"""Zero-Trust Lean 4 proof & statement integrity auditor.

Verifies that:
1. A Lean 4 theorem compiles cleanly via `lake`.
2. `#print axioms` reports ZERO `sorryAx`, ZERO compiler-trust shortcuts
   (`Lean.ofReduceBool`, `Lean.trustCompiler`), and ZERO custom axioms
   outside `{propext, Classical.choice, Quot.sound}`.
3. Upstream statements in `external/formal-conjectures` were not silently modified.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import uuid
from dataclasses import asdict, dataclass
from pathlib import Path

ALLOWED_AXIOMS: frozenset[str] = frozenset(
    {
        "propext",
        "Classical.choice",
        "Quot.sound",
    }
)

FORBIDDEN_KNOWN_AXIOMS: frozenset[str] = frozenset(
    {
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
    }
)


@dataclass
class AuditResult:
    is_valid: bool
    theorem: str
    module: str
    axioms: list[str]
    disallowed_axioms: list[str]
    reason: str
    raw_stdout: str = ""
    raw_stderr: str = ""

    def to_dict(self) -> dict:
        return asdict(self)


def _lean_env() -> dict[str, str]:
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    current_path = env.get("PATH", "")
    if elan_bin.lower() not in current_path.lower():
        env["PATH"] = f"{elan_bin}{os.pathsep}{current_path}"
    env["PYTHONUTF8"] = "1"
    return env


def parse_print_axioms(output: str, theorem_full_name: str) -> tuple[bool, list[str]]:
    """Parse `#print axioms <name>` output from Lean 4.

    Returns (found_directive_output, axioms_list).
    """
    no_axioms_pat = re.compile(
        r"'[^']+'\s+does not depend on any axioms", re.MULTILINE
    )
    if no_axioms_pat.search(output):
        return True, []

    dep_pat = re.compile(
        r"'[^']+'\s+depends on axioms:\s*\[([^\]]*)\]", re.MULTILINE | re.DOTALL
    )
    match = dep_pat.search(output)
    if not match:
        return False, []

    raw_items = match.group(1).strip()
    if not raw_items:
        return True, []
    axioms = [item.strip() for item in raw_items.split(",") if item.strip()]
    return True, axioms


def check_lean_theorem_axioms(
    project_dir: Path,
    module_import: str,
    theorem_full_name: str,
    ensure_build: bool = True,
    timeout_seconds: int = 180,
) -> AuditResult:
    """Compile module (if requested) and audit `#print axioms <theorem_full_name>`."""
    project_dir = Path(project_dir).resolve()
    env = _lean_env()

    if ensure_build:
        build_proc = subprocess.run(
            ["lake", "build", module_import],
            cwd=str(project_dir),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_seconds,
        )
        if build_proc.returncode != 0:
            return AuditResult(
                is_valid=False,
                theorem=theorem_full_name,
                module=module_import,
                axioms=[],
                disallowed_axioms=[],
                reason=f"`lake build {module_import}` failed with code {build_proc.returncode}",
                raw_stdout=build_proc.stdout,
                raw_stderr=build_proc.stderr,
            )

    tmp_name = f"_audit_driver_{uuid.uuid4().hex[:10]}.lean"
    tmp_path = project_dir / tmp_name
    driver_code = f"import {module_import}\n#print axioms {theorem_full_name}\n"

    try:
        tmp_path.write_text(driver_code, encoding="utf-8")
        proc = subprocess.run(
            ["lake", "env", "lean", tmp_name],
            cwd=str(project_dir),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_seconds,
        )
    finally:
        if tmp_path.exists():
            tmp_path.unlink()

    combined = f"{proc.stdout}\n{proc.stderr}"
    if proc.returncode != 0:
        return AuditResult(
            is_valid=False,
            theorem=theorem_full_name,
            module=module_import,
            axioms=[],
            disallowed_axioms=[],
            reason=f"`lake env lean` failed with code {proc.returncode}",
            raw_stdout=proc.stdout,
            raw_stderr=proc.stderr,
        )

    found, axioms = parse_print_axioms(combined, theorem_full_name)
    if not found:
        return AuditResult(
            is_valid=False,
            theorem=theorem_full_name,
            module=module_import,
            axioms=[],
            disallowed_axioms=[],
            reason="Could not parse `#print axioms` output from Lean.",
            raw_stdout=proc.stdout,
            raw_stderr=proc.stderr,
        )

    disallowed = [ax for ax in axioms if ax not in ALLOWED_AXIOMS]
    if disallowed:
        return AuditResult(
            is_valid=False,
            theorem=theorem_full_name,
            module=module_import,
            axioms=axioms,
            disallowed_axioms=disallowed,
            reason=f"Disallowed axioms detected: {', '.join(disallowed)}",
            raw_stdout=proc.stdout,
            raw_stderr=proc.stderr,
        )

    return AuditResult(
        is_valid=True,
        theorem=theorem_full_name,
        module=module_import,
        axioms=axioms,
        disallowed_axioms=[],
        reason="Kernel-verified: zero sorryAx and only standard Lean axioms.",
        raw_stdout=proc.stdout,
        raw_stderr=proc.stderr,
    )


def check_formal_conjectures_unmodified(fc_dir: Path, problem_number: int) -> bool:
    """Verify upstream FormalConjectures/ErdosProblems/<N>.lean matches git HEAD."""
    fc_dir = Path(fc_dir).resolve()
    rel_path = f"FormalConjectures/ErdosProblems/{problem_number}.lean"
    target = fc_dir / rel_path
    if not target.exists():
        return False

    proc = subprocess.run(
        ["git", "-C", str(fc_dir), "diff", "--quiet", "HEAD", "--", rel_path],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    return proc.returncode == 0


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Audit a Lean 4 theorem for sorryAx and non-standard axioms."
    )
    parser.add_argument("--project-dir", type=Path, required=True)
    parser.add_argument("--module", required=True, help="Lean module import name")
    parser.add_argument("--theorem", required=True, help="Full theorem name")
    parser.add_argument(
        "--no-build",
        action="store_true",
        help="Skip `lake build <module>` before running `#print axioms`",
    )
    parser.add_argument(
        "--check-fc-problem",
        type=int,
        default=None,
        help="Optionally verify FormalConjectures/ErdosProblems/<N>.lean is unmodified",
    )
    parser.add_argument(
        "--fc-dir",
        type=Path,
        default=Path("external/formal-conjectures"),
    )
    args = parser.parse_args()

    result = check_lean_theorem_axioms(
        project_dir=args.project_dir,
        module_import=args.module,
        theorem_full_name=args.theorem,
        ensure_build=not args.no_build,
    )
    payload = result.to_dict()
    if args.check_fc_problem is not None:
        fc_clean = check_formal_conjectures_unmodified(args.fc_dir, args.check_fc_problem)
        payload["formal_conjectures_unmodified"] = fc_clean
        if not fc_clean:
            payload["is_valid"] = False
            payload["reason"] += f" | Upstream ErdosProblems/{args.check_fc_problem}.lean modified!"

    print(json.dumps(payload, indent=2, ensure_ascii=False))
    return 0 if payload["is_valid"] else 1


if __name__ == "__main__":
    sys.exit(main())
