"""Tests for Lean 4 zero-trust axiom & statement integrity auditing (root Lake layout)."""

from __future__ import annotations

import re
from pathlib import Path

import pytest

from src.audit_proof import (
    ALLOWED_AXIOMS,
    check_lean_theorem_axioms,
    parse_print_axioms,
)

PROJECT_ROOT = Path(".")

CANONICAL_IS_VALID_ORDERING = (
    "abbrev IsValidOrdering {p : ℕ} (A : Finset (ZMod p)) (l : List (ZMod p)) : Prop :=\n"
    "  l.Nodup ∧ l.toFinset = A ∧\n"
    "    ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,\n"
    "      (l.take m).sum = (l.take n).sum → m = n"
)


def _needs_build() -> bool:
    return not (PROJECT_ROOT / ".lake" / "build" / "lib" / "lean" / "Solution.olean").exists()


def test_parse_print_axioms_detects_disallowed() -> None:
    found_ok, ax_ok = parse_print_axioms(
        "'Foo.bar' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
        "Foo.bar",
    )
    assert found_ok is True
    assert [a for a in ax_ok if a not in ALLOWED_AXIOMS] == []

    found_bad, ax_bad = parse_print_axioms(
        "'Foo.bad' depends on axioms: [propext, sorryAx, Lean.ofReduceBool]\n",
        "Foo.bad",
    )
    assert found_bad is True
    assert "sorryAx" in [a for a in ax_bad if a not in ALLOWED_AXIOMS]
    assert "Lean.ofReduceBool" in [a for a in ax_bad if a not in ALLOWED_AXIOMS]


@pytest.mark.parametrize(
    ("module_import", "theorem_name"),
    [
        ("Solution", "Erdos475.erdos_475_card_le_five"),
        ("Solution", "Erdos475.erdos_475_card_pow_lt"),
        ("Solution", "Erdos475.erdos_475_dense_ge_sub_four"),
        ("Solution", "Erdos475.erdos_475_of_neg_sum_not_mem"),
        ("Solution", "Erdos475.erdos_475_dense_ge_sub_five_of_neg_sum_not_mem"),
        ("Solution", "Erdos475.erdos_475_primes_below_seventeen"),
        ("Solution", "Erdos475.erdos_475_unconditional_frontier_v2"),
    ],
)
def test_solution_theorems_pass_audit(module_import: str, theorem_name: str) -> None:
    res = check_lean_theorem_axioms(
        project_dir=PROJECT_ROOT,
        module_import=module_import,
        theorem_full_name=theorem_name,
        ensure_build=_needs_build(),
    )
    assert res.is_valid is True, f"{res.reason}\n{res.raw_stdout}\n{res.raw_stderr}"
    assert res.disallowed_axioms == []
    assert "sorryAx" not in res.axioms
    assert "Lean.ofReduceBool" not in res.axioms
    assert "Lean.trustCompiler" not in res.axioms


def test_is_valid_ordering_and_zero_sorry_in_solution_and_proofs() -> None:
    base_text = (PROJECT_ROOT / "LeanVerifier" / "Erdos475Base.lean").read_text(encoding="utf-8")
    normalized_base = base_text.replace("\r\n", "\n")
    assert CANONICAL_IS_VALID_ORDERING in normalized_base

    lean_files = [PROJECT_ROOT / "Solution.lean"] + sorted((PROJECT_ROOT / "LeanVerifier").glob("*.lean"))
    for lean_file in lean_files:
        body = lean_file.read_text(encoding="utf-8")
        body = re.sub(r"/-.*?-/", "", body, flags=re.DOTALL)
        body = re.sub(r"--[^\n]*", "", body)
        assert not re.search(r"\bsorry\b", body), f"Found sorry in {lean_file}"
        assert not re.search(r"\bnative_decide\b", body), f"Found native_decide in {lean_file}"
        assert not re.search(r"\baxiom\b", body), f"Found custom axiom in {lean_file}"
