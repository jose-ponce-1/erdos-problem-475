# AI & Computational Resource Disclosure (Leiden Declaration 2026 Compliant)

## Author & Role Transparency
- **Contributor:** Jose Antonio Ponce Cerón (`0joseponce0@gmail.com`, `github.com/jose-ponce-1`), Computer Science Engineering student (*Grado en Ingeniería Informática*), **Universidad de Málaga (UMA)**.
- **Problem:** Erdős Problem #475 (*Graham's Rearrangement Conjecture* in $\mathbb{F}_p \setminus \{0\}$) — v2 unconditional partial / frontier theorems formally verified in Lean 4 (`palomar-v2` package).
- **Date:** 2026-12-23.
- **Scope of Human Contribution:** Software engineering, algorithmic problem formulation, pipeline architecture, compute funding (Google AI Pro subscription + local workstation), independent verifier design, and zero-trust formal verification auditing in Lean 4.
- **Honest Mathematical Attribution:** I do **not** claim manual pure-mathematics authorship of AI-discovered proof constructions, case analyses, or Lean tactic proofs. Every mathematical claim in this repository rests exclusively on deterministic computational artifacts and machine-checked Lean 4 kernel verification (`zero sorry` in `Solution.lean`, `zero native_decide`, standard axioms only).

## AI Models & Tools Used
- **LLM / Multi-Agent Reasoning, Proof Discovery & Adversarial Review:** Google AI Pro (Gemini / Antigravity multi-agent workflow with isolated Blind Mathematical Referee subagent audit, executed 2026-12-22/23).
- **Deterministic Python Verification & Orbit Enumeration:** Pure Python 3.13 scripts in `experiments/p475_fp_orderings/` (`verifier.py`, `orbit_solver.py`, `dense_complement_analysis.py`, `gen_small_primes_lean.py`, `p5_terrace_and_small_sets.py`, `adversarial_extremal_search.py`).
- **Formal Proof Assistant:** Lean 4 (`leanprover/lean4:v4.36.0`) with Mathlib (`v4.36.0`), matching `google-deepmind/formal-conjectures`.

## What Was Independently Verified
1. **Statement Integrity:** Checked character-for-character and by definitional equality (`rfl`) against `google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/475.lean` (`IsValidOrdering`, upstream file unmodified), and packaged for `lake comparator` in `Challenge.lean` / `Solution.lean` / `comparator.json`.
2. **Kernel Verification:** Compiled cleanly with `lake build LeanVerifier Challenge Solution` and audited via `#print axioms` (`src/audit_proof.py`) confirming for all 7 flagship theorems in `Solution.lean`:
   - `sorryAx` is **absent**.
   - `Lean.ofReduceBool` and `Lean.trustCompiler` (`native_decide`) are **absent**.
   - Only standard Lean axioms `[propext, Classical.choice, Quot.sound]` appear.
3. **Independent Deterministic Verifier & CI:** Checked by pure-Python verifiers (`experiments/p475_fp_orderings/verifier.py`), unit tests (`tests/`), and automated GitHub Actions CI (`.github/workflows/verify.yml` and `.github/workflows/palomar-preflight.yml`).
4. **Bibliography Integrity:** All 9 cited arXiv papers in `RESEARCH.md` were programmatically verified against `export.arxiv.org` via `src/verify_citations.py` (`0` failures).
5. **Blind Adversarial Review:** Passed isolated blind mathematical referee audits (`VERDICT: PASS`, `OPEN_OBJECTIONS: 0`) for both v1 and v2.

---

## Declaración de Transparencia (Español — UMA / LinkedIn / Palomar)
Como estudiante de **Grado en Ingeniería Informática en la Universidad de Málaga (UMA)**, financio, diseño y audito este pipeline abierto que combina modelos de IA (Google AI Pro / Gemini / Antigravity), verificadores deterministas en Python y verificación formal en **Lean 4 (`v4.36.0`)**. No me atribuyo ningún mérito matemático manual que corresponda a la IA: mi aportación es la ingeniería del sistema, la verificación adversarial ciega y el blindaje formal mediante el kernel de Lean 4, garantizando reproducibilidad total y cero alucinaciones.
