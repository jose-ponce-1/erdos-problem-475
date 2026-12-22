# AI & Computational Resource Disclosure (Leiden Declaration 2026 Compliant)

## Author & Role Transparency
- **Contributor:** Jose Antonio Ponce Cerón (`0joseponce0@gmail.com`, `github.com/jose-ponce-1`), Computer Science Engineering student (*Grado en Ingeniería Informática*), **Universidad de Málaga (UMA)**.
- **Problem:** Erdős Problem #475 (*Graham's Rearrangement Conjecture* in $\mathbb{F}_p \setminus \{0\}$) — unconditional partial / frontier theorems formally verified in Lean 4.
- **Date:** 2026-12-22.
- **Scope of Human Contribution:** Software engineering, algorithmic problem formulation, pipeline architecture, compute funding (Google AI Pro subscription + local workstation), independent verifier design, and zero-trust formal verification auditing in Lean 4.
- **Honest Mathematical Attribution:** I do **not** claim manual pure-mathematics authorship of AI-discovered proof constructions, case analyses, or Lean tactic proofs. Every mathematical claim in this repository rests exclusively on deterministic computational artifacts and machine-checked Lean 4 kernel verification (`zero sorry`, `zero native_decide`, standard axioms only).

## AI Models & Tools Used
- **LLM / Multi-Agent Reasoning, Proof Discovery & Adversarial Review:** Google AI Pro (Gemini / Antigravity agentic workflow with isolated Blind Mathematical Referee subagent audit, executed on 2026-12-22).
- **Deterministic Python Verification & Orbit Enumeration:** Pure Python 3.13 scripts in `experiments/p475_fp_orderings/` (`verifier.py`, `orbit_solver.py`, `dense_complement_analysis.py`, `gen_small_primes_lean.py`, `adversarial_extremal_search.py`).
- **Formal Proof Assistant:** Lean 4 (`leanprover/lean4:v4.36.0`) with Mathlib (`v4.36.0`), matching `google-deepmind/formal-conjectures`.

## What Was Independently Verified
1. **Statement Integrity:** Checked character-for-character and by definitional equality (`rfl`) against `google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/475.lean` (`IsValidOrdering`, upstream file unmodified).
2. **Kernel Verification:** Compiled cleanly with `lake build` and audited via `#print axioms` (`src/audit_proof.py`) confirming for all flagship theorems (`erdos_475_card_eq_sub_four`, `erdos_475_dense_ge_sub_four`, `erdos_475_int_bounded`, `erdos_475_card_pow_lt`, `erdos_475_primes_below_seventeen`, `erdos_475_unconditional_frontier`):
   - `sorryAx` is **absent**.
   - `Lean.ofReduceBool` and `Lean.trustCompiler` (`native_decide`) are **absent**.
   - Only standard Lean axioms `[propext, Classical.choice, Quot.sound]` appear (`cert11_ok` and `cert13_ok` via `decide +kernel` depend only on `[propext]`).
3. **Independent Deterministic Verifier & CI:** Checked by pure-Python verifiers (`experiments/p475_fp_orderings/verifier.py`), unit tests (`tests/`), and automated GitHub Actions CI (`.github/workflows/verify.yml`).
4. **Bibliography Integrity:** All 9 cited arXiv papers in `RESEARCH.md` and `README.md` were programmatically verified against `export.arxiv.org` via `src/verify_citations.py` (`0` failures).
5. **Blind Adversarial Review:** Passed an isolated blind mathematical referee audit (`VERDICT: PASS`, `OPEN_OBJECTIONS: 0`).

---

## Declaración de Transparencia (Español — UMA / LinkedIn / MathMining)
Como estudiante de **Grado en Ingeniería Informática en la Universidad de Málaga (UMA)**, financio, diseño y audito este pipeline abierto que combina modelos de IA (Google AI Pro / Gemini / Antigravity), verificadores deterministas en Python y verificación formal en **Lean 4 (`v4.36.0`)**. No me atribuyo ningún mérito matemático manual que corresponda a la IA: mi aportación es la ingeniería del sistema, la verificación adversarial ciega y el blindaje formal mediante el kernel de Lean 4, garantizando reproducibilidad total y cero alucinaciones.
