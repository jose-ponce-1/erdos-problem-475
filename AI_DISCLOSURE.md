# AI & Computational Resource Disclosure (Leiden Declaration 2026 Compliant)

## Author & Role Transparency
- **Contributor:** Jose Antonio Ponce Cerón (`0joseponce0@gmail.com`, `github.com/jose-ponce-1`), Computer Science Engineering student (*Grado en Ingeniería Informática*), **Universidad de Málaga (UMA)**.
- **Problem:** Erdős Problem #475 (*Graham's Rearrangement Conjecture* in $\mathbb{F}_p \setminus \{0\}$) — dense frontier and Kravitz rectification theorems formally verified in Lean 4 (Palomar package).
- **Date:** 2026-12-24 (revised Comparator selection focusing strictly on the four dense and rectification theorems).
- **Scope of Human Contribution:** Software engineering, algorithmic problem formulation, pipeline architecture, compute funding (Google AI Pro subscription + local workstation), independent verifier design, and formal verification auditing in Lean 4.
- **Honest Mathematical Attribution:** I do **not** claim manual pure-mathematics authorship of AI-discovered proof constructions, case analyses, or Lean tactic proofs. The mathematical validity of the four compared theorems rests on machine-checked Lean 4 kernel verification of `Solution.lean` against `Challenge.lean` (zero `sorry` in `Solution.lean` and `LeanVerifier/*`, zero `native_decide`, standard Lean axioms only; `Challenge.lean` deliberately contains four `sorry` placeholders as the Palomar Comparator statement file).

## AI Models & Tools Used
- **LLM / Multi-Agent Reasoning, Proof Discovery & Adversarial Review:** Google AI Pro (Gemini / Antigravity multi-agent workflow with an isolated AI "Blind Mathematical Referee" subagent audit, executed 2026-12-22/23).
- **Deterministic Python Verification & Experimental Scripts:** Pure Python 3.13 scripts in `experiments/p475_fp_orderings/` (`verifier.py`, `orbit_solver.py`, `dense_complement_analysis.py`, `gen_small_primes_lean.py`, `p5_terrace_and_small_sets.py`, `adversarial_extremal_search.py`).
- **Formal Proof Assistant:** Lean 4 (`leanprover/lean4:v4.36.0`) with Mathlib (`v4.36.0`), matching `google-deepmind/formal-conjectures`.

## What Each Check Establishes (and Its Limits)
1. **Statement Integrity (`Challenge.lean` / `Solution.lean` / `comparator.json`):** Checked character-for-character against `IsValidOrdering` in `google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/475.lean` and verified mechanically by Palomar / `lake comparator` to establish that `Solution.lean` proves the exact four declarations stated in `Challenge.lean`.
2. **Lean 4 Kernel Verification:** `lake build LeanVerifier Challenge Solution` and `#print axioms` (`src/audit_proof.py`) establish for all four compared theorems in `Solution.lean` (and all proof modules in `LeanVerifier/*`) that:
   - `sorryAx` is **absent** (the four `sorry` placeholders reside solely in the `Challenge.lean` statement file),
   - `Lean.ofReduceBool` and `Lean.trustCompiler` (`native_decide`) are **absent**, and
   - only the standard Lean axioms `[propext, Classical.choice, Quot.sound]` appear.
   *(Kernel verification guarantees logical soundness of the formalized theorems under those axioms; it does not check informal prose, novelty, or bibliographic attribution.)*
3. **Independent Deterministic Python Tests & CI:** `experiments/p475_fp_orderings/verifier.py`, `tests/`, and GitHub Actions (`.github/workflows/verify.yml`, `.github/workflows/palomar-preflight.yml`) validate the finite computational experiments, regex/API helpers, and Lean axiom checks on the tested inputs.
4. **Automated Citation Identifier Lookup (`src/verify_citations.py`):** Queries `export.arxiv.org` (and Crossref for DOIs) to verify only that each cited arXiv identifier resolves to a returned entry with a non-empty title and an `/abs/` URL. **Limitation:** This script is strictly an identifier lookup; it does **not** verify cited authorship, mathematical claims, theorem numbering, or attribution. Author lists, theorem numbering (including Kravitz `arXiv:2407.01835` Theorems 1.2, 1.3, and 2.1), and mathematical attribution were checked separately against the arXiv metadata and source papers.
5. **AI Blind Adversarial Review:** Internal self-assessment using an isolated AI subagent (`VERDICT: PASS`, `OPEN_OBJECTIONS: 0` on the core dense, rectification, and absorption developments). This is an automated pre-check and does **not** substitute for human mathematical peer review.

---

## Declaración de Transparencia (Español — UMA / Palomar)
Como estudiante de **Grado en Ingeniería Informática en la Universidad de Málaga (UMA)**, financio, diseño y audito este pipeline abierto que combina modelos de IA (Google AI Pro / Gemini / Antigravity), verificadores deterministas en Python y verificación formal en **Lean 4 (`v4.36.0`)**. No me atribuyo ningún mérito matemático manual que corresponda a la IA: mi aportación es la ingeniería del sistema, la auditoría técnica y la verificación formal de los teoremas en `Solution.lean` y `LeanVerifier/*` mediante el kernel de Lean 4 (sin `sorry` ni `native_decide`, únicamente con axiomas estándar). Cada comprobación automatizada se limita estrictamente a lo que verifica (validez lógica en el kernel de Lean 4 para los enunciados formalizados; comprobación finita de instancias en Python; resolución de identificadores en `export.arxiv.org` para los IDs de arXiv), mientras que la prosa, la atribución bibliográfica y la interpretación requieren revisión editorial humana.
