# Erdős Problem #475 — Formal Lean 4 Unconditional Frontier Results (v2 / Palomar Package)

- **Problem:** Erdős Problem #475 (*Graham's Rearrangement Conjecture* in $\mathbb{F}_p \setminus \{0\}$)
- **Erdős Catalog:** `https://erdosproblems.com/475`
- **Canonical Upstream Statement:** `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/475.lean`, unmodified)
- **Contributor:** Jose Antonio Ponce Cerón (`0joseponce0@gmail.com`, `github.com/jose-ponce-1`), *Grado en Ingeniería Informática*, **Universidad de Málaga (UMA)**
- **Lean 4 Toolchain:** `leanprover/lean4:v4.36.0` (Mathlib `v4.36.0`)
- **Scope:** **Unconditional partial / frontier Lean 4 formalization** (does **not** resolve the full open conjecture `erdos_475` for all primes $p$ and all subsets $A$)

---

## Summary of Kernel-Verified Results (`Challenge.lean` / `Solution.lean`)

All seven theorems below use the exact character-for-character predicate `IsValidOrdering` from `FormalConjectures/ErdosProblems/475.lean` (stated inline in `Challenge.lean` using Mathlib primitives only). In `Solution.lean` and all proof modules under `LeanVerifier/`, every declaration compiles with **zero `sorry`**, **zero `native_decide`**, and depends exclusively on standard Lean axioms `[propext, Classical.choice, Quot.sound]`. (`Challenge.lean` is the Palomar Comparator statement file and deliberately contains seven `sorry` placeholders corresponding to the seven compared theorems.)

### Provenance & Claimed Contributions by Result

1. **Formalization / Adaptation of Kravitz Rectification (`|A|^{|A|} < p`, all primes `p`):**
   - `Erdos475.erdos_475_card_pow_lt` (`LeanVerifier/Erdos475Rectification.lean`): formalizes Kravitz's inductive positive-before-negative ordering in $\mathbb{Z} \setminus \{0\}$ (`arXiv:2407.01835`, Theorem 1.3) and adapts his Dirichlet pigeonhole rectification argument into the explicit finite-field bound $|A|^{|A|} < p$ for every prime $p$.
2. **Algebraic Small-Set Bound (`|A| ≤ 5`, all moduli `ZMod p`):**
   - `Erdos475.erdos_475_card_le_five` (`LeanVerifier/Erdos475Extended.lean`): gives a purely algebraic, zero-search Lean 4 proof for $|A| \le 5$ stated uniformly for `ZMod p` across every $p \in \mathbb{N}$ (prime, composite, and $p = 0$, where $\mathrm{ZMod}\ 0 \simeq \mathbb{Z}$), extending `card_le_three` in `FormalConjectures/ErdosProblems/475.lean`.
   - **Prior literature note:** For all finite cyclic groups ($p > 0$), this falls within the stronger prior small-set theorem $|A| \le 20$ for finite abelian groups by Costa, Della Fiore, Fontana & Vena (`arXiv:2603.20961`, building on earlier bounds such as Costa & Pellegrini `arXiv:2003.05939`, $|A| \le 12$). The claimed contribution here is the self-contained algebraic Lean 4 proof and its uniform all-moduli `ZMod p` statement, not priority over the finite abelian small-set bound.
3. **Closed-Form Dense Frontier (`p ≤ |A| + 4`, i.e., `|A| ≥ p - 4`, all primes `p`):**
   - `Erdos475.erdos_475_dense_ge_sub_four` (`LeanVerifier/Erdos475Dense4.lean`, built on `LeanVerifier/Erdos475Walecki.lean`): closed-form Walecki–FGM 2-arc splice and antipodal parity-reflection construction covering **both zero-sum and non-zero-sum** subsets for every prime $p$, extending the dense non-zero-sum regime $|A| \ge p - 3$ of Hicks, Ollis & Schmitt (`arXiv:1809.02684`). *(Note: an independent informal constructive proof covering $|A| = p - 4$ and $|A| = p - 5$ without Lean 4 formalization was concurrently submitted by Josep Tormo Costa on `erdosproblemaday.com/submission/hx29xm`, Dec 21–22, 2026.)*
4. **Zero-Sum Complement Absorption & `|A| = p - 5` Sub-Frontier (`-∑ A ∉ A ∪ {0}`):**
   - `Erdos475.erdos_475_of_neg_sum_not_mem` (for all $p \in \mathbb{N}$) and `Erdos475.erdos_475_dense_ge_sub_five_of_neg_sum_not_mem` (`LeanVerifier/Erdos475Extended.lean`): resolves every prime $p$ and every $A \subseteq \mathbb{F}_p \setminus \{0\}$ with $p \le |A| + 5$ whenever $p \le |A| + 4$ or $\sum_{a \in A} a \neq 0 \land -\sum_{a \in A} a \notin A$.
5. **All Primes `p < 17` (`p ∈ {2, 3, 5, 7, 11, 13}`) in the Lean 4 Kernel:**
   - `Erdos475.erdos_475_primes_below_seventeen` (`LeanVerifier/Erdos475SmallPrimes.lean`): extends `475.lean`'s `primes_below_eight` ($p < 8$) to $p < 17$, using analytic closure for $p \le 7$ and linear `O(N)` `decide +kernel` orbit certificates for $p \in \{11, 13\}$. *(Note: finite checks for larger primes up to $p \le 31$ / $p \le 43$ have been reported computationally outside Lean, e.g., Antoine Menauges on `erdosproblemaday.com`, Dec 2026; the contribution here is the kernel-verified Lean 4 coverage for $p < 17$.)*
6. **Unified Unconditional Frontier (v2):**
   - `Erdos475.erdos_475_unconditional_frontier_v2` (`Solution.lean` / `LeanVerifier/Erdos475Main.lean`): bundles the five prime-modulus conditions above into a single theorem.

---

## Exact Coverage vs. Literature-Combined Gap

- **Covered directly by the compared Lean theorems:**
  - All moduli $p \in \mathbb{N}$: $|A| \le 5$ and zero-sum complement absorption.
  - All primes $p$: every $A \subseteq \mathbb{F}_p \setminus \{0\}$ satisfying $p < 17$, $|A| \le 5$, $|A|^{|A|} < p$, $p \le |A| + 4$, or $\bigl(p \le |A| + 5 \land \sum_{a \in A} a \neq 0 \land -\sum_{a \in A} a \notin A\bigr)$.
- **Not covered by the compared Lean theorems themselves:**
  - For every prime $p \ge 17$, any subset $A \subseteq \mathbb{F}_p \setminus \{0\}$ with $6 \le |A| \le p - 5$, $|A|^{|A|} \ge p$, and (when $|A| = p - 5$) either $\sum_{a \in A} a = 0$ or $-\sum_{a \in A} a \in A$ — starting at $p = 17$ with $|A| = 6$ (specifically $6 \le |A| \le 11$ and the excluded $|A| = 12$ cases at $p = 17$).
- **Narrower gap obtained only by combining with external literature (not formalized here):**
  - Combining our dense Lean theorem $|A| \ge p - 4$ with external results reported in the literature — specifically Costa, Della Fiore, Fontana & Vena (`arXiv:2603.20961`, $|A| \le 20$ for finite abelian groups) and Pham & Sauermann (`arXiv:2602.15797`, all sufficiently large primes $p \ge p_0$; see also Kuang & Wang `arXiv:2610.34424` and Nguyen, Tran & Vu `arXiv:2610.40712` for $|A| \ge n_0$) — narrows the remaining open range of Erdős Problem #475 in the literature to $21 \le |A| \le p - 5$ for $29 \le p < p_0$ (with the $\sum_{a \in A} a \neq 0 \land -\sum_{a \in A} a \notin A$ sub-case of $|A| = p - 5$ also covered by `erdos_475_dense_ge_sub_five_of_neg_sum_not_mem`). None of those external literature theorems is formalized in this repository.

---

## Zero-Trust Reproduction Instructions

```bash
# 1. Build all Lean 4 modules (downloads prebuilt Mathlib v4.36.0 cache)
lake exe cache get
lake build LeanVerifier Challenge Solution

# 2. Run Python tests, automated arXiv identifier lookup, and Lean 4 axiom audits
pip install -e .
pytest tests/ -v
python -m src.verify_citations README.md AI_DISCLOSURE.md RESEARCH.md
python -m src.audit_proof --no-build --project-dir . \
  --module Solution \
  --theorem Erdos475.erdos_475_unconditional_frontier_v2
```

## Palomar Registry Configuration
Root-level Palomar files: [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean), [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml).

## AI & Compute Disclosure (Leiden Declaration 2026)
See [AI_DISCLOSURE.md](AI_DISCLOSURE.md).
