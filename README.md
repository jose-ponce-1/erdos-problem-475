# Erdős Problem #475 — Formal Lean 4 Dense Frontier and Rectification Results (Palomar Package)

- **Problem:** Erdős Problem #475 (*Graham's Rearrangement Conjecture* in $\mathbb{F}_p \setminus \{0\}$)
- **Erdős Catalog:** `https://erdosproblems.com/475`
- **Canonical Upstream Statement:** `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/475.lean`, unmodified)
- **Contributor:** Jose Antonio Ponce Cerón (`0joseponce0@gmail.com`, `github.com/jose-ponce-1`), *Grado en Ingeniería Informática*, **Universidad de Málaga (UMA)**
- **Lean 4 Toolchain:** `leanprover/lean4:v4.36.0` (Mathlib `v4.36.0`)
- **Scope:** **Unconditional dense and rectification Lean 4 formalization** (does **not** resolve the full open conjecture `erdos_475` for all primes $p$ and all subsets $A$)

---

## Summary of Compared Kernel-Verified Results (`Challenge.lean` / `Solution.lean`)

The Palomar Comparator selection (`comparator.json`) exposes **four purely analytic / algebraic theorems** using the exact character-for-character predicate `IsValidOrdering` from `FormalConjectures/ErdosProblems/475.lean` (stated inline in `Challenge.lean` using Mathlib primitives only). In `Solution.lean` and all proof modules under `LeanVerifier/`, every declaration compiles with **zero `sorry`**, **zero `native_decide`**, and depends exclusively on standard Lean axioms `[propext, Classical.choice, Quot.sound]` (with zero finite-case bitmask tables in `Solution.lean`'s import graph). `Challenge.lean` is the Palomar Comparator statement file and deliberately contains four `sorry` placeholders corresponding to the four compared theorems.

### Provenance & Claimed Contributions by Result

1. **Formalization of Kravitz's Integer Rearrangement Theorem (`ℤ \ {0}`, Theorem 1.3):**
   - `Erdos475.erdos_475_int` (`LeanVerifier/Erdos475Rectification.lean`): exact formalization of Kravitz (`arXiv:2407.01835`, Theorem 1.3) — every finite subset $A \subseteq \mathbb{Z} \setminus \{0\}$ admits a valid ordering with pairwise distinct nonempty partial sums, proved via Kravitz's positive-before-negative bounded ordering (`erdos_475_int_bounded`, keeping all partial sums in $[-\sum N, +\sum P]$).
2. **Explicit Finite-Field Rectification (`|A|^{|A|} < p`, all primes `p`):**
   - `Erdos475.erdos_475_card_pow_lt` (`LeanVerifier/Erdos475Rectification.lean`): combines `erdos_475_int_bounded` with a self-contained Dirichlet pigeonhole dilation directly in $\mathbb{F}_p^\times$ (in place of Lev's Freiman-isomorphism Theorem 2.1 used in Kravitz's proof of Theorem 1.2, `arXiv:2407.01835`) to prove the explicit bound $|A|^{|A|} < p$ for every prime $p$. For every prime $p \ge 7$, Kravitz's logarithmic condition $|A| \le \log p / \log \log p$ implies $|A|^{|A|} < p$, and the power condition covers additional cases (e.g., $p = 29, |A| = 3$, where $3^3 = 27 < 29$ while $\log 29 / \log \log 29 \approx 2.77$).
3. **Closed-Form Dense Frontier (`p ≤ |A| + 4`, i.e., `|A| ≥ p - 4`, all primes `p`):**
   - `Erdos475.erdos_475_dense_ge_sub_four` (`LeanVerifier/Erdos475Dense4.lean`, built on `LeanVerifier/Erdos475Walecki.lean`): closed-form Walecki–FGM 2-arc splice and antipodal parity-reflection construction covering **both zero-sum and non-zero-sum** subsets for every prime $p$, unconditionally extending the dense non-zero-sum regime $|A| \ge p - 3$ of Hicks, Ollis & Schmitt (`arXiv:1809.02684`). *(Note: an independent informal constructive proof covering $|A| = p - 4$ and $|A| = p - 5$ without Lean 4 formalization was concurrently submitted by Josep Tormo Costa on `erdosproblemaday.com/submission/hx29xm`, Dec 21–22, 2026.)*
4. **Dense `|A| = p - 5` Sub-Frontier via Zero-Sum Complement Absorption (`-∑ A ∉ A ∪ {0}`, all primes `p`):**
   - `Erdos475.erdos_475_dense_ge_sub_five_of_neg_sum_not_mem` (`LeanVerifier/Erdos475Extended.lean`): combines `erdos_475_dense_ge_sub_four` with zero-sum complement rotation-and-slice absorption to resolve every prime $p$ and every $A \subseteq \mathbb{F}_p \setminus \{0\}$ with $p \le |A| + 5$ whenever $p \le |A| + 4$ or $\sum_{a \in A} a \neq 0 \land -\sum_{a \in A} a \notin A$ (for odd primes $p \ge 5$ at $|A| = p - 5$, equivalently 3 of the 4 omitted nonzero residues sum to $0 \bmod p$).

*(Repository note: additional auxiliary modules from the earlier `erdosproblemaday.com` submission — `Erdos475SmallPrimes.lean`, `Erdos475Cert.lean`, `Erdos475Main.lean`, and the small-set helper theorems in `Erdos475Extended.lean` — remain in `LeanVerifier/` for repository continuity, but are **excluded** from `comparator.json`, `Challenge.lean`, `Solution.lean`, and the claimed results of this Palomar submission.)*

---

## Exact Coverage vs. Literature-Combined Gap

- **Covered directly by the four compared Lean theorems:**
  - Every finite subset $A \subseteq \mathbb{Z} \setminus \{0\}$ (`erdos_475_int`).
  - For every prime $p$: every $A \subseteq \mathbb{F}_p \setminus \{0\}$ satisfying $|A|^{|A|} < p$, $p \le |A| + 4$, or $\bigl(p \le |A| + 5 \land \sum_{a \in A} a \neq 0 \land -\sum_{a \in A} a \notin A\bigr)$. In particular, all subsets for primes $p \in \{2, 3, 5, 7\}$ are completely covered.
- **Not covered by the four compared Lean theorems themselves:**
  - For every prime $p \ge 11$, any subset $A \subseteq \mathbb{F}_p \setminus \{0\}$ with $|A|^{|A|} \ge p$ and $|A| \le p - 5$ such that (when $|A| = p - 5$) either $\sum_{a \in A} a = 0$ or $-\sum_{a \in A} a \in A$ — starting at $p = 11$ with $|A| = 3$ (specifically $3 \le |A| \le 5$ and the excluded $|A| = 6$ subsets at $p = 11$).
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
python -m src.verify_citations README.md
python -m src.verify_citations AI_DISCLOSURE.md
python -m src.verify_citations RESEARCH.md
for thm in \
  Erdos475.erdos_475_int \
  Erdos475.erdos_475_card_pow_lt \
  Erdos475.erdos_475_dense_ge_sub_four \
  Erdos475.erdos_475_dense_ge_sub_five_of_neg_sum_not_mem; do
  python -m src.audit_proof --no-build --project-dir . --module Solution --theorem "$thm"
done
```

## Palomar Registry Configuration
Root-level Palomar files: [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean), [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml).

## AI & Compute Disclosure (Leiden Declaration 2026)
See [AI_DISCLOSURE.md](AI_DISCLOSURE.md).
