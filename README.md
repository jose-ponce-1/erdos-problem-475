# Erdős Problem #475 — Formal Lean 4 Unconditional Frontier Results (v2 / Palomar Package)

- **Problem:** Erdős Problem #475 (*Graham's Rearrangement Conjecture* in $\mathbb{F}_p \setminus \{0\}$)
- **Erdős Catalog:** `https://erdosproblems.com/475`
- **Canonical Upstream Statement:** `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/475.lean`, unmodified)
- **Contributor:** Jose Antonio Ponce Cerón (`0joseponce0@gmail.com`, `github.com/jose-ponce-1`), *Grado en Ingeniería Informática*, **Universidad de Málaga (UMA)**
- **Lean 4 Toolchain:** `leanprover/lean4:v4.36.0` (Mathlib `v4.36.0`)
- **Scope:** **Unconditional partial / frontier Lean 4 formalization** (does **not** claim full resolution of `erdos_475` for all $p$ and all $A$)

---

## Summary of Kernel-Verified Results (`Challenge.lean` / `Solution.lean`)

All seven theorems below use the exact character-for-character predicate `IsValidOrdering` from `FormalConjectures/ErdosProblems/475.lean` (stated inline in `Challenge.lean` using Mathlib primitives only), compile with **zero `sorry`** in `Solution.lean`, **zero `native_decide`**, and depend exclusively on standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

1. **Algebraic Small-Set Bound (`|A| ≤ 5`, all moduli `ZMod p`):**
   - `Erdos475.erdos_475_card_le_five` (`LeanVerifier/Erdos475Extended.lean`): extends `475.lean`'s `card_le_three` to $|A| \le 5$ for every modulus $p \in \mathbb{N}$ (prime or composite) with zero search.
2. **Explicit Kravitz Rectification (`|A|^|A| < p`, all primes `p`):**
   - `Erdos475.erdos_475_card_pow_lt` (`LeanVerifier/Erdos475Rectification.lean`): self-contained formalization of Dirichlet's pigeonhole principle in `ZMod p` combined with Kravitz's inductive ordering in $\mathbb{Z} \setminus \{0\}$ (`arXiv:2407.01835`).
3. **Unconditional All-Primes Dense Frontier (`p ≤ |A| + 4`, i.e., `|A| ≥ p - 4`):**
   - `Erdos475.erdos_475_dense_ge_sub_four` (`LeanVerifier/Erdos475Dense4.lean`, built on `LeanVerifier/Erdos475Walecki.lean`): closed-form Walecki–FGM 2-arc splice and antipodal parity-reflection construction covering both zero-sum and non-zero-sum subsets for every prime $p$, extending Hicks–Ollis–Schmitt (`arXiv:1809.02684`, $|A| \ge p - 3$). *(Note: an independent informal constructive proof for $|A| = p - 4$ and $|A| = p - 5$ without Lean 4 formalization was concurrently submitted by Josep Tormo Costa on `erdosproblemaday.com/submission/hx29xm`, Dec 21–22, 2026.)*
4. **Zero-Sum Complement Absorption & `|A| = p - 5` Sub-Frontier (`-∑ A ∉ A ∪ {0}`):**
   - `Erdos475.erdos_475_of_neg_sum_not_mem` and `Erdos475.erdos_475_dense_ge_sub_five_of_neg_sum_not_mem` (`LeanVerifier/Erdos475Extended.lean`): resolves every prime $p$ and every $A \subseteq \mathbb{F}_p \setminus \{0\}$ with $p \le |A| + 5$ whenever $p \le |A| + 4$ or $\sum_{a \in A} a \neq 0 \land -\sum_{a \in A} a \notin A$.
5. **All Primes `p < 17` (`p ∈ {2, 3, 5, 7, 11, 13}`):**
   - `Erdos475.erdos_475_primes_below_seventeen` (`LeanVerifier/Erdos475SmallPrimes.lean`): extends `475.lean`'s `primes_below_eight` ($p < 8$) to $p < 17$, using analytic closure for $p \le 7$ and linear `O(N)` `decide +kernel` orbit certificates for $p \in \{11, 13\}$.
6. **Unified Unconditional Frontier (v2):**
   - `Erdos475.erdos_475_unconditional_frontier_v2` (`Solution.lean` / `LeanVerifier/Erdos475Main.lean`).

---

## Zero-Trust Reproduction Instructions

```bash
# 1. Build all Lean 4 modules (downloads prebuilt Mathlib v4.36.0 cache)
lake exe cache get
lake build LeanVerifier Challenge Solution

# 2. Run Python tests, citation verifier, and Lean 4 axiom audits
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
