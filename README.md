# Erdős Problem #475 — Formal Lean 4 Unconditional Frontier Results

![Formal Verification CI](https://github.com/jose-ponce-1/erdos-problem-475/actions/workflows/verify.yml/badge.svg)

- **Problem:** Erdős Problem #475 (*Graham's Rearrangement Conjecture* in $\mathbb{F}_p \setminus \{0\}$)
- **Erdős Catalog:** `https://erdosproblems.com/475`
- **Canonical Upstream Statement:** `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/475.lean`, unmodified)
- **Contributor:** Jose Antonio Ponce Cerón (`0joseponce0@gmail.com`, `github.com/jose-ponce-1`), *Grado en Ingeniería Informática*, **Universidad de Málaga (UMA)**
- **Lean 4 Toolchain:** `leanprover/lean4:v4.36.0` (Mathlib `v4.36.0`)
- **Scope:** **Unconditional partial / frontier advance** (does **not** claim full resolution of `erdos_475` for all $p$ and all $A$)

---

## Summary of Kernel-Verified Results

All theorems below use the exact character-for-character predicate `IsValidOrdering` from `FormalConjectures/ErdosProblems/475.lean` (verified definitionally equal via `rfl`), compile with **zero `sorry`**, **zero `native_decide`**, and depend exclusively on standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

1. **New Unconditional All-Primes Dense Frontier (`|A| ≥ p - 4`):**
   - `LeanVerifier.Erdos475.erdos_475_card_eq_sub_four` and `LeanVerifier.Erdos475.erdos_475_dense_ge_sub_four` (`lean_verifier/LeanVerifier/Erdos475Dense4.lean`, built on `Erdos475Walecki.lean`):
     $$\forall p \text{ prime},\; \forall A \subseteq \mathbb{F}_p \setminus \{0\},\quad p \le |A| + 4 \implies \exists l,\; \mathrm{IsValidOrdering}(A, l).$$
   - Moves the unconditional all-primes dense frontier beyond Hicks–Ollis–Schmitt (2019, `arXiv:1809.02684`, $|A| \ge p - 3$ non-zero-sum) to $|A| \ge p - 4$ covering **both zero-sum and non-zero-sum subsets** for every prime $p$, via a completely closed-form, zero-search Walecki–FGM 2-arc splice construction with an antipodal parity-reflection lemma.
   - Formulated as `p ≤ A.card + 4` to avoid `ℕ` truncated subtraction on small primes ($p \in \{2, 3\}$).

2. **Explicit Kravitz Rectification Bound (`|A|^|A| < p`) and $\mathbb{Z} \setminus \{0\}$ Theorem:**
   - `LeanVerifier.Erdos475.erdos_475_int_bounded` and `LeanVerifier.Erdos475.erdos_475_card_pow_lt` (`lean_verifier/LeanVerifier/Erdos475Rectification.lean`):
     $$\forall p \text{ prime},\; \forall A \subseteq \mathbb{F}_p \setminus \{0\},\quad |A|^{|A|} < p \implies \exists l,\; \mathrm{IsValidOrdering}(A, l).$$
   - Self-contained formalization of Dirichlet's pigeonhole principle in `ZMod p` combined with Kravitz's inductive positive-before-negative ordering in $\mathbb{Z} \setminus \{0\}$ (`arXiv:2407.01835`).

3. **All Primes `p < 17` (`p ∈ {2, 3, 5, 7, 11, 13}`):**
   - `LeanVerifier.Erdos475.erdos_475_primes_below_seventeen` (`lean_verifier/LeanVerifier/Erdos475SmallPrimes.lean`):
     extends `475.lean`'s `primes_below_eight` ($p < 8$) to $p < 17$.
   - $p \in \{2, 3, 5, 7\}$ are closed 100% analytically via `erdos_475_card_le_three` + `erdos_475_dense_ge_sub_four` (zero brute force).
   - $p = 11$ ($4 \le |A| \le 6$: 70 multiplicative orbits $\to$ 336 normalized odd bitmasks) and $p = 13$ ($4 \le |A| \le 8$: 298 multiplicative orbits $\to$ 1,749 normalized odd bitmasks) are closed by a linear `O(N)` kernel check via `decide +kernel` (zero `native_decide`, matching `475.lean`'s `checkBelow_eight`) with a complete formal soundness bridge bitmask $\leftrightarrow$ `Finset (ZMod p)`.

4. **Unified Unconditional Frontier Bundle:**
   - `LeanVerifier.Erdos475.erdos_475_unconditional_frontier` (`lean_verifier/LeanVerifier/Erdos475Main.lean`):
     ```lean
     theorem erdos_475_unconditional_frontier :
         ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A →
           (p < 17 ∨ A.card ≤ 3 ∨ A.card ^ A.card < p ∨ p ≤ A.card + 4) →
           ∃ l : List (ZMod p), IsValidOrdering A l
     ```

### Honest Scope & Remaining Open Gap
Asymptotic 2026 papers (`arXiv:2602.15797`, `arXiv:2610.34424`, `arXiv:2610.40712`) prove Graham's conjecture for sufficiently large primes/sets with non-effective probabilistic absorption constants, while Costa–Della Fiore–Fontana–Vena (`arXiv:2603.20961`) prove $|A| \le 20$ in all finite abelian groups. Combined with our new dense bound $|A| \ge p - 4$, the open intermediate gap remains $21 \le |A| \le p - 5$ for intermediate primes $29 \le p < p_0$. See [RESEARCH.md](RESEARCH.md) for the full literature audit and strict separation between formal proofs and numerical experiments.

---

## Zero-Trust Reproduction Instructions

```bash
# 1. Build all Lean 4 modules (downloads prebuilt Mathlib v4.36.0 cache)
cd lean_verifier
lake exe cache get
lake build

# 2. Run zero-trust Lean 4 axiom audits, citation verifier, and Python unit tests
cd ..
pip install -e .
pytest tests/ -v
python -m src.verify_citations README.md AI_DISCLOSURE.md RESEARCH.md
python -m src.audit_proof --no-build --project-dir lean_verifier \
  --module LeanVerifier.Erdos475Main \
  --theorem LeanVerifier.Erdos475.erdos_475_unconditional_frontier
```

Expected `#print axioms` output:
```text
'LeanVerifier.Erdos475.erdos_475_unconditional_frontier' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Palomar Registry Bundle
See [`palomar/`](palomar/) (`Challenge.lean`, `Solution.lean`, `formalization.yaml`) for the ready-to-register `palomar-registry.org` artifacts.

## AI & Compute Disclosure (Leiden Declaration 2026)
See [AI_DISCLOSURE.md](AI_DISCLOSURE.md).
