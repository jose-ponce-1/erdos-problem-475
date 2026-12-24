module

public import LeanVerifier.Erdos475Dense4
public import LeanVerifier.Erdos475Extended
public import LeanVerifier.Erdos475Rectification
public import LeanVerifier.Erdos475SmallPrimes

/-!
# Erdős Problem #475 — Unified Unconditional Frontier Bundle

Combines all kernel-verified unconditional regimes for Graham's Rearrangement Conjecture
in `𝔽_p \ {0}` matching `FormalConjectures/ErdosProblems/475.lean`:

1. **All primes `p < 17`** (`erdos_475_primes_below_seventeen`): `p ∈ {2, 3, 5, 7, 11, 13}`.
2. **Small sets `|A| ≤ 5`** (`erdos_475_card_le_five`, extending `erdos_475_card_le_three`): all moduli.
3. **Kravitz rectification `|A|^|A| < p`** (`erdos_475_card_pow_lt`): all primes `p`.
4. **Dense frontier `|A| ≥ p - 4`** (`erdos_475_dense_ge_sub_four`, written `p ≤ A.card + 4`
   to avoid `ℕ` truncated subtraction, covering both zero-sum and non-zero-sum sets): all primes `p`.
5. **Zero-sum absorption sub-frontier `|A| = p - 5` with `-∑ A ∉ A ∪ {0}`**
   (`erdos_475_dense_ge_sub_five_of_neg_sum_not_mem`): all primes `p`.

Verified 100% by the Lean 4 kernel (`v4.36.0`): only standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace LeanVerifier.Erdos475

/-- **Unified Unconditional Frontier Theorem for Erdős Problem #475 (v1):**
    For every prime `p` and every subset `A ⊆ 𝔽_p \ {0}`, if ANY of
    `p < 17`, `A.card ≤ 3`, `A.card ^ A.card < p`, or `p ≤ A.card + 4` holds,
    then `A` admits a valid ordering under the exact `IsValidOrdering` predicate of `475.lean`. -/
theorem erdos_475_unconditional_frontier :
    ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A →
      (p < 17 ∨ A.card ≤ 3 ∨ A.card ^ A.card < p ∨ p ≤ A.card + 4) →
      ∃ l : List (ZMod p), IsValidOrdering A l := by
  intro p hp A hzero hcond
  rcases hcond with hp17 | hle3 | hpow | hdense
  · exact erdos_475_primes_below_seventeen p hp17 hp A hzero
  · exact erdos_475_card_le_three A hzero hle3
  · exact erdos_475_card_pow_lt p hp A hzero hpow
  · exact erdos_475_dense_ge_sub_four p hp A hzero hdense

/-- **Unified Unconditional Frontier Theorem for Erdős Problem #475 (v2):**
    Strengthens v1 by upgrading `|A| ≤ 3` to `|A| ≤ 5` and adding the all-primes
    `|A| = p - 5` zero-sum complement absorption regime `p ≤ A.card + 5 ∧ A.sum id ≠ 0 ∧ -A.sum id ∉ A`. -/
theorem erdos_475_unconditional_frontier_v2 :
    ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A →
      (p < 17 ∨ A.card ≤ 5 ∨ A.card ^ A.card < p ∨ p ≤ A.card + 4 ∨
        (p ≤ A.card + 5 ∧ A.sum id ≠ 0 ∧ -A.sum id ∉ A)) →
      ∃ l : List (ZMod p), IsValidOrdering A l := by
  intro p hp A hzero hcond
  rcases hcond with hp17 | hle5 | hpow | hdense | ⟨h5, hsum_ne, hneg_not⟩
  · exact erdos_475_primes_below_seventeen p hp17 hp A hzero
  · exact erdos_475_card_le_five A hzero hle5
  · exact erdos_475_card_pow_lt p hp A hzero hpow
  · exact erdos_475_dense_ge_sub_four p hp A hzero hdense
  · exact erdos_475_dense_ge_sub_five_of_neg_sum_not_mem p hp A hzero h5
      (Or.inr ⟨hsum_ne, hneg_not⟩)

end LeanVerifier.Erdos475
