import LeanVerifier.Erdos475Main

/-!
# Palomar Registry Solution Entrypoint — Erdős Problem #475

Re-exports the kernel-verified unconditional partial / frontier theorems for Erdős Problem #475
matching `FormalConjectures/ErdosProblems/475.lean`:
- `erdos_475_card_eq_sub_four` (`|A| = p - 4`, all primes `p`)
- `erdos_475_dense_ge_sub_four` (`p ≤ |A| + 4`, all primes `p`, zero-sum and non-zero-sum)
- `erdos_475_card_pow_lt` (`|A|^|A| < p`, all primes `p`)
- `erdos_475_primes_below_seventeen` (`p < 17`)
- `erdos_475_unconditional_frontier` (unified unconditional frontier)

Zero `sorryAx`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace PalomarErdos475Solution

open LeanVerifier.Erdos475

theorem dense_ge_sub_four :
    ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A →
      p ≤ A.card + 4 → ∃ l : List (ZMod p), IsValidOrdering A l :=
  erdos_475_dense_ge_sub_four

theorem card_pow_lt :
    ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A →
      A.card ^ A.card < p → ∃ l : List (ZMod p), IsValidOrdering A l :=
  erdos_475_card_pow_lt

theorem primes_below_seventeen :
    ∀ (p : ℕ), p < 17 → p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A →
      ∃ l : List (ZMod p), IsValidOrdering A l :=
  erdos_475_primes_below_seventeen

theorem unconditional_frontier :
    ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A →
      (p < 17 ∨ A.card ≤ 3 ∨ A.card ^ A.card < p ∨ p ≤ A.card + 4) →
      ∃ l : List (ZMod p), IsValidOrdering A l :=
  erdos_475_unconditional_frontier

end PalomarErdos475Solution
