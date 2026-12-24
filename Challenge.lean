module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Erdős Problem #475 — Unconditional Frontier Theorems (Graham's Rearrangement Conjecture)

Human-auditable, Mathlib-only statement surface verified by `lake comparator` against
`Solution.lean`. Every theorem below uses the exact valid-ordering predicate from
`google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/475.lean` stated
inline using Mathlib primitives only (`Finset`, `ZMod`, `List`, `Finset.Icc`, `List.take`,
`List.sum`), with zero custom definitions:

An ordering `l : List (ZMod p)` of a finite set `A : Finset (ZMod p)` is valid iff
`l.Nodup ∧ l.toFinset = A` and all nonempty prefix sums `(l.take m).sum` (`1 ≤ m ≤ l.length`)
are pairwise distinct modulo `p`. The empty partial sum is excluded, so an intermediate or
total partial sum may equal `0 mod p`.

## Advertised Theorems (v2 Unconditional Frontier)
1. `Erdos475.erdos_475_card_le_five`: purely algebraic zero-search proof of `|A| ≤ 5` for every
   modulus `p : ℕ` (`ZMod p`, prime, composite, or `0`; finite cyclic cases `p > 0` fall within
   the stronger prior bound `|A| ≤ 20` for finite abelian groups in `arXiv:2603.20961`).
2. `Erdos475.erdos_475_card_pow_lt`: formalization/adaptation of Kravitz rectification
   (`arXiv:2407.01835`) to the explicit bound `|A|^{|A|} < p` for every prime `p`.
3. `Erdos475.erdos_475_dense_ge_sub_four`: closed-form Walecki–FGM dense frontier `p ≤ |A| + 4`
   (`|A| ≥ p - 4`, covering both zero-sum and non-zero-sum subsets) for every prime `p`.
4. `Erdos475.erdos_475_of_neg_sum_not_mem`: zero-sum complement absorption for every modulus `p : ℕ`.
5. `Erdos475.erdos_475_dense_ge_sub_five_of_neg_sum_not_mem`: all-primes dense sub-frontier
   `p ≤ |A| + 5` when `p ≤ |A| + 4` or `A.sum id ≠ 0 ∧ -A.sum id ∉ A`.
6. `Erdos475.erdos_475_primes_below_seventeen`: all primes `p < 17` (`p ∈ {2, 3, 5, 7, 11, 13}`).
7. `Erdos475.erdos_475_unconditional_frontier_v2`: unified unconditional prime-modulus frontier bundle.

Note: This file is the Palomar Comparator statement surface; the seven `sorry` placeholders below
are deliberate and are proved with zero `sorry` in `Solution.lean`.
-/

@[expose] public section

namespace Erdos475

/-- Every subset `A ⊆ ZMod p \ {0}` with at most `5` elements admits a valid ordering
    (holds for every modulus `p : ℕ`, prime or composite). -/
theorem erdos_475_card_le_five {p : ℕ} (A : Finset (ZMod p)) (hzero : (0 : ZMod p) ∉ A)
    (hcard : A.card ≤ 5) :
    ∃ l : List (ZMod p),
      l.Nodup ∧ l.toFinset = A ∧
        ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,
          (l.take m).sum = (l.take n).sum → m = n := by
  sorry

/-- Explicit Kravitz rectification (`arXiv:2407.01835`): for every prime `p` and every
    `A ⊆ 𝔽_p \ {0}` with `|A|^{|A|} < p`, `A` admits a valid ordering. -/
theorem erdos_475_card_pow_lt :
    ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A → A.card ^ A.card < p →
      ∃ l : List (ZMod p),
        l.Nodup ∧ l.toFinset = A ∧
          ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,
            (l.take m).sum = (l.take n).sum → m = n := by
  sorry

/-- Unconditional all-primes dense frontier (`|A| ≥ p - 4`, written `p ≤ A.card + 4` to avoid
    `ℕ` truncated subtraction on small primes): holds for every prime `p` and every
    `A ⊆ 𝔽_p \ {0}` (both zero-sum and non-zero-sum). -/
theorem erdos_475_dense_ge_sub_four :
    ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A → p ≤ A.card + 4 →
      ∃ l : List (ZMod p),
        l.Nodup ∧ l.toFinset = A ∧
          ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,
            (l.take m).sum = (l.take n).sum → m = n := by
  sorry

/-- Zero-Sum Complement Absorption: for any `p : ℕ` and `A ⊆ ZMod p`, if `S = A.sum id ≠ 0`
    and `-S ∉ A`, any valid ordering of `insert (-S) A` rotates and slices to a valid
    ordering of `A`. -/
theorem erdos_475_of_neg_sum_not_mem {p : ℕ} (A : Finset (ZMod p))
    (hsum_ne : A.sum id ≠ 0) (hneg_not : -A.sum id ∉ A)
    (hins : ∃ l' : List (ZMod p),
      l'.Nodup ∧ l'.toFinset = insert (-A.sum id) A ∧
        ∀ m ∈ Finset.Icc 1 l'.length, ∀ n ∈ Finset.Icc 1 l'.length,
          (l'.take m).sum = (l'.take n).sum → m = n) :
    ∃ l : List (ZMod p),
      l.Nodup ∧ l.toFinset = A ∧
        ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,
          (l.take m).sum = (l.take n).sum → m = n := by
  sorry

/-- Unconditional all-primes dense sub-frontier at `|A| = p - 5`: for every prime `p` and
    every `A ⊆ 𝔽_p \ {0}` with `p ≤ A.card + 5`, if `p ≤ A.card + 4` or
    `A.sum id ≠ 0 ∧ -A.sum id ∉ A`, then `A` admits a valid ordering. -/
theorem erdos_475_dense_ge_sub_five_of_neg_sum_not_mem :
    ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A →
      p ≤ A.card + 5 →
      (p ≤ A.card + 4 ∨ (A.sum id ≠ 0 ∧ -A.sum id ∉ A)) →
      ∃ l : List (ZMod p),
        l.Nodup ∧ l.toFinset = A ∧
          ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,
            (l.take m).sum = (l.take n).sum → m = n := by
  sorry

/-- All primes strictly below `17` (`p ∈ {2, 3, 5, 7, 11, 13}`): every subset
    `A ⊆ 𝔽_p \ {0}` admits a valid ordering. -/
theorem erdos_475_primes_below_seventeen :
    ∀ (p : ℕ), p < 17 → p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A →
      ∃ l : List (ZMod p),
        l.Nodup ∧ l.toFinset = A ∧
          ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,
            (l.take m).sum = (l.take n).sum → m = n := by
  sorry

/-- Unified Unconditional Frontier Theorem (v2) for Erdős Problem #475. -/
theorem erdos_475_unconditional_frontier_v2 :
    ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A →
      (p < 17 ∨ A.card ≤ 5 ∨ A.card ^ A.card < p ∨ p ≤ A.card + 4 ∨
        (p ≤ A.card + 5 ∧ A.sum id ≠ 0 ∧ -A.sum id ∉ A)) →
      ∃ l : List (ZMod p),
        l.Nodup ∧ l.toFinset = A ∧
          ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,
            (l.take m).sum = (l.take n).sum → m = n := by
  sorry

end Erdos475
