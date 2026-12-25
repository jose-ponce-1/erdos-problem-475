module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Erdős Problem #475 — Dense and Rectification Results (Graham's Rearrangement Conjecture)

Human-auditable, Mathlib-only statement surface verified by `lake comparator` against
`Solution.lean`. Every finite-field theorem below uses the exact valid-ordering predicate from
`google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/475.lean` stated inline
using Mathlib primitives only (`Finset`, `ZMod`, `ℤ`, `List`, `Finset.Icc`, `List.take`,
`List.sum`), with zero custom definitions:

An ordering `l` of a finite set `A` is valid iff `l.Nodup ∧ l.toFinset = A` and all nonempty
prefix sums `(l.take m).sum` (`1 ≤ m ≤ l.length`) are pairwise distinct. The empty partial sum
is excluded, so an intermediate or total partial sum may equal `0`.

## Advertised Theorems (Dense and Rectification Focus)
1. `Erdos475.erdos_475_int`: formalization of Kravitz (`arXiv:2407.01835`, Theorem 1.3) — every
   finite subset `A ⊆ ℤ \ {0}` admits a valid ordering.
2. `Erdos475.erdos_475_card_pow_lt`: explicit finite-field rectification bound `|A|^{|A|} < p`
   for every prime `p`, proved by combining Kravitz's bounded positive-before-negative integer
   ordering with a self-contained Dirichlet pigeonhole dilation in `𝔽_p^×` (for every prime
   `p ≥ 7`, Kravitz's logarithmic condition `|A| ≤ log p / log log p` implies `|A|^{|A|} < p`,
   and the power condition covers additional cases such as `p = 29, |A| = 3`).
3. `Erdos475.erdos_475_dense_ge_sub_four`: unconditional all-primes dense frontier `p ≤ |A| + 4`
   (`|A| ≥ p - 4`, covering both zero-sum and non-zero-sum subsets) via a closed-form
   Walecki–FGM 2-arc splice and antipodal parity-reflection construction, extending the
   non-zero-sum `|A| ≥ p - 3` regime of Hicks–Ollis–Schmitt (`arXiv:1809.02684`).
4. `Erdos475.erdos_475_dense_ge_sub_five_of_neg_sum_not_mem`: unconditional all-primes dense
   sub-frontier `p ≤ |A| + 5` when `p ≤ |A| + 4` or `A.sum id ≠ 0 ∧ -A.sum id ∉ A`, obtained by
   applying zero-sum complement absorption to `erdos_475_dense_ge_sub_four`.

Note: This file is the Palomar Comparator statement surface; the four `sorry` placeholders below
are deliberate and are proved with zero `sorry` in `Solution.lean`.
-/

@[expose] public section

namespace Erdos475

/-- Integer Rearrangement Theorem (Kravitz `arXiv:2407.01835`, Theorem 1.3):
    every finite subset `A ⊆ ℤ \ {0}` admits a valid ordering with pairwise distinct
    nonempty partial sums. -/
theorem erdos_475_int (A : Finset ℤ) (hzero : (0 : ℤ) ∉ A) :
    ∃ l : List ℤ,
      l.Nodup ∧ l.toFinset = A ∧
        ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,
          (l.take m).sum = (l.take n).sum → m = n := by
  sorry

/-- Explicit Finite-Field Rectification (adapting Kravitz `arXiv:2407.01835`):
    for every prime `p` and every `A ⊆ 𝔽_p \ {0}` with `|A|^{|A|} < p`,
    `A` admits a valid ordering. -/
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

end Erdos475
