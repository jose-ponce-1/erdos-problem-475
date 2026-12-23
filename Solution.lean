module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import LeanVerifier.Erdos475Main

/-!
# Proved Solutions — Erdős Problem #475 (v2 Unconditional Frontier)

Proves all seven theorems advertised in `Challenge.lean` from the Lean 4 development in
`LeanVerifier/Erdos475*.lean`. Every declaration uses only the standard Lean axioms
`[propext, Quot.sound, Classical.choice]` with zero `sorry` and zero `native_decide`.
-/

@[expose] public section

namespace Erdos475

theorem erdos_475_card_le_five {p : ℕ} (A : Finset (ZMod p)) (hzero : (0 : ZMod p) ∉ A)
    (hcard : A.card ≤ 5) :
    ∃ l : List (ZMod p),
      l.Nodup ∧ l.toFinset = A ∧
        ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,
          (l.take m).sum = (l.take n).sum → m = n :=
  LeanVerifier.Erdos475.erdos_475_card_le_five A hzero hcard

theorem erdos_475_card_pow_lt :
    ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A → A.card ^ A.card < p →
      ∃ l : List (ZMod p),
        l.Nodup ∧ l.toFinset = A ∧
          ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,
            (l.take m).sum = (l.take n).sum → m = n :=
  LeanVerifier.Erdos475.erdos_475_card_pow_lt

theorem erdos_475_dense_ge_sub_four :
    ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A → p ≤ A.card + 4 →
      ∃ l : List (ZMod p),
        l.Nodup ∧ l.toFinset = A ∧
          ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,
            (l.take m).sum = (l.take n).sum → m = n :=
  LeanVerifier.Erdos475.erdos_475_dense_ge_sub_four

theorem erdos_475_of_neg_sum_not_mem {p : ℕ} (A : Finset (ZMod p))
    (hsum_ne : A.sum id ≠ 0) (hneg_not : -A.sum id ∉ A)
    (hins : ∃ l' : List (ZMod p),
      l'.Nodup ∧ l'.toFinset = insert (-A.sum id) A ∧
        ∀ m ∈ Finset.Icc 1 l'.length, ∀ n ∈ Finset.Icc 1 l'.length,
          (l'.take m).sum = (l'.take n).sum → m = n) :
    ∃ l : List (ZMod p),
      l.Nodup ∧ l.toFinset = A ∧
        ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,
          (l.take m).sum = (l.take n).sum → m = n :=
  LeanVerifier.Erdos475.erdos_475_of_neg_sum_not_mem A hsum_ne hneg_not hins

theorem erdos_475_dense_ge_sub_five_of_neg_sum_not_mem :
    ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A →
      p ≤ A.card + 5 →
      (p ≤ A.card + 4 ∨ (A.sum id ≠ 0 ∧ -A.sum id ∉ A)) →
      ∃ l : List (ZMod p),
        l.Nodup ∧ l.toFinset = A ∧
          ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,
            (l.take m).sum = (l.take n).sum → m = n :=
  LeanVerifier.Erdos475.erdos_475_dense_ge_sub_five_of_neg_sum_not_mem

theorem erdos_475_primes_below_seventeen :
    ∀ (p : ℕ), p < 17 → p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A →
      ∃ l : List (ZMod p),
        l.Nodup ∧ l.toFinset = A ∧
          ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,
            (l.take m).sum = (l.take n).sum → m = n :=
  LeanVerifier.Erdos475.erdos_475_primes_below_seventeen

theorem erdos_475_unconditional_frontier_v2 :
    ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A →
      (p < 17 ∨ A.card ≤ 5 ∨ A.card ^ A.card < p ∨ p ≤ A.card + 4 ∨
        (p ≤ A.card + 5 ∧ A.sum id ≠ 0 ∧ -A.sum id ∉ A)) →
      ∃ l : List (ZMod p),
        l.Nodup ∧ l.toFinset = A ∧
          ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,
            (l.take m).sum = (l.take n).sum → m = n :=
  LeanVerifier.Erdos475.erdos_475_unconditional_frontier_v2

end Erdos475
