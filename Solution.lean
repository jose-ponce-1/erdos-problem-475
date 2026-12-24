module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import LeanVerifier.Erdos475Rectification
public import LeanVerifier.Erdos475Dense4
public import LeanVerifier.Erdos475Extended

/-!
# Proved Solutions — Erdős Problem #475 (Dense and Rectification Results)

Proves all four theorems advertised in `Challenge.lean` from the purely analytic and algebraic
Lean 4 development in `LeanVerifier/Erdos475Rectification.lean`, `LeanVerifier/Erdos475Walecki.lean`,
`LeanVerifier/Erdos475Dense4.lean`, and `LeanVerifier/Erdos475Extended.lean`. Every declaration
uses only the standard Lean axioms `[propext, Quot.sound, Classical.choice]` with zero `sorry`,
zero `native_decide`, and zero finite-case bitmask tables in its import graph.
-/

@[expose] public section

namespace Erdos475

theorem erdos_475_int (A : Finset ℤ) (hzero : (0 : ℤ) ∉ A) :
    ∃ l : List ℤ,
      l.Nodup ∧ l.toFinset = A ∧
        ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,
          (l.take m).sum = (l.take n).sum → m = n :=
  LeanVerifier.Erdos475.erdos_475_int A hzero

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

theorem erdos_475_dense_ge_sub_five_of_neg_sum_not_mem :
    ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A →
      p ≤ A.card + 5 →
      (p ≤ A.card + 4 ∨ (A.sum id ≠ 0 ∧ -A.sum id ∉ A)) →
      ∃ l : List (ZMod p),
        l.Nodup ∧ l.toFinset = A ∧
          ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,
            (l.take m).sum = (l.take n).sum → m = n :=
  LeanVerifier.Erdos475.erdos_475_dense_ge_sub_five_of_neg_sum_not_mem

end Erdos475
