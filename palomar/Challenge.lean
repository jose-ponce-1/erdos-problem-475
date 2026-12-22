/-
Copyright 2026 The Formal Conjectures Authors / Jose Antonio Ponce Cerón.
Licensed under the Apache License, Version 2.0.

Canonical challenge reference extracted unmodified from:
  google-deepmind/formal-conjectures :: FormalConjectures/ErdosProblems/475.lean
  https://erdosproblems.com/475
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace PalomarErdos475Challenge

/-- Exact canonical predicate from `FormalConjectures/ErdosProblems/475.lean`. -/
abbrev IsValidOrdering {p : ℕ} (A : Finset (ZMod p)) (l : List (ZMod p)) : Prop :=
  l.Nodup ∧ l.toFinset = A ∧
    ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,
      (l.take m).sum = (l.take n).sum → m = n

/-- Open target statement (Graham's Rearrangement Conjecture, Erdős Problem #475). -/
def FullStatement : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A →
    ∃ l : List (ZMod p), IsValidOrdering A l

/-- Unconditional dense frontier statement proved in `Solution.lean` (`|A| ≥ p - 4` for all primes `p`). -/
def DenseGeSubFourStatement : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A →
    p ≤ A.card + 4 → ∃ l : List (ZMod p), IsValidOrdering A l

/-- Explicit Kravitz rectification statement proved in `Solution.lean` (`|A|^|A| < p` for all primes `p`). -/
def CardPowLtStatement : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A →
    A.card ^ A.card < p → ∃ l : List (ZMod p), IsValidOrdering A l

/-- Small-primes statement proved in `Solution.lean` (all primes `p < 17`). -/
def PrimesBelowSeventeenStatement : Prop :=
  ∀ (p : ℕ), p < 17 → p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A →
    ∃ l : List (ZMod p), IsValidOrdering A l

/-- Unified unconditional frontier statement proved in `Solution.lean`. -/
def UnconditionalFrontierStatement : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A →
    (p < 17 ∨ A.card ≤ 3 ∨ A.card ^ A.card < p ∨ p ≤ A.card + 4) →
    ∃ l : List (ZMod p), IsValidOrdering A l

end PalomarErdos475Challenge
