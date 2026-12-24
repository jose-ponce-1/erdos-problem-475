module

public import LeanVerifier.Erdos475Walecki

/-!
# Erdős Problem #475 — Unconditional All-Primes Dense Frontier `|A| ≥ p - 4`

Proves the new unconditional all-primes theorem:
```lean
theorem erdos_475_dense_ge_sub_four :
    ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), 0 ∉ A → p ≤ A.card + 4 →
      ∃ l : List (ZMod p), IsValidOrdering A l
```
advancing the unconditional dense frontier of Graham's Rearrangement Conjecture beyond
`|A| ≥ p - 3` (Hicks–Ollis–Schmitt 2019, `arXiv:1809.02684`) to `|A| ≥ p - 4` for ALL primes `p`
(covering both zero-sum and non-zero-sum subsets).

## Proof Structure
1. **`three_subset_has_good_ratio`**: For every prime `p ≥ 11` and any 3-element missing
   complement `B = {b₁, b₂, b₃} ⊆ 𝔽_p^×`, at least one pair `{u, v} ⊂ B` avoids the three
   excluded ratios `{-1, -3, -3⁻¹}` (otherwise `p | 4, 6, 10, 12, or 28`).
2. **`good_ratio_first_half_adj`** (from `Erdos475Walecki`): Dilating by `c ∈ 𝔽_p^×` maps
   `{u, v}` to an adjacent pair `(z_i, z_{i+1})` with `0 ≤ i ≤ m - 3`, whose sum is `(-1)^i = ±1`.
3. **`walecki_two_arc_splice_valid`**: For any `j ∈ [0, m - 3] ∪ [m, 2m - 3]` and any
   `k ∉ {j, j + 1}` satisfying the unified parity invariant `j % 2 = k % 2 ∨ k = m - 1`,
   concatenating the two complementary cyclic arcs `L₂ ++ L₁` yields a valid ordering of
   `𝔽_p^× \ {z_j, z_{j+1}, z_k}` (proved purely by `ℕ` vertex-step arithmetic on `waleckiVert`).
4. **Antipodal `-c` Dichotomy**: If `(i, k)` fails `i % 2 = k % 2 ∨ k = m - 1`, dilating by `-1`
   maps `(i, k)` to `(i' = 2m - 3 - i, k')` which satisfies `i' % 2 = k' % 2 ∨ k' = m - 1`.
-/

@[expose] public section

namespace LeanVerifier.Erdos475

/-- Helper: small positive integers whose prime factors are `< 11` are nonzero in `ZMod p` for prime `p ≥ 11`. -/
lemma zmod_small_ne_zero_of_prime_ge_11 {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    (2 : ZMod p) ≠ 0 ∧ (3 : ZMod p) ≠ 0 ∧ (4 : ZMod p) ≠ 0 ∧ (6 : ZMod p) ≠ 0 ∧
    (10 : ZMod p) ≠ 0 ∧ (12 : ZMod p) ≠ 0 ∧ (28 : ZMod p) ≠ 0 := by
  have hsmall : ∀ n : ℕ, 1 ≤ n → n < 11 → (n : ZMod p) ≠ 0 := by
    intro n hn1 hn2 h
    have := zmod_natCast_inj_lt (p := p) (a := n) (b := 0) (by omega) (by omega) (by simpa using h)
    omega
  have h2 := hsmall 2 (by omega) (by omega)
  have h3 := hsmall 3 (by omega) (by omega)
  have h4 := hsmall 4 (by omega) (by omega)
  have h6 := hsmall 6 (by omega) (by omega)
  have h10 := hsmall 10 (by omega) (by omega)
  have h7 := hsmall 7 (by omega) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨h2, h3, h4, h6, h10, ?_, ?_⟩
  · have : (12 : ZMod p) = 4 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h4 h3
  · have : (28 : ZMod p) = 4 * 7 := by norm_num
    rw [this]; exact mul_ne_zero h4 h7

/-- Helper: a single bad-ratio triple contradiction (kept modular for fast elaboration). -/
lemma three_subset_has_good_ratio {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {b₁ b₂ b₃ : ZMod p} (hb1 : b₁ ≠ 0) (hb2 : b₂ ≠ 0) (hb3 : b₃ ≠ 0)
    (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃) :
    ∃ u v w : ZMod p,
      ({u, v, w} : Finset (ZMod p)) = {b₁, b₂, b₃} ∧
      u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      u + v ≠ 0 ∧ v ≠ -(3 : ZMod p) * u ∧ u ≠ -(3 : ZMod p) * v := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h2, h3, h4, h6, h10, h12z, h28⟩ := zmod_small_ne_zero_of_prime_ge_11 hp hp11
  by_cases hg12 : b₁ + b₂ ≠ 0 ∧ b₂ ≠ -(3 : ZMod p) * b₁ ∧ b₁ ≠ -(3 : ZMod p) * b₂
  · exact ⟨b₁, b₂, b₃, rfl, hb1, hb2, hb3, h12, h13, h23, hg12.1, hg12.2.1, hg12.2.2⟩
  by_cases hg13 : b₁ + b₃ ≠ 0 ∧ b₃ ≠ -(3 : ZMod p) * b₁ ∧ b₁ ≠ -(3 : ZMod p) * b₃
  · refine ⟨b₁, b₃, b₂, ?_, hb1, hb3, hb2, h13, h12, h23.symm, hg13.1, hg13.2.1, hg13.2.2⟩
    ext x; simp; tauto
  by_cases hg23 : b₂ + b₃ ≠ 0 ∧ b₃ ≠ -(3 : ZMod p) * b₂ ∧ b₂ ≠ -(3 : ZMod p) * b₃
  · refine ⟨b₂, b₃, b₁, ?_, hb2, hb3, hb1, h23, h12.symm, h13.symm, hg23.1, hg23.2.1, hg23.2.2⟩
    ext x; simp; tauto
  exfalso
  have hbad : ∀ x y : ZMod p, ¬ (x + y ≠ 0 ∧ y ≠ -(3 : ZMod p) * x ∧ x ≠ -(3 : ZMod p) * y) →
      x + y = 0 ∨ y = -(3 : ZMod p) * x ∨ x = -(3 : ZMod p) * y := by
    intro x y h
    by_cases h1 : x + y = 0
    · exact Or.inl h1
    by_cases h2 : y = -(3 : ZMod p) * x
    · exact Or.inr (Or.inl h2)
    by_cases h3 : x = -(3 : ZMod p) * y
    · exact Or.inr (Or.inr h3)
    exact absurd ⟨h1, h2, h3⟩ h
  have hb12 := hbad b₁ b₂ hg12
  have hb13 := hbad b₁ b₃ hg13
  have hb23 := hbad b₂ b₃ hg23
  -- Normalize `x = b₂ * b₁⁻¹`, `y = b₃ * b₁⁻¹`: each lies in `{-1, -3, -3⁻¹}` and `x ≠ y`!
  have hcase_pair : ∀ x y : ZMod p, x ≠ 0 → y ≠ 0 → x ≠ y →
      (x + y = 0 ∨ y = -(3 : ZMod p) * x ∨ x = -(3 : ZMod p) * y) →
      ¬ ((x = -1 ∧ y = -3) ∨ (x = -1 ∧ -(3 : ZMod p) * y = 1) ∨
         (x = -3 ∧ -(3 : ZMod p) * y = 1)) := by
    intro x y _ _ _ hxy hcases
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, hy3⟩ | ⟨rfl, hy3⟩
    · rcases hxy with h | h | h
      · exact h4 (by linear_combination -h)
      · exact h6 (by linear_combination -h)
      · exact h10 (by linear_combination -h)
    · rcases hxy with h | h | h
      · exact h4 (by linear_combination -hy3 - 3 * h)
      · exact h10 (by linear_combination -hy3 - 3 * h)
      · exact h2 (by linear_combination -hy3 - h)
    · rcases hxy with h | h | h
      · exact h10 (by linear_combination -hy3 - 3 * h)
      · exact h28 (by linear_combination -hy3 - 3 * h)
      · exact h4 (by linear_combination -hy3 - h)
  have hnorm : ∀ a : ZMod p,
      (b₁ + a = 0 ∨ a = -(3 : ZMod p) * b₁ ∨ b₁ = -(3 : ZMod p) * a) →
      a * b₁⁻¹ = -1 ∨ a * b₁⁻¹ = -3 ∨ -(3 : ZMod p) * (a * b₁⁻¹) = 1 := by
    intro a ha
    rcases ha with h | h | h
    · left
      have : a = -b₁ := eq_neg_of_add_eq_zero_right h
      rw [this, neg_mul, mul_inv_cancel₀ hb1]
    · right; left
      rw [h, mul_assoc, mul_inv_cancel₀ hb1, mul_one]
    · right; right
      have h1 := congrArg (· * b₁⁻¹) h
      rw [mul_inv_cancel₀ hb1, mul_assoc] at h1
      exact h1.symm
  have hx := hnorm b₂ hb12
  have hy := hnorm b₃ hb13
  set x := b₂ * b₁⁻¹
  set y := b₃ * b₁⁻¹
  have hx0 : x ≠ 0 := mul_ne_zero hb2 (inv_ne_zero hb1)
  have hy0 : y ≠ 0 := mul_ne_zero hb3 (inv_ne_zero hb1)
  have hxy_ne : x ≠ y := fun h => h23 (mul_right_cancel₀ (inv_ne_zero hb1) h)
  have hxy_bad : x + y = 0 ∨ y = -(3 : ZMod p) * x ∨ x = -(3 : ZMod p) * y := by
    rcases hb23 with h | h | h
    · left; have := congrArg (· * b₁⁻¹) h; simpa [x, y, add_mul] using this
    · right; left; have := congrArg (· * b₁⁻¹) h; simpa [x, y, mul_assoc] using this
    · right; right; have := congrArg (· * b₁⁻¹) h; simpa [x, y, mul_assoc] using this
  have hxy_sym : y + x = 0 ∨ x = -(3 : ZMod p) * y ∨ y = -(3 : ZMod p) * x := by
    rcases hxy_bad with h | h | h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  rcases hx with hx1 | hx2 | hx3 <;> rcases hy with hy1 | hy2 | hy3
  · exact hxy_ne (hx1.trans hy1.symm)
  · exact hcase_pair x y hx0 hy0 hxy_ne hxy_bad (Or.inl ⟨hx1, hy2⟩)
  · exact hcase_pair x y hx0 hy0 hxy_ne hxy_bad (Or.inr (Or.inl ⟨hx1, hy3⟩))
  · exact hcase_pair y x hy0 hx0 hxy_ne.symm hxy_sym (Or.inl ⟨hy1, hx2⟩)
  · exact hxy_ne (hx2.trans hy2.symm)
  · exact hcase_pair x y hx0 hy0 hxy_ne hxy_bad (Or.inr (Or.inr ⟨hx2, hy3⟩))
  · exact hcase_pair y x hy0 hx0 hxy_ne.symm hxy_sym (Or.inr (Or.inl ⟨hy1, hx3⟩))
  · exact hcase_pair y x hy0 hx0 hxy_ne.symm hxy_sym (Or.inr (Or.inr ⟨hy2, hx3⟩))
  · exact hxy_ne (mul_left_cancel₀ (neg_ne_zero.mpr h3) (hx3.trans hy3.symm))

/-- **Unit-Sum Adjacency Identity:** For `j ∈ [0, m - 3] ∪ [m, 2m - 3]`,
    `waleckiDiff p j + waleckiDiff p (j + 1) = (-1)^j = ±1` in `ZMod p`. -/
lemma waleckiDiff_adj_sum {p j : ℕ} (hp : p = 2 * (p / 2) + 1)
    (hj : j + 3 ≤ p / 2 ∨ (p / 2 ≤ j ∧ j + 3 ≤ 2 * (p / 2))) :
    waleckiDiff p j + waleckiDiff p (j + 1) = if j % 2 = 0 then (1 : ZMod p) else -(1 : ZMod p) := by
  set m := p / 2
  have hfirst : ∀ i : ℕ, i + 3 ≤ m →
      waleckiDiff p i + waleckiDiff p (i + 1) = if i % 2 = 0 then (1 : ZMod p) else -(1 : ZMod p) := by
    intro i hi
    by_cases he : i % 2 = 0
    · have ho : (i + 1) % 2 = 1 := by omega
      rw [waleckiDiff_first_half_even hp (by omega) he,
          waleckiDiff_first_half_odd hp (by omega) ho, if_pos he]
      have hnat : (p / 2 - 1 - (i + 1)) + 1 = p / 2 - 1 - i := by omega
      have hcast := congrArg (Nat.cast : ℕ → ZMod p) hnat
      push_cast at hcast
      linear_combination -hcast
    · have ho : i % 2 = 1 := by omega
      have he2 : (i + 1) % 2 = 0 := by omega
      rw [waleckiDiff_first_half_odd hp (by omega) ho,
          waleckiDiff_first_half_even hp (by omega) he2, if_neg he]
      have hnat : (p / 2 - 1 - (i + 1)) + 1 = p / 2 - 1 - i := by omega
      have hcast := congrArg (Nat.cast : ℕ → ZMod p) hnat
      push_cast at hcast
      linear_combination hcast
  rcases hj with hj1 | ⟨hjlo, hjhi⟩
  · exact hfirst j hj1
  · set i := 2 * m - 3 - j
    have hi3 : i + 3 ≤ m := by omega
    have h1 := waleckiDiff_second_half (p := p) (i := j) hjlo (by omega)
    have h2 := waleckiDiff_second_half (p := p) (i := j + 1) (by omega) (by omega)
    have he1 : 2 * (p / 2) - 2 - j = i + 1 := by omega
    have he2 : 2 * (p / 2) - 2 - (j + 1) = i := by omega
    rw [he1] at h1
    rw [he2] at h2
    rw [h1, h2]
    have hf := hfirst i hi3
    by_cases he : j % 2 = 0
    · have hi_odd : ¬ (i % 2 = 0) := by omega
      rw [if_neg hi_odd] at hf
      rw [if_pos he]
      linear_combination -hf
    · have hi_ev : i % 2 = 0 := by omega
      rw [if_pos hi_ev] at hf
      rw [if_neg he]
      linear_combination -hf

/-- **Pure `ℕ` Vertex-Step Disjointness Lemma:**
    Under the unified parity condition `j % 2 = k % 2 ∨ k = m - 1`, shifting any `L₁` terrace
    vertex `v_r` (`r` in arc `(j + 2, k]`) by `-(-1)^j` can NEVER equal any `L₂` terrace vertex
    `v_s` (`s` in arc `(k + 1, j]`). -/
lemma waleckiVert_splice_disjoint {m j k r s : ℕ} (hm : 3 ≤ m)
    (hj : j + 3 ≤ m ∨ (m ≤ j ∧ j + 3 ≤ 2 * m))
    (hk : k < 2 * m) (hkj : k ≠ j) (hkj1 : k ≠ j + 1)
    (hpar : j % 2 = k % 2 ∨ k = m - 1)
    (hr : r < 2 * m) (hs : s < 2 * m)
    (hr_arc : 3 ≤ (r + 2 * m - j) % (2 * m) ∧ (r + 2 * m - j) % (2 * m) ≤ (k + 2 * m - j) % (2 * m))
    (hs_arc : (s + 2 * m - j) % (2 * m) = 0 ∨
      (k + 2 * m - j) % (2 * m) + 2 ≤ (s + 2 * m - j) % (2 * m)) :
    (j % 2 = 0 → waleckiVert m r ≠ waleckiVert m s + 1) ∧
    (j % 2 = 1 → waleckiVert m r + 1 ≠ waleckiVert m s) := by
  -- Express cyclic offsets cleanly without `%` by splitting on `< j` vs `≥ j`!
  have hmod_eq : ∀ x : ℕ, x < 2 * m →
      (x + 2 * m - j) % (2 * m) = if j ≤ x then x - j else x + 2 * m - j := by
    intro x hx
    split_ifs with h
    · have : x + 2 * m - j = (x - j) + 2 * m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hmod_eq r hr, hmod_eq k hk] at hr_arc
  rw [hmod_eq s hs, hmod_eq k hk] at hs_arc
  constructor
  · intro hev heq
    unfold waleckiVert waleckiAlpha at heq
    split_ifs at heq hr_arc hs_arc <;> omega
  · intro hodd heq
    unfold waleckiVert waleckiAlpha at heq
    split_ifs at heq hr_arc hs_arc <;> omega

/-- Telescoping partial sum of a rotated Walecki–FGM list `R = W.drop j ++ W.take j`. -/
lemma waleckiRot_take_sum {p j a : ℕ} (hj : j < 2 * (p / 2)) (ha : a ≤ 2 * (p / 2)) :
    (((waleckiDiffList p).drop j ++ (waleckiDiffList p).take j).take a).sum =
      (waleckiVert (p / 2) ((j + a) % (2 * (p / 2))) : ZMod p) - (waleckiVert (p / 2) j : ZMod p) := by
  set m := p / 2
  set W := waleckiDiffList p
  have hWlen : W.length = 2 * m := by change (waleckiDiffList p).length = 2 * (p / 2); simp [waleckiDiffList]
  have hdrop_len : (W.drop j).length = 2 * m - j := by rw [List.length_drop, hWlen]
  have hWsum0 : W.sum = 0 := waleckiDiffList_sum_zero
  by_cases hle : a ≤ 2 * m - j
  · rw [List.take_append_of_le_length (by omega)]
    have hsplit : W.take (j + a) = W.take j ++ (W.drop j).take a := by
      rw [← List.take_append_drop j (W.take (j + a)), List.take_take,
          Nat.min_eq_left (by omega : j ≤ j + a), List.drop_take, show j + a - j = a by omega]
    have hsum := congrArg List.sum hsplit
    rw [List.sum_append] at hsum
    have h1 := waleckiDiffList_take_sum (p := p) (k := j + a) (by omega)
    have h2 := waleckiDiffList_take_sum (p := p) (k := j) (by omega)
    rw [Nat.mod_eq_of_lt hj] at h2
    change (W.take (j + a)).sum = _ at h1
    change (W.take j).sum = _ at h2
    linear_combination h1 - h2 - hsum
  · rw [List.take_append, List.take_of_length_le (by omega), List.sum_append, hdrop_len,
        List.take_take, Nat.min_eq_left (by omega : a - (2 * m - j) ≤ j)]
    have hdrop_sum : (W.drop j).sum = -(W.take j).sum := by
      have h1 : (W.take j ++ W.drop j).sum = 0 := by rw [List.take_append_drop, hWsum0]
      rw [List.sum_append] at h1
      linear_combination h1
    rw [hdrop_sum]
    have h1 := waleckiDiffList_take_sum (p := p) (k := a - (2 * m - j)) (by omega)
    have h2 := waleckiDiffList_take_sum (p := p) (k := j) (by omega)
    rw [Nat.mod_eq_of_lt hj] at h2
    have hmod_eq : (a - (2 * m - j)) % (2 * m) = (j + a) % (2 * m) := by
      have : j + a = (a - (2 * m - j)) + 2 * m := by omega
      rw [this, Nat.add_mod_right]
    rw [hmod_eq] at h1
    change (W.take (a - (2 * m - j))).sum = _ at h1
    change (W.take j).sum = _ at h2
    linear_combination h1 - h2

/-- **Lemma 2 (Unified 2-Arc Splice Theorem):**
    For any odd prime `p = 2m + 1 ≥ 7`, any `j ∈ [0, m - 3] ∪ [m, 2m - 3]`, and any
    `k < 2m` (`k ≠ j`, `k ≠ j + 1`) satisfying `j % 2 = k % 2 ∨ k = m - 1`,
    deleting `{z_j, z_{j+1}, z_k}` from `waleckiDiffList p` and concatenating `L₂ ++ L₁`
    gives a valid ordering of `(Finset.univ.erase 0) \ {z_j, z_{j+1}, z_k}`. -/
theorem walecki_two_arc_splice_valid {p j k : ℕ} [NeZero p] (hp : p.Prime) (hp7 : 7 ≤ p)
    (hj : j + 3 ≤ p / 2 ∨ (p / 2 ≤ j ∧ j + 3 ≤ 2 * (p / 2)))
    (hk : k < 2 * (p / 2)) (hkj : k ≠ j) (hkj1 : k ≠ j + 1)
    (hpar : j % 2 = k % 2 ∨ k = p / 2 - 1) :
    ∃ l : List (ZMod p),
      IsValidOrdering
        (((Finset.univ.erase (0 : ZMod p)).erase (waleckiDiff p j)).erase
          (waleckiDiff p (j + 1)) |>.erase (waleckiDiff p k)) l := by
  have ⟨hpeq, hm1⟩ := odd_prime_eq_two_mul_add_one hp (by omega)
  set m := p / 2
  have hm3 : 3 ≤ m := by omega
  have hj_lt : j < 2 * m := by omega
  set W := waleckiDiffList p
  have hWlen : W.length = 2 * m := by change (waleckiDiffList p).length = 2 * (p / 2); simp [waleckiDiffList]
  have hWvalid : IsValidOrdering (Finset.univ.erase 0) W := waleckiDiffList_valid hp (by omega)
  have hWsum : W.sum = 0 := waleckiDiffList_sum_zero
  set R := W.drop j ++ W.take j
  have hR_valid : IsValidOrdering (Finset.univ.erase 0) R := by
    have h1 : W.take j ++ W.drop j = W := List.take_append_drop j W
    have hv' : IsValidOrdering (Finset.univ.erase 0) (W.take j ++ W.drop j) := by rw [h1]; exact hWvalid
    exact hv'.rotate_of_sum_eq_zero (by rw [h1]; exact hWsum)
  have hRlen : R.length = 2 * m := by
    rw [List.length_append, List.length_drop, List.length_take, hWlen]; omega
  set t := (k + 2 * m - j) % (2 * m)
  have ht_bounds : 2 ≤ t ∧ t < 2 * m := by
    have hmod : t = if j ≤ k then k - j else k + 2 * m - j := by
      change (k + 2 * m - j) % (2 * m) = _
      split_ifs with h
      · have : k + 2 * m - j = (k - j) + 2 * m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    split_ifs at hmod <;> omega
  -- Split `R = [R[0], R[1]] ++ L₁ ++ [R[t]] ++ L₂`
  set L₁ := (R.drop 2).take (t - 2)
  set L₂ := R.drop (t + 1)
  have hL1_len : L₁.length = t - 2 := by rw [List.length_take, List.length_drop, hRlen]; omega
  have hL2_len : L₂.length = 2 * m - (t + 1) := by rw [List.length_drop, hRlen]
  have hR_get : ∀ a (ha : a < R.length), R[a]'ha = waleckiDiff p ((j + a) % (2 * m)) := by
    intro a ha
    have hdrop_len : (W.drop j).length = 2 * m - j := by rw [List.length_drop, hWlen]
    by_cases hlt : a < 2 * m - j
    · rw [Nat.mod_eq_of_lt (by omega)]
      have hlt' : a < (W.drop j).length := by omega
      change (W.drop j ++ W.take j)[a]'(by change a < R.length; exact ha) = waleckiDiff p (j + a)
      rw [List.getElem_append_left hlt', List.getElem_drop]
      simp [W, waleckiDiffList]
    · have hmod : (j + a) % (2 * m) = a - (2 * m - j) := by
        have : j + a = (a - (2 * m - j)) + 2 * m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have hge' : (W.drop j).length ≤ a := by omega
      change (W.drop j ++ W.take j)[a]'(by change a < R.length; exact ha) = waleckiDiff p (a - (2 * m - j))
      rw [List.getElem_append_right hge', List.getElem_take]
      simp only [W, waleckiDiffList, List.getElem_ofFn]
      congr 1
      simp only [List.length_drop, List.length_ofFn]
      omega
  have hR0 : R[0]'(by omega) = waleckiDiff p j := by
    rw [hR_get 0 (by omega), Nat.add_zero, Nat.mod_eq_of_lt hj_lt]
  have hR1 : R[1]'(by omega) = waleckiDiff p (j + 1) := by
    rw [hR_get 1 (by omega), Nat.mod_eq_of_lt (by omega)]
  have hRt : R[t]'(by omega) = waleckiDiff p k := by
    rw [hR_get t (by omega)]
    have hjk : (j + t) % (2 * m) = k := by
      have hmod : t = if j ≤ k then k - j else k + 2 * m - j := by
        change (k + 2 * m - j) % (2 * m) = _
        split_ifs with h
        · have : k + 2 * m - j = (k - j) + 2 * m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      split_ifs at hmod with h
      · rw [hmod, show j + (k - j) = k by omega, Nat.mod_eq_of_lt hk]
      · rw [hmod, show j + (k + 2 * m - j) = k + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    rw [hjk]
  have hR_decomp : R = [waleckiDiff p j, waleckiDiff p (j + 1)] ++ L₁ ++ [waleckiDiff p k] ++ L₂ := by
    have h1 : R = R.take (t + 1) ++ L₂ := (List.take_append_drop (t + 1) R).symm
    have h2 : R.take (t + 1) = R.take t ++ [waleckiDiff p k] := by
      rw [List.take_succ_eq_append_getElem (by omega), hRt]
    have h3 : R.take t = R.take 2 ++ L₁ := by
      rw [← List.take_append_drop 2 (R.take t), List.take_take,
          Nat.min_eq_left (by omega : 2 ≤ t), List.drop_take]
    have h4 : R.take 2 = [waleckiDiff p j, waleckiDiff p (j + 1)] := by
      rw [List.take_succ_eq_append_getElem (by omega), hR1,
          List.take_succ_eq_append_getElem (by omega), hR0, List.take_zero]
      rfl
    rw [h1, h2, h3, h4]
  -- Candidate ordering: `L₂ ++ L₁`
  refine ⟨L₂ ++ L₁, ?_, ?_, ?_⟩
  · -- Nodup of `L₂ ++ L₁`
    have hnd := hR_valid.1
    rw [hR_decomp] at hnd
    simp only [List.nodup_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd ⊢
    refine ⟨hnd.2.1, hnd.1.1.2.1, ?_⟩
    intro x hx2 y hy1 hxy
    exact hnd.2.2 y (Or.inl (Or.inr hy1)) x hx2 hxy.symm
  · -- Element set `(L₂ ++ L₁).toFinset = (univ.erase 0).erase z_j |>.erase z_{j+1} |>.erase z_k`
    have hnd := hR_valid.1
    rw [hR_decomp] at hnd
    have hnd_all := hnd
    simp only [List.nodup_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd_all
    ext x
    rw [List.mem_toFinset]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hx
      have hxR : x ∈ R := by
        rw [hR_decomp]
        rcases List.mem_append.mp hx with h2 | h1
        · exact List.mem_append_right _ h2
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h1))
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp (by rwa [← hR_valid.2.1, List.mem_toFinset])).1
      have hnot_bad : x ≠ waleckiDiff p k ∧ x ≠ waleckiDiff p (j + 1) ∧ x ≠ waleckiDiff p j := by
        rcases List.mem_append.mp hx with h2 | h1
        · refine ⟨fun h => hnd_all.2.2 x (Or.inr h) x h2 rfl,
                  fun h => hnd_all.2.2 x (Or.inl (Or.inl (Or.inr h))) x h2 rfl,
                  fun h => hnd_all.2.2 x (Or.inl (Or.inl (Or.inl h))) x h2 rfl⟩
        · refine ⟨fun h => hnd_all.1.2.2 x (Or.inr h1) x h rfl,
                  fun h => hnd_all.1.1.2.2 x (Or.inr h) x h1 rfl,
                  fun h => hnd_all.1.1.2.2 x (Or.inl h) x h1 rfl⟩
      exact ⟨hnot_bad.1, hnot_bad.2.1, hnot_bad.2.2, hx0⟩
    · rintro ⟨hxk, hxj1, hxj, hx0⟩
      have hxR : x ∈ R := by
        rw [← List.mem_toFinset, hR_valid.2.1]
        exact Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩
      rw [hR_decomp] at hxR
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxR
      rcases hxR with ((h | h) | h) | h
      · rcases h with rfl | rfl <;> contradiction
      · exact List.mem_append_right _ h
      · exact absurd h hxk
      · exact List.mem_append_left _ h
  · -- Distinct nonempty partial sums of `L₂ ++ L₁`!
    -- Exact closed-form formulas for `(L₂.take a).sum` and `(L₁.take b).sum`:
    have hL2_take_sum : ∀ a ≤ L₂.length,
        (L₂.take a).sum =
          (waleckiVert m ((j + (t + 1 + a)) % (2 * m)) : ZMod p) -
          (waleckiVert m ((j + (t + 1)) % (2 * m)) : ZMod p) := by
      intro a ha
      have hsplit : R.take (t + 1 + a) = R.take (t + 1) ++ L₂.take a := by
        rw [← List.take_append_drop (t + 1) (R.take (t + 1 + a)), List.take_take,
            Nat.min_eq_left (by omega : t + 1 ≤ t + 1 + a), List.drop_take,
            show t + 1 + a - (t + 1) = a by omega]
      have hsum := congrArg List.sum hsplit
      rw [List.sum_append] at hsum
      have h1 := waleckiRot_take_sum (p := p) (j := j) (a := t + 1 + a) hj_lt (by omega)
      have h2 := waleckiRot_take_sum (p := p) (j := j) (a := t + 1) hj_lt (by omega)
      change (R.take (t + 1 + a)).sum = _ at h1
      change (R.take (t + 1)).sum = _ at h2
      linear_combination h1 - h2 - hsum
    have hL1_take_sum : ∀ b ≤ L₁.length,
        (L₁.take b).sum =
          (waleckiVert m ((j + (2 + b)) % (2 * m)) : ZMod p) -
          (waleckiVert m ((j + 2) % (2 * m)) : ZMod p) := by
      intro b hb
      have htake_eq : L₁.take b = (R.drop 2).take b := by
        simp only [L₁, List.take_take, Nat.min_eq_left (by omega : b ≤ t - 2)]
      rw [htake_eq]
      have hsplit : R.take (2 + b) = R.take 2 ++ (R.drop 2).take b := by
        rw [← List.take_append_drop 2 (R.take (2 + b)), List.take_take,
            Nat.min_eq_left (by omega : 2 ≤ 2 + b), List.drop_take,
            show 2 + b - 2 = b by omega]
      have hsum := congrArg List.sum hsplit
      rw [List.sum_append] at hsum
      have h1 := waleckiRot_take_sum (p := p) (j := j) (a := 2 + b) hj_lt (by omega)
      have h2 := waleckiRot_take_sum (p := p) (j := j) (a := 2) hj_lt (by omega)
      change (R.take (2 + b)).sum = _ at h1
      change (R.take 2).sum = _ at h2
      linear_combination h1 - h2 - hsum
    have hL2_sum : L₂.sum =
        (waleckiVert m j : ZMod p) - (waleckiVert m ((j + (t + 1)) % (2 * m)) : ZMod p) := by
      have h := hL2_take_sum L₂.length le_rfl
      rw [List.take_length] at h
      have hmod : (j + (t + 1 + L₂.length)) % (2 * m) = j := by
        rw [hL2_len, show j + (t + 1 + (2 * m - (t + 1))) = j + 2 * m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
      rwa [hmod] at h
    have hshift : (waleckiVert m ((j + 2) % (2 * m)) : ZMod p) - (waleckiVert m j : ZMod p) =
        if j % 2 = 0 then (1 : ZMod p) else -(1 : ZMod p) := by
      have h := waleckiRot_take_sum (p := p) (j := j) (a := 2) hj_lt (by omega)
      have hR2 : (R.take 2).sum = waleckiDiff p j + waleckiDiff p (j + 1) := by
        rw [hR_decomp]
        simp [List.take_succ_cons]
      change (R.take 2).sum = _ at h
      rw [← h, hR2, waleckiDiff_adj_sum hpeq hj]
    -- Now prove injectivity of prefix sums for `1 ≤ a, b ≤ L₂.length + L₁.length`!
    have hL2_valid : IsValidOrdering L₂.toFinset L₂ := by
      have hv' : IsValidOrdering (Finset.univ.erase 0)
          (([waleckiDiff p j, waleckiDiff p (j + 1)] ++ L₁ ++ [waleckiDiff p k]) ++ L₂ ++ []) := by
        rw [List.append_nil, ← hR_decomp]; exact hR_valid
      exact hv'.slice
    have hL1_valid : IsValidOrdering L₁.toFinset L₁ := by
      have hv' : IsValidOrdering (Finset.univ.erase 0)
          ([waleckiDiff p j, waleckiDiff p (j + 1)] ++ L₁ ++ ([waleckiDiff p k] ++ L₂)) := by
        have heq : [waleckiDiff p j, waleckiDiff p (j + 1)] ++ L₁ ++ ([waleckiDiff p k] ++ L₂) = R := by
          rw [hR_decomp]; simp only [List.append_assoc]
        rw [heq]; exact hR_valid
      exact hv'.slice
    -- Cross-collision impossibility between `1 ≤ a ≤ L₂.length` and `1 ≤ b ≤ L₁.length`:
    have hcross : ∀ a b : ℕ, 1 ≤ a → a ≤ L₂.length → 1 ≤ b → b ≤ L₁.length →
        (L₂.take a).sum ≠ L₂.sum + (L₁.take b).sum := by
      intro a b ha1 ha2 hb1 hb2 hcol
      rw [hL2_take_sum a ha2, hL2_sum, hL1_take_sum b hb2] at hcol
      set r := (j + (2 + b)) % (2 * m)
      set s := (j + (t + 1 + a)) % (2 * m)
      have hr_lt : r < 2 * m := Nat.mod_lt _ (by omega)
      have hs_lt : s < 2 * m := Nat.mod_lt _ (by omega)
      have hrot_id : ∀ x : ℕ, x < 2 * m → (((j + x) % (2 * m)) + 2 * m - j) % (2 * m) = x := by
        intro x hx
        by_cases hlt : j + x < 2 * m
        · rw [Nat.mod_eq_of_lt hlt, show j + x + 2 * m - j = x + 2 * m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        · have hmod : (j + x) % (2 * m) = j + x - 2 * m := by
            conv_lhs => rw [show j + x = (j + x - 2 * m) + 2 * m by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod, show j + x - 2 * m + 2 * m - j = x by omega, Nat.mod_eq_of_lt hx]
      have hr_arc : 3 ≤ (r + 2 * m - j) % (2 * m) ∧ (r + 2 * m - j) % (2 * m) ≤ t := by
        rw [hrot_id (2 + b) (by omega)]; omega
      have hs_arc : (s + 2 * m - j) % (2 * m) = 0 ∨ t + 2 ≤ (s + 2 * m - j) % (2 * m) := by
        by_cases htop : t + 1 + a = 2 * m
        · left
          have hs_eq : s = j := by
            change (j + (t + 1 + a)) % (2 * m) = j
            rw [htop, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
          rw [hs_eq, show j + 2 * m - j = 2 * m by omega, Nat.mod_self]
        · right
          rw [hrot_id (t + 1 + a) (by omega)]; omega
      have hdisj := waleckiVert_splice_disjoint hm3 hj hk hkj hkj1 hpar hr_lt hs_lt hr_arc hs_arc
      have hvr_b := waleckiVert_bounds hr_lt
      have hvs_b := waleckiVert_bounds hs_lt
      have hveq : (waleckiVert m r : ZMod p) - (waleckiVert m s : ZMod p) =
          if j % 2 = 0 then (1 : ZMod p) else -(1 : ZMod p) := by
        linear_combination -hcol + hshift
      by_cases hev : j % 2 = 0
      · rw [if_pos hev] at hveq
        have hnat_eq : ((waleckiVert m r : ℕ) : ZMod p) = ((waleckiVert m s + 1 : ℕ) : ZMod p) := by
          push_cast; linear_combination hveq
        by_cases htop : waleckiVert m s = 2 * m
        · rw [htop] at hnat_eq
          have h0 : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hpeq]; exact ZMod.natCast_self p
          rw [h0] at hnat_eq
          have := zmod_natCast_inj_lt (p := p) (a := waleckiVert m r) (b := 0) (by omega) (by omega)
            (by simpa using hnat_eq)
          omega
        · exact hdisj.1 hev (zmod_natCast_inj_lt (p := p) (by omega) (by omega) hnat_eq)
      · have hodd : j % 2 = 1 := by omega
        rw [if_neg hev] at hveq
        have hnat_eq : ((waleckiVert m r + 1 : ℕ) : ZMod p) = ((waleckiVert m s : ℕ) : ZMod p) := by
          push_cast; linear_combination hveq
        by_cases htop : waleckiVert m r = 2 * m
        · rw [htop] at hnat_eq
          have h0 : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hpeq]; exact ZMod.natCast_self p
          rw [h0] at hnat_eq
          have := zmod_natCast_inj_lt (p := p) (a := waleckiVert m s) (b := 0) (by omega) (by omega)
            (by simpa using hnat_eq.symm)
          omega
        · exact hdisj.2 hodd (zmod_natCast_inj_lt (p := p) (by omega) (by omega) hnat_eq)
    have htake_le : ∀ x ≤ L₂.length, ((L₂ ++ L₁).take x).sum = (L₂.take x).sum := by
      intro x hx; rw [List.take_append_of_le_length hx]
    have htake_gt : ∀ x, L₂.length ≤ x → ((L₂ ++ L₁).take x).sum = L₂.sum + (L₁.take (x - L₂.length)).sum := by
      intro x hx; rw [List.take_append, List.take_of_length_le hx, List.sum_append]
    intro a ha b hb hsum
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
    rw [List.length_append] at ha2 hb2
    by_cases haL : a ≤ L₂.length <;> by_cases hbL : b ≤ L₂.length
    · rw [htake_le a haL, htake_le b hbL] at hsum
      exact hL2_valid.2.2 a (Finset.mem_Icc.mpr ⟨ha1, haL⟩) b (Finset.mem_Icc.mpr ⟨hb1, hbL⟩) hsum
    · rw [htake_le a haL, htake_gt b (by omega)] at hsum
      exact absurd hsum (hcross a (b - L₂.length) ha1 haL (by omega) (by omega))
    · rw [htake_gt a (by omega), htake_le b hbL] at hsum
      exact absurd hsum.symm (hcross b (a - L₂.length) hb1 hbL (by omega) (by omega))
    · rw [htake_gt a (by omega), htake_gt b (by omega)] at hsum
      have h1 := add_left_cancel hsum
      have heq := hL1_valid.2.2 (a - L₂.length) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (b - L₂.length) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h1
      omega

/-- **Main Frontier Theorem (`|A| = p - 4`):** For every prime `p` and every subset
    `A ⊆ 𝔽_p \ {0}` with `|A| + 4 = p`, `A` admits a valid ordering. -/
theorem erdos_475_card_eq_sub_four :
    ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), 0 ∉ A → A.card + 4 = p →
      ∃ l : List (ZMod p), IsValidOrdering A l := by
  intro p hp A hzero hcard
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp11 : p < 11
  · -- For primes `p < 11` (`p ∈ {2, 3, 5, 7}`), `p ≤ 7`, so `A.card + 4 = p` forces `A.card ≤ 3`!
    have hp7 : p ≤ 7 := by
      have h8 : p ≠ 8 := by rintro rfl; exact absurd hp (by decide)
      have h9 : p ≠ 9 := by rintro rfl; exact absurd hp (by decide)
      have h10 : p ≠ 10 := by rintro rfl; exact absurd hp (by decide)
      omega
    exact erdos_475_card_le_three A hzero (by omega)
  · have hp11' : 11 ≤ p := by omega
    have ⟨hpeq, hm1⟩ := odd_prime_eq_two_mul_add_one hp (by omega)
    set m := p / 2
    have hm5 : 5 ≤ m := by omega
    have hsub : A ⊆ Finset.univ.erase (0 : ZMod p) := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hzero (h ▸ hx), Finset.mem_univ _⟩
    have hBcard : (Finset.univ.erase (0 : ZMod p) \ A).card = 3 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      omega
    obtain ⟨b₁, b₂, b₃, h12, h13, h23, hB_eq⟩ := Finset.card_eq_three.mp hBcard
    have hmemB : ∀ x ∈ ({b₁, b₂, b₃} : Finset (ZMod p)), x ≠ 0 := by
      intro x hx
      rw [← hB_eq] at hx
      exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).1
    have hb1 : b₁ ≠ 0 := hmemB b₁ (by simp)
    have hb2 : b₂ ≠ 0 := hmemB b₂ (by simp)
    have hb3 : b₃ ≠ 0 := hmemB b₃ (by simp)
    -- Step 1: Pick a good pair `{u, v}` from `{b₁, b₂, b₃}` via Lemma 1.
    obtain ⟨u, v, w, hsetB, hu, hv, hw, huv, huw, hvw, hneg1, hneg3, hneg3'⟩ :=
      three_subset_has_good_ratio hp hp11' hb1 hb2 hb3 h12 h13 h23
    -- Step 2: Find `0 ≤ i ≤ m - 3` and `c ≠ 0` such that `(c * z_i, c * z_{i+1}) = (u', v')`.
    obtain ⟨u', v', i, c, huv_or, hi3, hc, hci, hci1⟩ :=
      good_ratio_first_half_adj hp (by omega) hu hv huv hneg1 hneg3 hneg3'
    have hsetB' : ({u', v', w} : Finset (ZMod p)) = Finset.univ.erase 0 \ A := by
      rw [hB_eq, ← hsetB]
      rcases huv_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · ext x; simp; tauto
    -- Step 3: Find index `k < 2m` such that `waleckiDiff p k = c⁻¹ * w`!
    have hWvalid := waleckiDiffList_valid hp (by omega)
    have hcw_mem : c⁻¹ * w ∈ waleckiDiffList p := by
      rw [← List.mem_toFinset, hWvalid.2.1]
      exact Finset.mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hc) hw, Finset.mem_univ _⟩
    rw [waleckiDiffList, List.mem_ofFn] at hcw_mem
    obtain ⟨⟨k, hk⟩, hzk⟩ := hcw_mem
    have hck : c * waleckiDiff p k = w := by
      rw [hzk, mul_inv_cancel_left₀ hc]
    have hkj : k ≠ i := by
      intro h; subst h
      have hwu : w = u' := by rw [← hck, hci]
      rcases huv_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huw hwu.symm
      · exact hvw hwu.symm
    have hkj1 : k ≠ i + 1 := by
      intro h; subst h
      have hwv : w = v' := by rw [← hck, hci1]
      rcases huv_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hvw hwv.symm
      · exact huw hwv.symm
    -- Helper: relate `A.image (d * ·)` to `(univ.erase 0) \ {d*u', d*v', d*w}` for any `d ≠ 0`.
    have himg_compl : ∀ (d : ZMod p), d ≠ 0 →
        A.image (d * ·) =
          ((((Finset.univ.erase (0 : ZMod p)).erase (d * u')).erase (d * v')).erase (d * w)) := by
      intro d hd
      ext x
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨y, hyA, rfl⟩
        have hy0 : y ≠ 0 := fun h => hzero (h ▸ hyA)
        have hyB : y ∉ ({u', v', w} : Finset (ZMod p)) := by
          rw [hsetB']; exact fun h => (Finset.mem_sdiff.mp h).2 hyA
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyB
        refine ⟨fun h => hyB.2.2 (mul_left_cancel₀ hd h),
                fun h => hyB.2.1 (mul_left_cancel₀ hd h),
                fun h => hyB.1 (mul_left_cancel₀ hd h),
                mul_ne_zero hd hy0⟩
      · rintro ⟨hxw, hxv, hxu, hx0⟩
        refine ⟨d⁻¹ * x, ?_, mul_inv_cancel_left₀ hd x⟩
        by_contra hnotA
        have hmem : d⁻¹ * x ∈ Finset.univ.erase (0 : ZMod p) \ A :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hd) hx0, Finset.mem_univ _⟩, hnotA⟩
        simp only [← hsetB', Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact hxu (by have := congrArg (d * ·) h; simpa [mul_inv_cancel_left₀ hd] using this)
        · exact hxv (by have := congrArg (d * ·) h; simpa [mul_inv_cancel_left₀ hd] using this)
        · exact hxw (by have := congrArg (d * ·) h; simpa [mul_inv_cancel_left₀ hd] using this)
    -- Step 4: Exact parity dichotomy (+c vs -c)!
    by_cases hpar : i % 2 = k % 2 ∨ k = m - 1
    · -- Use dilation `+c⁻¹` at `(i, k)`:
      apply exists_validOrdering_of_dilate hp (inv_ne_zero hc)
      rw [himg_compl c⁻¹ (inv_ne_zero hc)]
      have h1 : c⁻¹ * u' = waleckiDiff p i := by rw [← hci, inv_mul_cancel_left₀ hc]
      have h2 : c⁻¹ * v' = waleckiDiff p (i + 1) := by rw [← hci1, inv_mul_cancel_left₀ hc]
      have h3 : c⁻¹ * w = waleckiDiff p k := by rw [← hck, inv_mul_cancel_left₀ hc]
      rw [h1, h2, h3]
      exact walecki_two_arc_splice_valid hp (by omega) (Or.inl hi3) hk hkj hkj1 hpar
    · -- Use antipodal dilation `-c⁻¹` at `i' = 2m - 3 - i ∈ [m, 2m - 3]`!
      have hpar_not : i % 2 ≠ k % 2 ∧ k ≠ m - 1 := not_or.mp hpar
      apply exists_validOrdering_of_dilate hp (neg_ne_zero.mpr (inv_ne_zero hc))
      rw [himg_compl (-c⁻¹) (neg_ne_zero.mpr (inv_ne_zero hc))]
      set ip := 2 * m - 3 - i
      have hip_range : m ≤ ip ∧ ip + 3 ≤ 2 * m := by omega
      have hzi_neg : -c⁻¹ * u' = waleckiDiff p (ip + 1) := by
        have hsec := waleckiDiff_second_half (p := p) (i := ip + 1) (by omega) (by omega)
        rw [show 2 * (p / 2) - 2 - (ip + 1) = i by omega] at hsec
        rw [hsec, ← hci]; simp [inv_mul_cancel_left₀ hc]
      have hzi1_neg : -c⁻¹ * v' = waleckiDiff p ip := by
        have hsec := waleckiDiff_second_half (p := p) (i := ip) (by omega) (by omega)
        rw [show 2 * (p / 2) - 2 - ip = i + 1 by omega] at hsec
        rw [hsec, ← hci1]; simp [inv_mul_cancel_left₀ hc]
      set kp := if k = 2 * m - 1 then m - 1 else 2 * m - 2 - k
      have hkp_lt : kp < 2 * m := by dsimp only [kp]; split_ifs <;> omega
      have hzk_neg : -c⁻¹ * w = waleckiDiff p kp := by
        dsimp only [kp]
        split_ifs with hlast
        · rw [waleckiDiff_mid hm1, ← hck, hlast, waleckiDiff_last hm1]
          have : -c⁻¹ * (c * -(m : ZMod p)) = (c⁻¹ * c) * (m : ZMod p) := by ring
          rw [this, inv_mul_cancel₀ hc, one_mul]
        · by_cases hklt : k < m
          · have hsec := waleckiDiff_second_half (p := p) (i := 2 * m - 2 - k) (by omega) (by omega)
            rw [show 2 * (p / 2) - 2 - (2 * m - 2 - k) = k by omega] at hsec
            rw [hsec, ← hck]; simp [inv_mul_cancel_left₀ hc]
          · have hsec := waleckiDiff_second_half (p := p) (i := k) (by omega) (by omega)
            rw [← hck, hsec]
            have : -c⁻¹ * (c * -waleckiDiff p (2 * (p / 2) - 2 - k)) =
                (c⁻¹ * c) * waleckiDiff p (2 * (p / 2) - 2 - k) := by ring
            rw [this, inv_mul_cancel₀ hc, one_mul]
      have hkp_ne1 : kp ≠ ip := by dsimp only [kp]; split_ifs <;> omega
      have hkp_ne2 : kp ≠ ip + 1 := by dsimp only [kp]; split_ifs <;> omega
      have hkp_par : ip % 2 = kp % 2 ∨ kp = m - 1 := by
        dsimp only [kp]
        split_ifs with hlast
        · exact Or.inr rfl
        · left; omega
      rw [hzi_neg, hzi1_neg, hzk_neg]
      have herase_comm :
          (((Finset.univ.erase (0 : ZMod p)).erase (waleckiDiff p (ip + 1))).erase
            (waleckiDiff p ip)).erase (waleckiDiff p kp) =
          (((Finset.univ.erase (0 : ZMod p)).erase (waleckiDiff p ip)).erase
            (waleckiDiff p (ip + 1))).erase (waleckiDiff p kp) := by
        ext x; simp; tauto
      rw [herase_comm]
      exact walecki_two_arc_splice_valid hp (by omega) (Or.inr hip_range) hkp_lt hkp_ne1 hkp_ne2 hkp_par

/-- **Unified Unconditional All-Primes Dense Frontier Theorem (`|A| ≥ p - 4`):**
    For EVERY prime `p` and EVERY subset `A ⊆ 𝔽_p \ {0}` satisfying `p ≤ A.card + 4`
    (covering `|A| ∈ {p - 1, p - 2, p - 3, p - 4}`, both zero-sum and non-zero-sum, and all
    small primes `p ∈ {2, 3, 5, 7}` with zero vacuity), `A` has a valid ordering. -/
theorem erdos_475_dense_ge_sub_four :
    ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), 0 ∉ A → p ≤ A.card + 4 →
      ∃ l : List (ZMod p), IsValidOrdering A l := by
  intro p hp A hzero hdense
  have : NeZero p := ⟨hp.ne_zero⟩
  have hsub : A ⊆ Finset.univ.erase (0 : ZMod p) := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => hzero (h ▸ hx), Finset.mem_univ _⟩
  have hle : A.card ≤ p - 1 := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at h1
    exact h1
  have hp2 : 2 ≤ p := hp.two_le
  have hcases : A.card + 1 = p ∨ A.card + 2 = p ∨ A.card + 3 = p ∨ A.card + 4 = p ∨ A.card ≤ 3 := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | hsmall
  · exact erdos_475_card_eq_sub_one p hp A hzero h1
  · exact erdos_475_card_eq_sub_two p hp A hzero h2
  · exact erdos_475_card_eq_sub_three p hp A hzero h3
  · exact erdos_475_card_eq_sub_four p hp A hzero h4
  · exact erdos_475_card_le_three A hzero hsmall

end LeanVerifier.Erdos475
