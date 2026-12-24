module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# Erdős Problem #475 — Core Definitions and Structural Invariance Lemmas

Matches the exact canonical definition `Erdos475.IsValidOrdering` from
`google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/475.lean`.
-/

@[expose] public section

namespace LeanVerifier.Erdos475

/--
The list `l` is a *valid ordering* of `A ⊆ 𝔽_p` if it lists each element of `A`
once, as `a_1, ..., a_t`, and the nonempty partial sums `∑_{1 ≤ k ≤ m} a_k`
are pairwise distinct for all `1 ≤ m ≤ t`.

Character-for-character identical to `Erdos475.IsValidOrdering` in
`FormalConjectures/ErdosProblems/475.lean`.
-/
abbrev IsValidOrdering {p : ℕ} (A : Finset (ZMod p)) (l : List (ZMod p)) : Prop :=
  l.Nodup ∧ l.toFinset = A ∧
    ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,
      (l.take m).sum = (l.take n).sum → m = n

lemma list_sum_map_mul {p : ℕ} (c : ZMod p) (l : List (ZMod p)) :
    (l.map (c * ·)).sum = c * l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp [List.sum_cons, ih, mul_add]

lemma IsValidOrdering.length_eq {p : ℕ} {A : Finset (ZMod p)} {l : List (ZMod p)}
    (h : IsValidOrdering A l) : l.length = A.card := by
  rw [← h.2.1, List.toFinset_card_of_nodup h.1]

/-- Multiplicative dilation by any nonzero `c ∈ 𝔽_p^×` preserves valid orderings. -/
theorem IsValidOrdering.dilate {p : ℕ} (hp : p.Prime) {A : Finset (ZMod p)} {l : List (ZMod p)}
    (h : IsValidOrdering A l) {c : ZMod p} (hc : c ≠ 0) :
    IsValidOrdering (A.image (c * ·)) (l.map (c * ·)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hinj : Function.Injective (fun x : ZMod p => c * x) :=
    fun x y hxy => mul_left_cancel₀ hc hxy
  refine ⟨h.1.map hinj, ?_, ?_⟩
  · ext y
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, by rwa [← h.2.1, List.mem_toFinset], rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← h.2.1, List.mem_toFinset] at hx
      exact ⟨x, hx, rfl⟩
  · intro m hm n hn hsum
    rw [List.length_map] at hm hn
    rw [← List.map_take, ← List.map_take, list_sum_map_mul, list_sum_map_mul] at hsum
    exact h.2.2 m hm n hn (mul_left_cancel₀ hc hsum)

/-- Pull back a valid ordering along a nonzero dilation `c ∈ 𝔽_p^×`. -/
theorem exists_validOrdering_of_dilate {p : ℕ} (hp : p.Prime) {A : Finset (ZMod p)}
    {c : ZMod p} (hc : c ≠ 0)
    (h : ∃ l : List (ZMod p), IsValidOrdering (A.image (c * ·)) l) :
    ∃ l : List (ZMod p), IsValidOrdering A l := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨l, hl⟩ := h
  refine ⟨l.map (c⁻¹ * ·), ?_⟩
  have h1 := hl.dilate hp (inv_ne_zero hc)
  have himg : (A.image (c * ·)).image (c⁻¹ * ·) = A := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      simpa [inv_mul_cancel_left₀ hc] using ha
    · intro hx
      exact ⟨c * x, ⟨x, hx, rfl⟩, inv_mul_cancel_left₀ hc x⟩
  rwa [himg] at h1

/-- Any contiguous sublist `l₂` of a valid ordering `l₁ ++ l₂ ++ l₃` is a valid ordering
    of its element set. -/
theorem IsValidOrdering.slice {p : ℕ} {A : Finset (ZMod p)}
    {l₁ l₂ l₃ : List (ZMod p)} (h : IsValidOrdering A (l₁ ++ l₂ ++ l₃)) :
    IsValidOrdering l₂.toFinset l₂ := by
  have hnodup : l₂.Nodup := by
    have h1 := h.1
    rw [List.nodup_append] at h1
    rw [List.nodup_append] at h1
    exact h1.1.2.1
  refine ⟨hnodup, rfl, ?_⟩
  intro m hm n hn hsum
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
  obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
  have hlen : (l₁ ++ l₂ ++ l₃).length = l₁.length + l₂.length + l₃.length := by
    simp [Nat.add_assoc]
  have hm' : l₁.length + m ∈ Finset.Icc 1 (l₁ ++ l₂ ++ l₃).length := by
    rw [Finset.mem_Icc, hlen]; omega
  have hn' : l₁.length + n ∈ Finset.Icc 1 (l₁ ++ l₂ ++ l₃).length := by
    rw [Finset.mem_Icc, hlen]; omega
  have htake : ∀ k ≤ l₂.length,
      ((l₁ ++ l₂ ++ l₃).take (l₁.length + k)).sum = l₁.sum + (l₂.take k).sum := by
    intro k hk
    rw [List.append_assoc, List.take_append, List.take_of_length_le (Nat.le_add_right _ _)]
    have hsub : l₁.length + k - l₁.length = k := by omega
    rw [hsub, List.take_append_of_le_length hk, List.sum_append]
  have hsum' : ((l₁ ++ l₂ ++ l₃).take (l₁.length + m)).sum =
      ((l₁ ++ l₂ ++ l₃).take (l₁.length + n)).sum := by
    rw [htake m hm2, htake n hn2, hsum]
  have heq := h.2.2 _ hm' _ hn' hsum'
  omega

/-- Cyclic rotation preserves valid orderings whenever the total sum is zero. -/
theorem IsValidOrdering.rotate_of_sum_eq_zero {p : ℕ} {A : Finset (ZMod p)}
    {l₁ l₂ : List (ZMod p)} (h : IsValidOrdering A (l₁ ++ l₂))
    (hzero : (l₁ ++ l₂).sum = 0) :
    IsValidOrdering A (l₂ ++ l₁) := by
  have hperm : (l₂ ++ l₁).Perm (l₁ ++ l₂) := List.perm_append_comm
  refine ⟨hperm.nodup_iff.mpr h.1, ?_, ?_⟩
  · rw [← h.2.1]
    ext x
    simpa using hperm.mem_iff
  · intro m hm n hn hsum
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    have hlen12 : (l₁ ++ l₂).length = l₁.length + l₂.length := List.length_append
    have hlen21 : (l₂ ++ l₁).length = l₂.length + l₁.length := List.length_append
    rw [hlen21] at hm2 hn2
    have hsum_rel : ∀ k, 1 ≤ k → k ≤ l₂.length + l₁.length →
        ∃ j ∈ Finset.Icc 1 (l₁ ++ l₂).length,
          ((l₂ ++ l₁).take k).sum = ((l₁ ++ l₂).take j).sum - l₁.sum ∧
          ((k ≤ l₂.length ∧ j = l₁.length + k) ∨ (l₂.length < k ∧ j = k - l₂.length)) := by
      intro k hk1 hk2
      by_cases hkle : k ≤ l₂.length
      · refine ⟨l₁.length + k, ?_, ?_, Or.inl ⟨hkle, rfl⟩⟩
        · rw [Finset.mem_Icc, hlen12]; omega
        · rw [List.take_append_of_le_length hkle, List.take_append,
            List.take_of_length_le (Nat.le_add_right _ _)]
          have hsub : l₁.length + k - l₁.length = k := by omega
          rw [hsub, List.sum_append]
          ring
      · refine ⟨k - l₂.length, ?_, ?_, Or.inr ⟨by omega, rfl⟩⟩
        · rw [Finset.mem_Icc, hlen12]; omega
        · rw [List.take_append, List.take_of_length_le (by omega : l₂.length ≤ k),
            List.sum_append]
          rw [List.take_append_of_le_length (by omega : k - l₂.length ≤ l₁.length)]
          have h12 : l₁.sum + l₂.sum = 0 := by simpa [List.sum_append] using hzero
          have h2 : l₂.sum = -l₁.sum := eq_neg_of_add_eq_zero_right h12
          rw [h2]
          ring
    obtain ⟨jm, hjm, hsm, hcm⟩ := hsum_rel m hm1 hm2
    obtain ⟨jn, hjn, hsn, hcn⟩ := hsum_rel n hn1 hn2
    have heq_j : jm = jn := by
      apply h.2.2 jm hjm jn hjn
      have hsub : ((l₁ ++ l₂).take jm).sum - l₁.sum = ((l₁ ++ l₂).take jn).sum - l₁.sum := by
        rw [← hsm, ← hsn, hsum]
      exact sub_left_inj.mp hsub
    rcases hcm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hcn with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

/-- Appending a final element `a` that brings the total sum to `0` preserves validity
    whenever all nonempty prefix sums of `l` are nonzero and pairwise distinct. -/
theorem IsValidOrdering.append_zero_total {p : ℕ} {l : List (ZMod p)} {a : ZMod p}
    (hl : IsValidOrdering l.toFinset l) (ha : a ∉ l)
    (hnonzero : ∀ m ∈ Finset.Icc 1 l.length, (l.take m).sum ≠ 0)
    (htotal : l.sum + a = 0) :
    IsValidOrdering (insert a l.toFinset) (l ++ [a]) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hl.1, List.nodup_singleton a, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst hy
    intro hxy
    subst hxy
    exact ha hx
  · ext x
    simp
  · intro m hm n hn hsum
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    simp only [List.length_append, List.length_singleton] at hm2 hn2
    have hlast : ((l ++ [a]).take (l.length + 1)).sum = 0 := by
      rw [List.take_of_length_le (by simp), List.sum_append, List.sum_singleton, htotal]
    by_cases hml : m ≤ l.length <;> by_cases hnl : n ≤ l.length
    · rw [List.take_append_of_le_length hml, List.take_append_of_le_length hnl] at hsum
      exact hl.2.2 m (Finset.mem_Icc.mpr ⟨hm1, hml⟩) n (Finset.mem_Icc.mpr ⟨hn1, hnl⟩) hsum
    · have hn_eq : n = l.length + 1 := by omega
      subst hn_eq
      rw [List.take_append_of_le_length hml, hlast] at hsum
      exact absurd hsum (hnonzero m (Finset.mem_Icc.mpr ⟨hm1, hml⟩))
    · have hm_eq : m = l.length + 1 := by omega
      subst hm_eq
      rw [hlast, List.take_append_of_le_length hnl] at hsum
      exact absurd hsum.symm (hnonzero n (Finset.mem_Icc.mpr ⟨hn1, hnl⟩))
    · omega

/-- Every subset of `𝔽_p \ {0}` with at most 3 elements has a valid ordering. -/
theorem erdos_475_card_le_three {p : ℕ} (A : Finset (ZMod p)) (hzero : (0 : ZMod p) ∉ A)
    (hcard : A.card ≤ 3) : ∃ l : List (ZMod p), IsValidOrdering A l := by
  have hcases : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
  rcases hcases with h | h | h | h
  · rw [Finset.card_eq_zero.mp h]
    refine ⟨[], List.nodup_nil, by simp, ?_⟩
    intro m hm; simp at hm
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    refine ⟨[a], List.nodup_singleton a, by simp, ?_⟩
    intro m hm n hn _
    simp only [List.length_singleton, Finset.mem_Icc] at hm hn
    omega
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
    have hb : b ≠ 0 := fun hb => hzero (by simp [hb])
    refine ⟨[a, b], by simp [hab], by ext x; simp, ?_⟩
    intro m hm n hn hsum
    simp only [List.length_cons, List.length_nil, Finset.mem_Icc] at hm hn
    have hm' : m = 1 ∨ m = 2 := by omega
    have hn' : n = 1 ∨ n = 2 := by omega
    rcases hm' with rfl | rfl <;> rcases hn' with rfl | rfl
    · rfl
    · simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero] at hsum
      exact absurd (by linear_combination -hsum : b = 0) hb
    · simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero] at hsum
      exact absurd (by linear_combination hsum : b = 0) hb
    · rfl
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h
    have ha : a ≠ 0 := fun h => hzero (by simp [h])
    have hb : b ≠ 0 := fun h => hzero (by simp [h])
    have hc : c ≠ 0 := fun h => hzero (by simp [h])
    have htriple : ∀ x y z : ZMod p, x ≠ y → x ≠ z → y ≠ z → y ≠ 0 → z ≠ 0 → y + z ≠ 0 →
        IsValidOrdering {x, y, z} [x, y, z] := by
      intro x y z hxy hxz hyz hy hz hyz0
      refine ⟨by simp [hxy, hxz, hyz], by ext u; simp, ?_⟩
      intro m hm n hn hsum
      simp only [List.length_cons, List.length_nil, Finset.mem_Icc] at hm hn
      have hm' : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      have hn' : n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hm' with rfl | rfl | rfl <;> rcases hn' with rfl | rfl | rfl
      · rfl
      · simp [List.take_succ_cons, add_zero] at hsum; exact absurd hsum hy
      · simp [List.take_succ_cons, add_zero] at hsum; exact absurd hsum hyz0
      · simp [List.take_succ_cons, add_zero] at hsum; exact absurd hsum hy
      · rfl
      · simp [List.take_succ_cons, add_zero] at hsum; exact absurd hsum hz
      · simp [List.take_succ_cons, add_zero] at hsum; exact absurd hsum hyz0
      · simp [List.take_succ_cons, add_zero] at hsum; exact absurd hsum hz
      · rfl
    by_cases hbc0 : b + c = 0
    · have hac0 : a + c ≠ 0 := fun h => hab (add_right_cancel (h.trans hbc0.symm))
      refine ⟨[b, a, c], ?_⟩
      have h1 := htriple b a c hab.symm hbc hac ha hc hac0
      have hset : ({b, a, c} : Finset (ZMod p)) = {a, b, c} := by ext u; simp; tauto
      rwa [hset] at h1
    · exact ⟨[a, b, c], htriple a b c hab hac hbc hb hc hbc0⟩

end LeanVerifier.Erdos475
