module

public import LeanVerifier.Erdos475Dense4

/-!
# Erdős Problem #475 — Extended Small-Set (`|A| ≤ 5`) and Zero-Sum Absorption Theorems

Formalizes purely algebraic, zero-search theorems extending the unconditional Lean 4 frontier:
1. **`erdos_475_card_le_four` and `erdos_475_card_le_five`:** Every subset `A ⊆ ZMod p \ {0}`
   of size `|A| ≤ 5` (for ANY modulus `p : ℕ`, prime or composite) admits a valid ordering,
   advancing `card_le_three` in `FormalConjectures/ErdosProblems/475.lean`.
2. **`erdos_475_of_neg_sum_not_mem` (Zero-Sum Complement Absorption):** Whenever
   `S = A.sum id ≠ 0` and `-S ∉ A`, any valid ordering of `insert (-S) A` has total sum `0`
   and therefore rotates and slices to a valid ordering of `A`.
3. **`erdos_475_dense_ge_sub_five_of_neg_sum_not_mem`:** Combined with
   `erdos_475_dense_ge_sub_four`, every subset `A ⊆ 𝔽_p \ {0}` with `p ≤ A.card + 5`
   (including `|A| = p - 5`, i.e., `|B| = 4`) whose total sum satisfies `S ≠ 0 ∧ -S ∉ A`
   (equivalently, 3 of the 4 omitted residues sum to `0 mod p`) admits a valid ordering for
   every prime `p`.
-/

@[expose] public section

namespace LeanVerifier.Erdos475

/-- Any finite set `A ⊆ ZMod p` with at least 2 elements has an element `x₁ ∈ A`
    whose removal leaves a nonzero sum `(A.erase x₁).sum id ≠ 0`. -/
lemma exists_erase_sum_ne_zero {p : ℕ} {A : Finset (ZMod p)} (hcard : 1 < A.card) :
    ∃ x₁ ∈ A, (A.erase x₁).sum id ≠ 0 := by
  obtain ⟨a₁, ha₁, a₂, ha₂, h12⟩ := Finset.one_lt_card.mp hcard
  by_cases h1 : (A.erase a₁).sum id = 0
  · refine ⟨a₂, ha₂, ?_⟩
    intro h2
    have hs1 : (A.erase a₁).sum id + a₁ = A.sum id := Finset.sum_erase_add A id ha₁
    have hs2 : (A.erase a₂).sum id + a₂ = A.sum id := Finset.sum_erase_add A id ha₂
    rw [h1, zero_add] at hs1
    rw [h2, zero_add] at hs2
    exact h12 (hs1.trans hs2.symm)
  · exact ⟨a₁, ha₁, h1⟩

/-- Sufficient algebraic criterion for `[x₁, x₂, x₃, x₄]` to be a valid ordering of `{x₁, x₂, x₃, x₄}`. -/
lemma quad_isValidOrdering {p : ℕ} {x₁ x₂ x₃ x₄ : ZMod p}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    (hx2 : x₂ ≠ 0) (hx3 : x₃ ≠ 0) (hx4 : x₄ ≠ 0)
    (h23_0 : x₂ + x₃ ≠ 0) (h34_0 : x₃ + x₄ ≠ 0) (h234_0 : x₂ + x₃ + x₄ ≠ 0) :
    IsValidOrdering {x₁, x₂, x₃, x₄} [x₁, x₂, x₃, x₄] := by
  refine ⟨by simp [h12, h13, h14, h23, h24, h34], by ext y; simp, ?_⟩
  have hlt : ∀ m n : ℕ, 1 ≤ m → m < n → n ≤ 4 →
      (([x₁, x₂, x₃, x₄] : List (ZMod p)).take m).sum ≠
      (([x₁, x₂, x₃, x₄] : List (ZMod p)).take n).sum := by
    intro m n hm hmn hn hsum
    have hcases : (m = 1 ∧ n = 2) ∨ (m = 1 ∧ n = 3) ∨ (m = 1 ∧ n = 4) ∨
        (m = 2 ∧ n = 3) ∨ (m = 2 ∧ n = 4) ∨ (m = 3 ∧ n = 4) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero] at hsum
    · exact hx2 (by linear_combination -hsum)
    · exact h23_0 (by linear_combination -hsum)
    · exact h234_0 (by linear_combination -hsum)
    · exact hx3 (by linear_combination -hsum)
    · exact h34_0 (by linear_combination -hsum)
    · exact hx4 (by linear_combination -hsum)
  intro m hm n hn hsum
  simp only [List.length_cons, List.length_nil, Finset.mem_Icc] at hm hn
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · exact absurd hsum (hlt m n hm.1 hmn hn.2)
  · rfl
  · exact absurd hsum.symm (hlt n m hn.1 hnm hm.2)

/-- Every subset of `ZMod p \ {0}` with at most 4 elements has a valid ordering. -/
theorem erdos_475_card_le_four {p : ℕ} (A : Finset (ZMod p)) (hzero : (0 : ZMod p) ∉ A)
    (hcard : A.card ≤ 4) : ∃ l : List (ZMod p), IsValidOrdering A l := by
  by_cases hle3 : A.card ≤ 3
  · exact erdos_475_card_le_three A hzero hle3
  have hcard4 : A.card = 4 := by omega
  obtain ⟨x₁, hx₁, hsum_ne⟩ := exists_erase_sum_ne_zero (A := A) (by omega)
  have hUcard : (A.erase x₁).card = 3 := by rw [Finset.card_erase_of_mem hx₁]; omega
  obtain ⟨u, v, t, huv, hut, hvt, hUeq⟩ := Finset.card_eq_three.mp hUcard
  have hx₁_not : x₁ ∉ ({u, v, t} : Finset (ZMod p)) := by
    rw [← hUeq]; exact Finset.notMem_erase x₁ A
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₁_not
  obtain ⟨hx1u, hx1v, hx1t⟩ := hx₁_not
  have hAeq : A = {x₁, u, v, t} := by
    rw [← Finset.insert_erase hx₁, hUeq]
  have hmemA : ∀ y ∈ ({x₁, u, v, t} : Finset (ZMod p)), y ≠ 0 := by
    intro y hy hy0; rw [← hAeq] at hy; exact hzero (hy0 ▸ hy)
  have hu0 : u ≠ 0 := hmemA u (by simp)
  have hv0 : v ≠ 0 := hmemA v (by simp)
  have ht0 : t ≠ 0 := hmemA t (by simp)
  have huvt : u + v + t ≠ 0 := by
    rw [hUeq] at hsum_ne
    have h1 : ({u, v, t} : Finset (ZMod p)).sum id = u + v + t := by
      rw [Finset.sum_insert (by simp [huv, hut]), Finset.sum_insert (by simp [hvt]),
          Finset.sum_singleton]
      simp only [id_eq]
      ring
    rwa [h1] at hsum_ne
  rw [hAeq]
  by_cases huv0 : u + v = 0
  · have hut0 : u + t ≠ 0 := fun h => hvt (by linear_combination huv0 - h)
    have htv0 : t + v ≠ 0 := fun h => hut (by linear_combination huv0 - h)
    have hset : ({x₁, u, t, v} : Finset (ZMod p)) = {x₁, u, v, t} := by ext y; simp; tauto
    rw [← hset]
    exact ⟨[x₁, u, t, v], quad_isValidOrdering hx1u hx1t hx1v hut huv hvt.symm
      hu0 ht0 hv0 hut0 htv0 (by intro h; exact huvt (by linear_combination h))⟩
  · by_cases hut0 : u + t ≠ 0
    · have hvu0 : v + u ≠ 0 := fun h => huv0 (by linear_combination h)
      have hset : ({x₁, v, u, t} : Finset (ZMod p)) = {x₁, u, v, t} := by ext y; simp; tauto
      rw [← hset]
      exact ⟨[x₁, v, u, t], quad_isValidOrdering hx1v hx1u hx1t huv.symm hvt hut
        hv0 hu0 ht0 hvu0 hut0 (by intro h; exact huvt (by linear_combination h))⟩
    · have hut0' : u + t = 0 := not_ne_iff.mp hut0
      have hvt0 : v + t ≠ 0 := fun h => huv (by linear_combination hut0' - h)
      exact ⟨[x₁, u, v, t], quad_isValidOrdering hx1u hx1v hx1t huv hut hvt
        hu0 hv0 ht0 huv0 hvt0 huvt⟩

/-- Sufficient algebraic criterion for `[x₁, x₂, x₃, x₄, x₅]` to be a valid ordering of `{x₁, x₂, x₃, x₄, x₅}`. -/
lemma quint_isValidOrdering {p : ℕ} {x₁ x₂ x₃ x₄ x₅ : ZMod p}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄) (h15 : x₁ ≠ x₅)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h25 : x₂ ≠ x₅)
    (h34 : x₃ ≠ x₄) (h35 : x₃ ≠ x₅) (h45 : x₄ ≠ x₅)
    (hx2 : x₂ ≠ 0) (hx3 : x₃ ≠ 0) (hx4 : x₄ ≠ 0) (hx5 : x₅ ≠ 0)
    (h23_0 : x₂ + x₃ ≠ 0) (h34_0 : x₃ + x₄ ≠ 0) (h45_0 : x₄ + x₅ ≠ 0)
    (h234_0 : x₂ + x₃ + x₄ ≠ 0) (h345_0 : x₃ + x₄ + x₅ ≠ 0)
    (h2345_0 : x₂ + x₃ + x₄ + x₅ ≠ 0) :
    IsValidOrdering {x₁, x₂, x₃, x₄, x₅} [x₁, x₂, x₃, x₄, x₅] := by
  refine ⟨by simp [h12, h13, h14, h15, h23, h24, h25, h34, h35, h45], by ext y; simp, ?_⟩
  have hlt : ∀ m n : ℕ, 1 ≤ m → m < n → n ≤ 5 →
      (([x₁, x₂, x₃, x₄, x₅] : List (ZMod p)).take m).sum ≠
      (([x₁, x₂, x₃, x₄, x₅] : List (ZMod p)).take n).sum := by
    intro m n hm hmn hn hsum
    have hcases :
        (m = 1 ∧ n = 2) ∨ (m = 1 ∧ n = 3) ∨ (m = 1 ∧ n = 4) ∨ (m = 1 ∧ n = 5) ∨
        (m = 2 ∧ n = 3) ∨ (m = 2 ∧ n = 4) ∨ (m = 2 ∧ n = 5) ∨
        (m = 3 ∧ n = 4) ∨ (m = 3 ∧ n = 5) ∨ (m = 4 ∧ n = 5) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero] at hsum
    · exact hx2 (by linear_combination -hsum)
    · exact h23_0 (by linear_combination -hsum)
    · exact h234_0 (by linear_combination -hsum)
    · exact h2345_0 (by linear_combination -hsum)
    · exact hx3 (by linear_combination -hsum)
    · exact h34_0 (by linear_combination -hsum)
    · exact h345_0 (by linear_combination -hsum)
    · exact hx4 (by linear_combination -hsum)
    · exact h45_0 (by linear_combination -hsum)
    · exact hx5 (by linear_combination -hsum)
  intro m hm n hn hsum
  simp only [List.length_cons, List.length_nil, Finset.mem_Icc] at hm hn
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · exact absurd hsum (hlt m n hm.1 hmn hn.2)
  · rfl
  · exact absurd hsum.symm (hlt n m hn.1 hnm hm.2)

/-- Any 4 pairwise distinct elements of `ZMod p` whose total sum is nonzero contain at most one
    zero-sum pair, so they can be relabeled `{a, b, c, d}` with all 5 pairs other than `{a, b}`
    having nonzero sum. -/
lemma four_at_most_one_zero_pair {p : ℕ} {u₁ u₂ u₃ u₄ : ZMod p}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h14 : u₁ ≠ u₄)
    (h23 : u₂ ≠ u₃) (h24 : u₂ ≠ u₄) (h34 : u₃ ≠ u₄)
    (hsum : u₁ + u₂ + u₃ + u₄ ≠ 0) :
    ∃ a b c d : ZMod p,
      ({a, b, c, d} : Finset (ZMod p)) = {u₁, u₂, u₃, u₄} ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      a + b + c + d ≠ 0 ∧
      a + c ≠ 0 ∧ a + d ≠ 0 ∧ b + c ≠ 0 ∧ b + d ≠ 0 ∧ c + d ≠ 0 := by
  have hof_pair : ∀ x y z w : ZMod p,
      ({x, y, z, w} : Finset (ZMod p)) = {u₁, u₂, u₃, u₄} →
      x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      x + y + z + w ≠ 0 → x + y = 0 →
      ∃ a b c d : ZMod p,
        ({a, b, c, d} : Finset (ZMod p)) = {u₁, u₂, u₃, u₄} ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        a + b + c + d ≠ 0 ∧
        a + c ≠ 0 ∧ a + d ≠ 0 ∧ b + c ≠ 0 ∧ b + d ≠ 0 ∧ c + d ≠ 0 := by
    intro x y z w hset hxy hxz hxw hyz hyw hzw hs hp0
    refine ⟨x, y, z, w, hset, hxy, hxz, hxw, hyz, hyw, hzw, hs, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun h => hyz (by linear_combination hp0 - h)
    · exact fun h => hyw (by linear_combination hp0 - h)
    · exact fun h => hxz (by linear_combination hp0 - h)
    · exact fun h => hxw (by linear_combination hp0 - h)
    · exact fun h => hs (by linear_combination hp0 + h)
  by_cases p12 : u₁ + u₂ = 0
  · exact hof_pair u₁ u₂ u₃ u₄ rfl h12 h13 h14 h23 h24 h34 hsum p12
  by_cases p13 : u₁ + u₃ = 0
  · exact hof_pair u₁ u₃ u₂ u₄ (by ext y; simp; tauto) h13 h12 h14 h23.symm h34 h24
      (by intro h; exact hsum (by linear_combination h)) p13
  by_cases p14 : u₁ + u₄ = 0
  · exact hof_pair u₁ u₄ u₂ u₃ (by ext y; simp; tauto) h14 h12 h13 h24.symm h34.symm h23
      (by intro h; exact hsum (by linear_combination h)) p14
  by_cases p23 : u₂ + u₃ = 0
  · exact hof_pair u₂ u₃ u₁ u₄ (by ext y; simp; tauto) h23 h12.symm h24 h13.symm h34 h14
      (by intro h; exact hsum (by linear_combination h)) p23
  by_cases p24 : u₂ + u₄ = 0
  · exact hof_pair u₂ u₄ u₁ u₃ (by ext y; simp; tauto) h24 h12.symm h23 h14.symm h34.symm h13
      (by intro h; exact hsum (by linear_combination h)) p24
  by_cases p34 : u₃ + u₄ = 0
  · exact hof_pair u₃ u₄ u₁ u₂ (by ext y; simp; tauto) h34 h13.symm h23.symm h14.symm h24.symm h12
      (by intro h; exact hsum (by linear_combination h)) p34
  exact ⟨u₁, u₂, u₃, u₄, rfl, h12, h13, h14, h23, h24, h34, hsum, p13, p14, p23, p24, p34⟩

/-- Every subset of `ZMod p \ {0}` with at most 5 elements has a valid ordering
    (holds for ALL `p : ℕ`, prime or composite, with zero search). -/
theorem erdos_475_card_le_five {p : ℕ} (A : Finset (ZMod p)) (hzero : (0 : ZMod p) ∉ A)
    (hcard : A.card ≤ 5) : ∃ l : List (ZMod p), IsValidOrdering A l := by
  by_cases hle4 : A.card ≤ 4
  · exact erdos_475_card_le_four A hzero hle4
  have hcard5 : A.card = 5 := by omega
  obtain ⟨x₁, hx₁, hUsum_ne⟩ := exists_erase_sum_ne_zero (A := A) (by omega)
  set U : Finset (ZMod p) := A.erase x₁
  have hUcard : U.card = 4 := by rw [Finset.card_erase_of_mem hx₁]; omega
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  have hU3 : (U.erase u₁).card = 3 := by rw [Finset.card_erase_of_mem hu₁]; omega
  obtain ⟨u₂, u₃, u₄, h23, h24, h34, hU3eq⟩ := Finset.card_eq_three.mp hU3
  have hu₁_not : u₁ ∉ ({u₂, u₃, u₄} : Finset (ZMod p)) := by
    rw [← hU3eq]; exact Finset.notMem_erase u₁ U
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu₁_not
  obtain ⟨h12, h13, h14⟩ := hu₁_not
  have hUeq : U = {u₁, u₂, u₃, u₄} := by
    rw [← Finset.insert_erase hu₁, hU3eq]
  have hUsum : u₁ + u₂ + u₃ + u₄ ≠ 0 := by
    rw [hUeq] at hUsum_ne
    have h1 : ({u₁, u₂, u₃, u₄} : Finset (ZMod p)).sum id = u₁ + u₂ + u₃ + u₄ := by
      rw [Finset.sum_insert (by simp [h12, h13, h14]),
          Finset.sum_insert (by simp [h23, h24]),
          Finset.sum_insert (by simp [h34]),
          Finset.sum_singleton]
      simp only [id_eq]
      ring
    rwa [h1] at hUsum_ne
  obtain ⟨a, b, c, d, habcd_set, hab, hac, had, hbc, hbd, hcd, hS', hac0, had0, hbc0, hbd0, hcd0⟩ :=
    four_at_most_one_zero_pair h12 h13 h14 h23 h24 h34 hUsum
  have hUeq' : U = {a, b, c, d} := hUeq.trans habcd_set.symm
  have hx₁_not : x₁ ∉ ({a, b, c, d} : Finset (ZMod p)) := by
    rw [← hUeq']; exact Finset.notMem_erase x₁ A
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₁_not
  obtain ⟨hx1a, hx1b, hx1c, hx1d⟩ := hx₁_not
  have hAeq : A = {x₁, a, b, c, d} := by
    rw [← Finset.insert_erase hx₁]; exact congrArg (insert x₁) hUeq'
  have hmemA : ∀ y ∈ ({x₁, a, b, c, d} : Finset (ZMod p)), y ≠ 0 := by
    intro y hy hy0; rw [← hAeq] at hy; exact hzero (hy0 ▸ hy)
  have ha0 : a ≠ 0 := hmemA a (by simp)
  have hb0 : b ≠ 0 := hmemA b (by simp)
  have hc0 : c ≠ 0 := hmemA c (by simp)
  have hd0 : d ≠ 0 := hmemA d (by simp)
  set S' : ZMod p := a + b + c + d
  rw [hAeq]
  by_cases hSad : S' = a ∨ S' = d
  · -- Use `[x₁, c, a, d, b]`
    have hca0 : c + a ≠ 0 := fun h => hac0 (by linear_combination h)
    have hdb0 : d + b ≠ 0 := fun h => hbd0 (by linear_combination h)
    have hcad0 : c + a + d ≠ 0 := by
      intro h
      have hSb : S' = b := by dsimp only [S']; linear_combination h
      rcases hSad with h1 | h1
      · exact hab (h1.symm.trans hSb)
      · exact hbd (hSb.symm.trans h1)
    have hadb0 : a + d + b ≠ 0 := by
      intro h
      have hSc : S' = c := by dsimp only [S']; linear_combination h
      rcases hSad with h1 | h1
      · exact hac (h1.symm.trans hSc)
      · exact hcd (hSc.symm.trans h1)
    have hset : ({x₁, c, a, d, b} : Finset (ZMod p)) = {x₁, a, b, c, d} := by
      ext y; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp,
             fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp⟩
    rw [← hset]
    exact ⟨[x₁, c, a, d, b], quint_isValidOrdering
      hx1c hx1a hx1d hx1b hac.symm hcd hbc.symm had hab hbd.symm
      hc0 ha0 hd0 hb0 hca0 had0 hdb0 hcad0 hadb0
      (by intro h; exact hS' (by linear_combination h))⟩
  · -- `S' ≠ a ∧ S' ≠ d`: use `[x₁, a, c, b, d]`
    obtain ⟨hSa, hSd⟩ := not_or.mp hSad
    have hcb0 : c + b ≠ 0 := fun h => hbc0 (by linear_combination h)
    have hacb0 : a + c + b ≠ 0 := by
      intro h
      exact hSd (by dsimp only [S']; linear_combination h)
    have hcbd0 : c + b + d ≠ 0 := by
      intro h
      exact hSa (by dsimp only [S']; linear_combination h)
    have hset : ({x₁, a, c, b, d} : Finset (ZMod p)) = {x₁, a, b, c, d} := by
      ext y; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp,
             fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp⟩
    rw [← hset]
    exact ⟨[x₁, a, c, b, d], quint_isValidOrdering
      hx1a hx1c hx1b hx1d hac hab had hbc.symm hcd hbd
      ha0 hc0 hb0 hd0 hac0 hcb0 hbd0 hacb0 hcbd0
      (by intro h; exact hS' (by linear_combination h))⟩

/-- **Zero-Sum Complement Absorption Theorem:**
    For any `p : ℕ` and `A ⊆ ZMod p`, if `S = A.sum id ≠ 0` and `-S ∉ A`, then any valid ordering
    of `insert (-S) A` has total sum `0`, so rotating `-S` to the end and slicing off `[-S]`
    yields a valid ordering of `A`. -/
theorem erdos_475_of_neg_sum_not_mem {p : ℕ} (A : Finset (ZMod p))
    (_hsum_ne : A.sum id ≠ 0) (hneg_not : -A.sum id ∉ A)
    (hins : ∃ l' : List (ZMod p), IsValidOrdering (insert (-A.sum id) A) l') :
    ∃ l : List (ZMod p), IsValidOrdering A l := by
  set b : ZMod p := -A.sum id
  obtain ⟨l', hl'⟩ := hins
  have hl'_sum : l'.sum = 0 := by
    have h1 : l'.sum = (insert b A).sum id := by
      rw [← hl'.2.1, List.sum_toFinset _ hl'.1]
      simp
    rw [Finset.sum_insert hneg_not] at h1
    simp only [id_eq, b] at h1
    linear_combination h1
  have hb_mem : b ∈ l' := by
    rw [← List.mem_toFinset, hl'.2.1]
    exact Finset.mem_insert_self b A
  obtain ⟨l₁, l₂, hl'_eq⟩ := List.append_of_mem hb_mem
  have hv' : IsValidOrdering (insert b A) ((l₁ ++ [b]) ++ l₂) := by
    simpa [hl'_eq, List.append_assoc] using hl'
  have hsum0 : ((l₁ ++ [b]) ++ l₂).sum = 0 := by
    simpa [hl'_eq, List.append_assoc] using hl'_sum
  have hrot : IsValidOrdering (insert b A) ((l₂ ++ l₁) ++ [b]) := by
    simpa [List.append_assoc] using hv'.rotate_of_sum_eq_zero hsum0
  have hslice : IsValidOrdering (l₂ ++ l₁).toFinset (l₂ ++ l₁) := by
    have hrot' : IsValidOrdering (insert b A) ([] ++ (l₂ ++ l₁) ++ [b]) := by
      simpa using hrot
    exact hrot'.slice
  have hset : (l₂ ++ l₁).toFinset = A := by
    have hnd := hrot.1
    rw [List.nodup_append] at hnd
    have hb_not : b ∉ l₂ ++ l₁ :=
      fun hm => hnd.2.2 b hm b (List.mem_singleton.mpr rfl) rfl
    have hx_all : ∀ x : ZMod p, x ∈ (l₂ ++ l₁) ++ [b] ↔ x ∈ insert b A := by
      intro x; rw [← hrot.2.1, List.mem_toFinset]
    ext x
    rw [List.mem_toFinset]
    constructor
    · intro hx
      have hx_ins : x ∈ insert b A := (hx_all x).mp (List.mem_append_left _ hx)
      have hxb : x ≠ b := fun h => hb_not (h ▸ hx)
      exact (Finset.mem_insert.mp hx_ins).resolve_left hxb
    · intro hxA
      have hxb : x ≠ b := fun h => hneg_not (h ▸ hxA)
      have hx_in : x ∈ (l₂ ++ l₁) ++ [b] := (hx_all x).mpr (Finset.mem_insert_of_mem hxA)
      rcases List.mem_append.mp hx_in with h | h
      · exact h
      · simp only [List.mem_singleton] at h
        exact absurd h hxb
  rw [hset] at hslice
  exact ⟨l₂ ++ l₁, hslice⟩

/-- **Unconditional All-Primes Dense Sub-Frontier (`|A| = p - 5` with `-∑ A ∉ A ∪ {0}`):**
    For every prime `p` and every subset `A ⊆ 𝔽_p \ {0}` with `p ≤ A.card + 5`, if either
    `p ≤ A.card + 4` OR (`A.sum id ≠ 0 ∧ -A.sum id ∉ A`, i.e., 3 of the 4 omitted nonzero
    elements sum to `0 mod p`), then `A` admits a valid ordering. -/
theorem erdos_475_dense_ge_sub_five_of_neg_sum_not_mem :
    ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A →
      p ≤ A.card + 5 →
      (p ≤ A.card + 4 ∨ (A.sum id ≠ 0 ∧ -A.sum id ∉ A)) →
      ∃ l : List (ZMod p), IsValidOrdering A l := by
  intro p hp A hzero h5 hcond
  rcases hcond with h4 | ⟨hsum_ne, hneg_not⟩
  · exact erdos_475_dense_ge_sub_four p hp A hzero h4
  · apply erdos_475_of_neg_sum_not_mem A hsum_ne hneg_not
    have hzero' : (0 : ZMod p) ∉ insert (-A.sum id) A := by
      rw [Finset.mem_insert, not_or]
      exact ⟨(neg_ne_zero.mpr hsum_ne).symm, hzero⟩
    have hcard' : p ≤ (insert (-A.sum id) A).card + 4 := by
      rw [Finset.card_insert_of_notMem hneg_not]
      omega
    exact erdos_475_dense_ge_sub_four p hp (insert (-A.sum id) A) hzero' hcard'

end LeanVerifier.Erdos475
