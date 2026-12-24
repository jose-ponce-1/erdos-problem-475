module

public import LeanVerifier.Erdos475Base
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Int.ModEq

/-!
# Erdős Problem #475 — Integer Case (`ℤ \ {0}`) and Explicit Rectification (`|A|^{|A|} < p`)

Formalizes:
1. **Kravitz (2024, `arXiv:2407.01835`, Theorem 1.3):** Every finite subset `S ⊆ ℤ \ {0}`
   admits a valid ordering in which all positive elements appear before all negative elements,
   so every partial sum stays inside `[-(∑ N), +(∑ P)]`.
2. **Self-contained Dirichlet Box Rectification:** For every prime `p` and every subset
   `A ⊆ 𝔽_p \ {0}` satisfying `A.card ^ A.card < p` (an explicit form of the
   `log p / log log p` barrier), `A` admits a valid ordering.
-/

@[expose] public section

namespace LeanVerifier.Erdos475

/-- Strict monotonicity of prefix sums for a list of positive natural numbers. -/
lemma nat_list_take_sum_strictMono {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x)
    {i j : ℕ} (hij : i < j) (hj : j ≤ l.length) :
    (l.take i).sum < (l.take j).sum := by
  have hsplit : l.take j = l.take i ++ (l.drop i).take (j - i) := by
    rw [← List.take_append_drop i (l.take j), List.take_take,
        Nat.min_eq_left (by omega : i ≤ j), List.drop_take]
  rw [hsplit, List.sum_append]
  have hne : ((l.drop i).take (j - i)).length ≥ 1 := by
    rw [List.length_take, List.length_drop]; omega
  match hrest : (l.drop i).take (j - i), hne with
  | x :: xs, _ =>
    have hx_mem : x ∈ l := by
      have h1 : x ∈ (l.drop i).take (j - i) := by rw [hrest]; simp
      exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
    have hx_pos : 0 < x := hpos x hx_mem
    simp only [List.sum_cons]
    omega

/-- **Kravitz's Inductive Pairing Lemma (`arXiv:2407.01835`):**
    Any two finite sets `P, N ⊆ ℕ_{>0}` can be ordered as `lp, ln` such that no nonempty
    prefix sum of `lp` equals a prefix sum of `ln` except possibly the two full sums. -/
lemma kravitz_pos_neg_lists :
    ∀ n : ℕ, ∀ P N : Finset ℕ, (∀ x ∈ P, 0 < x) → (∀ y ∈ N, 0 < y) → P.card + N.card = n →
      ∃ (lp ln : List ℕ),
        lp.Nodup ∧ lp.toFinset = P ∧
        ln.Nodup ∧ ln.toFinset = N ∧
        ∀ i ≤ lp.length, ∀ j ≤ ln.length,
          (lp.take i).sum = (ln.take j).sum →
            (i = 0 ∧ j = 0) ∨ (i = lp.length ∧ j = ln.length) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P N hP hN hcard
    -- Helper handling the asymmetric case `N.sum id ≤ P.sum id`!
    have h_asym : ∀ (A B : Finset ℕ), (∀ x ∈ A, 0 < x) → (∀ y ∈ B, 0 < y) →
        A.card + B.card = n → B.sum id ≤ A.sum id →
        ∃ (la lb : List ℕ),
          la.Nodup ∧ la.toFinset = A ∧
          lb.Nodup ∧ lb.toFinset = B ∧
          ∀ i ≤ la.length, ∀ j ≤ lb.length,
            (la.take i).sum = (lb.take j).sum →
              (i = 0 ∧ j = 0) ∨ (i = la.length ∧ j = lb.length) := by
      intro A B hA hB hAB hsum_le
      by_cases hA0 : A.card = 0
      · have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
        have hBsum0 : B.sum id = 0 := by rw [hAe, Finset.sum_empty] at hsum_le; omega
        have hBe : B = ∅ := by
          ext y; simp only [Finset.notMem_empty, iff_false]
          intro hy
          have h1 : y ≤ B.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hy
          have h2 := hB y hy
          omega
        refine ⟨[], [], List.nodup_nil, by simp [hAe], List.nodup_nil, by simp [hBe], ?_⟩
        intro i hi j hj _; simp at hi hj; exact Or.inl ⟨hi, hj⟩
      by_cases hA1 : A.card = 1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1
        have ha_pos : 0 < a := hA a (by simp)
        refine ⟨[a], B.toList, List.nodup_singleton a, by simp, B.nodup_toList, by simp, ?_⟩
        intro i hi j hj hsum
        have hBpos : ∀ y ∈ B.toList, 0 < y := fun y hy => hB y (Finset.mem_toList.mp hy)
        have hBsum_eq : B.toList.sum = B.sum id := Finset.sum_toList B
        simp only [List.length_cons, List.length_nil] at hi
        have hi_cases : i = 0 ∨ i = 1 := by omega
        rcases hi_cases with rfl | rfl
        · left
          refine ⟨rfl, ?_⟩
          by_contra hj0
          have hlt := nat_list_take_sum_strictMono hBpos (by omega : 0 < j) hj
          simp at hlt hsum
          omega
        · right
          refine ⟨rfl, ?_⟩
          by_contra hjne
          have hlt := nat_list_take_sum_strictMono hBpos (by omega : j < B.toList.length) le_rfl
          rw [List.take_length, hBsum_eq] at hlt
          simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero] at hsum
          simp only [Finset.sum_singleton, id_eq] at hsum_le
          change B.sum id ≤ a at hsum_le
          omega
      · -- `2 ≤ A.card`: pick `a* ∈ A` such that `(A.erase a*).sum id ≠ B.sum id`!
        have hA2 : 1 < A.card := by omega
        obtain ⟨a₁, ha₁, a₂, ha₂, h12⟩ := Finset.one_lt_card.mp hA2
        have hex : ∃ a ∈ A, (A.erase a).sum id ≠ B.sum id := by
          by_cases h1 : (A.erase a₁).sum id = B.sum id
          · refine ⟨a₂, ha₂, ?_⟩
            intro h2
            have hs1 : (A.erase a₁).sum id + a₁ = A.sum id := Finset.sum_erase_add A id ha₁
            have hs2 : (A.erase a₂).sum id + a₂ = A.sum id := Finset.sum_erase_add A id ha₂
            omega
          · exact ⟨a₁, ha₁, h1⟩
        obtain ⟨a, haA, hne_sum⟩ := hex
        have hA'_card : (A.erase a).card + B.card < n := by
          rw [Finset.card_erase_of_mem haA]; omega
        obtain ⟨la', lb, hnd_a', hset_a', hnd_b, hset_b, hih⟩ :=
          ih ((A.erase a).card + B.card) hA'_card (A.erase a) B
            (fun x hx => hA x (Finset.mem_of_mem_erase hx)) hB rfl
        have ha_not : a ∉ la' := by
          rw [← List.mem_toFinset, hset_a']; exact Finset.notMem_erase a A
        have hla'_sum : la'.sum = (A.erase a).sum id := by
          rw [← hset_a', List.sum_toFinset _ hnd_a']
          simp
        have hlb_sum : lb.sum = B.sum id := by
          rw [← hset_b, List.sum_toFinset _ hnd_b]
          simp
        refine ⟨la' ++ [a], lb, ?_, ?_, hnd_b, hset_b, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hnd_a', List.nodup_singleton a, ?_⟩
          intro x hx y hy hxy
          simp only [List.mem_singleton] at hy
          subst hy; subst hxy; exact ha_not hx
        · ext x; simp [hset_a', haA]
        · intro i hi j hj hsum
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hil : i ≤ la'.length
          · rw [List.take_append_of_le_length hil] at hsum
            rcases hih i hil j hj hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · rw [List.take_length, List.take_length, hla'_sum, hlb_sum] at hsum
              exact absurd hsum hne_sum
          · have hi_eq : i = la'.length + 1 := by omega
            subst hi_eq
            have hli : ((la' ++ [a]).take (la'.length + 1)).sum = A.sum id := by
              rw [show la'.length + 1 = (la' ++ [a]).length by simp, List.take_length,
                  List.sum_append, List.sum_singleton, hla'_sum]
              exact Finset.sum_erase_add A id haA
            rw [hli] at hsum
            right
            refine ⟨by simp, ?_⟩
            by_contra hjne
            have hlb_pos : ∀ y ∈ lb, 0 < y := fun y hy => hB y (by rwa [← hset_b, List.mem_toFinset])
            have hlt := nat_list_take_sum_strictMono hlb_pos (by omega : j < lb.length) le_rfl
            rw [List.take_length, hlb_sum] at hlt
            omega
    by_cases hle : N.sum id ≤ P.sum id
    · exact h_asym P N hP hN hcard hle
    · obtain ⟨ln, lp, hnd_n, hset_n, hnd_p, hset_p, hcol⟩ :=
        h_asym N P hN hP (by omega) (by omega)
      refine ⟨lp, ln, hnd_p, hset_p, hnd_n, hset_n, ?_⟩
      intro i hi j hj hsum
      rcases hcol j hj i hi hsum.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩

/-- **Integer Valid Ordering (`ℤ \ {0}`):**
    Every finite subset `S ⊆ ℤ \ {0}` admits a valid ordering whose partial sums all lie in
    `[-∑_{y ∈ N} y, +∑_{x ∈ P} x]`, where `P = {x > 0 | x ∈ S}` and `N = {y > 0 | -y ∈ S}`. -/
theorem erdos_475_int_bounded (P N : Finset ℕ) (hP : ∀ x ∈ P, 0 < x) (hN : ∀ y ∈ N, 0 < y) :
    ∃ L : List ℤ,
      L.Nodup ∧
      L.toFinset = P.image (fun x : ℕ => (x : ℤ)) ∪ N.image (fun y : ℕ => -(y : ℤ)) ∧
      (∀ m ∈ Finset.Icc 1 L.length, ∀ n ∈ Finset.Icc 1 L.length,
        (L.take m).sum = (L.take n).sum → m = n) ∧
      (∀ m ∈ Finset.Icc 1 L.length,
        -((N.sum id : ℕ) : ℤ) ≤ (L.take m).sum ∧ (L.take m).sum ≤ ((P.sum id : ℕ) : ℤ)) := by
  obtain ⟨lp, ln, hnd_p, hset_p, hnd_n, hset_n, hpair⟩ :=
    kravitz_pos_neg_lists (P.card + N.card) P N hP hN rfl
  have hlp_pos : ∀ x ∈ lp, 0 < x := fun x hx => hP x (by rwa [← hset_p, List.mem_toFinset])
  have hln_pos : ∀ y ∈ ln, 0 < y := fun y hy => hN y (by rwa [← hset_n, List.mem_toFinset])
  have hlp_sum : lp.sum = P.sum id := by rw [← hset_p, List.sum_toFinset _ hnd_p]; simp
  have hln_sum : ln.sum = N.sum id := by rw [← hset_n, List.sum_toFinset _ hnd_n]; simp
  set Lp : List ℤ := lp.reverse.map (fun x : ℕ => (x : ℤ))
  set Ln : List ℤ := ln.map (fun y : ℕ => -(y : ℤ))
  set L : List ℤ := Lp ++ Ln
  have hLp_len : Lp.length = lp.length := by simp [Lp]
  have hLn_len : Ln.length = ln.length := by simp [Ln]
  -- Exact sum formula for prefixes of `Lp`:
  have hLp_take : ∀ m ≤ lp.length,
      (Lp.take m).sum = (lp.sum : ℤ) - ((lp.take (lp.length - m)).sum : ℤ) := by
    intro m hm
    have hsplit : lp.take (lp.length - m) ++ lp.drop (lp.length - m) = lp :=
      List.take_append_drop _ lp
    have hrev : (lp.reverse).take m = (lp.drop (lp.length - m)).reverse := by
      rw [List.take_reverse]
    have hmap : Lp.take m = ((lp.drop (lp.length - m)).map (fun x : ℕ => (x : ℤ))).reverse := by
      change (lp.reverse.map (fun x : ℕ => (x : ℤ))).take m = _
      rw [← List.map_take, hrev, List.map_reverse]
    rw [hmap, List.sum_reverse]
    have hcast : ∀ xs : List ℕ, (xs.map (fun x : ℕ => (x : ℤ))).sum = (xs.sum : ℤ) := by
      intro xs
      induction xs with
      | nil => simp
      | cons a as iha => rw [List.map_cons, List.sum_cons, List.sum_cons, iha, Nat.cast_add]
    rw [hcast]
    have hsum_nat : (lp.take (lp.length - m)).sum + (lp.drop (lp.length - m)).sum = lp.sum := by
      rw [← List.sum_append, hsplit]
    omega
  have hLn_take : ∀ j ≤ ln.length,
      (Ln.take j).sum = -((ln.take j).sum : ℤ) := by
    intro j _
    simp only [Ln, ← List.map_take]
    have hcast : ∀ xs : List ℕ, (xs.map (fun y : ℕ => -(y : ℤ))).sum = -(xs.sum : ℤ) := by
      intro xs; induction xs with | nil => simp | cons a as iha => simp [iha]; ring
    exact hcast (ln.take j)
  have hLp_full : Lp.sum = (lp.sum : ℤ) := by
    have h := hLp_take lp.length le_rfl
    rw [← hLp_len, List.take_length, hLp_len, Nat.sub_self, List.take_zero, List.sum_nil] at h
    simpa using h
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · -- Nodup
    rw [List.nodup_append]
    refine ⟨(List.nodup_reverse.mpr hnd_p).map (fun _ _ h => Int.ofNat.inj h),
            hnd_n.map (fun _ _ h => Int.ofNat.inj (neg_inj.mp h)), ?_⟩
    intro x hx y hy hxy
    simp only [Lp, Ln, List.mem_map, List.mem_reverse] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have := hlp_pos a ha
    have := hln_pos b hb
    omega
  · -- toFinset
    ext z
    simp only [L, Lp, Ln, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
      List.mem_map, List.mem_reverse, Finset.mem_image]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact Or.inl ⟨a, by rwa [← hset_p, List.mem_toFinset], rfl⟩
      · exact Or.inr ⟨b, by rwa [← hset_n, List.mem_toFinset], rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact Or.inl ⟨a, by rwa [← List.mem_toFinset, hset_p], rfl⟩
      · exact Or.inr ⟨b, by rwa [← List.mem_toFinset, hset_n], rfl⟩
  · -- Distinct nonempty partial sums
    intro m hm n hn hsum
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    simp only [L, List.length_append, hLp_len, hLn_len] at hm2 hn2
    have hL_le : ∀ k ≤ lp.length, (L.take k).sum = (lp.sum : ℤ) - ((lp.take (lp.length - k)).sum : ℤ) := by
      intro k hk
      rw [show L = Lp ++ Ln from rfl, List.take_append_of_le_length (by omega), hLp_take k hk]
    have hL_gt : ∀ k, lp.length ≤ k → k ≤ lp.length + ln.length →
        (L.take k).sum = (lp.sum : ℤ) - ((ln.take (k - lp.length)).sum : ℤ) := by
      intro k hk1 hk2
      rw [show L = Lp ++ Ln from rfl, List.take_append, List.take_of_length_le (by omega),
          List.sum_append, hLp_full, hLp_len, hLn_take (k - lp.length) (by omega)]
      ring
    by_cases hml : m ≤ lp.length <;> by_cases hnl : n ≤ lp.length
    · rw [hL_le m hml, hL_le n hnl] at hsum
      have hnat : (lp.take (lp.length - m)).sum = (lp.take (lp.length - n)).sum := by omega
      by_contra hne
      rcases lt_or_gt_of_ne (show lp.length - m ≠ lp.length - n by omega) with hlt | hgt
      · exact absurd hnat (ne_of_lt (nat_list_take_sum_strictMono hlp_pos hlt (by omega)))
      · exact absurd hnat.symm (ne_of_lt (nat_list_take_sum_strictMono hlp_pos hgt (by omega)))
    · rw [hL_le m hml, hL_gt n (by omega) hn2] at hsum
      have hnat : (lp.take (lp.length - m)).sum = (ln.take (n - lp.length)).sum := by omega
      rcases hpair (lp.length - m) (by omega) (n - lp.length) (by omega) hnat with ⟨_, h0⟩ | ⟨hfull, _⟩
      · omega
      · omega
    · rw [hL_gt m (by omega) hm2, hL_le n hnl] at hsum
      have hnat : (lp.take (lp.length - n)).sum = (ln.take (m - lp.length)).sum := by omega
      rcases hpair (lp.length - n) (by omega) (m - lp.length) (by omega) hnat with ⟨_, h0⟩ | ⟨hfull, _⟩
      · omega
      · omega
    · rw [hL_gt m (by omega) hm2, hL_gt n (by omega) hn2] at hsum
      have hnat : (ln.take (m - lp.length)).sum = (ln.take (n - lp.length)).sum := by omega
      by_contra hne
      rcases lt_or_gt_of_ne (show m - lp.length ≠ n - lp.length by omega) with hlt | hgt
      · exact absurd hnat (ne_of_lt (nat_list_take_sum_strictMono hln_pos hlt (by omega)))
      · exact absurd hnat.symm (ne_of_lt (nat_list_take_sum_strictMono hln_pos hgt (by omega)))
  · -- Bounds `[-N.sum id, +P.sum id]`
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    simp only [L, List.length_append, hLp_len, hLn_len] at hm2
    have htake_le : ∀ (xs : List ℕ) (k : ℕ), (xs.take k).sum ≤ xs.sum := by
      intro xs k
      have h := congrArg List.sum (List.take_append_drop k xs)
      rw [List.sum_append] at h
      omega
    by_cases hml : m ≤ lp.length
    · rw [List.take_append_of_le_length (by omega), hLp_take m hml]
      have hle := htake_le lp (lp.length - m)
      omega
    · rw [List.take_append, List.take_of_length_le (by omega), List.sum_append, hLp_full, hLp_len,
          hLn_take (m - lp.length) (by omega)]
      have hle := htake_le ln (m - lp.length)
      omega

/-- **Kravitz's Integer Rearrangement Theorem (`arXiv:2407.01835`, Theorem 1.3):**
    Every finite subset `A ⊆ ℤ \ {0}` admits a valid ordering with pairwise distinct
    nonempty partial sums. -/
theorem erdos_475_int (A : Finset ℤ) (hzero : (0 : ℤ) ∉ A) :
    ∃ l : List ℤ,
      l.Nodup ∧ l.toFinset = A ∧
        ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,
          (l.take m).sum = (l.take n).sum → m = n := by
  set P : Finset ℕ := (A.filter (fun z : ℤ => 0 < z)).image Int.natAbs
  set N : Finset ℕ := (A.filter (fun z : ℤ => z < 0)).image Int.natAbs
  have hP : ∀ x ∈ P, 0 < x := by
    intro x hx
    simp only [P, Finset.mem_image, Finset.mem_filter] at hx
    obtain ⟨z, ⟨_, hz⟩, rfl⟩ := hx
    omega
  have hN : ∀ y ∈ N, 0 < y := by
    intro y hy
    simp only [N, Finset.mem_image, Finset.mem_filter] at hy
    obtain ⟨z, ⟨_, hz⟩, rfl⟩ := hy
    omega
  obtain ⟨L, hnd, hset, hdist, _⟩ := erdos_475_int_bounded P N hP hN
  refine ⟨L, hnd, ?_, hdist⟩
  rw [hset]
  ext z
  simp only [Finset.mem_union, Finset.mem_image, P, N, Finset.mem_filter]
  constructor
  · rintro (⟨x, ⟨w, ⟨hwA, hwpos⟩, rfl⟩, rfl⟩ | ⟨y, ⟨w, ⟨hwA, hwneg⟩, rfl⟩, rfl⟩)
    · have hEq : ((w.natAbs : ℕ) : ℤ) = w := by omega
      rwa [hEq]
    · have hEq : -((w.natAbs : ℕ) : ℤ) = w := by omega
      rwa [hEq]
  · intro hzA
    have hz0 : z ≠ 0 := fun h => hzero (h ▸ hzA)
    rcases lt_or_gt_of_ne hz0 with hneg | hpos
    · right
      exact ⟨z.natAbs, ⟨z, ⟨hzA, hneg⟩, rfl⟩, by omega⟩
    · left
      exact ⟨z.natAbs, ⟨z, ⟨hzA, hpos⟩, rfl⟩, by omega⟩

/-- **Explicit Small-Set Rectification Theorem (`|A|^{|A|} < p`):**
    For every prime `p` and every subset `A ⊆ 𝔽_p \ {0}` satisfying `A.card ^ A.card < p`,
    `A` has a valid ordering (self-contained Dirichlet Pigeonhole + Kravitz `ℤ \ {0}` proof). -/
theorem erdos_475_card_pow_lt :
    ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), 0 ∉ A → A.card ^ A.card < p →
      ∃ l : List (ZMod p), IsValidOrdering A l := by
  intro p hp A hzero hpow
  have : Fact p.Prime := ⟨hp⟩
  by_cases hA0 : A.card = 0
  · exact erdos_475_card_le_three A hzero (by omega)
  set t := A.card
  have ht1 : 1 ≤ t := by omega
  have hp_pos : 0 < p := hp.pos
  -- Dirichlet box map `Fin p → (A → Fin t)`
  let box : Fin p → ({a : ZMod p // a ∈ A} → Fin t) :=
    fun c a => ⟨((c.1 : ZMod p) * a.1).val * t / p, by
      have hlt : ((c.1 : ZMod p) * a.1).val < p := ZMod.val_lt _
      exact Nat.div_lt_of_lt_mul (by nlinarith)⟩
  have hcard_lt : Fintype.card ({a : ZMod p // a ∈ A} → Fin t) < Fintype.card (Fin p) := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin]
    exact hpow
  obtain ⟨c₁, c₂, hc12, hbox_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard_lt
  set c : ZMod p := (c₁.1 : ZMod p) - (c₂.1 : ZMod p)
  have hc_ne : c ≠ 0 := by
    intro h0
    have heq : (c₁.1 : ZMod p) = (c₂.1 : ZMod p) := sub_eq_zero.mp h0
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt c₁.2, ZMod.val_natCast_of_lt c₂.2] at hval
    exact hc12 (Fin.ext hval)
  -- Dilate `A` by `c`: every element `y ∈ A' = A.image (c * ·)` has small representative `±d`!
  apply exists_validOrdering_of_dilate hp hc_ne
  set A' := A.image (c * ·)
  have hA'_zero : (0 : ZMod p) ∉ A' := by
    simp only [A', Finset.mem_image, not_exists, not_and]
    intro a ha h0
    have ha0 : a ≠ 0 := fun h => hzero (h ▸ ha)
    exact mul_ne_zero hc_ne ha0 h0
  have hA'_card : A'.card = t := by
    rw [Finset.card_image_of_injective _ (fun x y h => mul_left_cancel₀ hc_ne h)]
  -- Every `y ∈ A'` satisfies `y.val * t ≤ p - 1 ∨ (p - y.val) * t ≤ p - 1`!
  have hsmall : ∀ y ∈ A', y.val * t ≤ p - 1 ∨ (p - y.val) * t ≤ p - 1 := by
    intro y hy
    simp only [A', Finset.mem_image] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    have hq := congrArg Fin.val (congrFun hbox_eq ⟨a, ha⟩)
    dsimp only [box] at hq
    set x₁ := ((c₁.1 : ZMod p) * a).val
    set x₂ := ((c₂.1 : ZMod p) * a).val
    have hx1_lt : x₁ < p := ZMod.val_lt _
    have hx2_lt : x₂ < p := ZMod.val_lt _
    have hq1_lo : (x₁ * t / p) * p ≤ x₁ * t := Nat.div_mul_le_self _ _
    have hq1_hi : x₁ * t < (x₁ * t / p) * p + p := by
      have := Nat.lt_div_mul_add (a := x₁ * t) hp_pos; linarith
    have hq2_lo : (x₂ * t / p) * p ≤ x₂ * t := Nat.div_mul_le_self _ _
    have hq2_hi : x₂ * t < (x₂ * t / p) * p + p := by
      have := Nat.lt_div_mul_add (a := x₂ * t) hp_pos; linarith
    have hdiff_bound : (if x₂ ≤ x₁ then x₁ - x₂ else x₂ - x₁) * t ≤ p - 1 := by
      rw [hq] at hq1_lo hq1_hi
      split_ifs with hle
      · rw [Nat.sub_mul]; omega
      · rw [Nat.sub_mul]; omega
    have hy_eq : c * a = ((c₁.1 : ZMod p) * a) - ((c₂.1 : ZMod p) * a) := by
      simp only [c, sub_mul]
    by_cases hle : x₂ ≤ x₁
    · left
      have hcast : ((x₁ - x₂ : ℕ) : ZMod p) = c * a := by
        rw [hy_eq, Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hval : (c * a).val = x₁ - x₂ := by
        rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
      rw [hval]
      simpa [hle] using hdiff_bound
    · right
      have hlt : x₁ < x₂ := by omega
      have hcast : ((p - (x₂ - x₁) : ℕ) : ZMod p) = c * a := by
        rw [hy_eq]
        have hnat : (p - (x₂ - x₁)) + x₂ = p + x₁ := by omega
        have hc := congrArg (Nat.cast : ℕ → ZMod p) hnat
        push_cast at hc
        rw [ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hc
        linear_combination hc
      have hval : (c * a).val = p - (x₂ - x₁) := by
        rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
      have hsub : p - (c * a).val = x₂ - x₁ := by omega
      rw [hsub]
      simpa [hle] using hdiff_bound
  -- Partition `A'` into `P` (small positive lifts) and `N` (small negative lifts)!
  set P : Finset ℕ := (A'.filter (fun y => y.val * t ≤ p - 1)).image ZMod.val
  set N : Finset ℕ := (A'.filter (fun y => ¬ (y.val * t ≤ p - 1))).image (fun y => p - y.val)
  have hP_pos : ∀ x ∈ P, 0 < x := by
    intro x hx
    simp only [P, Finset.mem_image, Finset.mem_filter] at hx
    obtain ⟨y, ⟨hyA', _⟩, rfl⟩ := hx
    have hy0 : y ≠ 0 := fun h => hA'_zero (h ▸ hyA')
    exact Nat.pos_of_ne_zero (fun h => hy0 (by rw [← ZMod.natCast_zmod_val y, h, Nat.cast_zero]))
  have hN_pos : ∀ y ∈ N, 0 < y := by
    intro x hx
    simp only [N, Finset.mem_image, Finset.mem_filter] at hx
    obtain ⟨y, _, rfl⟩ := hx
    have := ZMod.val_lt y; omega
  have hP_le : ∀ x ∈ P, x ≤ (p - 1) / t := by
    intro x hx
    simp only [P, Finset.mem_image, Finset.mem_filter] at hx
    obtain ⟨y, ⟨_, hle⟩, rfl⟩ := hx
    exact (Nat.le_div_iff_mul_le ht1).mpr hle
  have hN_le : ∀ x ∈ N, x ≤ (p - 1) / t := by
    intro x hx
    simp only [N, Finset.mem_image, Finset.mem_filter] at hx
    obtain ⟨y, ⟨hyA', hnot⟩, rfl⟩ := hx
    have hor := hsmall y hyA'
    have hle : (p - y.val) * t ≤ p - 1 := hor.resolve_left hnot
    exact (Nat.le_div_iff_mul_le ht1).mpr hle
  have hPN_card : P.card + N.card = t := by
    have hPc : P.card = (A'.filter (fun y => y.val * t ≤ p - 1)).card :=
      Finset.card_image_of_injective _ (ZMod.val_injective p)
    have hNc : N.card = (A'.filter (fun y => ¬ (y.val * t ≤ p - 1))).card := by
      apply Finset.card_image_of_injOn
      intro y₁ _ y₂ _ heq
      dsimp only at heq
      have h1 := ZMod.val_lt y₁; have h2 := ZMod.val_lt y₂
      exact ZMod.val_injective p (by omega)
    rw [hPc, hNc, Finset.card_filter_add_card_filter_not, hA'_card]
  have hsum_lt_p : P.sum id + N.sum id < p := by
    have hPs : P.sum id ≤ P.card * ((p - 1) / t) := by
      simpa using Finset.sum_le_card_nsmul P id ((p - 1) / t) hP_le
    have hNs : N.sum id ≤ N.card * ((p - 1) / t) := by
      simpa using Finset.sum_le_card_nsmul N id ((p - 1) / t) hN_le
    have hmul : (P.card + N.card) * ((p - 1) / t) ≤ p - 1 := by
      rw [hPN_card, mul_comm]
      exact Nat.div_mul_le_self (p - 1) t
    have hdist : P.card * ((p - 1) / t) + N.card * ((p - 1) / t) = (P.card + N.card) * ((p - 1) / t) :=
      (Nat.add_mul _ _ _).symm
    omega
  have hsum_lt_pZ : ((P.sum id : ℕ) : ℤ) + ((N.sum id : ℕ) : ℤ) < (p : ℤ) := by
    exact_mod_cast hsum_lt_p
  -- Apply `erdos_475_int_bounded` to `(P, N)` and cast to `ZMod p`!
  obtain ⟨L, hL_nd, hL_set, hL_dist, hL_bounds⟩ := erdos_475_int_bounded P N hP_pos hN_pos
  have hcast_inj : ∀ z₁ ∈ L, ∀ z₂ ∈ L, (z₁ : ZMod p) = (z₂ : ZMod p) → z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂ hceq
    have hzb : ∀ z ∈ L, -((N.sum id : ℕ) : ℤ) ≤ z ∧ z ≤ ((P.sum id : ℕ) : ℤ) := by
      intro z hz
      rw [← List.mem_toFinset, hL_set, Finset.mem_union] at hz
      rcases hz with h | h
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
        have h1 : x ≤ P.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
        omega
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
        have h1 : y ≤ N.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hy
        omega
    have hb1 := hzb z₁ hz₁
    have hb2 := hzb z₂ hz₂
    have hdvd : (p : ℤ) ∣ (z₁ - z₂) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; exact sub_eq_zero.mpr hceq
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : k = 0 := by
      by_contra hk_ne
      rcases lt_or_gt_of_ne hk_ne with hneg | hpos
      · nlinarith
      · nlinarith
    rw [hk0, mul_zero] at hk
    omega
  refine ⟨L.map (Int.cast : ℤ → ZMod p), ?_, ?_, ?_⟩
  · -- Nodup
    exact List.Nodup.map_on hcast_inj hL_nd
  · -- toFinset = A'
    ext y
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [← List.mem_toFinset, hL_set, Finset.mem_union] at hz
      rcases hz with h | h
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
        simp only [P, Finset.mem_image, Finset.mem_filter] at hx
        obtain ⟨y', ⟨hy'A', _⟩, rfl⟩ := hx
        simpa [ZMod.natCast_zmod_val] using hy'A'
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
        simp only [N, Finset.mem_image, Finset.mem_filter] at hx
        obtain ⟨y', ⟨hy'A', _⟩, rfl⟩ := hx
        have hcast : -((p - y'.val : ℕ) : ZMod p) = y' := by
          have hlt := ZMod.val_lt y'
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, ZMod.natCast_zmod_val]
          ring
        simpa [hcast] using hy'A'
    · intro hyA'
      by_cases hle : y.val * t ≤ p - 1
      · refine ⟨(y.val : ℤ), ?_, by simp [ZMod.natCast_zmod_val]⟩
        rw [← List.mem_toFinset, hL_set, Finset.mem_union]
        left
        exact Finset.mem_image.mpr ⟨y.val, Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyA', hle⟩, rfl⟩, rfl⟩
      · refine ⟨-((p - y.val : ℕ) : ℤ), ?_, ?_⟩
        · rw [← List.mem_toFinset, hL_set, Finset.mem_union]
          right
          exact Finset.mem_image.mpr ⟨p - y.val, Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyA', hle⟩, rfl⟩, rfl⟩
        · have hlt := ZMod.val_lt y
          push_cast
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, ZMod.natCast_zmod_val]
          ring
  · -- Distinct nonempty partial sums in `ZMod p`!
    intro m hm n hn hsum
    rw [List.length_map] at hm hn
    rw [← List.map_take, ← List.map_take] at hsum
    have hsum_cast : ∀ xs : List ℤ, (xs.map (Int.cast : ℤ → ZMod p)).sum = ((xs.sum : ℤ) : ZMod p) := by
      intro xs
      induction xs with
      | nil => simp
      | cons a as iha => rw [List.map_cons, List.sum_cons, List.sum_cons, iha, Int.cast_add]
    rw [hsum_cast, hsum_cast] at hsum
    have hbm := hL_bounds m hm
    have hbn := hL_bounds n hn
    have hdvd : (p : ℤ) ∣ ((L.take m).sum - (L.take n).sum) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
      exact sub_eq_zero.mpr hsum
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : k = 0 := by
      by_contra hk_ne
      rcases lt_or_gt_of_ne hk_ne with hneg | hpos
      · nlinarith
      · nlinarith
    rw [hk0, mul_zero] at hk
    exact hL_dist m hm n hn (sub_eq_zero.mp hk)

end LeanVerifier.Erdos475
