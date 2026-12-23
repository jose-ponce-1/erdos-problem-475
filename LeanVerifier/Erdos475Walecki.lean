module

public import LeanVerifier.Erdos475Base

/-!
# Erdős Problem #475 — Walecki–FGM Rotational Terrace and Dense Regimes `t = p - 1, p - 2, p - 3`

Formalizes the Friedlander–Gordon–Miller (1978) / Walecki rotational terrace for every odd
prime `p = 2m + 1`, proves its telescoping partial-sum and bijection properties, and deduces
unconditional all-primes valid orderings for `|A| = p - 1` (Graham 1971), `|A| = p - 2`
(Bode–Harborth 2005), and `|A| = p - 3` (Hicks–Ollis–Schmitt 2019, plus the zero-sum case
`B = {b, -b}` via `L_big ++ [b * m]`).
-/

@[expose] public section

namespace LeanVerifier.Erdos475

/-- Walecki graceful permutation of `{1, ..., m}` indexed by `0 ≤ i < m`. -/
def waleckiAlpha (m i : ℕ) : ℕ :=
  if i % 2 = 0 then 1 + i / 2 else m - i / 2

/-- Walecki–FGM directed rotational terrace vertices in `{1, ..., 2m}` for `p = 2m + 1`. -/
def waleckiVert (m i : ℕ) : ℕ :=
  if i < m then waleckiAlpha m i else waleckiAlpha m (2 * m - 1 - i) + m

/-- Consecutive differences of the Walecki–FGM terrace modulo `p`. -/
def waleckiDiff (p i : ℕ) : ZMod p :=
  (waleckiVert (p / 2) ((i + 1) % (2 * (p / 2))) : ZMod p) - (waleckiVert (p / 2) i : ZMod p)

/-- The Walecki–FGM rotational sequencing list of length `2 * (p / 2) = p - 1` (for odd `p`). -/
def waleckiDiffList (p : ℕ) : List (ZMod p) :=
  List.ofFn (fun i : Fin (2 * (p / 2)) => waleckiDiff p i.1)

lemma waleckiAlpha_bounds {m i : ℕ} (hi : i < m) :
    1 ≤ waleckiAlpha m i ∧ waleckiAlpha m i ≤ m := by
  unfold waleckiAlpha
  split_ifs <;> omega

lemma waleckiAlpha_inj {m i j : ℕ} (hi : i < m) (hj : j < m)
    (h : waleckiAlpha m i = waleckiAlpha m j) : i = j := by
  unfold waleckiAlpha at h
  split_ifs at h <;> omega

lemma waleckiVert_bounds {m i : ℕ} (hi : i < 2 * m) :
    1 ≤ waleckiVert m i ∧ waleckiVert m i ≤ 2 * m := by
  unfold waleckiVert
  split_ifs with h
  · have hb := waleckiAlpha_bounds h; omega
  · have hb := waleckiAlpha_bounds (m := m) (i := 2 * m - 1 - i) (by omega); omega

lemma waleckiVert_inj {m i j : ℕ} (hi : i < 2 * m) (hj : j < 2 * m)
    (h : waleckiVert m i = waleckiVert m j) : i = j := by
  unfold waleckiVert at h
  split_ifs at h with h1 h2 h3
  · exact waleckiAlpha_inj h1 h2 h
  · have hb1 := waleckiAlpha_bounds h1
    have hb2 := waleckiAlpha_bounds (m := m) (i := 2 * m - 1 - j) (by omega)
    omega
  · have hb1 := waleckiAlpha_bounds (m := m) (i := 2 * m - 1 - i) (by omega)
    have hb2 := waleckiAlpha_bounds h3
    omega
  · have hα : waleckiAlpha m (2 * m - 1 - i) = waleckiAlpha m (2 * m - 1 - j) := by omega
    have heq := waleckiAlpha_inj (m := m) (by omega) (by omega) hα
    omega

lemma odd_prime_eq_two_mul_add_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p = 2 * (p / 2) + 1 ∧ 1 ≤ p / 2 := by
  have hodd : p % 2 = 1 := by
    have := hp.eq_two_or_odd
    rcases this with rfl | h
    · exact absurd rfl hp2
    · exact h
  have hge3 : 3 ≤ p := by
    have := hp.two_le
    omega
  omega

lemma zmod_natCast_inj_lt {p a b : ℕ} (ha : a < p) (hb : b < p)
    (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have : NeZero p := ⟨by omega⟩
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

lemma waleckiVert_zmod_inj {p i j : ℕ} (hp : p = 2 * (p / 2) + 1)
    (hi : i < 2 * (p / 2)) (hj : j < 2 * (p / 2))
    (h : (waleckiVert (p / 2) i : ZMod p) = (waleckiVert (p / 2) j : ZMod p)) : i = j := by
  have hbi := waleckiVert_bounds hi
  have hbj := waleckiVert_bounds hj
  exact waleckiVert_inj hi hj (zmod_natCast_inj_lt (by omega) (by omega) h)

lemma waleckiDiff_first_half_even {p i : ℕ} (hp : p = 2 * (p / 2) + 1)
    (hi : i + 2 ≤ p / 2) (he : i % 2 = 0) :
    waleckiDiff p i = (((p / 2) - 1 - i : ℕ) : ZMod p) := by
  set m := p / 2
  have hm_mod : (i + 1) % (2 * m) = i + 1 := Nat.mod_eq_of_lt (by omega)
  unfold waleckiDiff
  change (waleckiVert m ((i + 1) % (2 * m)) : ZMod p) - (waleckiVert m i : ZMod p) =
    (((m - 1 - i : ℕ) : ZMod p))
  rw [hm_mod]
  unfold waleckiVert waleckiAlpha
  have h1 : i + 1 < m := by omega
  have h2 : i < m := by omega
  have hodd : (i + 1) % 2 ≠ 0 := by omega
  simp only [h1, h2, he, hodd, ↓reduceIte]
  have hnat : (1 + i / 2) + (m - 1 - i) = m - (i + 1) / 2 := by omega
  have hcast : ((1 + i / 2 : ℕ) : ZMod p) + ((m - 1 - i : ℕ) : ZMod p) =
      ((m - (i + 1) / 2 : ℕ) : ZMod p) := by
    have := congrArg (Nat.cast : ℕ → ZMod p) hnat
    simpa [Nat.cast_add] using this
  linear_combination -hcast

lemma waleckiDiff_first_half_odd {p i : ℕ} (hp : p = 2 * (p / 2) + 1)
    (hi : i + 2 ≤ p / 2) (ho : i % 2 = 1) :
    waleckiDiff p i = -(((p / 2) - 1 - i : ℕ) : ZMod p) := by
  set m := p / 2
  have hm_mod : (i + 1) % (2 * m) = i + 1 := Nat.mod_eq_of_lt (by omega)
  unfold waleckiDiff
  change (waleckiVert m ((i + 1) % (2 * m)) : ZMod p) - (waleckiVert m i : ZMod p) =
    -(((m - 1 - i : ℕ) : ZMod p))
  rw [hm_mod]
  unfold waleckiVert waleckiAlpha
  have h1 : i + 1 < m := by omega
  have h2 : i < m := by omega
  have hev : (i + 1) % 2 = 0 := by omega
  have hodd : i % 2 ≠ 0 := by omega
  simp only [h1, h2, hev, hodd, ↓reduceIte]
  have hnat : (1 + (i + 1) / 2) + (m - 1 - i) = m - i / 2 := by omega
  have hcast : ((1 + (i + 1) / 2 : ℕ) : ZMod p) + ((m - 1 - i : ℕ) : ZMod p) =
      ((m - i / 2 : ℕ) : ZMod p) := by
    have := congrArg (Nat.cast : ℕ → ZMod p) hnat
    simpa [Nat.cast_add] using this
  linear_combination hcast

lemma waleckiDiff_mid {p : ℕ} (hm : 1 ≤ p / 2) :
    waleckiDiff p (p / 2 - 1) = ((p / 2 : ℕ) : ZMod p) := by
  set m := p / 2
  have hmod : (m - 1 + 1) % (2 * m) = m := by
    rw [show m - 1 + 1 = m by omega]
    exact Nat.mod_eq_of_lt (by omega)
  unfold waleckiDiff
  change (waleckiVert m ((m - 1 + 1) % (2 * m)) : ZMod p) - (waleckiVert m (m - 1) : ZMod p) =
    (m : ZMod p)
  rw [hmod]
  unfold waleckiVert
  have h1 : ¬ (m < m) := by omega
  have h2 : m - 1 < m := by omega
  have h3 : 2 * m - 1 - m = m - 1 := by omega
  simp only [h1, h2, h3, ↓reduceIte, Nat.cast_add]
  ring

lemma waleckiDiff_last {p : ℕ} (hm : 1 ≤ p / 2) :
    waleckiDiff p (2 * (p / 2) - 1) = -((p / 2 : ℕ) : ZMod p) := by
  set m := p / 2
  have hmod : (2 * m - 1 + 1) % (2 * m) = 0 := by
    rw [show 2 * m - 1 + 1 = 2 * m by omega]
    exact Nat.mod_self _
  unfold waleckiDiff
  change (waleckiVert m ((2 * m - 1 + 1) % (2 * m)) : ZMod p) -
    (waleckiVert m (2 * m - 1) : ZMod p) = -(m : ZMod p)
  rw [hmod]
  unfold waleckiVert
  have h1 : 0 < m := by omega
  have h2 : ¬ (2 * m - 1 < m) := by omega
  have h3 : 2 * m - 1 - (2 * m - 1) = 0 := by omega
  simp only [h1, h2, h3, ↓reduceIte, Nat.cast_add]
  ring

lemma waleckiDiff_second_half {p i : ℕ} (hlo : p / 2 ≤ i) (hhi : i + 2 ≤ 2 * (p / 2)) :
    waleckiDiff p i = -waleckiDiff p (2 * (p / 2) - 2 - i) := by
  set m := p / 2
  set j := 2 * m - 2 - i
  have hmod1 : (i + 1) % (2 * m) = i + 1 := Nat.mod_eq_of_lt (by omega)
  have hmod2 : (j + 1) % (2 * m) = j + 1 := Nat.mod_eq_of_lt (by omega)
  unfold waleckiDiff
  change (waleckiVert m ((i + 1) % (2 * m)) : ZMod p) - (waleckiVert m i : ZMod p) =
    -((waleckiVert m ((j + 1) % (2 * m)) : ZMod p) - (waleckiVert m j : ZMod p))
  rw [hmod1, hmod2]
  unfold waleckiVert
  have h1 : ¬ (i + 1 < m) := by omega
  have h2 : ¬ (i < m) := by omega
  have h3 : j + 1 < m := by omega
  have h4 : j < m := by omega
  have he1 : 2 * m - 1 - (i + 1) = j := by omega
  have he2 : 2 * m - 1 - i = j + 1 := by omega
  simp only [h1, h2, h3, h4, he1, he2, ↓reduceIte, Nat.cast_add]
  ring

/-- Helper: in `ZMod (2m + 1)`, signed elements `±a` for `1 ≤ a ≤ m` are pairwise distinct and nonzero. -/
lemma zmod_signed_ne_zero {p a : ℕ} (hp : p = 2 * (p / 2) + 1) (ha1 : 1 ≤ a) (ha2 : a ≤ p / 2) :
    (a : ZMod p) ≠ 0 ∧ -((a : ZMod p)) ≠ 0 := by
  have hpos : (a : ZMod p) ≠ 0 := by
    intro h
    have := zmod_natCast_inj_lt (p := p) (a := a) (b := 0) (by omega) (by omega) (by simpa using h)
    omega
  exact ⟨hpos, neg_ne_zero.mpr hpos⟩

lemma zmod_pos_ne_neg {p a b : ℕ} (hp : p = 2 * (p / 2) + 1)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p / 2) (hb1 : 1 ≤ b) (hb2 : b ≤ p / 2) :
    (a : ZMod p) ≠ -((b : ZMod p)) := by
  intro h
  have hsum : ((a + b : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination h
  have := zmod_natCast_inj_lt (p := p) (a := a + b) (b := 0) (by omega) (by omega) (by simpa using hsum)
  omega

/-- Magnitude and sign decomposition of `waleckiDiff p i` for every `i < 2m`. -/
lemma waleckiDiff_signed {p i : ℕ} (hp : p = 2 * (p / 2) + 1) (hi : i < 2 * (p / 2)) :
    ∃ (a : ℕ) (sgn : Bool), 1 ≤ a ∧ a ≤ p / 2 ∧
      waleckiDiff p i = (if sgn then (a : ZMod p) else -((a : ZMod p))) ∧
      (a = p / 2 ↔ i = p / 2 - 1 ∨ i = 2 * (p / 2) - 1) ∧
      (i + 2 ≤ p / 2 → a = p / 2 - 1 - i ∧ sgn = decide (i % 2 = 0)) ∧
      (i = p / 2 - 1 → a = p / 2 ∧ sgn = true) ∧
      (p / 2 ≤ i ∧ i + 2 ≤ 2 * (p / 2) →
        a = i + 1 - p / 2 ∧ sgn = decide ((2 * (p / 2) - 2 - i) % 2 = 1)) ∧
      (i = 2 * (p / 2) - 1 → a = p / 2 ∧ sgn = false) := by
  set m := p / 2
  have hm : 1 ≤ m := by omega
  by_cases h1 : i + 2 ≤ m
  · by_cases he : i % 2 = 0
    · refine ⟨m - 1 - i, true, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using waleckiDiff_first_half_even hp h1 he
      · omega
      · intro _; exact ⟨rfl, by simp [he]⟩
      · omega
      · omega
      · omega
    · have ho : i % 2 = 1 := by omega
      refine ⟨m - 1 - i, false, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using waleckiDiff_first_half_odd hp h1 ho
      · omega
      · intro _; exact ⟨rfl, by simp [ho]⟩
      · omega
      · omega
      · omega
  · by_cases h2 : i = m - 1
    · refine ⟨m, true, by omega, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h2]; simpa using waleckiDiff_mid hm
      · omega
      · omega
      · intro _; exact ⟨rfl, rfl⟩
      · omega
      · omega
    · by_cases h3 : i + 2 ≤ 2 * m
      · set j := 2 * m - 2 - i
        have hj : j + 2 ≤ m := by omega
        have hsec := waleckiDiff_second_half (p := p) (i := i) (by omega) h3
        by_cases he : j % 2 = 0
        · refine ⟨i + 1 - m, false, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hsec, waleckiDiff_first_half_even hp hj he]
            have hsub : p / 2 - 1 - j = i + 1 - m := by omega
            simp only [Bool.false_eq_true, ↓reduceIte, hsub]
          · omega
          · omega
          · omega
          · intro _; exact ⟨rfl, by simp [j, he]⟩
          · omega
        · have ho : j % 2 = 1 := by omega
          refine ⟨i + 1 - m, true, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hsec, waleckiDiff_first_half_odd hp hj ho, neg_neg]
            have hsub : p / 2 - 1 - j = i + 1 - m := by omega
            simp only [↓reduceIte, hsub]
          · omega
          · omega
          · omega
          · intro _; exact ⟨rfl, by simp [j, ho]⟩
          · omega
      · have h4 : i = 2 * m - 1 := by omega
        refine ⟨m, false, by omega, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [h4]; simpa using waleckiDiff_last hm
        · omega
        · omega
        · omega
        · omega
        · intro _; exact ⟨rfl, rfl⟩

lemma waleckiDiff_ne_zero {p i : ℕ} (hp : p = 2 * (p / 2) + 1) (hi : i < 2 * (p / 2)) :
    waleckiDiff p i ≠ 0 := by
  obtain ⟨a, sgn, ha1, ha2, hval, _⟩ := waleckiDiff_signed hp hi
  rw [hval]
  cases sgn
  · exact (zmod_signed_ne_zero hp ha1 ha2).2
  · exact (zmod_signed_ne_zero hp ha1 ha2).1

lemma waleckiDiff_inj {p i j : ℕ} (hp : p = 2 * (p / 2) + 1)
    (hi : i < 2 * (p / 2)) (hj : j < 2 * (p / 2))
    (heq : waleckiDiff p i = waleckiDiff p j) : i = j := by
  obtain ⟨a, sa, ha1, ha2, hvi, hma, hf1, hmid1, hs1, hl1⟩ := waleckiDiff_signed hp hi
  obtain ⟨b, sb, hb1, hb2, hvj, hmb, hf2, hmid2, hs2, hl2⟩ := waleckiDiff_signed hp hj
  rw [hvi, hvj] at heq
  have hsgn_eq : sa = sb ∧ a = b := by
    cases sa <;> cases sb <;> simp only [↓reduceIte, Bool.false_eq_true] at heq
    · exact ⟨rfl, zmod_natCast_inj_lt (by omega) (by omega) (neg_inj.mp heq)⟩
    · exact absurd heq.symm (zmod_pos_ne_neg hp hb1 hb2 ha1 ha2)
    · exact absurd heq (zmod_pos_ne_neg hp ha1 ha2 hb1 hb2)
    · exact ⟨rfl, zmod_natCast_inj_lt (by omega) (by omega) heq⟩
  obtain ⟨rfl, rfl⟩ := hsgn_eq
  set m := p / 2
  by_cases ha_m : a = m
  · have hi_m := hma.mp ha_m
    have hj_m := hmb.mp ha_m
    rcases hi_m with rfl | rfl <;> rcases hj_m with rfl | rfl
    · rfl
    · have h1 := (hmid1 rfl).2; have h2 := (hl2 rfl).2; rw [h1] at h2; cases h2
    · have h1 := (hl1 rfl).2; have h2 := (hmid2 rfl).2; rw [h1] at h2; cases h2
    · rfl
  · have hi_lt : i + 2 ≤ m ∨ (m ≤ i ∧ i + 2 ≤ 2 * m) := by
      have : i ≠ m - 1 ∧ i ≠ 2 * m - 1 :=
        ⟨fun h => ha_m (hma.mpr (Or.inl h)), fun h => ha_m (hma.mpr (Or.inr h))⟩
      omega
    have hj_lt : j + 2 ≤ m ∨ (m ≤ j ∧ j + 2 ≤ 2 * m) := by
      have : j ≠ m - 1 ∧ j ≠ 2 * m - 1 :=
        ⟨fun h => ha_m (hmb.mpr (Or.inl h)), fun h => ha_m (hmb.mpr (Or.inr h))⟩
      omega
    rcases hi_lt with hi1 | hi2 <;> rcases hj_lt with hj1 | hj2
    · have := (hf1 hi1).1; have := (hf2 hj1).1; omega
    · have h1 := hf1 hi1; have h2 := hs2 hj2
      have hpar : (2 * m - 2 - j) = i := by omega
      rw [hpar] at h2
      have hcontr : decide (i % 2 = 0) = decide (i % 2 = 1) := h1.2.symm.trans h2.2
      by_cases h0 : i % 2 = 0
      · have h1' : decide (i % 2 = 0) = true := decide_eq_true h0
        have h2' : decide (i % 2 = 1) = false := decide_eq_false (by omega)
        rw [h1', h2'] at hcontr; cases hcontr
      · have h1' : decide (i % 2 = 0) = false := decide_eq_false h0
        have h2' : decide (i % 2 = 1) = true := decide_eq_true (by omega)
        rw [h1', h2'] at hcontr; cases hcontr
    · have h1 := hs1 hi2; have h2 := hf2 hj1
      have hpar : (2 * m - 2 - i) = j := by omega
      rw [hpar] at h1
      have hcontr : decide (j % 2 = 1) = decide (j % 2 = 0) := h1.2.symm.trans h2.2
      by_cases h0 : j % 2 = 0
      · have h1' : decide (j % 2 = 1) = false := decide_eq_false (by omega)
        have h2' : decide (j % 2 = 0) = true := decide_eq_true h0
        rw [h1', h2'] at hcontr; cases hcontr
      · have h1' : decide (j % 2 = 1) = true := decide_eq_true (by omega)
        have h2' : decide (j % 2 = 0) = false := decide_eq_false h0
        rw [h1', h2'] at hcontr; cases hcontr
    · have := (hs1 hi2).1; have := (hs2 hj2).1; omega

/-- Telescoping partial sum of the Walecki–FGM difference list. -/
lemma waleckiDiffList_take_sum {p k : ℕ} (hk : k ≤ 2 * (p / 2)) :
    ((waleckiDiffList p).take k).sum =
      (waleckiVert (p / 2) (k % (2 * (p / 2))) : ZMod p) - (waleckiVert (p / 2) 0 : ZMod p) := by
  set m := p / 2
  induction k with
  | zero => simp
  | succ k ih =>
    have hkl : k < (waleckiDiffList p).length := by
      simp [waleckiDiffList]; omega
    rw [List.take_succ_eq_append_getElem hkl, List.sum_append, List.sum_singleton, ih (by omega)]
    have hget : (waleckiDiffList p)[k]'hkl = waleckiDiff p k := by
      simp [waleckiDiffList]
    rw [hget]
    unfold waleckiDiff
    have hmodk : k % (2 * m) = k := Nat.mod_eq_of_lt (by omega)
    change ((waleckiVert m (k % (2 * m)) : ZMod p) - (waleckiVert m 0 : ZMod p)) +
      ((waleckiVert m ((k + 1) % (2 * m)) : ZMod p) - (waleckiVert m k : ZMod p)) =
      (waleckiVert m ((k + 1) % (2 * m)) : ZMod p) - (waleckiVert m 0 : ZMod p)
    rw [hmodk]
    ring

lemma waleckiDiffList_sum_zero {p : ℕ} :
    (waleckiDiffList p).sum = 0 := by
  have hlen : (waleckiDiffList p).length = 2 * (p / 2) := by simp [waleckiDiffList]
  have h := waleckiDiffList_take_sum (p := p) (k := 2 * (p / 2)) le_rfl
  rw [← hlen, List.take_length] at h
  rw [h, hlen, Nat.mod_self, sub_self]

/-- The Walecki–FGM list is a valid ordering of `𝔽_p \ {0}` for every odd prime `p`. -/
theorem waleckiDiffList_valid {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) :
    IsValidOrdering (Finset.univ.erase (0 : ZMod p)) (waleckiDiffList p) := by
  have ⟨hpeq, hm⟩ := odd_prime_eq_two_mul_add_one hp hp2
  have hnodup : (waleckiDiffList p).Nodup := by
    rw [waleckiDiffList, List.nodup_ofFn]
    intro a b hab
    exact Fin.ext (waleckiDiff_inj hpeq a.2 b.2 hab)
  have htoFinset : (waleckiDiffList p).toFinset = Finset.univ.erase (0 : ZMod p) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [List.mem_toFinset, waleckiDiffList, List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      exact Finset.mem_erase.mpr ⟨waleckiDiff_ne_zero hpeq i.2, Finset.mem_univ _⟩
    · rw [List.toFinset_card_of_nodup hnodup, waleckiDiffList, List.length_ofFn,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      omega
  refine ⟨hnodup, htoFinset, ?_⟩
  intro a ha b hb hsum
  obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
  simp only [waleckiDiffList, List.length_ofFn] at ha2 hb2
  rw [waleckiDiffList_take_sum ha2, waleckiDiffList_take_sum hb2] at hsum
  have hv := sub_left_inj.mp hsum
  have hmod := waleckiVert_zmod_inj hpeq (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hv
  by_cases ha_top : a = 2 * (p / 2) <;> by_cases hb_top : b = 2 * (p / 2)
  · omega
  · rw [ha_top, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · rw [hb_top, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; exact hmod

/-- **Graham (1971):** Every full nonzero set `|A| = p - 1` has a valid ordering. -/
theorem erdos_475_card_eq_sub_one :
    ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), 0 ∉ A → A.card + 1 = p →
      ∃ l : List (ZMod p), IsValidOrdering A l := by
  intro p hp A hzero hcard
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hp2 : p = 2
  · exact erdos_475_card_le_three A hzero (by omega)
  · have hA : A = Finset.univ.erase 0 := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hzero (h ▸ hx), Finset.mem_univ _⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
        omega
    rw [hA]
    exact ⟨waleckiDiffList p, waleckiDiffList_valid hp hp2⟩

/-- **Bode–Harborth (2005):** Every subset of `𝔽_p \ {0}` of size `p - 2` has a valid ordering. -/
theorem erdos_475_card_eq_sub_two :
    ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), 0 ∉ A → A.card + 2 = p →
      ∃ l : List (ZMod p), IsValidOrdering A l := by
  intro p hp A hzero hcard
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hp2 : p = 2
  · exact erdos_475_card_le_three A hzero (by omega)
  · have ⟨_, _hm⟩ := odd_prime_eq_two_mul_add_one hp hp2
    have hsub : A ⊆ Finset.univ.erase (0 : ZMod p) := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hzero (h ▸ hx), Finset.mem_univ _⟩
    have hBcard : (Finset.univ.erase (0 : ZMod p) \ A).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      omega
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hBcard
    have hv := waleckiDiffList_valid hp hp2
    have hb_mem : b ∈ waleckiDiffList p := by
      rw [← List.mem_toFinset, hv.2.1]
      have : b ∈ Finset.univ.erase (0 : ZMod p) \ A := by rw [hb_eq]; simp
      exact (Finset.mem_sdiff.mp this).1
    obtain ⟨l₁, l₂, hl_eq⟩ := List.append_of_mem hb_mem
    -- Rewrite `waleckiDiffList p = (l₁ ++ [b]) ++ l₂`, rotate to `l₂ ++ l₁ ++ [b]`, then slice `l₂ ++ l₁`.
    have hrot : IsValidOrdering (Finset.univ.erase (0 : ZMod p)) ((l₂ ++ l₁) ++ [b]) := by
      have hv' : IsValidOrdering (Finset.univ.erase (0 : ZMod p)) ((l₁ ++ [b]) ++ l₂) := by
        simpa [hl_eq, List.append_assoc] using hv
      have hsum0 : ((l₁ ++ [b]) ++ l₂).sum = 0 := by
        simpa [hl_eq, List.append_assoc] using waleckiDiffList_sum_zero (p := p)
      simpa [List.append_assoc] using hv'.rotate_of_sum_eq_zero hsum0
    have hslice : IsValidOrdering (l₂ ++ l₁).toFinset (l₂ ++ l₁) := by
      have hrot' : IsValidOrdering (Finset.univ.erase (0 : ZMod p)) ([] ++ (l₂ ++ l₁) ++ [b]) := by
        simpa using hrot
      exact hrot'.slice
    have hset : (l₂ ++ l₁).toFinset = A := by
      have hnd := hrot.1
      rw [List.nodup_append] at hnd
      have hb_not : b ∉ l₂ ++ l₁ := fun hm => hnd.2.2 b hm b (List.mem_singleton.mpr rfl) rfl
      ext x
      simp only [List.mem_toFinset]
      have hx_all : x ∈ (l₂ ++ l₁) ++ [b] ↔ x ∈ Finset.univ.erase (0 : ZMod p) := by
        rw [← hrot.2.1, List.mem_toFinset]
      constructor
      · intro hx
        have hx1 : x ∈ Finset.univ.erase (0 : ZMod p) := hx_all.mp (List.mem_append_left _ hx)
        have hxb : x ≠ b := fun h => hb_not (h ▸ hx)
        by_contra hnotA
        have : x ∈ Finset.univ.erase (0 : ZMod p) \ A := Finset.mem_sdiff.mpr ⟨hx1, hnotA⟩
        rw [hb_eq, Finset.mem_singleton] at this
        exact hxb this
      · intro hxA
        have hx1 : x ∈ Finset.univ.erase (0 : ZMod p) := hsub hxA
        have hxb : x ≠ b := by
          intro h; subst h
          have : x ∈ Finset.univ.erase (0 : ZMod p) \ A := by rw [hb_eq]; simp
          exact (Finset.mem_sdiff.mp this).2 hxA
        rcases List.mem_append.mp (hx_all.mpr hx1) with h | h
        · exact h
        · simp only [List.mem_singleton] at h; exact absurd h hxb
    rw [hset] at hslice
    exact ⟨l₂ ++ l₁, hslice⟩

/-- Helper: given any `ρ ∉ {0, 1, -1, -3, -3⁻¹}` in `𝔽_p` (`p = 2m + 1 ≥ 7`),
    either `((ρ + 1)⁻¹).val ∈ [2, m - 1]` or `((ρ⁻¹ + 1)⁻¹).val ∈ [2, m - 1]`,
    explicitly yielding an index `i ∈ [0, m - 3]` and nonzero `c` matching adjacent
    Walecki–FGM differences `(c * z_i, c * z_{i+1}) = (u, v)` or `(v, u)`. -/
lemma good_ratio_first_half_adj {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    {u v : ZMod p} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (hneg1 : u + v ≠ 0)
    (hneg3 : v ≠ -(3 : ZMod p) * u)
    (hneg3' : u ≠ -(3 : ZMod p) * v) :
    ∃ (u' v' : ZMod p) (i : ℕ) (c : ZMod p),
      ((u' = u ∧ v' = v) ∨ (u' = v ∧ v' = u)) ∧
      i + 3 ≤ p / 2 ∧ c ≠ 0 ∧
      c * waleckiDiff p i = u' ∧ c * waleckiDiff p (i + 1) = v' := by
  have : Fact p.Prime := ⟨hp⟩
  have ⟨hpeq, hm⟩ := odd_prime_eq_two_mul_add_one hp (by omega)
  set m := p / 2
  have hm3 : 3 ≤ m := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have := zmod_natCast_inj_lt (p := p) (a := 2) (b := 0) (by omega) (by omega) (by simpa using h)
    omega
  -- Helper: if `d = ((ρ + 1)⁻¹).val` satisfies `2 ≤ d ≤ m - 1`, build `(i, c)` directly!
  have hbuild : ∀ (a b : ZMod p), a ≠ 0 → b ≠ 0 → a + b ≠ 0 →
      2 ≤ (((b * a⁻¹ + 1)⁻¹ : ZMod p).val) → (((b * a⁻¹ + 1)⁻¹ : ZMod p).val) ≤ m - 1 →
      ∃ (i : ℕ) (c : ZMod p), i + 3 ≤ m ∧ c ≠ 0 ∧
        c * waleckiDiff p i = a ∧ c * waleckiDiff p (i + 1) = b := by
    intro a b ha hb hab hd_lo hd_hi
    set ρ : ZMod p := b * a⁻¹
    set t : ZMod p := (ρ + 1)⁻¹
    set d : ℕ := t.val
    have ht_cast : (d : ZMod p) = t := ZMod.natCast_zmod_val t
    have hρ1 : ρ + 1 ≠ 0 := by
      intro h
      have : b + a = 0 := by
        have h1 := congrArg (· * a) h
        simp only [ρ, add_mul, inv_mul_cancel_right₀ ha, one_mul, zero_mul] at h1
        exact h1
      exact hab (by linear_combination this)
    have ht_ne : t ≠ 0 := inv_ne_zero hρ1
    have hd_ne : (d : ZMod p) ≠ 0 := by rwa [ht_cast]
    have hρ_eq : ρ = -((d - 1 : ℕ) : ZMod p) * (d : ZMod p)⁻¹ := by
      have h1 : (d : ZMod p) * (ρ + 1) = 1 := by rw [ht_cast]; exact inv_mul_cancel₀ hρ1
      have hcast_sub : ((d - 1 : ℕ) : ZMod p) = (d : ZMod p) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [hcast_sub]
      apply mul_right_cancel₀ hd_ne
      have hrhs : -((d : ZMod p) - 1) * (d : ZMod p)⁻¹ * (d : ZMod p) = -((d : ZMod p) - 1) := by
        rw [mul_assoc, inv_mul_cancel₀ hd_ne, mul_one]
      rw [hrhs]
      linear_combination h1
    set i : ℕ := m - 1 - d
    have hi3 : i + 3 ≤ m := by omega
    have hzi_ne : waleckiDiff p i ≠ 0 := waleckiDiff_ne_zero hpeq (by omega)
    refine ⟨i, a * (waleckiDiff p i)⁻¹, hi3, mul_ne_zero ha (inv_ne_zero hzi_ne), ?_, ?_⟩
    · rw [mul_assoc, inv_mul_cancel₀ hzi_ne, mul_one]
    · -- Compute `waleckiDiff p (i + 1) / waleckiDiff p i = -(d - 1) / d = ρ = b / a`
      have hratio : waleckiDiff p (i + 1) = ρ * waleckiDiff p i := by
        by_cases he : i % 2 = 0
        · have ho : (i + 1) % 2 = 1 := by omega
          rw [waleckiDiff_first_half_even hpeq (by omega) he,
              waleckiDiff_first_half_odd hpeq (by omega) ho, hρ_eq]
          have h1 : m - 1 - i = d := by omega
          have h2 : m - 1 - (i + 1) = d - 1 := by omega
          rw [h1, h2, mul_assoc, inv_mul_cancel₀ hd_ne, mul_one]
        · have ho : i % 2 = 1 := by omega
          have he2 : (i + 1) % 2 = 0 := by omega
          rw [waleckiDiff_first_half_odd hpeq (by omega) ho,
              waleckiDiff_first_half_even hpeq (by omega) he2, hρ_eq]
          have h1 : m - 1 - i = d := by omega
          have h2 : m - 1 - (i + 1) = d - 1 := by omega
          rw [h1, h2]
          have : -((d - 1 : ℕ) : ZMod p) * (d : ZMod p)⁻¹ * -(d : ZMod p) =
              ((d - 1 : ℕ) : ZMod p) * ((d : ZMod p)⁻¹ * (d : ZMod p)) := by ring
          rw [this, inv_mul_cancel₀ hd_ne, mul_one]
      rw [hratio]
      calc a * (waleckiDiff p i)⁻¹ * (ρ * waleckiDiff p i)
          = a * ρ * ((waleckiDiff p i)⁻¹ * waleckiDiff p i) := by ring
        _ = a * (b * a⁻¹) * 1 := by rw [inv_mul_cancel₀ hzi_ne]
        _ = b * (a * a⁻¹) := by ring
        _ = b := by rw [mul_inv_cancel₀ ha, mul_one]
  -- Now check `t = (v * u⁻¹ + 1)⁻¹`: exclude `val ∈ {0, 1, m, m + 1}`!
  set ρ : ZMod p := v * u⁻¹
  have hρ_ne0 : ρ ≠ 0 := mul_ne_zero hv (inv_ne_zero hu)
  have hρ_ne1 : ρ ≠ 1 := by
    intro h
    have : v = u := by
      have h1 := congrArg (· * u) h
      simpa [ρ, inv_mul_cancel_right₀ hu] using h1
    exact huv this.symm
  have hρ1 : ρ + 1 ≠ 0 := by
    intro h
    have h1 := congrArg (· * u) h
    simp only [ρ, add_mul, inv_mul_cancel_right₀ hu, one_mul, zero_mul] at h1
    exact hneg1 (by linear_combination h1)
  set t : ZMod p := (ρ + 1)⁻¹
  have ht_lt : t.val < p := ZMod.val_lt t
  have ht_ne0 : t.val ≠ 0 := by
    intro h
    have : t = 0 := by rw [← ZMod.natCast_zmod_val t, h, Nat.cast_zero]
    exact inv_ne_zero hρ1 this
  have ht_ne1 : t.val ≠ 1 := by
    intro h
    have ht1 : t = 1 := by rw [← ZMod.natCast_zmod_val t, h, Nat.cast_one]
    have : ρ + 1 = 1 := by
      have := inv_mul_cancel₀ hρ1
      change t * (ρ + 1) = 1 at this
      rwa [ht1, one_mul] at this
    exact hρ_ne0 (by linear_combination this)
  have ht_nem1 : t.val ≠ m + 1 := by
    intro h
    have htm : (2 : ZMod p) * t = 1 := by
      rw [← ZMod.natCast_zmod_val t, h]
      have hnat : 2 * (m + 1) = p + 1 := by omega
      have hcast : ((2 * (m + 1) : ℕ) : ZMod p) = ((p + 1 : ℕ) : ZMod p) := by rw [hnat]
      push_cast at hcast
      simpa [ZMod.natCast_self] using hcast
    have : ρ + 1 = 2 := by
      have h1 := inv_mul_cancel₀ hρ1
      change t * (ρ + 1) = 1 at h1
      have h2 : t * (ρ + 1) = t * 2 := by linear_combination h1 - htm
      exact mul_left_cancel₀ (inv_ne_zero hρ1) h2
    exact hρ_ne1 (by linear_combination this)
  have ht_nem : t.val ≠ m := by
    intro h
    have htm : (2 : ZMod p) * t = -1 := by
      rw [← ZMod.natCast_zmod_val t, h]
      have hnat : 2 * m + 1 = p := by omega
      have hcast : ((2 * m + 1 : ℕ) : ZMod p) = (p : ZMod p) := by rw [hnat]
      push_cast at hcast
      rw [ZMod.natCast_self] at hcast
      linear_combination hcast
    have hρ3 : ρ = -3 := by
      have h1 := inv_mul_cancel₀ hρ1
      change t * (ρ + 1) = 1 at h1
      have h2 : t * (ρ + 1) = t * (-2) := by linear_combination h1 + htm
      have h3 := mul_left_cancel₀ (inv_ne_zero hρ1) h2
      linear_combination h3
    have : v = -(3 : ZMod p) * u := by
      have h1 := congrArg (· * u) hρ3
      simpa [ρ, inv_mul_cancel_right₀ hu] using h1
    exact hneg3 this
  by_cases hle : t.val ≤ m - 1
  · have ht_lo : 2 ≤ (v * u⁻¹ + 1)⁻¹.val := by change 2 ≤ t.val; omega
    have ht_hi : (v * u⁻¹ + 1)⁻¹.val ≤ m - 1 := hle
    obtain ⟨i, c, hi3, hc, h1, h2⟩ := hbuild u v hu hv hneg1 ht_lo ht_hi
    exact ⟨u, v, i, c, Or.inl ⟨rfl, rfl⟩, hi3, hc, h1, h2⟩
  · -- Flip `(u, v) ↦ (v, u)`: `t' = (u * v⁻¹ + 1)⁻¹ = 1 - t`, so `t'.val = p + 1 - t.val ∈ [2, m - 1]`!
    have ht_ge : m + 2 ≤ t.val := by omega
    set t' : ZMod p := (u * v⁻¹ + 1)⁻¹
    have ht'_eq : t' = 1 - t := by
      have huv1 : u * v⁻¹ + 1 ≠ 0 := by
        intro h
        have h1 := congrArg (· * v) h
        simp only [add_mul, inv_mul_cancel_right₀ hv, one_mul, zero_mul] at h1
        exact hneg1 h1
      apply mul_left_cancel₀ huv1
      rw [mul_inv_cancel₀ huv1]
      have h1 : (u * v⁻¹ + 1) * (1 - t) = (u * v⁻¹ + 1) - (u * v⁻¹ + 1) * t := by ring
      have h2 : (u * v⁻¹ + 1) = ρ⁻¹ * (ρ + 1) := by
        simp only [ρ, mul_inv_rev, inv_inv]
        field_simp [hu, hv]
        ring
      rw [h1, h2, mul_assoc, show (ρ + 1) * t = 1 from mul_inv_cancel₀ hρ1, mul_one]
      have h3 : ρ⁻¹ * (ρ + 1) - ρ⁻¹ = ρ⁻¹ * ρ := by ring
      rw [h3, inv_mul_cancel₀ hρ_ne0]
    have ht'_val : t'.val = p + 1 - t.val := by
      have hlt : p + 1 - t.val < p := by omega
      have hcast : ((p + 1 - t.val : ℕ) : ZMod p) = t' := by
        have hnat : (p + 1 - t.val) + t.val = p + 1 := by omega
        have hc : ((p + 1 - t.val + t.val : ℕ) : ZMod p) = ((p + 1 : ℕ) : ZMod p) := by rw [hnat]
        push_cast at hc
        rw [ZMod.natCast_self, ZMod.natCast_zmod_val t] at hc
        rw [ht'_eq]
        linear_combination hc
      have hv1 := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt hlt] at hv1
      exact hv1.symm
    have ht'_nem : t'.val ≠ m := by
      intro h
      have htm : (2 : ZMod p) * t' = -1 := by
        rw [← ZMod.natCast_zmod_val t', h]
        have hnat : 2 * m + 1 = p := by omega
        have hc : ((2 * m + 1 : ℕ) : ZMod p) = (p : ZMod p) := by rw [hnat]
        push_cast at hc
        rw [ZMod.natCast_self] at hc
        linear_combination hc
      have huv1 : u * v⁻¹ + 1 ≠ 0 := by
        intro h0
        have h1 := congrArg (· * v) h0
        simp only [add_mul, inv_mul_cancel_right₀ hv, one_mul, zero_mul] at h1
        exact hneg1 h1
      have h1 : t' * (u * v⁻¹ + 1) = 1 := inv_mul_cancel₀ huv1
      have h2 : t' * (u * v⁻¹ + 1) = t' * (-2) := by linear_combination h1 + htm
      have h3 := mul_left_cancel₀ (inv_ne_zero huv1) h2
      have h4 : u * v⁻¹ = -3 := by linear_combination h3
      have h5 := congrArg (· * v) h4
      simp only [inv_mul_cancel_right₀ hv] at h5
      exact hneg3' h5
    have ht'_lo : 2 ≤ (u * v⁻¹ + 1)⁻¹.val := by change 2 ≤ t'.val; omega
    have ht'_hi : (u * v⁻¹ + 1)⁻¹.val ≤ m - 1 := by change t'.val ≤ m - 1; omega
    obtain ⟨i, c, hi3, hc, h1, h2⟩ :=
      hbuild v u hv hu (by rwa [add_comm]) ht'_lo ht'_hi
    exact ⟨v, u, i, c, Or.inr ⟨rfl, rfl⟩, hi3, hc, h1, h2⟩

/-- **Hicks–Ollis–Schmitt (2019) + Zero-Sum Extension:** Every subset of `𝔽_p \ {0}` of size
    `p - 3` (whether zero-sum or non-zero-sum) has a valid ordering. -/
theorem erdos_475_card_eq_sub_three :
    ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), 0 ∉ A → A.card + 3 = p →
      ∃ l : List (ZMod p), IsValidOrdering A l := by
  intro p hp A hzero hcard
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp7 : p < 7
  · exact erdos_475_card_le_three A hzero (by omega)
  · have hp7' : 7 ≤ p := by omega
    have ⟨hpeq, hm⟩ := odd_prime_eq_two_mul_add_one hp (by omega)
    set m := p / 2
    have hm3 : 3 ≤ m := by omega
    have hsub : A ⊆ Finset.univ.erase (0 : ZMod p) := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hzero (h ▸ hx), Finset.mem_univ _⟩
    have hBcard : (Finset.univ.erase (0 : ZMod p) \ A).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      omega
    obtain ⟨b₁, b₂, hb12, hB_eq⟩ := Finset.card_eq_two.mp hBcard
    have hb1_ne : b₁ ≠ 0 := by
      have : b₁ ∈ Finset.univ.erase (0 : ZMod p) \ A := by rw [hB_eq]; simp
      exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp this).1).1
    have hb2_ne : b₂ ≠ 0 := by
      have : b₂ ∈ Finset.univ.erase (0 : ZMod p) \ A := by rw [hB_eq]; simp
      exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp this).1).1
    have hA_eq : A = ((Finset.univ.erase (0 : ZMod p)).erase b₁).erase b₂ := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hxA
        have hx0 : x ≠ 0 := fun h => hzero (h ▸ hxA)
        have hxB : x ∉ (Finset.univ.erase (0 : ZMod p) \ A) := fun h => (Finset.mem_sdiff.mp h).2 hxA
        rw [hB_eq, Finset.mem_insert, Finset.mem_singleton, not_or] at hxB
        exact ⟨hxB.2, hxB.1, hx0⟩
      · rintro ⟨hx2, hx1, hx0⟩
        by_contra hnotA
        have : x ∈ Finset.univ.erase (0 : ZMod p) \ A :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩, hnotA⟩
        rw [hB_eq, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact hx1 rfl
        · exact hx2 rfl
    -- Helper: if `{b₁, b₂}` appear as adjacent elements `(c * z_i, c * z_{(i+1) % 2m})` in `c • waleckiDiffList p`,
    -- deleting them leaves a single contiguous arc of length `2m - 2`.
    have h_of_adj : ∀ (i : ℕ) (c : ZMod p), i < 2 * m → c ≠ 0 →
        ({c * waleckiDiff p i, c * waleckiDiff p ((i + 1) % (2 * m))} : Finset (ZMod p)) = {b₁, b₂} →
        ∃ l : List (ZMod p), IsValidOrdering A l := by
      intro i c hi hc hpair
      have hv_dil := (waleckiDiffList_valid hp (by omega)).dilate hp hc
      have himg : (Finset.univ.erase (0 : ZMod p)).image (c * ·) = Finset.univ.erase 0 := by
        ext x; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact mul_ne_zero hc hy
        · intro hx; exact ⟨c⁻¹ * x, mul_ne_zero (inv_ne_zero hc) hx, mul_inv_cancel_left₀ hc x⟩
      rw [himg] at hv_dil
      set L := (waleckiDiffList p).map (c * ·)
      have hLlen : L.length = 2 * m := by
        change ((waleckiDiffList p).map (c * ·)).length = 2 * (p / 2); simp [waleckiDiffList]
      have hLsum : L.sum = 0 := by rw [list_sum_map_mul, waleckiDiffList_sum_zero, mul_zero]
      -- Rotate `L` by `i` so that positions `0, 1` are `c * z_i` and `c * z_{(i+1) % 2m}`!
      set R := L.drop i ++ L.take i
      have hR_valid : IsValidOrdering (Finset.univ.erase 0) R := by
        have h1 : L.take i ++ L.drop i = L := List.take_append_drop i L
        have hv' : IsValidOrdering (Finset.univ.erase 0) (L.take i ++ L.drop i) := by rwa [h1]
        exact hv'.rotate_of_sum_eq_zero (by rwa [h1])
      have hRlen : R.length = 2 * m := by
        rw [List.length_append, List.length_drop, List.length_take, hLlen]; omega
      have hR0 : R[0]'(by omega) = c * waleckiDiff p i := by
        have hlt0 : 0 < (L.drop i).length := by rw [List.length_drop, hLlen]; omega
        change (L.drop i ++ L.take i)[0]'(by change 0 < R.length; omega) = c * waleckiDiff p i
        rw [List.getElem_append_left hlt0, List.getElem_drop]
        simp [L, waleckiDiffList]
      have hR1 : R[1]'(by omega) = c * waleckiDiff p ((i + 1) % (2 * m)) := by
        by_cases hlt : i + 1 < 2 * m
        · rw [Nat.mod_eq_of_lt hlt]
          have hlt1 : 1 < (L.drop i).length := by rw [List.length_drop, hLlen]; omega
          change (L.drop i ++ L.take i)[1]'(by change 1 < R.length; omega) = c * waleckiDiff p (i + 1)
          rw [List.getElem_append_left hlt1, List.getElem_drop]
          simp [L, waleckiDiffList]
        · have hi_last : i = 2 * m - 1 := by omega
          have hmod0 : (i + 1) % (2 * m) = 0 := by rw [show i + 1 = 2 * m by omega, Nat.mod_self]
          rw [hmod0]
          have hlen_drop : (L.drop i).length = 1 := by rw [List.length_drop, hLlen]; omega
          have hge1 : (L.drop i).length ≤ 1 := by omega
          change (L.drop i ++ L.take i)[1]'(by change 1 < R.length; omega) = c * waleckiDiff p 0
          rw [List.getElem_append_right hge1]
          simp only [List.getElem_take, L, List.getElem_map, waleckiDiffList, List.getElem_ofFn]
          congr 2
          simp only [List.length_drop, List.length_map, List.length_ofFn]
          omega
      have hR_split : R = [R[0]'(by omega), R[1]'(by omega)] ++ R.drop 2 := by
        apply List.ext_getElem
        · simp [hRlen]; omega
        · intro idx h1 h2
          by_cases h0 : idx = 0
          · subst h0; simp
          by_cases h1' : idx = 1
          · subst h1'; simp
          · have hge2 : [R[0]'(by omega), R[1]'(by omega)].length ≤ idx := by
              simp only [List.length_cons, List.length_nil]; omega
            rw [List.getElem_append_right hge2, List.getElem_drop]
            congr 1
            simp only [List.length_cons, List.length_nil]
            omega
      have hslice : IsValidOrdering (R.drop 2).toFinset (R.drop 2) := by
        have hv' : IsValidOrdering (Finset.univ.erase 0)
            ([R[0]'(by omega), R[1]'(by omega)] ++ R.drop 2 ++ []) := by
          simpa [← hR_split] using hR_valid
        exact hv'.slice
      have hset : (R.drop 2).toFinset = A := by
        have hnd := hR_valid.1
        rw [hR_split, List.nodup_append] at hnd
        have hdisj : ∀ x ∈ R.drop 2, x ∉ ({b₁, b₂} : Finset (ZMod p)) := by
          intro x hx hxb
          rw [← hpair, Finset.mem_insert, Finset.mem_singleton] at hxb
          rcases hxb with rfl | rfl
          · exact hnd.2.2 _ (by simp [hR0]) _ hx rfl
          · exact hnd.2.2 _ (by simp [hR1]) _ hx rfl
        ext x
        rw [List.mem_toFinset, hA_eq]
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro hx
          have hxR : x ∈ R := by rw [hR_split]; exact List.mem_append_right _ hx
          have hx0 : x ≠ 0 := (Finset.mem_erase.mp (by rwa [← hR_valid.2.1, List.mem_toFinset])).1
          have hxb := hdisj x hx
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxb
          exact ⟨hxb.2, hxb.1, hx0⟩
        · rintro ⟨hx2, hx1, hx0⟩
          have hxR : x ∈ R := by
            rw [← List.mem_toFinset, hR_valid.2.1]
            exact Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩
          rw [hR_split, List.mem_append] at hxR
          rcases hxR with h | h
          · have : x ∈ ({b₁, b₂} : Finset (ZMod p)) := by
              rw [← hpair, Finset.mem_insert, Finset.mem_singleton]
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rwa [hR0, hR1] at h
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> contradiction
          · exact h
      rw [hset] at hslice
      exact ⟨R.drop 2, hslice⟩
    -- Case 1: Zero-sum case `b₁ + b₂ = 0`, i.e., `B = {b₁, -b₁}`!
    by_cases hneg1 : b₁ + b₂ = 0
    · -- Dilate by `b₁⁻¹` so missing pair is `{1, -1}`!
      apply exists_validOrdering_of_dilate hp (inv_ne_zero hb1_ne)
      have himgA : A.image (b₁⁻¹ * ·) = ((Finset.univ.erase (0 : ZMod p)).erase 1).erase (-1) := by
        have hb2_eq : b₂ = -b₁ := eq_neg_of_add_eq_zero_right hneg1
        ext x
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨y, hyA, rfl⟩
          rw [hA_eq, hb2_eq] at hyA
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hyA
          refine ⟨?_, ?_, mul_ne_zero (inv_ne_zero hb1_ne) hyA.2.2⟩
          · intro h; apply hyA.1
            have := congrArg (b₁ * ·) h
            simpa [mul_inv_cancel_left₀ hb1_ne] using this
          · intro h; apply hyA.2.1
            have := congrArg (b₁ * ·) h
            simpa [mul_inv_cancel_left₀ hb1_ne] using this
        · rintro ⟨hx_n1, hx_1, hx0⟩
          refine ⟨b₁ * x, ?_, inv_mul_cancel_left₀ hb1_ne x⟩
          rw [hA_eq, hb2_eq]
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          refine ⟨?_, ?_, mul_ne_zero hb1_ne hx0⟩
          · intro h; apply hx_n1
            have := congrArg (b₁⁻¹ * ·) h
            simpa [inv_mul_cancel_left₀ hb1_ne, inv_mul_cancel₀ hb1_ne] using this
          · intro h; apply hx_1
            have := congrArg (b₁⁻¹ * ·) h
            simpa [inv_mul_cancel_left₀ hb1_ne, inv_mul_cancel₀ hb1_ne] using this
      rw [himgA]
      -- In `waleckiDiffList p`, `{z_{m-2}, z_m} = {1, -1}` and `z_{m-1} = m`!
      set W := waleckiDiffList p
      have hWlen : W.length = 2 * m := by change (waleckiDiffList p).length = 2 * (p / 2); simp [waleckiDiffList]
      have hWvalid : IsValidOrdering (Finset.univ.erase 0) W := waleckiDiffList_valid hp (by omega)
      have hWsum : W.sum = 0 := waleckiDiffList_sum_zero
      -- Rotate `W` by `m + 1`: `R = W.drop (m + 1) ++ W.take (m + 1)`
      set R := W.drop (m + 1) ++ W.take (m + 1)
      have hR_valid : IsValidOrdering (Finset.univ.erase 0) R := by
        have h1 : W.take (m + 1) ++ W.drop (m + 1) = W := List.take_append_drop (m + 1) W
        have hv' : IsValidOrdering (Finset.univ.erase 0) (W.take (m + 1) ++ W.drop (m + 1)) := by
          rw [h1]; exact hWvalid
        exact hv'.rotate_of_sum_eq_zero (by rw [h1]; exact hWsum)
      have hRlen : R.length = 2 * m := by
        rw [List.length_append, List.length_drop, List.length_take, hWlen]; omega
      set Lbig := R.take (2 * m - 3)
      have hLbig_len : Lbig.length = 2 * m - 3 := by rw [List.length_take, hRlen]; omega
      -- Last 3 elements of `R` are `z_{m-2}, z_{m-1}, z_m`!
      have hR_split : R = Lbig ++ [waleckiDiff p (m - 2), waleckiDiff p (m - 1), waleckiDiff p m] := by
        apply List.ext_getElem
        · simp [hRlen, hLbig_len]; omega
        · intro idx h1 h2
          by_cases hlt : idx < 2 * m - 3
          · have hlt' : idx < Lbig.length := by rw [hLbig_len]; exact hlt
            rw [List.getElem_append_left hlt']
            change R[idx]'h1 = (R.take (2 * m - 3))[idx]'hlt'
            rw [List.getElem_take]
          · have hge' : Lbig.length ≤ idx := by rw [hLbig_len]; omega
            rw [List.getElem_append_right hge']
            have hidx_cases : idx = 2 * m - 3 ∨ idx = 2 * m - 2 ∨ idx = 2 * m - 1 := by omega
            have hdrop_len : (W.drop (m + 1)).length = m - 1 := by rw [List.length_drop, hWlen]; omega
            rcases hidx_cases with rfl | rfl | rfl
            · simp only [show 2 * m - 3 - Lbig.length = 0 by omega, List.getElem_cons_zero]
              change (W.drop (m + 1) ++ W.take (m + 1))[2 * m - 3]'h1 = waleckiDiff p (m - 2)
              rw [List.getElem_append_right (by omega : (W.drop (m + 1)).length ≤ 2 * m - 3)]
              simp only [hdrop_len, show 2 * m - 3 - (m - 1) = m - 2 by omega, List.getElem_take]
              simp [W, waleckiDiffList]
            · simp only [show 2 * m - 2 - Lbig.length = 1 by omega, List.getElem_cons_succ, List.getElem_cons_zero]
              change (W.drop (m + 1) ++ W.take (m + 1))[2 * m - 2]'h1 = waleckiDiff p (m - 1)
              rw [List.getElem_append_right (by omega : (W.drop (m + 1)).length ≤ 2 * m - 2)]
              simp only [hdrop_len, show 2 * m - 2 - (m - 1) = m - 1 by omega, List.getElem_take]
              simp [W, waleckiDiffList]
            · simp only [show 2 * m - 1 - Lbig.length = 2 by omega, List.getElem_cons_succ, List.getElem_cons_zero]
              change (W.drop (m + 1) ++ W.take (m + 1))[2 * m - 1]'h1 = waleckiDiff p m
              rw [List.getElem_append_right (by omega : (W.drop (m + 1)).length ≤ 2 * m - 1)]
              simp only [hdrop_len, show 2 * m - 1 - (m - 1) = m by omega, List.getElem_take]
              simp [W, waleckiDiffList]
      have hLbig_valid : IsValidOrdering Lbig.toFinset Lbig := by
        have hv' : IsValidOrdering (Finset.univ.erase 0)
            ([] ++ Lbig ++ [waleckiDiff p (m - 2), waleckiDiff p (m - 1), waleckiDiff p m]) := by
          simpa [← hR_split] using hR_valid
        exact hv'.slice
      -- Note `z_m = -z_{m-2}` and `{z_{m-2}, z_m} = {1, -1}`!
      have hzm_neg : waleckiDiff p m = -waleckiDiff p (m - 2) := by
        have := waleckiDiff_second_half (p := p) (i := m) le_rfl (by omega)
        rwa [show 2 * m - 2 - m = m - 2 by omega] at this
      have hz_pm1 : ({waleckiDiff p (m - 2), waleckiDiff p m} : Finset (ZMod p)) = {1, -1} := by
        rw [hzm_neg]
        by_cases he : (m - 2) % 2 = 0
        · have h1 := waleckiDiff_first_half_even hpeq (by omega) he
          rw [show m - 1 - (m - 2) = 1 by omega, Nat.cast_one] at h1
          rw [h1]
        · have ho : (m - 2) % 2 = 1 := by omega
          have h1 := waleckiDiff_first_half_odd hpeq (by omega) ho
          rw [show m - 1 - (m - 2) = 1 by omega, Nat.cast_one] at h1
          rw [h1, neg_neg]
          ext x; simp [or_comm]
      have hR_sum0 : R.sum = 0 := by
        have hperm : R.Perm W := List.perm_append_comm.trans (by rw [List.take_append_drop])
        rw [hperm.sum_eq, hWsum]
      have hLbig_total : Lbig.sum + waleckiDiff p (m - 1) = 0 := by
        have h1 : Lbig.sum + waleckiDiff p (m - 2) + waleckiDiff p (m - 1) + waleckiDiff p m = 0 := by
          have := congrArg List.sum hR_split
          simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero] at this
          rw [hR_sum0] at this
          linear_combination -this
        rw [hzm_neg] at h1
        linear_combination h1
      have hLbig_nonzero : ∀ k ∈ Finset.Icc 1 Lbig.length, (Lbig.take k).sum ≠ 0 := by
        intro k hk hsum0
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
        have hR_k : (R.take k).sum = 0 := by
          rw [hR_split, List.take_append_of_le_length hk2]; exact hsum0
        have hR_full : (R.take R.length).sum = 0 := by rw [List.take_length, hR_sum0]
        have heq := hR_valid.2.2 k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
          R.length (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) (hR_k.trans hR_full.symm)
        omega
      have hm_not : waleckiDiff p (m - 1) ∉ Lbig := by
        have hnd := hR_valid.1
        rw [hR_split, List.nodup_append] at hnd
        intro hmem
        exact hnd.2.2 _ hmem _ (by simp) rfl
      have hfinal := hLbig_valid.append_zero_total hm_not hLbig_nonzero hLbig_total
      have hset : insert (waleckiDiff p (m - 1)) Lbig.toFinset =
          ((Finset.univ.erase (0 : ZMod p)).erase 1).erase (-1) := by
        have hnd := hR_valid.1
        rw [hR_split, List.nodup_append] at hnd
        ext x
        simp only [Finset.mem_insert, List.mem_toFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro hx
          have hxR : x ∈ R := by
            rw [hR_split, List.mem_append]
            rcases hx with rfl | hx
            · exact Or.inr (by simp)
            · exact Or.inl hx
          have hx0 : x ≠ 0 := (Finset.mem_erase.mp (by rwa [← hR_valid.2.1, List.mem_toFinset])).1
          have hx_not_pm1 : x ∉ ({1, -1} : Finset (ZMod p)) := by
            rw [← hz_pm1, Finset.mem_insert, Finset.mem_singleton, not_or]
            rcases hx with rfl | hx
            · have hnd3 := hnd.2.1
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd3
              exact ⟨Ne.symm hnd3.1.1, hnd3.2.1⟩
            · exact ⟨fun h => hnd.2.2 x hx _ (by simp) h, fun h => hnd.2.2 x hx _ (by simp) h⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not_pm1
          exact ⟨hx_not_pm1.2, hx_not_pm1.1, hx0⟩
        · rintro ⟨hx_n1, hx_1, hx0⟩
          have hxR : x ∈ R := by
            rw [← List.mem_toFinset, hR_valid.2.1]
            exact Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩
          rw [hR_split, List.mem_append] at hxR
          rcases hxR with hxL | hx3
          · exact Or.inr hxL
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx3
            rcases hx3 with rfl | rfl | rfl
            · exfalso
              have : waleckiDiff p (m - 2) ∈ ({1, -1} : Finset (ZMod p)) := by rw [← hz_pm1]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with h | h <;> contradiction
            · exact Or.inl rfl
            · exfalso
              have : waleckiDiff p m ∈ ({1, -1} : Finset (ZMod p)) := by rw [← hz_pm1]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with h | h <;> contradiction
      rw [hset] at hfinal
      exact ⟨Lbig ++ [waleckiDiff p (m - 1)], hfinal⟩
    -- Case 2: Non-zero-sum case `b₁ + b₂ ≠ 0`!
    · -- Check special ratio `b₂ = -3 * b₁` or `b₁ = -3 * b₂` (adjacent at `(2m - 1, 0)`)!
      have hz_last_ratio : waleckiDiff p 0 = -(3 : ZMod p) * waleckiDiff p (2 * m - 1) := by
        rw [waleckiDiff_first_half_even hpeq (by omega) (by decide),
            waleckiDiff_last hm, Nat.sub_zero]
        have h2m : (2 : ZMod p) * (m : ZMod p) = -1 := by
          have hnat : 2 * m + 1 = p := by omega
          have hc : ((2 * m + 1 : ℕ) : ZMod p) = (p : ZMod p) := by rw [hnat]
          push_cast at hc
          rw [ZMod.natCast_self] at hc
          linear_combination hc
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        linear_combination -h2m
      by_cases hneg3 : b₂ = -(3 : ZMod p) * b₁
      · set c := b₁ * (waleckiDiff p (2 * m - 1))⁻¹
        have hz_ne := waleckiDiff_ne_zero hpeq (i := 2 * m - 1) (by omega)
        apply h_of_adj (2 * m - 1) c (by omega) (mul_ne_zero hb1_ne (inv_ne_zero hz_ne))
        have hmod0 : (2 * m - 1 + 1) % (2 * m) = 0 := by
          rw [show 2 * m - 1 + 1 = 2 * m by omega, Nat.mod_self]
        rw [hmod0, hz_last_ratio]
        have h1 : c * waleckiDiff p (2 * m - 1) = b₁ := by
          simp [c, mul_assoc, inv_mul_cancel₀ hz_ne]
        have h2 : c * (-(3 : ZMod p) * waleckiDiff p (2 * m - 1)) = b₂ := by
          rw [hneg3]; linear_combination -(3 : ZMod p) * h1
        rw [h1, h2]
      · by_cases hneg3' : b₁ = -(3 : ZMod p) * b₂
        · set c := b₂ * (waleckiDiff p (2 * m - 1))⁻¹
          have hz_ne := waleckiDiff_ne_zero hpeq (i := 2 * m - 1) (by omega)
          apply h_of_adj (2 * m - 1) c (by omega) (mul_ne_zero hb2_ne (inv_ne_zero hz_ne))
          have hmod0 : (2 * m - 1 + 1) % (2 * m) = 0 := by
            rw [show 2 * m - 1 + 1 = 2 * m by omega, Nat.mod_self]
          rw [hmod0, hz_last_ratio]
          have h1 : c * waleckiDiff p (2 * m - 1) = b₂ := by
            simp [c, mul_assoc, inv_mul_cancel₀ hz_ne]
          have h2 : c * (-(3 : ZMod p) * waleckiDiff p (2 * m - 1)) = b₁ := by
            rw [hneg3']; linear_combination -(3 : ZMod p) * h1
          rw [h1, h2]
          ext x; simp [or_comm]
        · obtain ⟨u', v', i, c, huv_or, hi3, hc, h1, h2⟩ :=
            good_ratio_first_half_adj hp hp7' hb1_ne hb2_ne hb12 hneg1 hneg3 hneg3'
          apply h_of_adj i c (by omega) hc
          rw [Nat.mod_eq_of_lt (by omega : i + 1 < 2 * m), h1, h2]
          rcases huv_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · ext x; simp [or_comm]

end LeanVerifier.Erdos475
