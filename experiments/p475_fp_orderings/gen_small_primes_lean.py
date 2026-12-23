"""Generate `lean_verifier/LeanVerifier/Erdos475SmallPrimes.lean`.

Produces a fast, kernel-checked (`decide +kernel`, ZERO `native_decide`, ZERO `sorry`)
proof of `erdos_475_primes_below_seventeen`:
  ∀ p < 17, p.Prime → ∀ A : Finset (ZMod p), 0 ∉ A → ∃ l : List (ZMod p), IsValidOrdering A l

Strategy:
- `p ∈ {2, 3, 5, 7}`: 100% covered analytically by `erdos_475_card_le_three` +
  `erdos_475_dense_ge_sub_four` (zero brute force).
- `p = 11`: `|A| ≤ 3` and `|A| ≥ 7` covered analytically; only `4 ≤ |A| ≤ 6` remains
  (70 multiplicative `F_11^x`-orbits -> 336 normalized odd bitmasks with `1 ∈ A'`).
- `p = 13`: `|A| ≤ 3` and `|A| ≥ 9` covered analytically; only `4 ≤ |A| ≤ 8` remains
  (298 multiplicative `F_13^x`-orbits -> 1,749 normalized odd bitmasks with `1 ∈ A'`).
- For any nonempty `A ⊆ F_p \\ {0}`, dilating by `a⁻¹` (`a ∈ A`) puts `1 ∈ A'`, so `A'` is encoded
  as an odd bitmask `2 * rest + 1` with `rest < 2^(p - 2)` (`512` for `p = 11`, `2048` for `p = 13`).
- Python computes orbit witnesses and dilates each witness back to `ord_rest` for every mid-range
  odd mask, emitting `oddOrderings11` / `oddOrderings13 : List (List Nat)` checked in a single
  `O(N)` linear pass by `decide +kernel` (matching `FormalConjectures/ErdosProblems/475.lean:318`).
"""

from __future__ import annotations

from pathlib import Path

from experiments.p475_fp_orderings.orbit_solver import find_valid_ordering
from experiments.p475_fp_orderings.verifier import is_valid_ordering


def mask_to_subset(p: int, mask: int) -> list[int]:
    return [k for k in range(1, p) if (mask >> (k - 1)) & 1]


def dilate_mask(p: int, c: int, mask: int) -> int:
    out = 0
    for k in range(1, p):
        if (mask >> (k - 1)) & 1:
            ck = (c * k) % p
            out |= 1 << (ck - 1)
    return out


def build_direct_odd_orderings(p: int, min_card: int, max_card: int) -> tuple[int, int, list[list[int]]]:
    """Return `(num_orbits, num_mid_masks, odd_orderings)` for `rest ∈ 0 .. 2^(p-2) - 1`."""
    orbit_witnesses: dict[int, list[int]] = {}
    odd_orderings: list[list[int]] = []
    mid_count = 0

    half_space = 1 << (p - 2)
    for rest in range(half_space):
        mask = 2 * rest + 1
        card = mask.bit_count()
        if not (min_card <= card <= max_card):
            odd_orderings.append([])
            continue

        mid_count += 1
        best_m = None
        best_c = 1
        for c in range(1, p):
            dm = dilate_mask(p, c, mask)
            if best_m is None or dm < best_m:
                best_m = dm
                best_c = c
        assert best_m is not None

        if best_m not in orbit_witnesses:
            sub = tuple(mask_to_subset(p, best_m))
            ord_l = find_valid_ordering(p, sub)
            assert ord_l is not None and is_valid_ordering(p, sub, ord_l)
            orbit_witnesses[best_m] = ord_l

        inv_c = pow(best_c, p - 2, p)
        rep_ord = orbit_witnesses[best_m]
        ord_rest = [(inv_c * y) % p for y in rep_ord]
        sub_rest = tuple(mask_to_subset(p, mask))
        assert is_valid_ordering(p, sub_rest, ord_rest), (
            f"Dilated witness invalid for p={p}, mask={mask}: {ord_rest}"
        )
        odd_orderings.append(ord_rest)

    return len(orbit_witnesses), mid_count, odd_orderings


def format_odd_orderings(name: str, orderings: list[list[int]], per_line: int = 8) -> str:
    lines = [f"def {name} : List (List Nat) := ["]
    for i in range(0, len(orderings), per_line):
        chunk = orderings[i : i + per_line]
        row = ", ".join(str(x) for x in chunk)
        comma = "," if i + per_line < len(orderings) else ""
        lines.append(f"  {row}{comma}")
    lines.append("]")
    return "\n".join(lines)


def generate_small_primes_lean(output_path: Path) -> None:
    orb11, mid11, ords11 = build_direct_odd_orderings(11, 4, 6)
    orb13, mid13, ords13 = build_direct_odd_orderings(13, 4, 8)
    print(
        f"Generated odd-mask certificates: p=11 -> {orb11} orbits ({mid11}/{len(ords11)} mid masks), "
        f"p=13 -> {orb13} orbits ({mid13}/{len(ords13)} mid masks)"
    )

    template = r"""import LeanVerifier.Erdos475Dense4

/-!
# Erdős Problem #475 — Complete Kernel-Verified Proof for All Primes `p < 17`

Extends `FormalConjectures/ErdosProblems/475.lean`'s `primes_below_eight` (`p < 8`)
to `erdos_475_primes_below_seventeen` (`p < 17`, i.e., `p ∈ {2, 3, 5, 7, 11, 13}`):
- `p ∈ {2, 3, 5, 7}`: proved purely analytically from `erdos_475_card_le_three` and
  `erdos_475_dense_ge_sub_four` (zero brute force).
- `p = 11`: only `4 ≤ |A| ≤ 6` remains (`__N11__` multiplicative `𝔽_11^×`-orbits,
  `__M11__` normalized odd bitmasks with `1 ∈ A'`).
- `p = 13`: only `4 ≤ |A| ≤ 8` remains (`__N13__` multiplicative `𝔽_13^×`-orbits,
  `__M13__` normalized odd bitmasks with `1 ∈ A'`).

Every finite certificate check runs inside the Lean 4 kernel (`decide +kernel`,
ZERO `native_decide`, ZERO `sorry`, standard axioms only).
-/

namespace LeanVerifier.Erdos475

/-- Population count of bits `0 .. p - 2` in `mask`. -/
def maskPopcount (p mask : ℕ) : ℕ :=
  ((List.range (p - 1)).filter (fun j => (mask >>> j) &&& 1 == 1)).length

/-- Compute nonempty prefix sums modulo `p`. -/
def prefixSumsModSmall (p : ℕ) (l : List ℕ) : List ℕ :=
  let rec go (acc : ℕ) : List ℕ → List ℕ
    | [] => []
    | x :: xs =>
      let acc' := (acc + x) % p
      acc' :: go acc' xs
  go 0 l

/-- Decidable duplicate-free check for `List ℕ`. -/
def allDistinctSmall : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinctSmall xs

/-- Bitmask of elements appearing in `ord`. -/
def listToMask (ord : List ℕ) : ℕ :=
  ord.foldl (fun acc x => acc ||| (1 <<< (x - 1))) 0

/-- Decidable check that `ord` is a valid ordering of the nonzero subset encoded by `mask` mod `p`. -/
def isValidMaskOrdering (p mask : ℕ) (ord : List ℕ) : Bool :=
  ord.all (fun x => 0 < x && x < p) &&
  allDistinctSmall ord &&
  (listToMask ord == mask) &&
  allDistinctSmall (prefixSumsModSmall p ord)

/-- Linear `O(N)` kernel walk checking every mid-range odd mask `2 * rest + 1`. -/
def checkOddMasksDirect (p minC maxC : ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | rest, ord :: ords =>
    let mask := 2 * rest + 1
    let c := maskPopcount p mask
    (if minC ≤ c && c ≤ maxC then isValidMaskOrdering p mask ord else true) &&
    checkOddMasksDirect p minC maxC (rest + 1) ords

/-- Full odd-mask certificate predicate: exact length `2^(p - 2)` plus linear validity walk. -/
def checkOddCert (p minC maxC : ℕ) (ords : List (List ℕ)) : Bool :=
  (ords.length == 2 ^ (p - 2)) && checkOddMasksDirect p minC maxC 0 ords

__ORDS11__

__ORDS13__

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert11_ok : checkOddCert 11 4 6 oddOrderings11 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cert13_ok : checkOddCert 13 4 8 oddOrderings13 = true := by
  decide +kernel

/-! ### Soundness Bridge from Decidable Bitmask Checkers to `IsValidOrdering` -/

lemma allDistinctSmall_eq_true_iff (l : List ℕ) :
    allDistinctSmall l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [allDistinctSmall]
  | cons x xs ih =>
    simp only [allDistinctSmall, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons, ih]
    have hmem : (xs.contains x = false) ↔ x ∉ xs := by
      simp [Bool.eq_false_iff]
    rw [hmem]

lemma prefixSumsModSmall_go_length (p acc : ℕ) (l : List ℕ) :
    (prefixSumsModSmall.go p acc l).length = l.length := by
  induction l generalizing acc with
  | nil => simp [prefixSumsModSmall.go]
  | cons x xs ih => simp [prefixSumsModSmall.go, ih]

lemma prefixSumsModSmall_go_getElem (p : ℕ) [NeZero p] (acc : ℕ) (l : List ℕ) :
    ∀ i (hi : i < l.length),
      ((prefixSumsModSmall.go p acc l)[i]'(by rw [prefixSumsModSmall_go_length]; exact hi) : ZMod p) =
        (acc : ZMod p) + ((l.take (i + 1)).map (Nat.cast : ℕ → ZMod p)).sum := by
  induction l generalizing acc with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [prefixSumsModSmall.go, List.getElem_cons_zero, List.take_succ_cons,
        List.take_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [ZMod.natCast_mod, Nat.cast_add]
    | succ k =>
      simp only [prefixSumsModSmall.go, List.getElem_cons_succ, List.take_succ_cons,
        List.map_cons, List.sum_cons]
      have hk := ih ((acc + x) % p) k (by simp at hi; omega)
      rw [hk, ZMod.natCast_mod, Nat.cast_add, add_assoc]

lemma bit_mem_foldl_or (acc : ℕ) (l : List ℕ) (k : ℕ) :
    ((l.foldl (fun a x => a ||| (1 <<< (x - 1))) acc) >>> k) &&& 1 =
      if (acc >>> k) &&& 1 = 1 ∨ ∃ x ∈ l, x - 1 = k then 1 else 0 := by
  induction l generalizing acc with
  | nil =>
    simp only [List.foldl_nil, List.not_mem_nil, false_and, exists_false, or_false]
    have hle : (acc >>> k) &&& 1 ≤ 1 := by
      have : (acc >>> k) &&& 1 = (acc >>> k) % 2 := Nat.and_one_is_mod _
      omega
    split_ifs with h <;> omega
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rw [ih (acc ||| (1 <<< (y - 1)))]
    have hbit : (((acc ||| (1 <<< (y - 1))) >>> k) &&& 1 = 1) ↔
        ((acc >>> k) &&& 1 = 1 ∨ y - 1 = k) := by
      rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
      have h1 : ((1 <<< (y - 1)) >>> k) &&& 1 = if y - 1 = k then 1 else 0 := by
        rw [Nat.and_one_is_mod]
        have hsh : (1 <<< (y - 1)) = 2 ^ (y - 1) := by simp [Nat.shiftLeft_eq]
        rw [hsh, Nat.shiftRight_eq_div_pow]
        split_ifs with heq
        · rw [heq, Nat.div_self (Nat.two_pow_pos _)]
        · by_cases hlt : y - 1 < k
          · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) hlt)]
          · have hgt : k < y - 1 := by omega
            have hpow : 2 ^ (y - 1) = 2 ^ k * (2 * 2 ^ (y - 1 - k - 1)) := by
              rw [← pow_succ', ← pow_add]; congr 1; omega
            rw [hpow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
            omega
      rw [h1]
      have ha : (acc >>> k) &&& 1 = 0 ∨ (acc >>> k) &&& 1 = 1 := by
        have := Nat.and_one_is_mod (acc >>> k); omega
      rcases ha with h | h <;> split_ifs with heq <;> simp [h, heq]
    have hiff : (((acc ||| (1 <<< (y - 1))) >>> k) &&& 1 = 1 ∨ ∃ x ∈ ys, x - 1 = k) ↔
        ((acc >>> k) &&& 1 = 1 ∨ ∃ x ∈ y :: ys, x - 1 = k) := by
      rw [hbit]
      simp only [List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨x, hx, hxk⟩)
        · exact Or.inl h
        · exact Or.inr ⟨y, Or.inl rfl, h⟩
        · exact Or.inr ⟨x, Or.inr hx, hxk⟩
      · rintro (h | ⟨x, rfl | hx, hxk⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hxk)
        · exact Or.inr ⟨x, hx, hxk⟩
    by_cases hcond : ((acc ||| (1 <<< (y - 1))) >>> k) &&& 1 = 1 ∨ ∃ x ∈ ys, x - 1 = k
    · rw [if_pos hcond, if_pos (hiff.mp hcond)]
    · rw [if_neg hcond, if_neg (mt hiff.mpr hcond)]

/-- Decode a bitmask into a `Finset (ZMod p)` of nonzero residues. -/
def maskToFinset (p mask : ℕ) : Finset (ZMod p) :=
  ((Finset.range (p - 1)).filter (fun j => (mask >>> j) &&& 1 = 1)).image (fun j => ((j + 1 : ℕ) : ZMod p))

lemma mem_maskToFinset {p mask : ℕ} [NeZero p] (hp : 2 ≤ p) (x : ZMod p) :
    x ∈ maskToFinset p mask ↔ x ≠ 0 ∧ (mask >>> (x.val - 1)) &&& 1 = 1 := by
  simp only [maskToFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨j, ⟨hj, hbit⟩, rfl⟩
    have hlt : j + 1 < p := by omega
    have hval : ((j + 1 : ℕ) : ZMod p).val = j + 1 := ZMod.val_natCast_of_lt hlt
    refine ⟨?_, ?_⟩
    · intro h0
      have hv := congrArg ZMod.val h0
      rw [hval, ZMod.val_zero] at hv; omega
    · rwa [hval, Nat.add_sub_cancel]
  · rintro ⟨hx0, hbit⟩
    have hlt := ZMod.val_lt x
    have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx0 (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero]))
    refine ⟨x.val - 1, ⟨by omega, hbit⟩, ?_⟩
    rw [show x.val - 1 + 1 = x.val by omega, ZMod.natCast_zmod_val]

lemma isValidMaskOrdering_sound {p mask : ℕ} {ord : List ℕ} [NeZero p] (hp : 2 ≤ p)
    (h : isValidMaskOrdering p mask ord = true) :
    IsValidOrdering (maskToFinset p mask) (ord.map (Nat.cast : ℕ → ZMod p)) := by
  simp only [isValidMaskOrdering, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨hbounds, hnd_ord⟩, hmask_eq⟩, hnd_ps⟩ := h
  have hnd_ord' : ord.Nodup := (allDistinctSmall_eq_true_iff ord).mp hnd_ord
  have hnd_ps' : (prefixSumsModSmall p ord).Nodup := (allDistinctSmall_eq_true_iff _).mp hnd_ps
  have hlt_ord : ∀ x ∈ ord, 0 < x ∧ x < p := hbounds
  refine ⟨?_, ?_, ?_⟩
  · -- Nodup
    apply List.Nodup.map_on _ hnd_ord'
    intro a ha b hb heq
    have h1 := hlt_ord a ha
    have h2 := hlt_ord b hb
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt h1.2, ZMod.val_natCast_of_lt h2.2] at hv
  · -- toFinset = maskToFinset p mask
    ext y
    rw [List.mem_toFinset, List.mem_map, mem_maskToFinset hp]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxb := hlt_ord x hx
      have hval : (x : ZMod p).val = x := ZMod.val_natCast_of_lt hxb.2
      refine ⟨?_, ?_⟩
      · intro h0; have hv := congrArg ZMod.val h0; rw [hval, ZMod.val_zero] at hv; omega
      · rw [hval, ← hmask_eq, listToMask, bit_mem_foldl_or]
        rw [if_pos (Or.inr ⟨x, hx, rfl⟩)]
    · rintro ⟨hy0, hbit⟩
      rw [← hmask_eq, listToMask, bit_mem_foldl_or] at hbit
      have h0bit : (0 >>> (y.val - 1)) &&& 1 ≠ 1 := by simp
      have hex : ∃ x ∈ ord, x - 1 = y.val - 1 := by
        by_contra hno
        have hnot : ¬ ((0 >>> (y.val - 1)) &&& 1 = 1 ∨ ∃ x ∈ ord, x - 1 = y.val - 1) :=
          not_or.mpr ⟨h0bit, hno⟩
        rw [if_neg hnot] at hbit; omega
      obtain ⟨x, hx, hxeq⟩ := hex
      have hxb := hlt_ord x hx
      have hypos : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy0 (by rw [← ZMod.natCast_zmod_val y, h, Nat.cast_zero]))
      have : x = y.val := by omega
      exact ⟨x, hx, by rw [this, ZMod.natCast_zmod_val]⟩
  · -- Distinct nonempty partial sums
    intro m hm n hn hsum
    rw [List.length_map] at hm hn
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    rw [← List.map_take, ← List.map_take] at hsum
    have hplen : (prefixSumsModSmall p ord).length = ord.length :=
      prefixSumsModSmall_go_length p 0 ord
    have hpget := prefixSumsModSmall_go_getElem p 0 ord
    have hps_lt : ∀ u ∈ prefixSumsModSmall p ord, u < p := by
      have hgo_lt : ∀ acc l, ∀ u ∈ prefixSumsModSmall.go p acc l, u < p := by
        intro acc l
        induction l generalizing acc with
        | nil => simp [prefixSumsModSmall.go]
        | cons x xs ih =>
          intro u hu
          simp only [prefixSumsModSmall.go, List.mem_cons] at hu
          rcases hu with rfl | hu'
          · exact Nat.mod_lt _ (by omega)
          · exact ih _ _ hu'
      exact hgo_lt 0 ord
    have hm_eq := hpget (m - 1) (by omega)
    have hn_eq := hpget (n - 1) (by omega)
    simp only [Nat.cast_zero, zero_add, show m - 1 + 1 = m by omega, show n - 1 + 1 = n by omega] at hm_eq hn_eq
    have hmlt : m - 1 < (prefixSumsModSmall p ord).length := by omega
    have hnlt : n - 1 < (prefixSumsModSmall p ord).length := by omega
    have hz_eq : ((prefixSumsModSmall p ord)[m - 1]'hmlt : ZMod p) =
        ((prefixSumsModSmall p ord)[n - 1]'hnlt : ZMod p) :=
      hm_eq.trans (hsum.trans hn_eq.symm)
    have hnat_eq : (prefixSumsModSmall p ord)[m - 1]'hmlt =
        (prefixSumsModSmall p ord)[n - 1]'hnlt := by
      have hv := congrArg ZMod.val hz_eq
      rw [ZMod.val_natCast_of_lt (hps_lt _ (List.getElem_mem hmlt)),
          ZMod.val_natCast_of_lt (hps_lt _ (List.getElem_mem hnlt))] at hv
      exact hv
    have hinj := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd_ps')
      (a₁ := ⟨m - 1, hmlt⟩) (a₂ := ⟨n - 1, hnlt⟩) hnat_eq)
    dsimp only at hinj
    omega

/-- Encode any `A : Finset (ZMod p)` (`0 ∉ A`) into its bitmask. -/
def finsetToMask (p : ℕ) (A : Finset (ZMod p)) : ℕ :=
  ((List.range (p - 1)).filter (fun j => decide (((j + 1 : ℕ) : ZMod p) ∈ A))).foldl
    (fun acc j => acc ||| (1 <<< j)) 0

lemma bit_mem_foldl_raw (acc : ℕ) (l : List ℕ) (k : ℕ) :
    ((l.foldl (fun a j => a ||| (1 <<< j)) acc) >>> k) &&& 1 =
      if (acc >>> k) &&& 1 = 1 ∨ k ∈ l then 1 else 0 := by
  have h := bit_mem_foldl_or acc (l.map (· + 1)) k
  have hfold : (l.map (· + 1)).foldl (fun a x => a ||| (1 <<< (x - 1))) acc =
      l.foldl (fun a j => a ||| (1 <<< j)) acc := by
    rw [List.foldl_map]
    simp
  rw [hfold] at h
  rw [h]
  have hiff : ((acc >>> k) &&& 1 = 1 ∨ ∃ x ∈ l.map (· + 1), x - 1 = k) ↔
      ((acc >>> k) &&& 1 = 1 ∨ k ∈ l) := by
    simp only [List.mem_map]
    constructor
    · rintro (h1 | ⟨_, ⟨j, hj, rfl⟩, hjk⟩)
      · exact Or.inl h1
      · simp at hjk; rw [← hjk]; exact Or.inr hj
    · rintro (h1 | hk)
      · exact Or.inl h1
      · exact Or.inr ⟨k + 1, ⟨k, hk, rfl⟩, Nat.add_sub_cancel k 1⟩
  by_cases hc : (acc >>> k) &&& 1 = 1 ∨ ∃ x ∈ l.map (· + 1), x - 1 = k
  · rw [if_pos hc, if_pos (hiff.mp hc)]
  · rw [if_neg hc, if_neg (mt hiff.mpr hc)]

lemma finsetToMask_bit {p : ℕ} [NeZero p] (A : Finset (ZMod p)) {j : ℕ} (hj : j < p - 1) :
    ((finsetToMask p A) >>> j) &&& 1 = if ((j + 1 : ℕ) : ZMod p) ∈ A then 1 else 0 := by
  unfold finsetToMask
  rw [bit_mem_foldl_raw]
  simp only [Nat.zero_shiftRight, Nat.zero_and, zero_ne_one, false_or, List.mem_filter,
    List.mem_range, decide_eq_true_eq, hj, true_and]

lemma finsetToMask_lt {p : ℕ} (A : Finset (ZMod p)) :
    finsetToMask p A < 2 ^ (p - 1) := by
  have hfold_lt : ∀ (acc : ℕ) (l : List ℕ), acc < 2 ^ (p - 1) → (∀ j ∈ l, j < p - 1) →
      l.foldl (fun a j => a ||| (1 <<< j)) acc < 2 ^ (p - 1) := by
    intro acc l
    induction l generalizing acc with
    | nil => intro h _; exact h
    | cons y ys ih =>
      intro hacc hall
      simp only [List.foldl_cons]
      apply ih
      · have hy : y < p - 1 := hall y (List.mem_cons_self ..)
        have h1 : (1 <<< y) < 2 ^ (p - 1) := by
          rw [Nat.shiftLeft_eq, one_mul]
          exact Nat.pow_lt_pow_right (by omega) hy
        exact Nat.or_lt_two_pow hacc h1
      · intro j hj; exact hall j (List.mem_cons_of_mem y hj)
  apply hfold_lt 0 _ (Nat.two_pow_pos _)
  intro j hj
  exact List.mem_range.mp (List.mem_filter.mp hj).1

lemma maskToFinset_finsetToMask {p : ℕ} [NeZero p] (hp : 2 ≤ p) (A : Finset (ZMod p))
    (hzero : (0 : ZMod p) ∉ A) :
    maskToFinset p (finsetToMask p A) = A := by
  ext x
  rw [mem_maskToFinset hp]
  constructor
  · rintro ⟨hx0, hbit⟩
    have hlt := ZMod.val_lt x
    have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx0 (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero]))
    rw [finsetToMask_bit A (by omega : x.val - 1 < p - 1)] at hbit
    split_ifs at hbit with hmem
    rwa [show x.val - 1 + 1 = x.val by omega, ZMod.natCast_zmod_val] at hmem
  · intro hxA
    have hx0 : x ≠ 0 := fun h => hzero (h ▸ hxA)
    have hlt := ZMod.val_lt x
    have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx0 (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero]))
    refine ⟨hx0, ?_⟩
    rw [finsetToMask_bit A (by omega : x.val - 1 < p - 1)]
    rw [show x.val - 1 + 1 = x.val by omega, ZMod.natCast_zmod_val, if_pos hxA]

lemma maskPopcount_finsetToMask {p : ℕ} [NeZero p] (hp : 2 ≤ p) (A : Finset (ZMod p))
    (hzero : (0 : ZMod p) ∉ A) :
    maskPopcount p (finsetToMask p A) = A.card := by
  have h1 := congrArg Finset.card (maskToFinset_finsetToMask hp A hzero)
  rw [← h1]
  unfold maskToFinset maskPopcount
  have hinj : Set.InjOn (fun j : ℕ => ((j + 1 : ℕ) : ZMod p))
      ↑((Finset.range (p - 1)).filter (fun j => (finsetToMask p A >>> j) &&& 1 = 1)) := by
    intro a ha b hb heq
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_range] at ha hb
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  rw [Finset.card_image_of_injOn hinj]
  have hlist_nd : ((List.range (p - 1)).filter (fun j => (finsetToMask p A >>> j) &&& 1 == 1)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hlist_nd]
  congr 1
  ext j
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq,
    Finset.mem_filter, Finset.mem_range]

lemma checkOddMasksDirect_get {p minC maxC : ℕ} :
    ∀ (ords : List (List ℕ)) (start i : ℕ) (hi : i < ords.length),
      checkOddMasksDirect p minC maxC start ords = true →
      minC ≤ maskPopcount p (2 * (start + i) + 1) →
      maskPopcount p (2 * (start + i) + 1) ≤ maxC →
      isValidMaskOrdering p (2 * (start + i) + 1) (ords[i]'hi) = true
  | [], _, _, hi, _, _, _ => by simp at hi
  | ord :: ords, start, 0, hi, hok, hmin, hmax => by
    simp only [checkOddMasksDirect, Bool.and_eq_true] at hok
    have hcond : decide (minC ≤ maskPopcount p (2 * start + 1)) = true ∧
        decide (maskPopcount p (2 * start + 1) ≤ maxC) = true := by
      simp only [decide_eq_true_eq]
      simpa using And.intro hmin hmax
    have hhead := hok.1
    rw [if_pos hcond] at hhead
    simpa using hhead
  | ord :: ords, start, k + 1, hi, hok, hmin, hmax => by
    simp only [checkOddMasksDirect, Bool.and_eq_true] at hok
    have hk : k < ords.length := by simp at hi; omega
    have heq : start + (k + 1) = (start + 1) + k := by omega
    rw [heq] at hmin hmax
    have hrec := checkOddMasksDirect_get ords (start + 1) k hk hok.2 hmin hmax
    simpa [heq] using hrec

/-- Generic bridge: if a prime `p` has a kernel-checked odd-mask certificate for `[4, p - 5]`,
    then EVERY subset `A ⊆ 𝔽_p \ {0}` admits a valid ordering. -/
theorem modulus_of_odd_list_cert (p : ℕ) (hp : p.Prime)
    (ords : List (List ℕ))
    (hcert : checkOddCert p 4 (p - 5) ords = true) :
    ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A → ∃ l : List (ZMod p), IsValidOrdering A l := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  intro A hzero
  by_cases hsmall : A.card ≤ 3
  · exact erdos_475_card_le_three A hzero hsmall
  by_cases hdense : p ≤ A.card + 4
  · exact erdos_475_dense_ge_sub_four p hp A hzero hdense
  -- Now `4 ≤ A.card ≤ p - 5`! Pick any `a ∈ A` and dilate by `a⁻¹` so `1 ∈ A'`!
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, haA⟩ := hne
  have ha0 : a ≠ 0 := fun h => hzero (h ▸ haA)
  apply exists_validOrdering_of_dilate hp (inv_ne_zero ha0)
  set A' := A.image (a⁻¹ * ·)
  have hA'_zero : (0 : ZMod p) ∉ A' := by
    simp only [A', Finset.mem_image, not_exists, not_and]
    intro x hx h0
    exact mul_ne_zero (inv_ne_zero ha0) (fun h => hzero (h ▸ hx)) h0
  have h1_mem : (1 : ZMod p) ∈ A' :=
    Finset.mem_image.mpr ⟨a, haA, inv_mul_cancel₀ ha0⟩
  have hA'_card : A'.card = A.card :=
    Finset.card_image_of_injective _ (fun x y h => mul_left_cancel₀ (inv_ne_zero ha0) h)
  set mask := finsetToMask p A'
  have hmask_lt : mask < 2 ^ (p - 1) := finsetToMask_lt A'
  have hbit0 : (mask >>> 0) &&& 1 = 1 := by
    have := finsetToMask_bit A' (j := 0) (by omega)
    simpa [h1_mem] using this
  have hodd : mask % 2 = 1 := by
    rwa [Nat.shiftRight_zero, Nat.and_one_is_mod] at hbit0
  set rest := mask / 2
  have hmask_eq : mask = 2 * rest + 1 := by omega
  have hrest_lt : rest < 2 ^ (p - 2) := by
    have hpow : 2 ^ (p - 1) = 2 * 2 ^ (p - 2) := by
      rw [← pow_succ']; congr 1; omega
    omega
  have hpop : maskPopcount p mask = A.card := by
    rw [maskPopcount_finsetToMask hp2 A' hA'_zero, hA'_card]
  simp only [checkOddCert, Bool.and_eq_true, beq_iff_eq] at hcert
  obtain ⟨hlen, hdirect⟩ := hcert
  have hrest_idx : rest < ords.length := by omega
  have hvalid : isValidMaskOrdering p mask (ords[rest]'hrest_idx) = true := by
    have h := checkOddMasksDirect_get ords 0 rest hrest_idx hdirect
      (by simpa [← hmask_eq, hpop] using (by omega : 4 ≤ A.card))
      (by simpa [← hmask_eq, hpop] using (by omega : A.card ≤ p - 5))
    simpa [← hmask_eq] using h
  refine ⟨(ords[rest]'hrest_idx).map (Nat.cast : ℕ → ZMod p), ?_⟩
  have hsound := isValidMaskOrdering_sound hp2 hvalid
  rwa [maskToFinset_finsetToMask hp2 A' hA'_zero] at hsound

/-- **All Primes `p < 17` Theorem (`p ∈ {2, 3, 5, 7, 11, 13}`):**
    Extends `FormalConjectures/ErdosProblems/475.lean`'s `primes_below_eight` to every prime
    strictly below 17, verified 100% by the Lean 4 kernel (zero `sorry`, zero `native_decide`). -/
theorem erdos_475_primes_below_seventeen :
    ∀ (p : ℕ), p < 17 → p.Prime → ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A →
      ∃ l : List (ZMod p), IsValidOrdering A l := by
  intro p hp_lt hp A hzero
  have hcases : p ≤ 7 ∨ p = 11 ∨ p = 13 := by
    have h8 : p ≠ 8 := by rintro rfl; exact absurd hp (by decide)
    have h9 : p ≠ 9 := by rintro rfl; exact absurd hp (by decide)
    have h10 : p ≠ 10 := by rintro rfl; exact absurd hp (by decide)
    have h12 : p ≠ 12 := by rintro rfl; exact absurd hp (by decide)
    have h14 : p ≠ 14 := by rintro rfl; exact absurd hp (by decide)
    have h15 : p ≠ 15 := by rintro rfl; exact absurd hp (by decide)
    have h16 : p ≠ 16 := by rintro rfl; exact absurd hp (by decide)
    omega
  rcases hcases with hle7 | rfl | rfl
  · by_cases h3 : A.card ≤ 3
    · exact erdos_475_card_le_three A hzero h3
    · exact erdos_475_dense_ge_sub_four p hp A hzero (by omega)
  · exact modulus_of_odd_list_cert 11 (by decide) oddOrderings11 cert11_ok A hzero
  · exact modulus_of_odd_list_cert 13 (by decide) oddOrderings13 cert13_ok A hzero

end LeanVerifier.Erdos475
"""
    content = (
        template.replace("__N11__", str(orb11))
        .replace("__M11__", str(mid11))
        .replace("__N13__", str(orb13))
        .replace("__M13__", str(mid13))
        .replace("__ORDS11__", format_odd_orderings("oddOrderings11", ords11))
        .replace("__ORDS13__", format_odd_orderings("oddOrderings13", ords13))
    )
    output_path.write_text(content, encoding="utf-8")
    print(f"Wrote {output_path} ({len(content)} bytes)")


if __name__ == "__main__":
    generate_small_primes_lean(Path("lean_verifier/LeanVerifier/Erdos475SmallPrimes.lean"))
