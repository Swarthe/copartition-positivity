import Copart.Shift

/-!
# Section 2 of `proof.md`: partitions

`section2`: for `k ≥ 1`, `L > 2n` and every `c`, the sum over the
partitions `r` of `n` (weakly decreasing lists of length `L`) of
`∑_{a < L} (-1)^a [r_a + k a ≤ c]` is non-negative. For `L > c` this
inner sum is the full signed count `w_c(pi)` of `proof.md`, so this is
the non-negativity of the coefficient of `z^c Q^n` in `Xi_k`, given
identity (1) there.
-/

open Finset

noncomputable section

namespace Copart

open Classical

variable {k : ℤ} {L n : ℕ}

/-- For a partition `r`, `nu k r` is valid, its last entry is
`k (L - 1)` and no entry is larger. -/
lemma nu_props (hk : 1 ≤ k) (hL : 2 * n < L) {r : List ℕ} (hr : r ∈ R L n) :
    ValidZ k (nu k r) ∧ (∀ y ∈ nu k r, y ≤ k * ((L - 1 : ℕ) : ℤ)) ∧
      (nu k r).getLast? = some (k * ((L - 1 : ℕ) : ℤ)) := by
  obtain ⟨hlen, hp, hsum⟩ := mem_R.mp hr
  have hpg := List.pairwise_iff_getElem.mp hp
  have hk0 : 0 ≤ k := by linarith
  have hzero : ∀ i (h : i < r.length), n ≤ i → r[i] = 0 := by
    intro i h hi
    by_contra hne
    have := index_lt_sum hp i h (by omega)
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [ValidZ, List.isChain_iff_getElem]
    intro i hi
    have hi' : i + 1 < r.length := by simpa using hi
    rw [getElem_nu k r i (by omega), getElem_nu k r (i + 1) hi']
    have h1 := hpg i (i + 1) (by omega) hi' (by omega)
    have h2 : (r[i + 1] : ℤ) ≤ r[i] := by exact_mod_cast h1
    push_cast
    linarith
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    have hi' : i < r.length := by simpa using hi
    rw [getElem_nu k r i hi']
    by_cases h0 : r[i] = 0
    · rw [h0]
      have h1 : (i : ℤ) ≤ ((L - 1 : ℕ) : ℤ) := by
        exact_mod_cast (by omega : i ≤ L - 1)
      have h2 := mul_le_mul_of_nonneg_left h1 hk0
      simpa using h2
    · have h1 := index_lt_sum hp i hi' (by omega)
      have h2 : r[i] ≤ n := by
        have := List.le_sum_of_mem (List.getElem_mem hi')
        omega
      have h3 : (r[i] : ℤ) ≤ n := by exact_mod_cast h2
      have h4 : (i : ℤ) ≤ (n : ℤ) - 1 := by
        have : (i : ℤ) + 1 ≤ n := by exact_mod_cast (by omega : i + 1 ≤ n)
        linarith
      have h5 : (2 * n : ℤ) ≤ ((L - 1 : ℕ) : ℤ) := by
        exact_mod_cast (by omega : 2 * n ≤ L - 1)
      have a1 := mul_le_mul_of_nonneg_left h4 hk0
      have a2 := mul_le_mul_of_nonneg_left h5 hk0
      have a3 : (n : ℤ) ≤ k * n := le_mul_of_one_le_left (Nat.cast_nonneg n) hk
      linarith
  · have hl : (nu k r).length - 1 < (nu k r).length := by
      simp only [length_nu]
      omega
    have key : ∀ j (hj : j < r.length), j = L - 1 →
        (nu k r)[j]'(by simpa using hj) = k * ((L - 1 : ℕ) : ℤ) := by
      intro j hj e
      rw [getElem_nu k r j hj, hzero j hj (by omega), e]
      simp
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hl]
    exact congrArg some (key _ (by simpa using hl) (by simp only [length_nu]; omega))

/-- The classes `X k V` exhaust the image of `nu`. -/
lemma image_nu_filter (hk : 1 ≤ k) (hL : 2 * n < L) {r0 : List ℕ}
    (hr0 : r0 ∈ R L n) :
    ((R L n).image (nu k)).filter
        (fun l : List ℤ => (l : Multiset ℤ) = ((nu k r0 : List ℤ) : Multiset ℤ)) =
      X k ((nu k r0 : List ℤ) : Multiset ℤ) := by
  ext l
  rw [mem_filter, mem_image, mem_X]
  constructor
  · rintro ⟨⟨r, hr, rfl⟩, hV⟩
    obtain ⟨h1, h2, h3⟩ := nu_props hk hL hr
    refine ⟨hV, h1, ?_⟩
    intro x hx y hy
    rw [h3] at hx
    obtain rfl : k * ((L - 1 : ℕ) : ℤ) = x := by simpa using hx
    rw [← hV, Multiset.mem_coe] at hy
    exact h2 y hy
  · rintro ⟨hV, hv, hl⟩
    have hperm : l.Perm (nu k r0) := Multiset.coe_eq_coe.mp hV
    obtain ⟨h1, h2, h3⟩ := nu_props hk hL hr0
    obtain ⟨hlen0, hp0, hsum0⟩ := mem_R.mp hr0
    have hlen : l.length = L := by rw [hperm.length_eq, length_nu, hlen0]
    have hMmem : k * ((L - 1 : ℕ) : ℤ) ∈ nu k r0 :=
      List.mem_of_mem_getLast? (Option.mem_def.mpr h3)
    -- the last entry of `l` is `k (L - 1)`
    have hlastl : ∀ (h : L - 1 < l.length), l[L - 1] = k * ((L - 1 : ℕ) : ℤ) := by
      intro h
      have hx : l.getLast? = some l[L - 1] := by
        rw [List.getLast?_eq_getElem?, ← List.getElem?_eq_getElem h, hlen]
      have hge := hl _ (Option.mem_def.mpr hx) _ (Multiset.mem_coe.mpr hMmem)
      have hle := h2 _ (hperm.mem_iff.mp (List.getElem_mem h))
      exact le_antisymm hle hge
    -- the shifted list is weakly decreasing and ends in 0
    have hDlen : (sh k 0 l).length = L := by rw [length_sh, hlen]
    have hDget : ∀ i (h : i < l.length),
        (sh k 0 l)[i]'(by simpa using h) = l[i] - k * (i : ℤ) := by
      intro i h
      rw [getElem_sh k 0 l i h]
      simp
    have hchain : (sh k 0 l).IsChain (· ≥ ·) := by
      rw [List.isChain_iff_getElem]
      intro i hi
      have hi' : i + 1 < l.length := by simpa using hi
      rw [hDget i (by omega), hDget (i + 1) hi']
      have := (List.isChain_iff_getElem.mp hv) i hi'
      push_cast
      linarith
    have hDp : (sh k 0 l).Pairwise (· ≥ ·) := List.isChain_iff_pairwise.mp hchain
    have hDnn : ∀ x ∈ sh k 0 l, 0 ≤ x := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have hi' : i < l.length := by simpa using hi
      have hL1 : L - 1 < l.length := by omega
      have hend : (sh k 0 l)[L - 1]'(by simpa using hL1) = 0 := by
        rw [hDget (L - 1) hL1, hlastl hL1]
        simp
      rcases Nat.eq_or_lt_of_le (show i ≤ L - 1 by omega) with rfl | hlt
      · exact le_of_eq hend.symm
      · have := List.pairwise_iff_getElem.mp hDp i (L - 1) hi
          (by simpa using hL1) hlt
        rw [hend] at this
        exact this
    have hcast := map_toNat_cast hDnn
    refine ⟨⟨(sh k 0 l).map Int.toNat, mem_R.mpr ⟨?_, ?_, ?_⟩, ?_⟩, hV⟩
    · rw [List.length_map, hDlen]
    · exact hDp.map Int.toNat fun a b hab => Int.toNat_le_toNat hab
    · have e1 : ((((sh k 0 l).map Int.toNat).sum : ℕ) : ℤ) = (sh k 0 l).sum := by
        rw [Nat.cast_list_sum, hcast]
      have e2 := sum_sh k 0 l
      have e3 := sum_nu k r0
      rw [hlen] at e2
      rw [hlen0, ← hperm.sum_eq] at e3
      have : ((((sh k 0 l).map Int.toNat).sum : ℕ) : ℤ) = (n : ℤ) := by
        rw [e1, e2, e3, hsum0]
        ring
      exact_mod_cast this
    · rw [nu, hcast, sh_neg_sh]

/-- Section 2 of `proof.md` in terms of `wZ` and `nu`. -/
theorem section2_wZ (hk : 1 ≤ k) (hL : 2 * n < L) (c : ℤ) :
    0 ≤ ∑ r ∈ R L n, wZ c (nu k r) := by
  have hk0 : 0 ≤ k := by linarith
  rw [← Finset.sum_image (f := wZ c) (g := nu k) (s := R L n)
    ((nu_injective k).injOn)]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun l : List ℤ => (l : Multiset ℤ))
    (t := ((R L n).image (nu k)).image fun l : List ℤ => (l : Multiset ℤ))
    (fun l hl => Finset.mem_image_of_mem _ hl)]
  refine Finset.sum_nonneg fun V hV => ?_
  obtain ⟨l0, hl0, rfl⟩ := mem_image.mp hV
  obtain ⟨r0, hr0, rfl⟩ := mem_image.mp hl0
  rw [image_nu_filter hk hL hr0]
  exact prop3 k c hk0 _

/-- **Section 2 of `proof.md`.** For `k ≥ 1` and `L > 2n`, the signed
count `∑_{a < L} (-1)^a [r_a + k a ≤ c]`, summed over the partitions `r`
of `n` written as weakly decreasing lists of length `L`, is
non-negative. -/
theorem section2 (hk : 1 ≤ k) (hL : 2 * n < L) (c : ℤ) :
    0 ≤ ∑ r ∈ R L n, ∑ a ∈ range L,
      if (r.getD a 0 : ℤ) + k * a ≤ c then (-1 : ℤ) ^ a else 0 := by
  refine le_of_le_of_eq (section2_wZ hk hL c) (Finset.sum_congr rfl fun r hr => ?_)
  have hlen := (mem_R.mp hr).1
  rw [wZ_eq_sum, length_nu, hlen]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a < r.length := by
    rw [hlen]
    exact mem_range.mp ha
  rw [List.getD_eq_getElem _ _ (by simpa using ha'), getElem_nu k r a ha',
    List.getD_eq_getElem _ _ ha']

end Copart
