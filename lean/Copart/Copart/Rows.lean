import Copart.Partition

/-!
# Adding a column to a partition

`Cy y a n = ∑_{p ⊢ n} y ^ p_a` in a commutative ring, where `p_a` is the
`a`-th largest part (from `a = 0`). Adding 1 to the first `a + 1` parts
is a bijection from the partitions of `n` onto the partitions `p` of
`n + a + 1` with `p_{a+1} < p_a`. This gives the recurrence `Cy_rec`.
-/

open Finset

noncomputable section

namespace Copart

open Classical

variable {L n a : ℕ}

/-- The list `[f 0, ..., f (L - 1)]`. -/
def mkL (L : ℕ) (f : ℕ → ℕ) : List ℕ := (List.range L).map f

@[simp] lemma length_mkL (L : ℕ) (f : ℕ → ℕ) : (mkL L f).length = L := by
  simp [mkL]

lemma getD_mkL (L : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (mkL L f).getD i 0 = if i < L then f i else 0 := by
  by_cases h : i < L
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp [mkL, h]
  · rw [List.getD_eq_default _ _ (by simpa using h)]
    simp [h]

lemma ext_getD {r s : List ℕ} (hl : r.length = s.length)
    (h : ∀ i < r.length, r.getD i 0 = s.getD i 0) : r = s := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i h1
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

lemma eq_mkL (r : List ℕ) : r = mkL r.length fun i => r.getD i 0 := by
  refine ext_getD (by simp) fun i hi => ?_
  rw [getD_mkL]
  simp [hi]

lemma sum_mkL (L : ℕ) (f : ℕ → ℕ) : (mkL L f).sum = ∑ i ∈ range L, f i := by
  induction L with
  | zero => simp [mkL]
  | succ L ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [mkL, List.range_succ]

lemma sum_getD (r : List ℕ) : ∑ i ∈ range r.length, r.getD i 0 = r.sum :=
  calc ∑ i ∈ range r.length, r.getD i 0
      = (mkL r.length fun i => r.getD i 0).sum := (sum_mkL _ _).symm
    _ = r.sum := congrArg List.sum (eq_mkL r).symm

lemma mkL_mem_R {f : ℕ → ℕ} (hanti : ∀ i j, i ≤ j → j < L → f j ≤ f i)
    (hsum : ∑ i ∈ range L, f i = n) : mkL L f ∈ R L n := by
  rw [mem_R]
  refine ⟨length_mkL L f, ?_, by rw [sum_mkL, hsum]⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [mkL, List.getElem_map, List.getElem_range]
  exact hanti i j hij.le (by simpa using hj)

lemma getD_anti {r : List ℕ} (hr : r.Pairwise (· ≥ ·)) {i j : ℕ} (hij : i ≤ j) :
    r.getD j 0 ≤ r.getD i 0 := by
  by_cases hj : j < r.length
  · rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega)]
      exact List.pairwise_iff_getElem.mp hr i j (by omega) hj hlt
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

lemma sum_ind (L a : ℕ) :
    ∑ i ∈ range L, (if i < a then 1 else 0) = min a L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> omega

/-- Add 1 to the first `a` entries. -/
def bump (a : ℕ) (r : List ℕ) : List ℕ :=
  mkL r.length fun i => r.getD i 0 + if i < a then 1 else 0

/-- Subtract 1 from the first `a` entries. -/
def unbump (a : ℕ) (r : List ℕ) : List ℕ :=
  mkL r.length fun i => r.getD i 0 - if i < a then 1 else 0

/-- The partitions of `n + a + 1` whose entry at `a + 1` is smaller than
the entry at `a`. -/
def T (L n a : ℕ) : Finset (List ℕ) :=
  (R L (n + (a + 1))).filter fun r => r.getD (a + 1) 0 < r.getD a 0

lemma bump_getD_succ (a : ℕ) (r : List ℕ) :
    (bump (a + 1) r).getD (a + 1) 0 = r.getD (a + 1) 0 := by
  rw [bump, getD_mkL]
  by_cases h : a + 1 < r.length
  · simp [h]
  · simp [h]

lemma bump_getD (a : ℕ) {r : List ℕ} (h : a < r.length) :
    (bump (a + 1) r).getD a 0 = r.getD a 0 + 1 := by
  rw [bump, getD_mkL]
  simp [h]

lemma bump_mem (ha : a + 1 ≤ L) {r : List ℕ} (hr : r ∈ R L n) :
    bump (a + 1) r ∈ T L n a := by
  obtain ⟨hlen, hp, hsum⟩ := mem_R.mp hr
  subst hlen
  rw [T, mem_filter]
  refine ⟨mkL_mem_R ?_ ?_, ?_⟩
  · intro i j hij _
    have := getD_anti hp hij
    split_ifs <;> omega
  · rw [Finset.sum_add_distrib, sum_getD, sum_ind, hsum]
    omega
  · rw [bump_getD_succ, bump_getD a (by omega)]
    have := getD_anti hp (show a ≤ a + 1 by omega)
    omega

lemma unbump_mem (ha : a + 1 ≤ L) {r : List ℕ} (hr : r ∈ T L n a) :
    unbump (a + 1) r ∈ R L n := by
  rw [T, mem_filter] at hr
  obtain ⟨hr, hlt⟩ := hr
  obtain ⟨hlen, hp, hsum⟩ := mem_R.mp hr
  subst hlen
  have hpos : ∀ i, i < a + 1 → 1 ≤ r.getD i 0 := fun i hi => by
    have := getD_anti hp (show i ≤ a by omega)
    omega
  refine mkL_mem_R ?_ ?_
  · intro i j hij _
    have h1 := getD_anti hp hij
    by_cases hi : i < a + 1 <;> by_cases hj : j < a + 1
    · simp only [hi, hj, ↓reduceIte]
      omega
    · have h2 := getD_anti hp (show a + 1 ≤ j by omega)
      have h3 := getD_anti hp (show i ≤ a by omega)
      simp only [hi, hj, ↓reduceIte]
      omega
    · omega
    · simp only [hi, hj, ↓reduceIte]
      omega
  · have h1 : ∑ i ∈ range r.length,
          (r.getD i 0 - if i < a + 1 then 1 else 0) +
        ∑ i ∈ range r.length, (if i < a + 1 then 1 else 0) = r.sum := by
      rw [← Finset.sum_add_distrib, ← sum_getD]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i < a + 1
      · have := hpos i hi
        simp only [hi, ↓reduceIte]
        omega
      · simp [hi]
    rw [sum_ind, hsum] at h1
    omega

lemma unbump_bump (a : ℕ) (r : List ℕ) : unbump a (bump a r) = r := by
  refine ext_getD (by simp [unbump, bump]) fun i hi => ?_
  have hi' : i < r.length := by simpa [unbump, bump] using hi
  simp only [unbump, bump, getD_mkL, length_mkL, hi', ↓reduceIte]
  split_ifs <;> omega

lemma bump_unbump {r : List ℕ} (hr : r ∈ T L n a) :
    bump (a + 1) (unbump (a + 1) r) = r := by
  rw [T, mem_filter] at hr
  obtain ⟨hr, hlt⟩ := hr
  obtain ⟨hlen, hp, hsum⟩ := mem_R.mp hr
  refine ext_getD (by simp [unbump, bump]) fun i hi => ?_
  have hi' : i < r.length := by simpa [unbump, bump] using hi
  simp only [unbump, bump, getD_mkL, length_mkL, hi', ↓reduceIte]
  by_cases h : i < a + 1
  · have := getD_anti hp (show i ≤ a by omega)
    simp only [h, ↓reduceIte]
    omega
  · simp [h]

variable {A : Type*} [CommRing A] (y : A)

/-- `∑ y ^ r_a` over the partitions `r` of `n` as lists of length `L`. -/
def Cl (L a n : ℕ) : A := ∑ r ∈ R L n, y ^ (r.getD a 0)

lemma Cl_rec (ha : a + 1 ≤ L) (n : ℕ) :
    Cl y L (a + 1) (n + (a + 1)) - Cl y L (a + 1) n =
      Cl y L a (n + (a + 1)) - y * Cl y L a n := by
  have e1 : Cl y L (a + 1) n = ∑ r ∈ T L n a, y ^ (r.getD (a + 1) 0) :=
    Finset.sum_nbij' (bump (a + 1)) (unbump (a + 1))
      (fun r hr => bump_mem ha hr) (fun r hr => unbump_mem ha hr)
      (fun r _ => unbump_bump _ r) (fun r hr => bump_unbump hr)
      (fun r _ => by rw [bump_getD_succ])
  have e2 : y * Cl y L a n = ∑ r ∈ T L n a, y ^ (r.getD a 0) := by
    rw [Cl, Finset.mul_sum]
    refine Finset.sum_nbij' (bump (a + 1)) (unbump (a + 1))
      (fun r hr => bump_mem ha hr) (fun r hr => unbump_mem ha hr)
      (fun r _ => unbump_bump _ r) (fun r hr => bump_unbump hr)
      (fun r hr => ?_)
    rw [bump_getD a (by rw [(mem_R.mp hr).1]; omega), pow_succ']
  have e3 : ∑ r ∈ (R L (n + (a + 1))).filter
        (fun r => ¬ r.getD (a + 1) 0 < r.getD a 0), y ^ (r.getD (a + 1) 0) =
      ∑ r ∈ (R L (n + (a + 1))).filter
        (fun r => ¬ r.getD (a + 1) 0 < r.getD a 0), y ^ (r.getD a 0) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨hr, hnl⟩ := mem_filter.mp hr
    have := getD_anti (mem_R.mp hr).2.1 (show a ≤ a + 1 by omega)
    rw [show r.getD (a + 1) 0 = r.getD a 0 by omega]
  have e4 := Finset.sum_filter_add_sum_filter_not (R L (n + (a + 1)))
    (fun r => r.getD (a + 1) 0 < r.getD a 0) (fun r => y ^ (r.getD (a + 1) 0))
  have e5 := Finset.sum_filter_add_sum_filter_not (R L (n + (a + 1)))
    (fun r => r.getD (a + 1) 0 < r.getD a 0) (fun r => y ^ (r.getD a 0))
  rw [e1, e2]
  rw [Cl, Cl, ← e4, ← e5, e3, T]
  ring

/-- `∑ y ^ p_a` over the partitions `p` of `n`. -/
def Cy (a n : ℕ) : A := ∑ p : n.Partition, y ^ ((rows p).getD a 0)

lemma Cy_eq_Cl (hL : n ≤ L) (a : ℕ) : Cy y a n = Cl y L a n := by
  rw [Cl, ← sum_partition_eq hL fun r => y ^ (r.getD a 0)]
  simp only [getD_pad, Cy]

lemma Cy_rec (a n : ℕ) :
    Cy y (a + 1) (n + (a + 1)) - Cy y (a + 1) n =
      Cy y a (n + (a + 1)) - y * Cy y a n := by
  have hL : n + (a + 1) ≤ n + (a + 1) := le_rfl
  rw [Cy_eq_Cl y hL, Cy_eq_Cl y hL, Cy_eq_Cl y (show n ≤ n + (a + 1) by omega),
    Cy_eq_Cl y (show n ≤ n + (a + 1) by omega)]
  exact Cl_rec y (by omega) n

lemma Cy_of_le (h : n ≤ a) : Cy y a n = (Fintype.card n.Partition : A) := by
  rw [Cy, Finset.sum_congr rfl fun p _ => by
    rw [List.getD_eq_default _ _ ((rows_length_le p).trans h), pow_zero]]
  simp

lemma Cy_zero_zero (n : ℕ) : Cy (0 : A) 0 n = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [Cy_eq_Cl 0 (le_refl 0), Cl]
    have : R 0 0 = {[]} := by
      ext r
      rw [mem_R, Finset.mem_singleton]
      constructor
      · rintro ⟨h, -⟩
        exact List.length_eq_zero_iff.mp h
      · rintro rfl
        simp
    rw [this]
    simp
  · refine Finset.sum_eq_zero fun p _ => ?_
    have hs := rows_sum p
    cases hr : rows p with
    | nil =>
      rw [hr] at hs
      exact absurd hs.symm h
    | cons x t =>
      have hx : 0 < x := rows_pos p x (by rw [hr]; simp)
      simp only [List.getD_cons_zero]
      exact zero_pow (by omega)

end Copart
