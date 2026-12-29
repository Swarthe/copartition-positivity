import Copart.Finite.TailBox

/-!
# Proposition 4 of `copart/finite.md`

`Tc k u c` is non-negative for `c ≥ k m`. The coefficients `u j (c - k j)`
are replaced by the four cases of `Lemma2`, as in formula (3). The terms
`p(s, i)` of the row `i < m` with `s ≤ (c - i) / k` (`low`) pay for the
negative terms with `j ≥ m`; the terms `p(2h, 0)`, which have
`2h > c / k`, pay for the box partitions of Lemma 3.
-/

open Finset Polynomial

noncomputable section

namespace Copart

open Classical

/-- The sum of `p(s, i)` over `s ≤ c - k i`. -/
def row (m k c i : ℕ) : ℤ[X] :=
  ∑ s ∈ Ico (m + i + 1) (c - k * i + 1), pp m s i

/-- The part `s ≤ (c - i) / k` of `row`. -/
def low (m k c i : ℕ) : ℤ[X] :=
  ∑ s ∈ Ico (m + i + 1) ((c - i) / k + 1), pp m s i

lemma NNp_low (m k c i : ℕ) : NNp (low m k c i) :=
  NNp_sum fun _ _ => NNp_pp _ _ _

lemma low_subset {m k c i : ℕ} (hk : 2 ≤ k) :
    Ico (m + i + 1) ((c - i) / k + 1) ⊆
      Ico (m + i + 1) (c - k * i + 1) := by
  intro s hs
  rw [mem_Ico, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega)] at hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ s by omega)
  have h1 : (i + 1 + d) * k = k * i + k * (1 + d) := by ring
  have h2 : 1 * (1 + d) ≤ k * (1 + d) := Nat.mul_le_mul_right _ (by omega)
  rw [mem_Ico]
  omega

lemma low_le_row {m k c i : ℕ} (hk : 2 ≤ k) :
    NNp (row m k c i - low m k c i) :=
  NNp_sum_sub (low_subset hk) fun _ _ => NNp_pp _ _ _

/-- The row `i = 0` pays for `low` and for the partitions with a gap. -/
lemma low_add_gap_le_row {m k c : ℕ} (hk : 2 ≤ k) (hc : k * m ≤ c) :
    NNp (row m k c 0 - (low m k c 0 +
      ∑ j ∈ (range m).filter (fun j => c < k * j + m),
        boxGF m m (Gap j))) := by
  set J := (range m).filter fun j => c < k * j + m with hJ
  have hm : 2 * m ≤ k * m := Nat.mul_le_mul_right m hk
  have key : ∀ j ∈ J, j < m ∧ m < 2 * j + 2 ∧ c / k < 2 * j + 2 ∧
      2 * j + 2 ≤ c := by
    intro j hj
    rw [hJ, mem_filter, mem_range] at hj
    obtain ⟨h1, h2⟩ := hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1.le
    have h3 : k * (j + d) = k * j + k * d := by ring
    have h4 : 2 * d ≤ k * d := Nat.mul_le_mul_right d hk
    have h5 : (2 * j + 2) * k = 2 * (k * j) + 2 * k := by ring
    refine ⟨h1, by omega, ?_, by omega⟩
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    omega
  have h1 : NNp (∑ j ∈ J, pp m (2 * j + 2) 0 -
      ∑ j ∈ J, boxGF m m (Gap j)) := by
    rw [← sum_sub_distrib]
    exact NNp_sum fun j hj => gap_le_pp (key j hj).1 (key j hj).2.1.le
  have h2 : ∑ j ∈ J, pp m (2 * j + 2) 0 =
      ∑ s ∈ J.image (fun j => 2 * j + 2), pp m s 0 := by
    rw [sum_image]
    intro x _ y _ h
    simp only at h
    omega
  have hd : Disjoint (Ico (m + 0 + 1) ((c - 0) / k + 1))
      (J.image fun j => 2 * j + 2) := by
    rw [disjoint_left]
    intro s hs hs'
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hs'
    have := key j hj
    rw [mem_Ico, Nat.sub_zero] at hs
    omega
  have hs : Ico (m + 0 + 1) ((c - 0) / k + 1) ∪
      (J.image fun j => 2 * j + 2) ⊆ Ico (m + 0 + 1) (c - k * 0 + 1) := by
    refine union_subset (low_subset (i := 0) hk) fun s hs => ?_
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hs
    have := key j hj
    rw [mem_Ico]
    omega
  have h3 := NNp_sum_sub hs fun s _ => NNp_pp m s 0
  rw [sum_union hd, ← h2] at h3
  have h4 := NNp_add h1 h3
  convert h4 using 1
  simp only [row, low]
  ring

/-- All rows together. -/
lemma sum_low_add_gap_le {m k c : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    (hc : k * m ≤ c) :
    NNp (∑ i ∈ range m, row m k c i - (∑ i ∈ range m, low m k c i +
      ∑ j ∈ (range m).filter (fun j => c < k * j + m),
        boxGF m m (Gap j))) := by
  have h1 := low_add_gap_le_row hk hc
  have h2 : NNp (∑ i ∈ (range m).erase 0, (row m k c i - low m k c i)) :=
    NNp_sum fun i _ => low_le_row hk
  have h0 : 0 ∈ range m := mem_range.mpr hm
  rw [sum_sub_distrib] at h2
  rw [← add_sum_erase _ (row m k c) h0, ← add_sum_erase _ (low m k c) h0]
  convert NNp_add h1 h2 using 1
  ring

/-- The terms with `j < m`. -/
lemma term_lt {m k c : ℕ} {u : ℕ → ℕ → ℤ[X]} (hu : Lemma2 m u) {j : ℕ}
    (hj : j < m) :
    (-1) ^ j * u j (c - k * j) = (-1) ^ j * qb (2 * m) m + row m k c j -
      (-1) ^ j * boxGF m m fun l => c - k * j < l.getD j 0 := by
  by_cases h : c - k * j < m
  · rw [hu.a j _ hj h, row, Ico_eq_empty (by omega), sum_empty]
    ring
  · rw [hu.b j _ hj (not_lt.mp h), boxGF_false, row, mul_add, ← mul_assoc,
      ← pow_add, (Even.add_self j).neg_one_pow]
    · ring
    · intro l hl h1
      obtain ⟨h2, h3, -⟩ := mem_Box.mp hl
      rw [List.getD_eq_getElem l 0 (by omega)] at h1
      have := h3 _ (List.getElem_mem (by omega : j < l.length))
      omega

/-- The terms with `j ≥ m`. -/
lemma term_ge {m k c : ℕ} (hk : 2 ≤ k) {u : ℕ → ℕ → ℤ[X]}
    (hu : Lemma2 m u) {j : ℕ} (hj : m ≤ j) (hc : k * j ≤ c) :
    NNp ((-1) ^ j * u j (c - k * j) - (-1) ^ j * qb (2 * m) m +
      if c - k * j < m then low m k c (c - k * j) else 0) := by
  by_cases h : c - k * j < m
  · have h1 : (c - (c - k * j)) / k = j := by
      rw [Nat.sub_sub_self hc]
      exact Nat.mul_div_cancel_left j (by omega)
    have h2 := NNp_low m k c (c - k * j)
    rw [ite_eq_left h, hu.c j _ h hj]
    simp only [low, h1] at h2 ⊢
    generalize ∑ s ∈ Ico (m + (c - k * j) + 1) (j + 1),
      pp m s (c - k * j) = S at h2 ⊢
    rcases neg_one_pow_eq_or ℤ[X] (j + (c - k * j)) with h3 | h3 <;>
      rw [pow_add] at h3
    · convert NNp_add h2 h2 using 1
      linear_combination S * h3
    · convert NNp_zero using 1
      linear_combination S * h3
  · rw [ite_eq_right h, hu.d j _ hj (not_lt.mp h)]
    simpa using NNp_zero

/-- Different `j` use different rows. -/
lemma sum_low_le {m k c n : ℕ} (hk : 2 ≤ k)
    (hn : ∀ x < n, k * (m + x) ≤ c) :
    NNp (∑ i ∈ range m, low m k c i - ∑ x ∈ range n,
      if c - k * (m + x) < m then low m k c (c - k * (m + x)) else 0) := by
  rw [← sum_filter, ← sum_image (f := low m k c)
    (g := fun x => c - k * (m + x))]
  · refine NNp_sum_sub ?_ fun i _ => NNp_low m k c i
    intro i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (mem_filter.mp hx).2
  · intro x hx y hy h
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx hy h
    have h1 := hn x hx.1
    have h2 := hn y hy.1
    have h3 : k * (m + x) = k * (m + y) := by omega
    have h4 := Nat.eq_of_mul_eq_mul_left (by omega) h3
    omega

/-- **Proposition 4 of `finite.md`.** -/
theorem prop4 {m k c : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) (hc : k * m ≤ c)
    {u : ℕ → ℕ → ℤ[X]} (hu : Lemma2 m u) : NNp (Tc k u c) := by
  have hq : m ≤ c / k := by
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
    exact hc
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show m ≤ c / k + 1 by omega)
  have hj : ∀ x < n, k * (m + x) ≤ c := by
    intro x hx
    rw [mul_comm, ← Nat.le_div_iff_mul_le (by omega)]
    omega
  have h0 : NNp (∑ j ∈ range (m + n), (-1) ^ j * qb (2 * m) m) := by
    rw [← sum_mul, neg_one_geom_sum]
    split_ifs
    · simpa using NNp_zero
    · simpa using NNp_qb _ _
  have h1 := NNp_sum fun x (hx : x ∈ range n) =>
    term_ge hk hu (Nat.le_add_right m x) (hj x (mem_range.mp hx))
  have h2 := sum_low_le hk hj
  have h3 := sum_low_add_gap_le hm hk hc
  have h4 := gap_sub_alt hk hc
  have h5 := sum_congr rfl fun j (hj : j ∈ range m) =>
    term_lt (k := k) (c := c) hu (mem_range.mp hj)
  rw [sum_add_distrib, sum_sub_distrib] at h1
  rw [sum_sub_distrib, sum_add_distrib] at h5
  rw [sum_range_add] at h0
  rw [Tc, hn, sum_range_add, h5]
  convert NNp_add h0 (NNp_add h1 (NNp_add h2 (NNp_add h3 h4))) using 1
  ring

end Copart
