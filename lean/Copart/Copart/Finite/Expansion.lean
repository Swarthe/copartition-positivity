import Copart.Finite.Defs
import Copart.Finite.BoxGF
import Copart.Finite.ExpansionSeries

/-!
# Lemmas 1 and 2 of `finite.md`

The coefficients `uu` of `A_(m,m)`, computed in the fraction field of
`ℤ[Q]`, are the images of the polynomials `uPoly` of Lemma 2
(`map_uPoly`), so the product formula descends to `ℤ[Q]`
(`exists_lemma2`).
-/

open Finset Polynomial

noncomputable section

namespace Copart

open Classical

namespace Expansion

/-- The fraction field of `ℤ[Q]`. -/
abbrev KQ : Type := FractionRing ℤ[X]

/-- The embedding of `ℤ[Q]`. -/
abbrev φ : ℤ[X] →+* KQ := algebraMap ℤ[X] KQ

/-- The image of `Q`. -/
abbrev q : KQ := φ Qv

lemma φ_inj : Function.Injective φ := IsFractionRing.injective ℤ[X] KQ

lemma q_ne_zero : q ≠ 0 := by
  rw [Ne, map_eq_zero_iff φ φ_inj]
  exact Polynomial.X_ne_zero

lemma q_pow_ne_one (i : ℕ) : q ^ (i + 1) ≠ 1 := by
  rw [← map_pow, Ne, map_eq_one_iff φ φ_inj]
  intro h
  have := congrArg Polynomial.natDegree h
  simp at this

lemma br_qb (a b : ℕ) : br q a b = φ (qb a b) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp [qb]
    | succ b => rw [br_eq_zero q (by simp) (by push_cast; omega)]; simp [qb]
  | succ a ih =>
    cases b with
    | zero => simp [qb]
    | succ b =>
      rw [br_pascal' q_ne_zero q_pow_ne_one,
        show ((a + 1 : ℕ) : ℤ) - 1 = a by push_cast; ring, ih, ih, qb, map_add,
        map_mul, map_pow]

lemma br_of_eq {a : ℤ} {a' : ℕ} (b : ℕ) (h : a = a') :
    br q a b = φ (qb a' b) := by rw [h, br_qb]

/-! ### The terms `t(s, j)` -/

variable {m s j l : ℕ}

lemma tt_box (hj : j < m) (hs : s ≤ m) :
    tt q m m s j = φ (boxGF m m fun r => r.getD j 0 = s) := by
  rw [boxGF_row m j s hj hs, tt,
    br_of_eq (a' := m - 1 - j + s) s (by omega),
    br_of_eq (a' := m - s + j) j (by omega), map_mul, map_mul, map_pow]

lemma tt_mid (h1 : m < s) (h2 : s ≤ m + j) : tt q m m s j = 0 := by
  rw [tt, br_eq_zero q (a := m - s + j) (by omega) (by omega), mul_zero]

lemma tt_far (h1 : m ≤ j) (h2 : j < m + s) : tt q m m s j = 0 := by
  rw [tt, br_eq_zero q (a := m - 1 - j + s) (by omega) (by omega), mul_zero,
    zero_mul]

lemma tt_pp (hj : j < m) (hs : m + j + 1 ≤ s) :
    tt q m m s j = (-1) ^ j * φ (pp m s j) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hs
  have h := br_neg q_ne_zero q_pow_ne_one i j
  rw [br_of_eq (a := (i : ℤ) + j) (a' := i + j) j (by push_cast; ring)] at h
  rw [tt, br_of_eq (a' := m - 1 - j + (m + j + 1 + i)) _ (by omega),
    show (m : ℤ) - (m + j + 1 + i : ℕ) + j = -(i + 1) by push_cast; ring, pp,
    show m + j + 1 + i - m - 1 = i + j by omega, map_mul, map_mul, map_pow,
    pow_add _ _ (j * (j + 1) / 2),
    show (m + j + 1 + i) * (j + 1) =
      m + j + 1 + i + m * j + (i + 1 + j) * j by ring, pow_add _ _ (_ * j)]
  linear_combination q ^ (m + j + 1 + i + m * j) *
    φ (qb (m - 1 - j + (m + j + 1 + i)) (m + j + 1 + i)) * h

/-! ### Lemma 2 -/

/-- The four cases of Lemma 2. -/
def uPoly (m j l : ℕ) : ℤ[X] :=
  if j < m then
    if l < m then qb (2 * m) m - boxGF m m fun r => l < r.getD j 0
    else qb (2 * m) m + (-1) ^ j * ∑ s ∈ Ico (m + j + 1) (l + 1), pp m s j
  else
    if l < m then
      qb (2 * m) m + (-1) ^ l * ∑ s ∈ Ico (m + l + 1) (j + 1), pp m s l
    else qb (2 * m) m

lemma lemma2_uPoly (m : ℕ) : Lemma2 m (uPoly m) where
  a j l hj hl := by simp [uPoly, hj, hl]
  b j l hj hl := by simp [uPoly, hj, hl.not_gt]
  c j l hl hj := by simp [uPoly, hl, hj.not_gt]
  d j l hj hl := by simp [uPoly, hj.not_gt, hl.not_gt]

lemma sum_boxGF_eq (m j l : ℕ) :
    ∑ s ∈ range (l + 1), boxGF m m (fun r => r.getD j 0 = s) =
      boxGF m m fun r => r.getD j 0 ≤ l := by
  simp only [boxGF, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : r.getD j 0 ≤ l
  · rw [ite_eq_left h, sum_eq_single (r.getD j 0), ite_eq_left rfl]
    · exact fun s _ hs => ite_eq_right hs.symm
    · exact fun hs => absurd (mem_range.mpr (by omega)) hs
  · rw [ite_eq_right h]
    exact sum_eq_zero fun s hs => ite_eq_right
      (by have := mem_range.mp hs; omega)

lemma boxGF_compl (m j l : ℕ) :
    (boxGF m m fun r => r.getD j 0 ≤ l) =
      qb (2 * m) m - boxGF m m fun r => l < r.getD j 0 := by
  rw [two_mul, ← boxGF_true, eq_sub_iff_add_eq]
  simp only [boxGF, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : r.getD j 0 ≤ l
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), ite_eq_left trivial,
      add_zero]
  · rw [ite_eq_right h, ite_eq_left (not_le.mp h), ite_eq_left trivial,
      zero_add]

lemma uu_a (hj : j < m) (hl : l ≤ m) : uu q m m j l =
    φ (qb (2 * m) m - boxGF m m fun r => l < r.getD j 0) := by
  rw [← boxGF_compl, ← sum_boxGF_eq, map_sum, uu]
  exact sum_congr rfl fun s hs =>
    tt_box hj (by have := mem_range.mp hs; omega)

lemma boxGF_gt (m j : ℕ) : (boxGF m m fun r => m < r.getD j 0) = 0 := by
  simp only [boxGF, sum_filter]
  refine sum_eq_zero fun r hr => ite_eq_right fun h2 => ?_
  obtain ⟨hl, hr⟩ := mem_lenLists.mp (mem_filter.mp hr).1
  by_cases h : j < r.length
  · rw [List.getD_eq_getElem _ _ h] at h2
    have := mem_range.mp (hr _ (List.getElem_mem h))
    omega
  · rw [List.getD_eq_default _ _ (not_lt.mp h)] at h2
    omega

lemma uu_b (hj : j < m) (hl : m ≤ l) : uu q m m j l =
    φ (qb (2 * m) m + (-1) ^ j * ∑ s ∈ Ico (m + j + 1) (l + 1), pp m s j) := by
  induction l, hl using Nat.le_induction with
  | base =>
    rw [uu_a hj le_rfl, boxGF_gt, Ico_eq_empty_of_le (by omega)]
    simp
  | succ l hl ih =>
    rw [uu, sum_range_succ, ← uu, ih]
    by_cases h : l + 1 ≤ m + j
    · rw [tt_mid (by omega) h, Ico_eq_empty_of_le (show l + 1 ≤ _ by omega),
        Ico_eq_empty_of_le (by omega), add_zero]
    · rw [tt_pp hj (by omega),
        sum_Ico_succ_top (show m + j + 1 ≤ l + 1 by omega)]
      simp only [map_add, map_mul, map_pow, map_neg, map_one]
      ring

lemma uu_symm' (m j l : ℕ) : uu q m m j l = uu q m m l j :=
  uu_symm q_ne_zero q_pow_ne_one m m j l

/-- For `j ≥ m` the sum is constant from `l = j - m` on. -/
lemma uu_const (hj : m ≤ j) (hl : j ≤ m + l) (l' : ℕ) :
    uu q m m j (l + l') = uu q m m j l := by
  induction l' with
  | zero => rfl
  | succ l' ih =>
    rw [← add_assoc, uu, sum_range_succ, ← uu, ih, tt_far hj (by omega),
      add_zero]

lemma uu_d (hm : 1 ≤ m) (hj : m ≤ j) (hl : m ≤ l) :
    uu q m m j l = φ (qb (2 * m) m) := by
  induction j using Nat.strong_induction_on generalizing l with
  | _ j ih =>
    obtain rfl | hlt := hj.eq_or_lt
    · have h := uu_const (m := m) (l := 0) le_rfl le_rfl l
      rw [zero_add] at h
      rw [h, uu, sum_range_one, tt,
        br_of_eq (a' := 2 * m) m (by push_cast; ring)]
      simp
    · by_cases h : l < j
      · rw [uu_symm']
        exact ih l h hl hj
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le
          (show m + i ≤ l by omega)
        rw [uu_const hj (by omega), uu_symm']
        exact ih (m + i) (by omega) (by omega) hj

lemma map_uPoly (hm : 1 ≤ m) (j l : ℕ) : φ (uPoly m j l) = uu q m m j l := by
  rw [uPoly]
  split_ifs with h1 h2 h2
  · exact (uu_a h1 h2.le).symm
  · exact (uu_b h1 (not_lt.mp h2)).symm
  · rw [uu_symm']
    exact (uu_b h2 (not_lt.mp h1)).symm
  · exact (uu_d hm (not_lt.mp h1) (not_lt.mp h2)).symm

end Expansion

open Expansion

/-- Lemmas 1 and 2 of `finite.md`: the coefficients of `A_(m,m)`. -/
theorem exists_lemma2 (m : ℕ) (hm : 1 ≤ m) : ∃ u, Lemma2 m u ∧
    ∀ k, 1 ≤ k → PowerSeries.mk (Tc k u) * denF k m m = numF k (2 * m) := by
  refine ⟨uPoly m, lemma2_uPoly m, fun k hk => ?_⟩
  apply PowerSeries.map_injective φ φ_inj
  have h : PowerSeries.map φ (PowerSeries.mk (Tc k (uPoly m))) =
      ser k (uu q m m) := by
    ext c
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, Tc, ser, map_sum,
      map_mul, map_pow, map_neg, map_one, map_uPoly hm]
  have := ser_uu q_ne_zero q_pow_ne_one hk m m
  rw [map_mul, h, denF, numF, two_mul]
  simpa only [map_mul, map_prod, map_add, map_sub, map_one, map_pow,
    PowerSeries.map_C, PowerSeries.map_X] using this

end Copart
