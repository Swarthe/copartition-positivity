import Copart.Finite.ExpansionBr

/-!
# The series `A_(n,m)` at `y = z^k`

`ser k f = ∑_(j,l) (-1)^j f(j, l) z^(k j + l)`. The recurrences `uu_Y` and
`uu_Z` turn into the product formula `ser_uu`.
-/

open Finset

noncomputable section

namespace Copart.Expansion

variable {K : Type*} [Field K]

/-- `∑_(j,l) (-1)^j f(j, l) z^(k j + l)`. -/
def ser (k : ℕ) (f : ℕ → ℕ → K) : PowerSeries K :=
  PowerSeries.mk fun c => ∑ j ∈ range (c / k + 1), (-1) ^ j * f j (c - k * j)

lemma coeff_ser {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℕ → K) {c B : ℕ} (hB : c < B) :
    PowerSeries.coeff c (ser k f) =
      ∑ j ∈ range B, if k * j ≤ c then (-1) ^ j * f j (c - k * j) else 0 := by
  rw [ser, PowerSeries.coeff_mk, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  have h : j < c / k + 1 ↔ k * j ≤ c := by
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega), mul_comm]
  simp only [mem_range, mem_filter, h]
  refine ⟨fun h1 => ⟨?_, h1⟩, fun h1 => h1.2⟩
  have := Nat.le_mul_of_pos_left j (show 0 < k by omega)
  omega

lemma ser_sub (k : ℕ) (f g : ℕ → ℕ → K) (a : K) :
    ser k (fun j l => f j l - a * g j l) =
      ser k f - PowerSeries.C a * ser k g := by
  ext c
  simp only [ser, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
    mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma ser_Sl {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℕ → K) :
    ser k (Sl f) = PowerSeries.X * ser k f := by
  ext c
  cases c with
  | zero => simp [ser, Sl]
  | succ c =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_ser hk _ (Nat.lt_succ_self _),
      coeff_ser hk f (show c < c + 2 by omega)]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : k * j ≤ c
    · rw [ite_eq_left h, ite_eq_left (by omega),
        show c + 1 - k * j = c - k * j + 1 by omega]
      rfl
    · rw [ite_eq_right h]
      split_ifs with h1
      · rw [show c + 1 - k * j = 0 by omega]
        simp [Sl]
      · rfl

lemma ser_Sj {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℕ → K) :
    ser k (Sj f) = -(PowerSeries.X ^ k * ser k f) := by
  ext c
  rw [coeff_ser hk _ (show c < c + 1 + 1 by omega), sum_range_succ', map_neg,
    PowerSeries.coeff_X_pow_mul']
  simp only [Sj, mul_zero, ite_self, add_zero]
  by_cases h : k ≤ c
  · rw [ite_eq_left h, coeff_ser hk f (show c - k < c + 1 by omega),
      ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h1 : k * j ≤ c - k
    · rw [ite_eq_left h1, ite_eq_left (by rw [mul_add]; omega),
        show c - k * (j + 1) = c - k - k * j by rw [mul_add]; omega]
      ring
    · rw [ite_eq_right h1, ite_eq_right (by rw [mul_add]; omega), neg_zero]
  · rw [ite_eq_right h, neg_zero]
    exact sum_eq_zero fun j _ => ite_eq_right (by rw [mul_add]; omega)

lemma ser_one {k : ℕ} (hk : 1 ≤ k) :
    ser k (fun _ _ => (1 : K)) *
      ((1 + PowerSeries.X ^ k) * (1 - PowerSeries.X)) = 1 := by
  have h1 : ser k (fun _ _ => (1 : K)) * (1 - PowerSeries.X) =
      ser k (fun _ l => if l = 0 then 1 else 0) := by
    have := ser_sub k (fun _ _ => (1 : K)) (Sl fun _ _ => 1) 1
    rw [ser_Sl hk, map_one, one_mul] at this
    rw [mul_sub, mul_one, mul_comm _ PowerSeries.X, ← this]
    congr 1
    ext j l
    cases l <;> simp [Sl]
  have h2 : ser k (fun _ l => if l = 0 then (1 : K) else 0) *
      (1 + PowerSeries.X ^ k) =
      ser k (fun j l => if j = 0 ∧ l = 0 then 1 else 0) := by
    have := ser_sub k (fun _ l => if l = 0 then (1 : K) else 0)
      (Sj fun _ l => if l = 0 then 1 else 0) 1
    rw [ser_Sj hk, map_one, one_mul, sub_neg_eq_add] at this
    rw [mul_add, mul_one, mul_comm _ (PowerSeries.X ^ k), ← this]
    congr 1
    ext j l
    cases j <;> simp [Sj]
  rw [mul_comm (1 + _), ← mul_assoc, h1, h2]
  ext c
  rw [coeff_ser hk _ (Nat.lt_succ_self c), sum_range_succ',
    PowerSeries.coeff_one]
  simp

variable {Q : K}

lemma ser_Y (hQ0 : Q ≠ 0) (hQ : ∀ i : ℕ, Q ^ (i + 1) ≠ 1) {k : ℕ}
    (hk : 1 ≤ k) (n m : ℕ) :
    ser k (uu Q (n + 1 : ℕ) m) *
        (1 + PowerSeries.C (Q ^ (n + 1)) * PowerSeries.X ^ k) =
      ser k (uu Q n m) *
        (1 + PowerSeries.C (Q ^ (n + m + 1)) * PowerSeries.X ^ (k + 1)) := by
  have h : (fun j l => uu Q (n + 1 : ℕ) m j l -
      Q ^ (n + 1) * Sj (uu Q (n + 1 : ℕ) m) j l) = fun j l =>
      uu Q n m j l - Q ^ (n + m + 1) * Sj (Sl (uu Q n m)) j l := by
    ext j l
    have := uu_Y hQ0 hQ (n + 1 : ℕ) m j l
    rw [← Nat.cast_add, zpow_natCast, zpow_natCast,
      show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring] at this
    rw [this, show n + 1 + m = n + m + 1 by ring]
  have h' := congrArg (ser k) h
  rw [ser_sub, ser_sub, ser_Sj hk, ser_Sj hk, ser_Sl hk] at h'
  linear_combination h'

lemma ser_Z (hQ0 : Q ≠ 0) (hQ : ∀ i : ℕ, Q ^ (i + 1) ≠ 1) {k : ℕ}
    (hk : 1 ≤ k) (n m : ℕ) :
    ser k (uu Q n (m + 1 : ℕ)) *
        (1 - PowerSeries.C (Q ^ (m + 1)) * PowerSeries.X) =
      ser k (uu Q n m) *
        (1 + PowerSeries.C (Q ^ (n + m + 1)) * PowerSeries.X ^ (k + 1)) := by
  have h : (fun j l => uu Q n (m + 1 : ℕ) j l -
      Q ^ (m + 1) * Sl (uu Q n (m + 1 : ℕ)) j l) = fun j l =>
      uu Q n m j l - Q ^ (n + m + 1) * Sj (Sl (uu Q n m)) j l := by
    ext j l
    have := uu_Z hQ0 hQ n (m + 1 : ℕ) j l
    rw [← Nat.cast_add, zpow_natCast, zpow_natCast,
      show ((m + 1 : ℕ) : ℤ) - 1 = m by push_cast; ring] at this
    rw [this, add_assoc]
  have h' := congrArg (ser k) h
  rw [ser_sub, ser_sub, ser_Sl hk, ser_Sj hk, ser_Sl hk] at h'
  linear_combination h'

/-- The product formula for `A_(n,m)` at `y = z^k`. -/
theorem ser_uu (hQ0 : Q ≠ 0) (hQ : ∀ i : ℕ, Q ^ (i + 1) ≠ 1) {k : ℕ}
    (hk : 1 ≤ k) (n m : ℕ) :
    ser k (uu Q n m) *
      ((∏ i ∈ range (n + 1),
          (1 + PowerSeries.C (Q ^ i) * PowerSeries.X ^ k)) *
        ∏ i ∈ range (m + 1), (1 - PowerSeries.C (Q ^ i) * PowerSeries.X)) =
      ∏ i ∈ range (n + m),
        (1 + PowerSeries.C (Q ^ (i + 1)) * PowerSeries.X ^ (k + 1)) := by
  induction m with
  | zero =>
    induction n with
    | zero =>
      have h : uu Q (0 : ℕ) (0 : ℕ) = fun _ _ => 1 := by
        ext j l
        exact uu_zero hQ j l
      rw [h]
      simpa using ser_one (K := K) hk
    | succ n ih =>
      rw [prod_range_succ _ (n + 1), show n + 1 + 0 = n + 0 + 1 by ring,
        prod_range_succ (fun i => 1 + PowerSeries.C (Q ^ (i + 1)) *
          PowerSeries.X ^ (k + 1)) (n + 0), ← ih]
      linear_combination (∏ i ∈ range (n + 1),
          (1 + PowerSeries.C (Q ^ i) * PowerSeries.X ^ k)) *
        (∏ i ∈ range (0 + 1), (1 - PowerSeries.C (Q ^ i) * PowerSeries.X)) *
        ser_Y hQ0 hQ hk n 0
  | succ m ih =>
    rw [prod_range_succ _ (m + 1), ← add_assoc, prod_range_succ _ (n + m), ← ih]
    linear_combination (∏ i ∈ range (n + 1),
        (1 + PowerSeries.C (Q ^ i) * PowerSeries.X ^ k)) *
      (∏ i ∈ range (m + 1), (1 - PowerSeries.C (Q ^ i) * PowerSeries.X)) *
      ser_Z hQ0 hQ hk n m

end Copart.Expansion
