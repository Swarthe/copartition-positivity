import Mathlib

/-!
# Generalised `Q`-brackets and the coefficients of `A_(n,m)`

Section 1 of `finite.md`, over a field `K` with an element `Q` that is
neither zero nor a root of unity. `br Q a b` is `[a, b]` for `a : ℤ`,
`tt` is `t_(n,m)(s, j)` and `uu Q n m j l = ∑_(s ≤ l) t_(n,m)(s, j)`, for
`n m : ℤ`. The two Pascal rules give the recurrences `uu_Y` and `uu_Z`,
which replace the polynomial argument of Lemma 1 and also give the symmetry
`uu_symm`.
-/

open Finset

noncomputable section

namespace Copart.Expansion

variable {K : Type*} [Field K]

/-- `[a, b]` for an integer `a`. -/
def br (Q : K) (a : ℤ) (b : ℕ) : K :=
  ∏ i ∈ range b, (1 - Q ^ (a - i)) / (1 - Q ^ (i + 1))

@[simp] lemma br_zero (Q : K) (a : ℤ) : br Q a 0 = 1 := by simp [br]

lemma br_succ (Q : K) (a : ℤ) (b : ℕ) :
    br Q a (b + 1) = br Q a b * ((1 - Q ^ (a - b)) / (1 - Q ^ (b + 1))) :=
  prod_range_succ _ _

lemma br_eq_zero (Q : K) {a : ℤ} {b : ℕ} (h0 : 0 ≤ a) (h : a < b) :
    br Q a b = 0 := by
  refine prod_eq_zero (i := a.toNat) (mem_range.mpr (by omega)) ?_
  rw [Int.toNat_of_nonneg h0]
  simp

variable {Q : K}

lemma one_sub_ne (hQ : ∀ i : ℕ, Q ^ (i + 1) ≠ 1) (i : ℕ) :
    1 - Q ^ (i + 1) ≠ 0 := sub_ne_zero.mpr (hQ i).symm

lemma br_succ' (hQ : ∀ i : ℕ, Q ^ (i + 1) ≠ 1) (a : ℤ) (b : ℕ) :
    br Q a (b + 1) = (1 - Q ^ a) / (1 - Q ^ (b + 1)) * br Q (a - 1) b := by
  induction b with
  | zero => simp [br]
  | succ b ih =>
    rw [br_succ, ih, br_succ Q (a - 1) b]
    have h1 := one_sub_ne hQ b
    have h2 := one_sub_ne hQ (b + 1)
    rw [show a - 1 - (b : ℤ) = a - ((b + 1 : ℕ) : ℤ) by push_cast; ring]
    field_simp

/-- First Pascal rule. -/
lemma br_pascal (hQ0 : Q ≠ 0) (hQ : ∀ i : ℕ, Q ^ (i + 1) ≠ 1) (a : ℤ)
    (b : ℕ) : br Q a (b + 1) =
      br Q (a - 1) (b + 1) + Q ^ (a - 1 - b) * br Q (a - 1) b := by
  rw [br_succ' hQ, br_succ]
  have h1 := one_sub_ne hQ b
  have h2 : Q ^ a = Q ^ (a - 1 - b) * Q ^ (b + 1) := by
    rw [← zpow_natCast, ← zpow_add₀ hQ0]
    congr 1
    push_cast
    ring
  rw [h2]
  field_simp
  ring

/-- Second Pascal rule. -/
lemma br_pascal' (hQ0 : Q ≠ 0) (hQ : ∀ i : ℕ, Q ^ (i + 1) ≠ 1) (a : ℤ)
    (b : ℕ) : br Q a (b + 1) =
      br Q (a - 1) b + Q ^ (b + 1) * br Q (a - 1) (b + 1) := by
  rw [br_succ' hQ, br_succ]
  have h1 := one_sub_ne hQ b
  have h2 : Q ^ a = Q ^ (a - 1 - b) * Q ^ (b + 1) := by
    rw [← zpow_natCast, ← zpow_add₀ hQ0]
    congr 1
    push_cast
    ring
  rw [h2]
  field_simp
  ring

/-- Brackets with a negative top. -/
lemma br_neg (hQ0 : Q ≠ 0) (hQ : ∀ i : ℕ, Q ^ (i + 1) ≠ 1) (i j : ℕ) :
    Q ^ ((i + 1 + j) * j) * br Q (-(i + 1)) j =
      (-1) ^ j * Q ^ (j * (j + 1) / 2) * br Q (i + j) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : (j + 1) * (j + 1 + 1) / 2 = j * (j + 1) / 2 + (j + 1) := by
      rw [show (j + 1) * (j + 1 + 1) = j * (j + 1) + (j + 1) * 2 by ring,
        Nat.add_mul_div_right _ _ (by norm_num)]
    have h1 := one_sub_ne hQ j
    have h2 : Q ^ (-(i + 1 : ℤ) - j) = (Q ^ (i + 1 + j))⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg]
      congr 1
      push_cast
      ring
    have h3 : Q ^ ((i : ℤ) + (j + 1 : ℕ)) = Q ^ (i + 1 + j) := by
      rw [← zpow_natCast]
      congr 1
      push_cast
      ring
    have h4 : Q ^ (i + 1 + j) ≠ 0 := pow_ne_zero _ hQ0
    rw [br_succ, br_succ' hQ, e, h2, h3,
      show (i : ℤ) + (j + 1 : ℕ) - 1 = i + j by push_cast; ring,
      show (i + 1 + (j + 1)) * (j + 1) =
        (i + 1 + j) * j + (i + 1 + j) + (j + 1) by ring]
    have h5 : (1 - (Q ^ (i + 1 + j))⁻¹) * Q ^ (i + 1 + j) =
        -(1 - Q ^ (i + 1 + j)) := by
      field_simp
      ring
    calc _ = (Q ^ ((i + 1 + j) * j) * br Q (-(i + 1)) j) *
          ((1 - (Q ^ (i + 1 + j))⁻¹) * Q ^ (i + 1 + j)) *
          Q ^ (j + 1) / (1 - Q ^ (j + 1)) := by rw [pow_add, pow_add]; ring
      _ = _ := by rw [ih, h5, pow_add _ _ (j + 1), pow_succ (-1 : K)]; ring

/-! ### The terms and their sums -/

/-- `t_(n,m)(s, j)`. -/
def tt (Q : K) (n m : ℤ) (s j : ℕ) : K :=
  Q ^ (s * (j + 1)) * br Q (m - 1 - j + s) s * br Q (n - s + j) j

/-- `(-1)^j` times the coefficient of `y^j z^l` in `A_(n,m)`. -/
def uu (Q : K) (n m : ℤ) (j l : ℕ) : K := ∑ s ∈ range (l + 1), tt Q n m s j

/-- Shift in the first index. -/
def Sj (f : ℕ → ℕ → K) : ℕ → ℕ → K
  | 0, _ => 0
  | j + 1, l => f j l

/-- Shift in the second index. -/
def Sl (f : ℕ → ℕ → K) : ℕ → ℕ → K
  | _, 0 => 0
  | j, l + 1 => f j l

lemma tt_rec1 (hQ0 : Q ≠ 0) (hQ : ∀ i : ℕ, Q ^ (i + 1) ≠ 1) (n m : ℤ)
    (s j : ℕ) : tt Q n m (s + 1) j =
      tt Q n (m - 1) (s + 1) j + Q ^ m * tt Q (n - 1) m s j := by
  have h : Q ^ ((s + 1) * (j + 1)) * Q ^ (m - 1 - j) =
      Q ^ m * Q ^ (s * (j + 1)) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hQ0, ← zpow_add₀ hQ0]
    congr 1
    push_cast
    ring
  rw [tt, tt, tt, br_pascal hQ0 hQ (m - 1 - j + (s + 1 : ℕ)) s,
    show m - 1 - j + (s + 1 : ℕ) - 1 = m - 1 - j + s by push_cast; ring,
    show m - 1 - j + s - (s : ℤ) = m - 1 - j by ring,
    show m - 1 - 1 - j + (s + 1 : ℕ) = m - 1 - j + s by push_cast; ring,
    show n - (s + 1 : ℕ) + j = n - 1 - s + j by push_cast; ring]
  linear_combination br Q (m - 1 - j + s) s * br Q (n - 1 - s + j) j * h

lemma tt_rec2 (hQ0 : Q ≠ 0) (hQ : ∀ i : ℕ, Q ^ (i + 1) ≠ 1) (n m : ℤ)
    (s j : ℕ) : tt Q n m s (j + 1) =
      tt Q (n - 1) m s (j + 1) + Q ^ n * tt Q n (m - 1) s j := by
  have h : Q ^ (s * (j + 1 + 1)) * Q ^ (n - s) =
      Q ^ n * Q ^ (s * (j + 1)) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hQ0, ← zpow_add₀ hQ0]
    congr 1
    push_cast
    ring
  rw [tt, tt, tt, br_pascal hQ0 hQ (n - s + (j + 1 : ℕ)) j,
    show n - s + (j + 1 : ℕ) - 1 = n - s + j by push_cast; ring,
    show n - s + j - (j : ℤ) = n - s by ring,
    show n - 1 - s + (j + 1 : ℕ) = n - s + j by push_cast; ring,
    show m - 1 - (j + 1 : ℕ) + s = m - 1 - 1 - j + s by push_cast; ring]
  linear_combination br Q (m - 1 - 1 - j + s) s * br Q (n - s + j) j * h

lemma uu_rec1 (hQ0 : Q ≠ 0) (hQ : ∀ i : ℕ, Q ^ (i + 1) ≠ 1) (n m : ℤ)
    (j l : ℕ) : uu Q n m j l =
      uu Q n (m - 1) j l + Q ^ m * Sl (uu Q (n - 1) m) j l := by
  have h0 : tt Q n m 0 j = tt Q n (m - 1) 0 j := by simp [tt]
  cases l with
  | zero => simp [uu, Sl, h0]
  | succ l =>
    rw [uu, uu, sum_range_succ', sum_range_succ' _ (l + 1), h0]
    simp only [tt_rec1 hQ0 hQ n m, sum_add_distrib, Sl, uu, mul_sum]
    ring

lemma uu_rec2 (hQ0 : Q ≠ 0) (hQ : ∀ i : ℕ, Q ^ (i + 1) ≠ 1) (n m : ℤ)
    (j l : ℕ) : uu Q n m j l =
      uu Q (n - 1) m j l + Q ^ n * Sj (uu Q n (m - 1)) j l := by
  cases j with
  | zero => simp [uu, Sj, tt]
  | succ j =>
    simp only [uu, tt_rec2 hQ0 hQ n m, sum_add_distrib, Sj, mul_sum]

/-- `(1 + y Q^n) A_(n,m) = (1 + y z Q^(n+m)) A_(n-1,m)`. -/
lemma uu_Y (hQ0 : Q ≠ 0) (hQ : ∀ i : ℕ, Q ^ (i + 1) ≠ 1) (n m : ℤ)
    (j l : ℕ) : uu Q n m j l - Q ^ n * Sj (uu Q n m) j l =
      uu Q (n - 1) m j l - Q ^ (n + m) * Sj (Sl (uu Q (n - 1) m)) j l := by
  rw [uu_rec2 hQ0 hQ n m j l, zpow_add₀ hQ0]
  cases j with
  | zero => simp [Sj]
  | succ j =>
    simp only [Sj]
    rw [uu_rec1 hQ0 hQ n m j l]
    ring

/-- `(1 - z Q^m) A_(n,m) = (1 + y z Q^(n+m)) A_(n,m-1)`. -/
lemma uu_Z (hQ0 : Q ≠ 0) (hQ : ∀ i : ℕ, Q ^ (i + 1) ≠ 1) (n m : ℤ)
    (j l : ℕ) : uu Q n m j l - Q ^ m * Sl (uu Q n m) j l =
      uu Q n (m - 1) j l - Q ^ (n + m) * Sj (Sl (uu Q n (m - 1))) j l := by
  rw [uu_rec1 hQ0 hQ n m j l, zpow_add₀ hQ0]
  cases l with
  | zero => cases j <;> simp [Sj, Sl]
  | succ l =>
    simp only [Sl]
    rw [uu_rec2 hQ0 hQ n m j l]
    cases j <;> simp only [Sj, Sl] <;> ring

lemma br_self (hQ : ∀ i : ℕ, Q ^ (i + 1) ≠ 1) (j : ℕ) : br Q j j = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [br_succ' hQ, show ((j + 1 : ℕ) : ℤ) - 1 = j by push_cast; ring, ih,
      zpow_natCast, mul_one, div_self (one_sub_ne hQ j)]

lemma uu_zero (hQ : ∀ i : ℕ, Q ^ (i + 1) ≠ 1) (j l : ℕ) : uu Q 0 0 j l = 1 := by
  rw [uu, sum_range_succ', sum_eq_zero, zero_add]
  · rw [tt]
    simp only [zero_mul, pow_zero, br_zero, mul_one, one_mul, Nat.cast_zero,
      sub_zero, zero_add]
    exact br_self hQ j
  · intro s _
    rw [tt]
    by_cases h : s + 1 ≤ j
    · rw [br_eq_zero Q (a := 0 - (s + 1 : ℕ) + j) (by omega) (by omega),
        mul_zero]
    · rw [br_eq_zero Q (a := 0 - 1 - j + (s + 1 : ℕ)) (by omega) (by omega),
        mul_zero, zero_mul]

lemma eq_of_Sj {f g : ℕ → ℕ → K} (a : K)
    (h : ∀ j l, f j l - a * Sj f j l = g j l - a * Sj g j l) (j l : ℕ) :
    f j l = g j l := by
  induction j with
  | zero => simpa [Sj] using h 0 l
  | succ j ih =>
    have := h (j + 1) l
    simp only [Sj, ih] at this
    exact sub_left_inj.mp this

lemma Sl_swap (f : ℕ → ℕ → K) (j l : ℕ) :
    Sl f l j = Sj (fun j l => f l j) j l := by cases j <;> rfl

lemma SS_swap (f : ℕ → ℕ → K) (j l : ℕ) :
    Sj (Sl f) l j = Sj (Sl fun j l => f l j) j l := by
  cases j <;> cases l <;> rfl

lemma uu_symm_step (hQ0 : Q ≠ 0) (hQ : ∀ i : ℕ, Q ^ (i + 1) ≠ 1) (n m : ℤ)
    (h : ∀ j l, uu Q (n - 1) m j l = uu Q m (n - 1) l j) (j l : ℕ) :
    uu Q n m j l = uu Q m n l j := by
  refine eq_of_Sj (g := fun j l => uu Q m n l j) (Q ^ n) (fun j l => ?_) j l
  have e : uu Q (n - 1) m = fun j l => uu Q m (n - 1) l j := by
    ext j l
    exact h j l
  rw [uu_Y hQ0 hQ, ← Sl_swap (uu Q m n), uu_Z hQ0 hQ, SS_swap, e, add_comm n m]

/-- `A_(n,m)(y, z) = A_(m,n)(-z, -y)`. -/
lemma uu_symm (hQ0 : Q ≠ 0) (hQ : ∀ i : ℕ, Q ^ (i + 1) ≠ 1) (n m : ℕ)
    (j l : ℕ) : uu Q n m j l = uu Q m n l j := by
  have h0 : ∀ m : ℕ, ∀ j l, uu Q m 0 j l = uu Q 0 m l j := by
    intro m
    induction m with
    | zero => intro j l; simp [uu_zero hQ]
    | succ m ih =>
      refine uu_symm_step hQ0 hQ _ _ fun j l => ?_
      simpa using ih j l
  induction n generalizing j l with
  | zero => exact (h0 m l j).symm
  | succ n ih =>
    refine uu_symm_step hQ0 hQ _ _ (fun j l => ?_) j l
    simpa using ih j l

end Copart.Expansion
