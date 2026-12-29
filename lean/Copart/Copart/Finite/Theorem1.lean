import Copart.Finite.Expansion
import Copart.Finite.Prop6
import Copart.Finite.Tail

/-!
# Theorem 1 of `finite.md`

`finite_theorem1`: for `k ≥ 1` and `n ≤ m`, the quotient
`numF k (n + m) / denF k n m` has non-negative coefficients. The case
`n < m` is reduced to `n = m`; there `k = 1` and `m = 0` are direct, and
Propositions 4 and 6 give the rest.
-/

open Finset Polynomial

noncomputable section

namespace Copart

open Classical

/-- The series over `ℤ[Q]` with non-negative coefficients. -/
def nnSer : Subsemiring (PowerSeries ℤ[X]) where
  carrier := {F | ∀ c, PowerSeries.coeff c F ∈ nnSub}
  zero_mem' c := by simp
  one_mem' c := by
    rw [PowerSeries.coeff_one]
    split_ifs <;> simp
  add_mem' {f g} hf hg c := by
    rw [map_add]
    exact add_mem (hf c) (hg c)
  mul_mem' {f g} hf hg c := by
    rw [PowerSeries.coeff_mul]
    exact sum_mem fun p _ => mul_mem (hf _) (hg _)

lemma X_mem_nnSer : (PowerSeries.X : PowerSeries ℤ[X]) ∈ nnSer := fun c => by
  rw [PowerSeries.coeff_X]
  split_ifs <;> simp

lemma C_mem_nnSer (i : ℕ) : PowerSeries.C (Qv ^ i) ∈ nnSer := fun c => by
  rw [PowerSeries.coeff_C]
  split_ifs
  · exact pow_mem Qv_mem i
  · exact zero_mem _

lemma numF_mem (k r : ℕ) : numF k r ∈ nnSer :=
  prod_mem fun _ _ => add_mem (one_mem _)
    (mul_mem (C_mem_nnSer _) (pow_mem X_mem_nnSer _))

/-- `1 / (1 - f)` is non-negative if `f` is, for `f` without constant
term. -/
lemma exists_geom {f : PowerSeries ℤ[X]} (hf : f ∈ nnSer)
    (h0 : PowerSeries.constantCoeff f = 0) : ∃ g ∈ nnSer, g * (1 - f) = 1 := by
  have h1 : PowerSeries.constantCoeff (1 - f) = ((1 : ℤ[X]ˣ) : ℤ[X]) := by
    simp [h0]
  refine ⟨PowerSeries.invOfUnit (1 - f) 1, ?_,
    PowerSeries.invOfUnit_mul _ _ h1⟩
  have hg := PowerSeries.invOfUnit_mul (1 - f) 1 h1
  generalize PowerSeries.invOfUnit (1 - f) 1 = g at hg
  have hg' : g = 1 + f * g := by linear_combination hg
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    rw [hg', map_add, PowerSeries.coeff_mul]
    refine add_mem (nnSer.one_mem c) (sum_mem fun p hp => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases Nat.eq_zero_or_pos p.1 with h | h
    · rw [h, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, zero_mul]
      exact zero_mem _
    · exact mul_mem (hf _) (ih _ (by omega))

lemma constantCoeff_denF {k : ℕ} (hk : 1 ≤ k) (n m : ℕ) :
    PowerSeries.constantCoeff (denF k n m) = 1 := by
  simp [denF, map_prod, Nat.ne_of_gt hk]

lemma denF_ne_zero {k : ℕ} (hk : 1 ≤ k) (n m : ℕ) : denF k n m ≠ 0 := by
  intro h
  have := constantCoeff_denF hk n m
  simp [h] at this

/-- The quotient exists and is non-negative. -/
def Good (k n m : ℕ) : Prop :=
  ∃ F ∈ nnSer, F * denF k n m = numF k (n + m)

lemma good_zero {k : ℕ} (hk : 1 ≤ k) : Good k 0 0 := by
  obtain ⟨g, hg, h⟩ := exists_geom
    (f := (PowerSeries.X : PowerSeries ℤ[X]) ^ (2 * k))
    (pow_mem X_mem_nnSer _) (by simp [Nat.ne_of_gt hk])
  refine ⟨g * ∑ i ∈ range k, PowerSeries.X ^ i,
    mul_mem hg (sum_mem fun i _ => pow_mem X_mem_nnSer i), ?_⟩
  have h2 := geom_sum_mul (PowerSeries.X : PowerSeries ℤ[X]) k
  simp only [denF, numF, zero_add, Finset.prod_range_one, pow_zero, map_one,
    one_mul, Finset.prod_range_zero, add_zero]
  rw [mul_comm 2 k, pow_mul] at h
  linear_combination h - g * (1 + PowerSeries.X ^ k) * h2

lemma good_one (m : ℕ) : Good 1 m m := by
  have h : ∀ r : ℕ, ∃ g ∈ nnSer, g * ∏ i ∈ range r,
      ((1 + PowerSeries.C (Qv ^ i) * PowerSeries.X ^ 1) *
        (1 - PowerSeries.C (Qv ^ i) * PowerSeries.X)) = 1 := by
    intro r
    induction r with
    | zero => exact ⟨1, one_mem _, by simp⟩
    | succ r ih =>
      obtain ⟨g, hg, h⟩ := ih
      obtain ⟨g', hg', h'⟩ := exists_geom
        (f := (PowerSeries.C (Qv ^ r) * PowerSeries.X) ^ 2)
        (pow_mem (mul_mem (C_mem_nnSer r) X_mem_nnSer) 2) (by simp)
      refine ⟨g * g', mul_mem hg hg', ?_⟩
      rw [Finset.prod_range_succ]
      linear_combination h + g * (∏ i ∈ range r,
        ((1 + PowerSeries.C (Qv ^ i) * PowerSeries.X ^ 1) *
          (1 - PowerSeries.C (Qv ^ i) * PowerSeries.X))) * h'
  obtain ⟨g, hg, h⟩ := h (m + 1)
  refine ⟨g * numF 1 (m + m), mul_mem hg (numF_mem 1 _), ?_⟩
  rw [Finset.prod_mul_distrib] at h
  rw [denF]
  linear_combination numF 1 (m + m) * h

lemma good_diag {k : ℕ} (hk : 1 ≤ k) (m : ℕ) : Good k m m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact good_zero hk
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · exact good_one m
  obtain ⟨u, hu, h⟩ := exists_lemma2 m hm
  refine ⟨PowerSeries.mk (Tc k u), fun c => ?_, by rw [h k hk, two_mul]⟩
  rw [PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge c (k * m) with hc | hc
  · exact prop6 hm hk hc hu
  · exact prop4 hm hk2 hc hu

lemma good {k n m : ℕ} (hk : 1 ≤ k) (hnm : n ≤ m) : Good k n m := by
  induction m, hnm using Nat.le_induction with
  | base => exact good_diag hk n
  | succ m _ ih =>
    obtain ⟨F, hF, h⟩ := ih
    obtain ⟨g, hg, h'⟩ := exists_geom
      (f := PowerSeries.C (Qv ^ (m + 1)) * PowerSeries.X)
      (mul_mem (C_mem_nnSer _) X_mem_nnSer) (by simp)
    refine ⟨F * g * (1 + PowerSeries.C (Qv ^ (n + m + 1)) *
      PowerSeries.X ^ (k + 1)), mul_mem (mul_mem hF hg) (add_mem (one_mem _)
        (mul_mem (C_mem_nnSer _) (pow_mem X_mem_nnSer _))), ?_⟩
    have e1 : denF k n (m + 1) = denF k n m *
        (1 - PowerSeries.C (Qv ^ (m + 1)) * PowerSeries.X) := by
      rw [denF, denF, Finset.prod_range_succ _ (m + 1), mul_assoc]
    have e2 : numF k (n + (m + 1)) = numF k (n + m) *
        (1 + PowerSeries.C (Qv ^ (n + m + 1)) * PowerSeries.X ^ (k + 1)) :=
      Finset.prod_range_succ _ _
    rw [e1, e2, ← h]
    linear_combination F * denF k n m *
      (1 + PowerSeries.C (Qv ^ (n + m + 1)) * PowerSeries.X ^ (k + 1)) * h'

/-- **Theorem 1 of `finite.md`.** -/
theorem finite_theorem1 {k n m : ℕ} (hk : 1 ≤ k) (hnm : n ≤ m)
    (F : PowerSeries ℤ[X]) (hF : F * denF k n m = numF k (n + m)) (c : ℕ) :
    NNp (PowerSeries.coeff c F) := by
  obtain ⟨F', hF', h⟩ := good hk hnm
  rw [mul_right_cancel₀ (denF_ne_zero hk n m) (hF.trans h.symm)]
  exact hF' c

end Copart
