import Mathlib

/-!
# Infinite sums and products in `ℤ⟦X⟧`

Tools for the q-series identity of `proof.md`, Section 1. Throughout,
`Q` is a power series with zero constant coefficient.

* `Phi Q u = ∑' n, Q ^ n * u n`.
* `Poch Q w N = ∏_{j < N} (1 - w Q^j)` and its limit `PochInf Q w`.
* `NNs f`: all coefficients of `f` are non-negative.
-/

open PowerSeries Filter Topology Finset
open scoped PowerSeries.WithPiTopology

noncomputable section

namespace Copart

variable {Q : ℤ⟦X⟧}

lemma coeff_pow_mul (hQ : constantCoeff Q = 0) (w : ℤ⟦X⟧) {d n : ℕ}
    (h : d < n) : coeff d (Q ^ n * w) = 0 :=
  X_pow_dvd_iff.mp
    ((pow_dvd_pow_of_dvd (X_dvd_iff.mpr hQ) n).mul_right w) d h

lemma coeff_mul_pow (hQ : constantCoeff Q = 0) (w : ℤ⟦X⟧) {d n : ℕ}
    (h : d < n) : coeff d (w * Q ^ n) = 0 := by
  rw [mul_comm]
  exact coeff_pow_mul hQ w h

/-- A family is summable if each coefficient vanishes for all but
finitely many members. -/
lemma summable_of_coeff {ι : Type*} (f : ι → ℤ⟦X⟧)
    (h : ∀ d, {i | coeff d (f i) ≠ 0}.Finite) : Summable f :=
  (WithPiTopology.summable_iff_summable_coeff _).mpr fun d =>
    summable_of_hasFiniteSupport (h d)

lemma coeff_tsum {ι : Type*} {f : ι → ℤ⟦X⟧} (hf : Summable f) (d : ℕ) :
    coeff d (∑' i, f i) = ∑' i, coeff d (f i) :=
  hf.map_tsum (coeff d) (WithPiTopology.continuous_coeff ℤ d)

lemma summable_pow_mul (hQ : constantCoeff Q = 0) (u : ℕ → ℤ⟦X⟧) :
    Summable fun n => Q ^ n * u n := by
  refine summable_of_coeff _ fun d => (Set.finite_Iic d).subset fun n hn => ?_
  by_contra hlt
  exact hn (coeff_pow_mul hQ _ (not_le.mp hlt))

lemma summable_mul_pow (hQ : constantCoeff Q = 0) (u : ℕ → ℤ⟦X⟧) :
    Summable fun n => u n * Q ^ n := by
  simpa only [mul_comm] using summable_pow_mul hQ u

/-- A sequence converges if each coefficient is eventually the right one. -/
lemma tendsto_of_coeff (f : ℕ → ℤ⟦X⟧) (g : ℤ⟦X⟧)
    (h : ∀ d N, d ≤ N → coeff d (f N) = coeff d g) : Tendsto f atTop (𝓝 g) := by
  rw [WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  exact tendsto_atTop_of_eventually_const (i₀ := d) fun N hN => h d N hN

/-! ### The operator `Phi` -/

/-- `Phi Q u = ∑' n, Q ^ n * u n`. -/
def Phi (Q : ℤ⟦X⟧) (u : ℕ → ℤ⟦X⟧) : ℤ⟦X⟧ := ∑' n, Q ^ n * u n

lemma coeff_Phi (hQ : constantCoeff Q = 0) (u : ℕ → ℤ⟦X⟧) (d : ℕ) :
    coeff d (Phi Q u) = ∑ n ∈ range (d + 1), coeff d (Q ^ n * u n) := by
  rw [Phi, coeff_tsum (summable_pow_mul hQ u)]
  refine tsum_eq_sum fun n hn => coeff_pow_mul hQ _ ?_
  simpa using hn

lemma Phi_sub (hQ : constantCoeff Q = 0) (u v : ℕ → ℤ⟦X⟧) :
    Phi Q (fun n => u n - v n) = Phi Q u - Phi Q v := by
  simp only [Phi, mul_sub]
  exact (summable_pow_mul hQ u).tsum_sub (summable_pow_mul hQ v)

lemma mul_Phi (hQ : constantCoeff Q = 0) (w : ℤ⟦X⟧) (u : ℕ → ℤ⟦X⟧) :
    w * Phi Q u = Phi Q fun n => w * u n := by
  simp only [Phi, mul_left_comm _ w]
  exact ((summable_pow_mul hQ u).tsum_mul_left w).symm

lemma pow_mul_Phi (hQ : constantCoeff Q = 0) (a : ℕ) (u : ℕ → ℤ⟦X⟧) :
    Q ^ a * Phi Q u = Phi Q fun n => if a ≤ n then u (n - a) else 0 := by
  have hs := summable_pow_mul hQ fun n => if a ≤ n then u (n - a) else 0
  rw [Phi, Phi, ← (summable_pow_mul hQ u).tsum_mul_left,
    ← hs.sum_add_tsum_nat_add a, Finset.sum_eq_zero, zero_add]
  · refine tsum_congr fun n => ?_
    simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel]
    rw [← mul_assoc, ← pow_add, add_comm]
  · intro n hn
    have : ¬ a ≤ n := by simpa using hn
    simp [this]

/-- If the sequences `U a` agree with `V` up to index `a`, then
`Phi Q (U a)` tends to `Phi Q V`. -/
lemma tendsto_Phi (hQ : constantCoeff Q = 0) (U : ℕ → ℕ → ℤ⟦X⟧)
    (V : ℕ → ℤ⟦X⟧) (h : ∀ a n, n ≤ a → U a n = V n) :
    Tendsto (fun a => Phi Q (U a)) atTop (𝓝 (Phi Q V)) := by
  refine tendsto_of_coeff _ _ fun d N hN => ?_
  rw [coeff_Phi hQ, coeff_Phi hQ]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [h N n (by have := mem_range.mp hn; omega)]

/-! ### q-Pochhammer products -/

/-- `Poch Q w N = ∏_{j < N} (1 - w Q^j)`. -/
def Poch (Q w : ℤ⟦X⟧) (N : ℕ) : ℤ⟦X⟧ := ∏ j ∈ range N, (1 - w * Q ^ j)

/-- `PochInf Q w = ∏_{j ≥ 0} (1 - w Q^j)`. -/
def PochInf (Q w : ℤ⟦X⟧) : ℤ⟦X⟧ := ∏' j, (1 - w * Q ^ j)

lemma multipliable_Poch (hQ : constantCoeff Q = 0) (w : ℤ⟦X⟧) :
    Multipliable fun j => 1 - w * Q ^ j := by
  simp_rw [sub_eq_add_neg]
  apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n =>
    Filter.eventually_atTop.mpr ⟨n + 1, fun j hj => ?_⟩
  have h1 : (j : ℕ∞) ≤ (-(w * Q ^ j)).order :=
    nat_le_order _ _ fun i hi => by
      rw [map_neg, coeff_mul_pow hQ w hi, neg_zero]
  refine lt_of_lt_of_le ?_ h1
  exact_mod_cast (by omega : n < j)

lemma tendsto_Poch (hQ : constantCoeff Q = 0) (w : ℤ⟦X⟧) :
    Tendsto (Poch Q w) atTop (𝓝 (PochInf Q w)) :=
  (multipliable_Poch hQ w).hasProd.tendsto_prod_nat

lemma Poch_succ (Q w : ℤ⟦X⟧) (N : ℕ) :
    Poch Q w (N + 1) = Poch Q w N * (1 - w * Q ^ N) :=
  Finset.prod_range_succ _ _

lemma Poch_succ' (Q w : ℤ⟦X⟧) (N : ℕ) :
    Poch Q w (N + 1) = (1 - w) * Poch Q (w * Q) N := by
  rw [Poch, Finset.prod_range_succ', pow_zero, mul_one, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [pow_succ]
  ring

lemma PochInf_eq (hQ : constantCoeff Q = 0) (w : ℤ⟦X⟧) :
    PochInf Q w = (1 - w) * PochInf Q (w * Q) := by
  have h1 := (tendsto_Poch hQ w).comp (tendsto_add_atTop_nat 1)
  have h2 := (tendsto_Poch hQ (w * Q)).const_mul (1 - w)
  refine tendsto_nhds_unique h1 ?_
  convert h2 using 1
  ext N : 1
  exact Poch_succ' Q w N

lemma PochInf_zero (Q : ℤ⟦X⟧) : PochInf Q 0 = 1 := by
  simp [PochInf]

lemma constantCoeff_PochInf (hQ : constantCoeff Q = 0) {w : ℤ⟦X⟧}
    (hw : constantCoeff w = 0) : constantCoeff (PochInf Q w) = 1 := by
  rw [PochInf, (multipliable_Poch hQ w).map_tprod _
    (WithPiTopology.continuous_constantCoeff ℤ)]
  simp [hw]

lemma PochInf_ne_zero (hQ : constantCoeff Q = 0) {w : ℤ⟦X⟧}
    (hw : constantCoeff w = 0) : PochInf Q w ≠ 0 := by
  intro h
  have := constantCoeff_PochInf hQ hw
  rw [h] at this
  simp at this

/-! ### Non-negative series -/

/-- All coefficients are non-negative. -/
def NNs (f : ℤ⟦X⟧) : Prop := ∀ d, 0 ≤ coeff d f

lemma NNs.mul {f g : ℤ⟦X⟧} (hf : NNs f) (hg : NNs g) : NNs (f * g) := by
  intro d
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf _) (hg _)

lemma NNs.add {f g : ℤ⟦X⟧} (hf : NNs f) (hg : NNs g) : NNs (f + g) := by
  intro d
  rw [map_add]
  exact add_nonneg (hf _) (hg _)

lemma NNs_one : NNs 1 := by
  intro d
  rw [coeff_one]
  split_ifs <;> norm_num

lemma NNs_X_pow (n : ℕ) : NNs (X ^ n) := by
  intro d
  rw [coeff_X_pow]
  split_ifs <;> norm_num

lemma NNs_C {a : ℤ} (ha : 0 ≤ a) : NNs (C a) := by
  intro d
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact le_rfl

lemma NNs.tsum {ι : Type*} {f : ι → ℤ⟦X⟧} (hs : Summable f)
    (hf : ∀ i, NNs (f i)) : NNs (∑' i, f i) := by
  intro d
  rw [coeff_tsum hs]
  exact tsum_nonneg fun i => hf i d

end Copart
