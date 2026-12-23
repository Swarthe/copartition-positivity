import Copart.Rows
import Copart.Series

/-!
# The q-series identity

For power series `Q`, `x` with zero constant coefficient and any `y`,

  `(∑' a, cc Q y a * x ^ a) * (x; Q)_∞ * (yQ; Q)_∞ = (xyQ; Q)_∞`,

where `cc Q y a = ∑_π Q^|π| y^(π_a)` over all partitions `π`
(`qseries_identity`). This is identity (1) of `proof.md` before the
substitution `x = -z^k`, `y = z`. The proof uses the recurrence
`(1 - Q^(a+1)) c_(a+1) = (1 - y Q^(a+1)) c_a` from `Cy_rec` and the
functional equation under `x ↦ xQ`.
-/

open PowerSeries Filter Topology Finset
open scoped PowerSeries.WithPiTopology

noncomputable section

namespace Copart

variable {Q : ℤ⟦X⟧}

/-! ### Sequences with the recurrence -/

section Abstract

variable (c : ℕ → ℤ⟦X⟧) (y : ℤ⟦X⟧)

/-- `Fx c x = ∑' a, c a * x ^ a`. -/
def Fx (c : ℕ → ℤ⟦X⟧) (x : ℤ⟦X⟧) : ℤ⟦X⟧ := ∑' a, c a * x ^ a

lemma Fx_eq {x : ℤ⟦X⟧} (hx : constantCoeff x = 0) :
    Fx c x = c 0 + ∑' a, c (a + 1) * x ^ (a + 1) := by
  rw [Fx, (summable_mul_pow hx c).tsum_eq_zero_add, pow_zero, mul_one]

variable {c y}

lemma Fx_fe (hrec : ∀ a, (1 - Q ^ (a + 1)) * c (a + 1) =
      (1 - y * Q ^ (a + 1)) * c a) {x : ℤ⟦X⟧} (hx : constantCoeff x = 0) :
    (1 - x) * Fx c x = (1 - x * y * Q) * Fx c (x * Q) := by
  have hxQ : constantCoeff (x * Q) = 0 := by simp [hx]
  have s1 := summable_mul_pow hx c
  have s2 := summable_mul_pow hxQ c
  have s1' := (summable_nat_add_iff 1).mpr s1
  have s2' := (summable_nat_add_iff 1).mpr s2
  have l1 : x * Fx c x = ∑' a, x * (c a * x ^ a) := (s1.tsum_mul_left x).symm
  have l2 : x * y * Q * Fx c (x * Q) = ∑' a, x * y * Q * (c a * (x * Q) ^ a) :=
    (s2.tsum_mul_left _).symm
  rw [sub_mul, sub_mul, one_mul, one_mul, l1, l2, Fx_eq c hx, Fx_eq c hxQ,
    add_sub_assoc, add_sub_assoc, ← s1'.tsum_sub (s1.mul_left x),
    ← s2'.tsum_sub (s2.mul_left _)]
  congr 1
  refine tsum_congr fun a => ?_
  linear_combination (x ^ (a + 1)) * hrec a

lemma Fx_iter (hrec : ∀ a, (1 - Q ^ (a + 1)) * c (a + 1) =
      (1 - y * Q ^ (a + 1)) * c a) {x : ℤ⟦X⟧} (hx : constantCoeff x = 0)
    (N : ℕ) :
    Fx c x * Poch Q x N = Poch Q (x * y * Q) N * Fx c (x * Q ^ N) := by
  induction N with
  | zero => simp [Poch]
  | succ N ih =>
    have hxN : constantCoeff (x * Q ^ N) = 0 := by simp [hx]
    have fe := Fx_fe hrec hxN
    rw [Poch_succ, Poch_succ, ← mul_assoc, ih, mul_assoc, mul_comm (Fx c _), fe]
    rw [show x * Q ^ N * Q = x * Q ^ (N + 1) by ring]
    ring

lemma coeff_Fx_of_dvd {w : ℤ⟦X⟧} {N d : ℕ}
    (hw : (PowerSeries.X : ℤ⟦X⟧) ^ (N + 1) ∣ w)
    (hd : d ≤ N) : coeff d (Fx c w) = coeff d (c 0) := by
  have hw0 : constantCoeff w = 0 :=
    X_dvd_iff.mp
      ((dvd_pow_self (PowerSeries.X : ℤ⟦X⟧) (Nat.succ_ne_zero N)).trans hw)
  have s := (summable_nat_add_iff 1).mpr (summable_mul_pow hw0 c)
  rw [Fx_eq c hw0, map_add, coeff_tsum s, add_eq_left]
  refine (tsum_congr fun a => ?_).trans tsum_zero
  exact X_pow_dvd_iff.mp
    ((hw.trans (dvd_pow_self w (Nat.succ_ne_zero a))).mul_left _) d (by omega)

lemma tendsto_Fx (hQ : constantCoeff Q = 0) {x : ℤ⟦X⟧}
    (hx : constantCoeff x = 0) :
    Tendsto (fun N => Fx c (x * Q ^ N)) atTop (𝓝 (c 0)) := by
  refine tendsto_of_coeff _ _ fun d N hN => coeff_Fx_of_dvd ?_ hN
  rw [pow_succ']
  exact mul_dvd_mul (X_dvd_iff.mpr hx) (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hQ) N)

/-- The q-binomial theorem for a sequence with the recurrence. -/
lemma Fx_mul_PochInf (hrec : ∀ a, (1 - Q ^ (a + 1)) * c (a + 1) =
      (1 - y * Q ^ (a + 1)) * c a) (hQ : constantCoeff Q = 0)
    {x : ℤ⟦X⟧} (hx : constantCoeff x = 0) :
    Fx c x * PochInf Q x = PochInf Q (x * y * Q) * c 0 := by
  have h1 := (tendsto_Poch hQ x).const_mul (Fx c x)
  have h2 := (tendsto_Poch hQ (x * y * Q)).mul (tendsto_Fx (c := c) hQ hx)
  refine tendsto_nhds_unique h1 ?_
  convert h2 using 1
  ext N : 1
  exact Fx_iter hrec hx N

lemma rec_Poch (hrec : ∀ a, (1 - Q ^ (a + 1)) * c (a + 1) =
      (1 - y * Q ^ (a + 1)) * c a) (a : ℕ) :
    c a * Poch Q Q a = c 0 * Poch Q (y * Q) a := by
  induction a with
  | zero => simp [Poch]
  | succ a ih =>
    rw [Poch_succ, Poch_succ]
    linear_combination (Poch Q Q a) * hrec a + (1 - y * Q ^ (a + 1)) * ih

/-- If moreover `c a` tends to `P`, then
`P * (Q; Q)_∞ = c 0 * (yQ; Q)_∞`. -/
lemma lim_mul_PochInf (hrec : ∀ a, (1 - Q ^ (a + 1)) * c (a + 1) =
      (1 - y * Q ^ (a + 1)) * c a) (hQ : constantCoeff Q = 0)
    {P : ℤ⟦X⟧} (hP : Tendsto c atTop (𝓝 P)) :
    P * PochInf Q Q = c 0 * PochInf Q (y * Q) := by
  have h1 := hP.mul (tendsto_Poch hQ Q)
  have h2 := (tendsto_Poch hQ (y * Q)).const_mul (c 0)
  refine tendsto_nhds_unique h1 ?_
  convert h2 using 1
  ext a : 1
  exact rec_Poch hrec a

end Abstract

/-! ### The partition series -/

/-- `cc Q y a = ∑_π Q^|π| y^(π_a)`. -/
def cc (Q y : ℤ⟦X⟧) (a : ℕ) : ℤ⟦X⟧ := Phi Q fun n => Cy y a n

/-- The generating function of the partition numbers in `Q`. -/
def PP (Q : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  Phi Q fun n => (Fintype.card n.Partition : ℤ⟦X⟧)

lemma cc_rec (hQ : constantCoeff Q = 0) (y : ℤ⟦X⟧) (a : ℕ) :
    (1 - Q ^ (a + 1)) * cc Q y (a + 1) = (1 - y * Q ^ (a + 1)) * cc Q y a := by
  rw [sub_mul, sub_mul, one_mul, one_mul, mul_comm y, mul_assoc, cc, cc,
    mul_Phi hQ y, pow_mul_Phi hQ, pow_mul_Phi hQ, ← Phi_sub hQ, ← Phi_sub hQ]
  congr 1
  ext n : 1
  by_cases h : a + 1 ≤ n
  · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' h
    simp only [h, ↓reduceIte, Nat.add_sub_cancel]
    exact Cy_rec y a n'
  · simp only [h, ↓reduceIte, sub_zero]
    rw [Cy_of_le y (show n ≤ a + 1 by omega), Cy_of_le y (show n ≤ a by omega)]

lemma tendsto_cc (hQ : constantCoeff Q = 0) (y : ℤ⟦X⟧) :
    Tendsto (cc Q y) atTop (𝓝 (PP Q)) :=
  tendsto_Phi hQ _ _ fun _ _ h => Cy_of_le y h

lemma cc_zero_zero (Q : ℤ⟦X⟧) : cc Q 0 0 = 1 := by
  rw [cc, Phi, tsum_eq_single 0 fun n hn => by rw [Cy_zero_zero]; simp [hn]]
  rw [Cy_zero_zero]
  simp

lemma PP_mul_PochInf (hQ : constantCoeff Q = 0) : PP Q * PochInf Q Q = 1 := by
  rw [lim_mul_PochInf (cc_rec hQ 0) hQ (tendsto_cc hQ 0), cc_zero_zero, zero_mul,
    PochInf_zero, one_mul]

lemma cc_zero_mul_PochInf (hQ : constantCoeff Q = 0) (y : ℤ⟦X⟧) :
    cc Q y 0 * PochInf Q (y * Q) = 1 := by
  rw [← lim_mul_PochInf (cc_rec hQ y) hQ (tendsto_cc hQ y), PP_mul_PochInf hQ]

/-- **The q-series identity.** -/
theorem qseries_identity (hQ : constantCoeff Q = 0) {x : ℤ⟦X⟧}
    (hx : constantCoeff x = 0) (y : ℤ⟦X⟧) :
    (∑' a, cc Q y a * x ^ a) * PochInf Q x * PochInf Q (y * Q) =
      PochInf Q (x * y * Q) := by
  have h := Fx_mul_PochInf (cc_rec hQ y) hQ hx
  rw [Fx] at h
  rw [h, mul_assoc, cc_zero_mul_PochInf hQ y, mul_one]

end Copart
