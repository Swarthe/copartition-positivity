import Copart.Series
import Copart.Finite.Theorem1

/-!
# Conjecture 5.3 of Burson and Eichhorn

`burson_eichhorn_finite`: for positive integers with `b ∣ a`,
`a + b = M'` and `N ≤ M`, the quotient

  `(-q^M'; q^M')_(N+M-1) / ((-q^a; q^M')_N (q^b; q^M')_M)`

has non-negative coefficients. It follows from Theorem 1 of `finite.md`
by the substitution `z ↦ q^b`, `Q ↦ q^M'` (`exists_ev`).
-/

open Finset
open scoped PowerSeries.WithPiTopology

noncomputable section

namespace Copart

open Classical

/-- The ring homomorphism `ℤ[Q] → ℤ⟦q⟧` with `Q ↦ q^s`. -/
def evQ (s : ℕ) : Polynomial ℤ →+* PowerSeries ℤ :=
  Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.X ^ s)

lemma NNs_sum {ι : Type*} (t : Finset ι) {f : ι → PowerSeries ℤ}
    (h : ∀ i ∈ t, NNs (f i)) : NNs (∑ i ∈ t, f i) := fun d => by
  rw [map_sum]
  exact Finset.sum_nonneg fun i hi => h i hi d

lemma NNs_evQ (s : ℕ) {f : Polynomial ℤ} (hf : NNp f) : NNs (evQ s f) := by
  rw [evQ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
  refine NNs_sum _ fun i _ => (NNs_C (hf i)).mul ?_
  rw [← pow_mul]
  exact NNs_X_pow _

/-- There is a ring homomorphism `ℤ[Q]⟦z⟧ → ℤ⟦q⟧` with `Q ↦ q^s`,
`z ↦ q^b`, and it preserves non-negativity. -/
theorem exists_ev (s : ℕ) {b : ℕ} (hb : 0 < b) :
    ∃ ev : PowerSeries (Polynomial ℤ) →+* PowerSeries ℤ,
      (∀ f, ev (PowerSeries.C f) = evQ s f) ∧
      ev PowerSeries.X = PowerSeries.X ^ b ∧
      ∀ F, (∀ c, NNp (PowerSeries.coeff c F)) → NNs (ev F) := by
  let _ : UniformSpace (Polynomial ℤ) := ⊥
  have _ : DiscreteUniformity (Polynomial ℤ) := ⟨rfl⟩
  have ha : PowerSeries.HasEval (PowerSeries.X ^ b : PowerSeries ℤ) := by
    refine PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero ?_
    simp [Nat.ne_of_gt hb]
  have hc : Continuous (evQ s) := continuous_of_discreteTopology
  refine ⟨PowerSeries.eval₂Hom hc ha, ?_, ?_, ?_⟩
  · intro f
    rw [PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]
  · rw [PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]
  · intro F hF
    have h := PowerSeries.hasSum_eval₂ hc ha F
    rw [PowerSeries.coe_eval₂Hom, ← h.tsum_eq]
    refine NNs.tsum h.summable fun d => (NNs_evQ s (hF d)).mul ?_
    rw [← pow_mul]
    exact NNs_X_pow _

/-- The denominator `(-q^a; q^s)_N (q^b; q^s)_M`. -/
def denFin (a b s N M : ℕ) : PowerSeries ℤ :=
  (∏ j ∈ range N, (1 + PowerSeries.X ^ (a + s * j))) *
    ∏ j ∈ range M, (1 - PowerSeries.X ^ (b + s * j))

lemma constantCoeff_denFin {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (s N M : ℕ) :
    PowerSeries.constantCoeff (denFin a b s N M) = 1 := by
  simp [denFin, map_prod, Nat.ne_of_gt ha, Nat.ne_of_gt hb]

/-- **Conjecture 5.3 of Burson and Eichhorn** (arXiv:2209.13784). For
positive integers `a`, `b`, `N ≤ M` with `b ∣ a` and `M' = a + b`, the
power series `(-q^M'; q^M')_(N+M-1) / ((-q^a; q^M')_N (q^b; q^M')_M)` has
non-negative coefficients. -/
theorem burson_eichhorn_finite (a b M' N M : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : b ∣ a) (hM' : a + b = M') (hN : 0 < N) (hNM : N ≤ M)
    (F : PowerSeries ℤ)
    (hF : F * ((∏ j ∈ range N, (1 + PowerSeries.X ^ (a + M' * j))) *
        ∏ j ∈ range M, (1 - PowerSeries.X ^ (b + M' * j))) =
      ∏ j ∈ range (N + M - 1), (1 + PowerSeries.X ^ (M' + M' * j)))
    (n : ℕ) : 0 ≤ PowerSeries.coeff n F := by
  obtain ⟨k, rfl⟩ := hab
  have hk : 1 ≤ k := Nat.pos_of_mul_pos_left ha
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_lt hN
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_lt (hN.trans_le hNM)
  simp only [zero_add] at *
  obtain ⟨G, hG, hGe⟩ := good hk (show N ≤ M by omega)
  obtain ⟨ev, e1, e2, e3⟩ := exists_ev M' hb
  have e1' : ev (PowerSeries.C Qv) = PowerSeries.X ^ M' := by
    rw [e1, evQ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hden : ev (denF k N M) = denFin (b * k) b M' (N + 1) (M + 1) := by
    simp only [denF, denFin, map_mul, map_prod, map_add, map_sub, map_one,
      map_pow, e1', e2, pow_add, pow_mul, mul_comm]
  have hnum : (1 + PowerSeries.X ^ M') * ev (numF k (N + M)) =
      ∏ j ∈ range (N + 1 + (M + 1) - 1),
        (1 + PowerSeries.X ^ (M' + M' * j)) := by
    have e : N + 1 + (M + 1) - 1 = N + M + 1 := by omega
    rw [e, Finset.prod_range_succ', mul_comm]
    simp only [numF, map_mul, map_prod, map_add, map_one, map_pow, e1', e2,
      mul_zero, add_zero]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_mul, ← pow_mul, ← pow_add, ← hM']
    congr 2
    ring
  have h0 : denFin (b * k) b M' (N + 1) (M + 1) ≠ 0 := by
    intro h
    have := constantCoeff_denFin ha hb M' (N + 1) (M + 1)
    simp [h] at this
  have hFq : F = (1 + PowerSeries.X ^ M') * ev G := by
    refine mul_right_cancel₀ h0 (hF.trans ?_)
    rw [mul_assoc, ← hden, ← map_mul, hGe, hnum]
  rw [hFq]
  exact ((NNs_one.add (NNs_X_pow _)).mul (e3 G hG)) n

/-- The quotient in `burson_eichhorn_finite` exists. -/
theorem burson_eichhorn_finite_exists (a b M' N M : ℕ) (ha : 0 < a)
    (hb : 0 < b) :
    ∃ F : PowerSeries ℤ,
      F * ((∏ j ∈ range N, (1 + PowerSeries.X ^ (a + M' * j))) *
          ∏ j ∈ range M, (1 - PowerSeries.X ^ (b + M' * j))) =
        ∏ j ∈ range (N + M - 1), (1 + PowerSeries.X ^ (M' + M' * j)) := by
  refine ⟨(∏ j ∈ range (N + M - 1), (1 + PowerSeries.X ^ (M' + M' * j))) *
    PowerSeries.invOfUnit (denFin a b M' N M) 1, ?_⟩
  rw [mul_assoc, ← denFin, PowerSeries.invOfUnit_mul _ _ (by
    rw [constantCoeff_denFin ha hb, Units.val_one]), mul_one]

end Copart
