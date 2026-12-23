import Copart.QBinomial

/-!
# Conjecture 5.1 of Burson and Eichhorn

`burson_eichhorn`: for positive integers `a`, `b`, `m` with `b ∣ a`, the
power series

  `(-q^(a+b); q^m)_∞ / ((-q^a; q^m)_∞ (q^b; q^m)_∞)`

has non-negative coefficients. The quotient is given as any `F` with
`F * denominator = numerator`; `burson_eichhorn_exists` shows that such
an `F` exists (it is unique because the denominator is not zero).

With `z = q^b`, `Q = q^m`, `a = k b`, the series
`Xi = ∑ sgn k n c z^c Q^n` has non-negative coefficients by
`partition_sum_nonneg` and satisfies
`Xi * (-z^k; Q)_∞ * (z; Q)_∞ = (-z^(k+1) Q; Q)_∞` by `qseries_identity`.
-/

open PowerSeries Filter Topology Finset
open scoped PowerSeries.WithPiTopology

noncomputable section

namespace Copart

local notation "q" => (PowerSeries.X : ℤ⟦X⟧)

/-! ### A sequence `v` with `a ≤ v a` -/

section Seq

variable (v : ℕ → ℕ)

/-- `∑_{a ≤ c} (-1)^a [v a ≤ c]`. -/
def tv (c : ℕ) : ℤ := ∑ a ∈ range (c + 1), if v a ≤ c then (-1 : ℤ) ^ a else 0

/-- `∑_{a ≤ c} (-1)^a [v a = c]`. -/
def dv (c : ℕ) : ℤ := ∑ a ∈ range (c + 1), if v a = c then (-1 : ℤ) ^ a else 0

variable {v}

lemma tv_zero : tv v 0 = dv v 0 := by
  simp [tv, dv]

lemma tv_succ (hv : ∀ a, a ≤ v a) (c : ℕ) : tv v (c + 1) - tv v c = dv v (c + 1) := by
  have h : tv v c = ∑ a ∈ range (c + 1 + 1), if v a ≤ c then (-1 : ℤ) ^ a else 0 := by
    have h1 : ¬ v (c + 1) ≤ c := by
      have := hv (c + 1)
      omega
    rw [Finset.sum_range_succ _ (c + 1), tv]
    simp only [h1, ↓reduceIte, add_zero]
  rw [h, tv, dv, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> first | (exfalso; omega) | simp

lemma one_sub_mul_tsum_tv (hv : ∀ a, a ≤ v a) {z : ℤ⟦X⟧}
    (hz : constantCoeff z = 0) :
    (1 - z) * ∑' c, C (tv v c) * z ^ c = ∑' a, (-1) ^ a * z ^ (v a) := by
  have s := summable_mul_pow hz fun c => C (tv v c)
  have s' := (summable_nat_add_iff 1).mpr s
  have sd := summable_mul_pow hz fun c => C (dv v c)
  -- the left side is `∑ dv v c z^c`
  have e1 : (1 - z) * ∑' c, C (tv v c) * z ^ c = ∑' c, C (dv v c) * z ^ c := by
    rw [sub_mul, one_mul, ← s.tsum_mul_left z]
    nth_rewrite 1 [s.tsum_eq_zero_add]
    rw [add_sub_assoc, ← s'.tsum_sub (s.mul_left z), sd.tsum_eq_zero_add, tv_zero]
    congr 1
    refine tsum_congr fun c => ?_
    rw [← tv_succ hv c, map_sub]
    ring
  -- regroup by the value of `v a`
  let g : ℕ → ℕ → ℤ⟦X⟧ := fun c a => if c = v a then (-1) ^ a * z ^ c else 0
  have e2 : ∀ c, C (dv v c) * z ^ c = ∑' a, g c a := by
    intro c
    rw [tsum_eq_sum (s := range (c + 1)) fun a ha => by
      have h1 : c < a := by simpa using ha
      have h2 := hv a
      have h3 : ¬ c = v a := by omega
      simp only [g, h3, ↓reduceIte]]
    rw [dv, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [g]
    by_cases h : v a = c
    · subst h
      simp
    · have h' : ¬ c = v a := fun e => h e.symm
      simp [h, h']
  have hs : Summable (Function.uncurry g) := by
    refine summable_of_coeff _ fun d =>
      ((Set.finite_Iic d).prod (Set.finite_Iic d)).subset ?_
    rintro ⟨c, a⟩ h
    simp only [Function.uncurry, g, Set.mem_ofPred_eq] at h
    by_cases hc : c = v a
    · subst hc
      simp only [↓reduceIte] at h
      have hcd : v a ≤ d := by
        by_contra hlt
        exact h (coeff_mul_pow hz _ (not_le.mp hlt))
      have := hv a
      exact ⟨hcd, by simp only [Set.mem_Iic]; omega⟩
    · simp [hc] at h
  rw [e1, tsum_congr e2, ← hs.tsum_comm]
  refine tsum_congr fun a => ?_
  simp only [g]
  exact tsum_ite_eq (v a) fun c => (-1 : ℤ⟦X⟧) ^ a * z ^ c

end Seq

/-! ### The series `Xi` -/

/-- The signed count of `partition_sum_nonneg`. -/
def sgn (k n c : ℕ) : ℤ :=
  ∑ p : n.Partition, ∑ a ∈ range (c + 1),
    if ((rows p).getD a 0 : ℤ) + (k : ℤ) * a ≤ c then (-1 : ℤ) ^ a else 0

lemma sgn_nonneg {k : ℕ} (hk : 1 ≤ k) (n c : ℕ) : 0 ≤ sgn k n c :=
  partition_sum_nonneg (k : ℤ) (by exact_mod_cast hk) n c

lemma sgn_eq (k n c : ℕ) :
    sgn k n c = ∑ p : n.Partition, tv (fun a => (rows p).getD a 0 + k * a) c := by
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => ?_
  have : ((rows p).getD a 0 : ℤ) + (k : ℤ) * a ≤ c ↔
      (rows p).getD a 0 + k * a ≤ c := by norm_cast
  simp only [this]

/-- The coefficient of `Q^n` in `Xi`. -/
def Xin (k : ℕ) (z : ℤ⟦X⟧) (n : ℕ) : ℤ⟦X⟧ := ∑' c, C (sgn k n c) * z ^ c

/-- `Xi = ∑ sgn k n c z^c Q^n`. -/
def Xi (k : ℕ) (z Q : ℤ⟦X⟧) : ℤ⟦X⟧ := Phi Q (Xin k z)

variable {k : ℕ} {z Q : ℤ⟦X⟧}

lemma one_sub_mul_Xin (hk : 1 ≤ k) (hz : constantCoeff z = 0) (n : ℕ) :
    (1 - z) * Xin k z n = ∑' a, (-z ^ k) ^ a * Cy z a n := by
  have hx : constantCoeff (-z ^ k) = 0 := by
    simp [hz, Nat.ne_of_gt hk]
  have e1 : Xin k z n = ∑ p : n.Partition,
      ∑' c, C (tv (fun a => (rows p).getD a 0 + k * a) c) * z ^ c := by
    rw [← Summable.tsum_finsetSum fun p _ => summable_mul_pow hz _]
    refine tsum_congr fun c => ?_
    rw [sgn_eq, map_sum, Finset.sum_mul]
  have e2 : ∑' a, (-z ^ k) ^ a * Cy z a n = ∑ p : n.Partition,
      ∑' a, (-1) ^ a * z ^ ((rows p).getD a 0 + k * a) := by
    rw [← Summable.tsum_finsetSum fun p _ => ?_]
    · refine tsum_congr fun a => ?_
      rw [Cy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [neg_pow, ← pow_mul, pow_add]
      ring
    · have := summable_pow_mul hx fun a => z ^ ((rows p).getD a 0)
      refine this.congr fun a => ?_
      rw [neg_pow, ← pow_mul, pow_add]
      ring
  rw [e1, e2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => one_sub_mul_tsum_tv (fun a => ?_) hz
  calc a ≤ k * a := Nat.le_mul_of_pos_left a hk
    _ ≤ _ := Nat.le_add_left _ _

lemma one_sub_mul_Xi (hk : 1 ≤ k) (hz : constantCoeff z = 0)
    (hQ : constantCoeff Q = 0) :
    (1 - z) * Xi k z Q = ∑' a, cc Q z a * (-z ^ k) ^ a := by
  have hx : constantCoeff (-z ^ k) = 0 := by
    simp [hz, Nat.ne_of_gt hk]
  let f : ℕ → ℕ → ℤ⟦X⟧ := fun a n => Q ^ n * ((-z ^ k) ^ a * Cy z a n)
  have hs : Summable (Function.uncurry f) := by
    refine summable_of_coeff _ fun d =>
      ((Set.finite_Iic d).prod (Set.finite_Iic d)).subset ?_
    rintro ⟨a, n⟩ h
    simp only [Function.uncurry, f, Set.mem_ofPred_eq] at h
    refine ⟨?_, ?_⟩
    · by_contra hlt
      rw [mul_left_comm] at h
      exact h (coeff_pow_mul hx _ (not_le.mp hlt))
    · by_contra hlt
      exact h (coeff_pow_mul hQ _ (not_le.mp hlt))
  rw [Xi, mul_Phi hQ, Phi]
  have e1 : ∀ n, Q ^ n * ((1 - z) * Xin k z n) = ∑' a, f a n := by
    intro n
    rw [one_sub_mul_Xin hk hz, ← (summable_pow_mul hx _).tsum_mul_left]
  have e2 : ∀ a, ∑' n, f a n = cc Q z a * (-z ^ k) ^ a := by
    intro a
    rw [cc, Phi, mul_comm, ← (summable_pow_mul hQ _).tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [f]
    ring
  rw [tsum_congr e1, hs.tsum_comm, tsum_congr e2]

lemma NNs_Xi (hk : 1 ≤ k) (hz : constantCoeff z = 0) (hQ : constantCoeff Q = 0)
    (nz : NNs z) (nQ : NNs Q) : NNs (Xi k z Q) := by
  have npow : ∀ {w : ℤ⟦X⟧}, NNs w → ∀ n : ℕ, NNs (w ^ n) := by
    intro w hw n
    induction n with
    | zero => simpa using NNs_one
    | succ n ih => rw [pow_succ]; exact ih.mul hw
  refine NNs.tsum (summable_pow_mul hQ _) fun n => (npow nQ n).mul ?_
  exact NNs.tsum (summable_mul_pow hz _) fun c =>
    (NNs_C (sgn_nonneg hk n c)).mul (npow nz c)

/-- Theorem 1 of `proof.md` after the substitution:
`Xi * (-z^k; Q)_∞ * (z; Q)_∞ = (-z^(k+1) Q; Q)_∞`. -/
theorem Xi_identity (hk : 1 ≤ k) (hz : constantCoeff z = 0)
    (hQ : constantCoeff Q = 0) :
    Xi k z Q * (PochInf Q (-z ^ k) * PochInf Q z) =
      PochInf Q (-z ^ (k + 1) * Q) := by
  have hx : constantCoeff (-z ^ k) = 0 := by
    simp [hz, Nat.ne_of_gt hk]
  have h := qseries_identity hQ hx z
  rw [← one_sub_mul_Xi hk hz hQ] at h
  rw [PochInf_eq hQ z, show -z ^ (k + 1) * Q = -z ^ k * z * Q by ring, ← h]
  ring

/-! ### The conjecture -/

section Main

variable (a b m : ℕ)

/-- The denominator `(-q^a; q^m)_∞ (q^b; q^m)_∞`. -/
def den : ℤ⟦X⟧ := ∏' j : ℕ, ((1 + q ^ (a + m * j)) * (1 - q ^ (b + m * j)))

/-- The numerator `(-q^(a+b); q^m)_∞`. -/
def num : ℤ⟦X⟧ := ∏' j : ℕ, (1 + q ^ (a + b + m * j))

variable {a b m}

lemma constantCoeff_q_pow {e : ℕ} (he : 0 < e) : constantCoeff (q ^ e) = 0 := by
  simp [Nat.ne_of_gt he]

lemma den_eq (hm : 0 < m) (k : ℕ) :
    den (b * k) b m = PochInf (q ^ m) (-(q ^ b) ^ k) * PochInf (q ^ m) (q ^ b) := by
  have hQ := constantCoeff_q_pow hm
  rw [PochInf, PochInf, ← (multipliable_Poch hQ _).tprod_mul (multipliable_Poch hQ _)]
  refine tprod_congr fun j => ?_
  ring

lemma num_eq (k : ℕ) :
    num (b * k) b m = PochInf (q ^ m) (-(q ^ b) ^ (k + 1)) := by
  refine tprod_congr fun j => ?_
  ring

/-- The infinite products in `burson_eichhorn` converge. -/
lemma multipliable_den (a b : ℕ) (hm : 0 < m) :
    Multipliable fun j : ℕ => (1 + q ^ (a + m * j)) * (1 - q ^ (b + m * j)) := by
  have hQ := constantCoeff_q_pow hm
  refine ((multipliable_Poch hQ (-q ^ a)).mul
    (multipliable_Poch hQ (q ^ b))).congr fun j => ?_
  ring

lemma multipliable_num (a : ℕ) (hm : 0 < m) :
    Multipliable fun j : ℕ => 1 + q ^ (a + m * j) := by
  have hQ := constantCoeff_q_pow hm
  refine (multipliable_Poch hQ (-q ^ a)).congr fun j => ?_
  ring

lemma den_ne_zero (hb : 0 < b) (hm : 0 < m) {k : ℕ} (hk : 1 ≤ k) :
    den (b * k) b m ≠ 0 := by
  have hQ := constantCoeff_q_pow hm
  have hz := constantCoeff_q_pow hb
  rw [den_eq hm]
  refine mul_ne_zero (PochInf_ne_zero hQ ?_) (PochInf_ne_zero hQ hz)
  simp [Nat.ne_of_gt hb, Nat.ne_of_gt hk]

/-- The explicit quotient: `(1 + q^(a+b)) Xi_k(q^b, q^m)`. -/
def quot (k b m : ℕ) : ℤ⟦X⟧ := (1 + (q ^ b) ^ (k + 1)) * Xi k (q ^ b) (q ^ m)

lemma quot_mul_den (hb : 0 < b) (hm : 0 < m) {k : ℕ} (hk : 1 ≤ k) :
    quot k b m * den (b * k) b m = num (b * k) b m := by
  have hQ := constantCoeff_q_pow hm
  have hz := constantCoeff_q_pow hb
  rw [den_eq hm, num_eq, quot, mul_assoc, Xi_identity hk hz hQ,
    PochInf_eq hQ (-(q ^ b) ^ (k + 1))]
  ring

lemma NNs_quot (hb : 0 < b) (hm : 0 < m) {k : ℕ} (hk : 1 ≤ k) :
    NNs (quot k b m) := by
  refine (NNs_one.add ?_).mul
    (NNs_Xi hk (constantCoeff_q_pow hb) (constantCoeff_q_pow hm)
      (NNs_X_pow b) (NNs_X_pow m))
  rw [← pow_mul]
  exact NNs_X_pow _

/-- **Conjecture 5.1 of Burson and Eichhorn** (arXiv:2209.13784). For
positive integers `a`, `b`, `m` with `b ∣ a`, the power series
`(-q^(a+b); q^m)_∞ / ((-q^a; q^m)_∞ (q^b; q^m)_∞)` has non-negative
coefficients. -/
theorem burson_eichhorn (a b m : ℕ) (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (hab : b ∣ a) (F : ℤ⟦X⟧)
    (hF : F * ∏' j : ℕ, ((1 + q ^ (a + m * j)) * (1 - q ^ (b + m * j))) =
      ∏' j : ℕ, (1 + q ^ (a + b + m * j)))
    (n : ℕ) : 0 ≤ coeff n F := by
  obtain ⟨k, rfl⟩ := hab
  have hk : 1 ≤ k := Nat.pos_of_mul_pos_left ha
  have h := quot_mul_den hb hm hk
  rw [den, num] at h
  have hFq : F = quot k b m :=
    mul_right_cancel₀ (den_ne_zero hb hm hk) (hF.trans h.symm)
  rw [hFq]
  exact NNs_quot hb hm hk n

/-- The quotient in `burson_eichhorn` exists. -/
theorem burson_eichhorn_exists (a b m : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hm : 0 < m) (hab : b ∣ a) :
    ∃ F : ℤ⟦X⟧,
      F * ∏' j : ℕ, ((1 + q ^ (a + m * j)) * (1 - q ^ (b + m * j))) =
        ∏' j : ℕ, (1 + q ^ (a + b + m * j)) := by
  obtain ⟨k, rfl⟩ := hab
  have hk : 1 ≤ k := Nat.pos_of_mul_pos_left ha
  exact ⟨quot k b m, quot_mul_den hb hm hk⟩

end Main

end Copart
