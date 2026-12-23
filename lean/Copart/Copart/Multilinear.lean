import Mathlib

/-!
# Multilinear parts of polynomials

`Poly = MvPolynomial ℕ ℤ`. The ideal `J` consists of the polynomials
without multilinear monomials; the quotient `Poly ⧸ J` is the ring
`Z[x_e] / (x_e^2)` of `proof.md`, Section 4. `NN p` says that the
multilinear coefficients of `p` are non-negative.
-/

open MvPolynomial

noncomputable section

namespace Copart

abbrev Poly := MvPolynomial ℕ ℤ

/-- Exponent vectors of multilinear monomials. -/
def ML (m : ℕ →₀ ℕ) : Prop := ∀ i, m i ≤ 1

lemma ML.left {a b m : ℕ →₀ ℕ} (hm : ML m) (h : a + b = m) : ML a := fun i => by
  have h1 := hm i
  rw [← h, add_apply] at h1
  omega

lemma ML.right {a b m : ℕ →₀ ℕ} (hm : ML m) (h : a + b = m) : ML b := fun i => by
  have h1 := hm i
  rw [← h, add_apply] at h1
  omega

/-- The polynomials all of whose multilinear coefficients vanish. -/
def J : Ideal Poly where
  carrier := {p | ∀ m, ML m → p.coeff m = 0}
  add_mem' := by
    intro p q hp hq m hm
    simp [hp m hm, hq m hm]
  zero_mem' := by
    intro m _
    simp
  smul_mem' := by
    intro r p hp m hm
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [hp x.2 (hm.right hx), mul_zero]

lemma mem_J {p : Poly} : p ∈ J ↔ ∀ m, ML m → p.coeff m = 0 := Iff.rfl

/-- Projection to `Z[x_e] / (x_e^2)`. -/
def π : Poly →+* Poly ⧸ J := Ideal.Quotient.mk J

lemma π_eq {p q : Poly} : π p = π q ↔ p - q ∈ J := Ideal.Quotient.eq

lemma π_eq_zero {p : Poly} : π p = 0 ↔ p ∈ J := Ideal.Quotient.eq_zero_iff_mem

lemma X_sq_mem (i : ℕ) : (X i : Poly) ^ 2 ∈ J := by
  rw [mem_J]
  intro m hm
  classical
  rw [X_pow_eq_monomial, coeff_monomial]
  have h1 : Finsupp.single i 2 ≠ m := fun h => by
    have := hm i
    rw [← h, Finsupp.single_eq_same] at this
    omega
  simp [h1.symm]

/-- Non-negative multilinear coefficients. -/
def NN (p : Poly) : Prop := ∀ m, ML m → 0 ≤ p.coeff m

lemma NN.add {p q : Poly} (hp : NN p) (hq : NN q) : NN (p + q) := fun m hm => by
  have : (p + q).coeff m = p.coeff m + q.coeff m := by simp
  rw [this]
  exact add_nonneg (hp m hm) (hq m hm)

lemma NN.mul {p q : Poly} (hp : NN p) (hq : NN q) : NN (p * q) := fun m hm => by
  classical
  rw [coeff_mul]
  refine Finset.sum_nonneg fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  exact mul_nonneg (hp _ (hm.left hx)) (hq _ (hm.right hx))

lemma NN.sum {ι : Type*} {s : Finset ι} {f : ι → Poly} (h : ∀ i ∈ s, NN (f i)) :
    NN (∑ i ∈ s, f i) := fun m hm => by
  rw [coeff_sum]
  exact Finset.sum_nonneg fun i hi => h i hi m hm

lemma NN_zero : NN 0 := fun m _ => by simp

lemma NN_C {z : ℤ} (hz : 0 ≤ z) : NN (C z) := fun m _ => by
  classical
  rw [coeff_C]
  split_ifs
  · exact hz
  · exact le_rfl

lemma NN_one : NN 1 := by
  have := NN_C (z := 1) (by norm_num)
  simpa using this

lemma NN_X (i : ℕ) : NN (X i) := fun m _ => by
  classical
  rw [X, coeff_monomial]
  split_ifs <;> norm_num

lemma NN.congr {p q : Poly} (hp : NN p) (h : q - p ∈ J) : NN q := fun m hm => by
  have h1 := h m hm
  have h2 : (q - p).coeff m = q.coeff m - p.coeff m := by simp
  have := hp m hm
  linarith

lemma NN.of_π {p q : Poly} (hp : NN p) (h : π q = π p) : NN q :=
  hp.congr (π_eq.mp h)

/-! ## Monomials of words -/

/-- The monomial of a word. -/
def mon (u : List ℕ) : Poly := (u.map X).prod

@[simp] lemma mon_nil : mon [] = 1 := by simp [mon]

@[simp] lemma mon_cons (x : ℕ) (u : List ℕ) : mon (x :: u) = X x * mon u := by
  simp [mon]

lemma mon_append (u v : List ℕ) : mon (u ++ v) = mon u * mon v := by
  simp [mon]

lemma NN_mon (u : List ℕ) : NN (mon u) := by
  induction u with
  | nil => simpa using NN_one
  | cons x u ih => simpa using (NN_X x).mul ih

lemma mon_of_mem {i : ℕ} {u : List ℕ} (h : i ∈ u) : ∃ r, mon u = X i * r := by
  induction u with
  | nil => simp at h
  | cons x u ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨mon u, by simp⟩
    · obtain ⟨r, hr⟩ := ih h
      exact ⟨X x * r, by rw [mon_cons, hr]; ring⟩

lemma mon_mul_mem_J {u v : List ℕ} (h : ¬ u.Disjoint v) : mon u * mon v ∈ J := by
  rw [List.disjoint_left] at h
  push Not at h
  obtain ⟨i, hu, hv⟩ := h
  obtain ⟨r, hr⟩ := mon_of_mem hu
  obtain ⟨s, hs⟩ := mon_of_mem hv
  have : mon u * mon v = X i ^ 2 * (r * s) := by rw [hr, hs]; ring
  rw [this]
  exact J.mul_mem_right _ (X_sq_mem i)

/-- The exponent vector of a word. -/
def expo (u : List ℕ) : ℕ →₀ ℕ := (u.map fun i => Finsupp.single i 1).sum

lemma mon_eq (u : List ℕ) : mon u = monomial (expo u) 1 := by
  induction u with
  | nil => simp [expo]
  | cons x u ih =>
    rw [mon_cons, ih, X, monomial_mul_monomial]
    simp [expo]

lemma expo_apply (u : List ℕ) (i : ℕ) : expo u i = u.count i := by
  induction u with
  | nil => simp [expo]
  | cons x u ih =>
    have h1 : expo (x :: u) = Finsupp.single x 1 + expo u := by simp [expo]
    rw [h1, add_apply, ih, Finsupp.single_apply, List.count_cons]
    by_cases h : x = i
    · subst h
      simp [add_comm]
    · have h' : ¬ i = x := fun e => h e.symm
      simp [h, h']

/-- The exponent vector of the multilinear monomial `x^U`. -/
def indU (U : Finset ℕ) : ℕ →₀ ℕ := ∑ i ∈ U, Finsupp.single i 1

lemma indU_apply (U : Finset ℕ) (i : ℕ) : indU U i = if i ∈ U then 1 else 0 := by
  simp [indU, Finsupp.single_apply]

lemma ML_indU (U : Finset ℕ) : ML (indU U) := fun i => by
  rw [indU_apply]
  split_ifs <;> omega

lemma expo_eq_indU {u : List ℕ} (hu : u.Nodup) (U : Finset ℕ) :
    expo u = indU U ↔ u.toFinset = U := by
  constructor
  · intro h
    ext i
    have := congrArg (fun f => f i) h
    simp only [expo_apply, indU_apply] at this
    rw [List.mem_toFinset]
    by_cases hi : i ∈ U
    · simp only [hi, ite_true] at this
      simp [hi, List.count_pos_iff.mp (by omega : 0 < u.count i)]
    · simp only [hi, ite_false] at this
      simp [hi, List.count_eq_zero.mp this]
  · rintro rfl
    ext i
    rw [expo_apply, indU_apply]
    by_cases hi : i ∈ u
    · simp [hi, List.count_eq_one_of_mem hu hi]
    · simp [hi, List.count_eq_zero_of_not_mem hi]

end Copart
