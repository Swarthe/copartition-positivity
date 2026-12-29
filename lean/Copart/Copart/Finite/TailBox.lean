import Copart.Finite.BoxGF

/-!
# Lemma 3 of `copart/finite.md`

`alt_le` bounds an alternating sum over a set of positions by the number
of positions `j` in the set with `j + 1` outside it. `boxGF_gap` is the
generating function of the box partitions with
`λ_(j+1) ≥ λ_(j+2) + 2`. Together they bound the signed sum of the
generating functions `f(j, c - kj)` (`gap_sub_alt`).
-/

open Finset Polynomial

noncomputable section

namespace Copart

open Classical

/-! ### Polynomials with non-negative coefficients -/

lemma NNp_zero : NNp 0 := fun d => by simp

lemma NNp_X_pow (n : ℕ) : NNp (Qv ^ n) := fun d => by
  rw [coeff_X_pow]
  split_ifs <;> simp

lemma NNp_one : NNp 1 := by simpa using NNp_X_pow 0

lemma NNp_add {f g : ℤ[X]} (hf : NNp f) (hg : NNp g) : NNp (f + g) :=
  fun d => by
    rw [coeff_add]
    exact add_nonneg (hf d) (hg d)

lemma NNp_mul {f g : ℤ[X]} (hf : NNp f) (hg : NNp g) : NNp (f * g) :=
  fun d => by
    rw [coeff_mul]
    exact sum_nonneg fun x _ => mul_nonneg (hf _) (hg _)

lemma NNp_sum {ι : Type*} {s : Finset ι} {f : ι → ℤ[X]}
    (h : ∀ i ∈ s, NNp (f i)) : NNp (∑ i ∈ s, f i) := fun d => by
  rw [finsetSum_coeff]
  exact sum_nonneg fun i hi => h i hi d

lemma NNp_trans {f g h : ℤ[X]} (h1 : NNp (g - f)) (h2 : NNp (h - g)) :
    NNp (h - f) := by
  have := NNp_add h1 h2
  rwa [show g - f + (h - g) = h - f by ring] at this

/-- Sums of non-negative terms grow with the index set. -/
lemma NNp_sum_sub {ι : Type*} {s t : Finset ι} (hst : s ⊆ t) {f : ι → ℤ[X]}
    (h : ∀ i ∈ t, NNp (f i)) : NNp (∑ i ∈ t, f i - ∑ i ∈ s, f i) := by
  rw [← sum_sdiff hst, add_sub_cancel_right]
  exact NNp_sum fun i hi => h i (mem_sdiff.mp hi).1

lemma NNp_qb (n r : ℕ) : NNp (qb n r) := by
  induction n generalizing r with
  | zero =>
    cases r
    · exact NNp_one
    · exact NNp_zero
  | succ n ih =>
    cases r with
    | zero => exact NNp_one
    | succ r =>
      exact NNp_add (ih r) (NNp_mul (NNp_X_pow _) (ih _))

lemma NNp_pp (m s j : ℕ) : NNp (pp m s j) :=
  NNp_mul (NNp_mul (NNp_X_pow _) (NNp_qb _ _)) (NNp_qb _ _)

/-! ### Larger boxes -/

lemma qb_mono_right (m r a : ℕ) :
    NNp (qb (m + (r + a)) m - qb (m + r) m) := by
  induction a with
  | zero => simpa using NNp_zero
  | succ a ih =>
    refine NNp_trans ih ?_
    rcases m with _ | m
    · simpa using NNp_zero
    · have h := qb_succ' m (r + a + 1)
      rw [show m + 1 + (r + (a + 1)) = m + (r + a + 1) + 1 by ring, h,
        show m + 1 + (r + a) = m + (r + a + 1) by ring, add_sub_cancel_right]
      exact NNp_mul (NNp_X_pow _) (NNp_qb _ _)

lemma qb_mono_left (m r a : ℕ) :
    NNp (qb (m + a + r) (m + a) - qb (m + r) m) := by
  have h := qb_mono_right r m a
  rwa [show r + (m + a) = m + a + r by ring, show r + m = m + r by ring,
    ← qb_symm (m + a) r, ← qb_symm m r] at h

/-- `[2m - 2, m] ≤ [m - 1 + s, s]` for `s ≥ m`, with `m = r + 2`. -/
lemma qb_le_qb {r s : ℕ} (hs : r + 2 ≤ s) :
    NNp (qb (r + 1 + s) s - qb (r + 2 + r) (r + 2)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hs
  have h := NNp_trans (qb_mono_left (r + 2) r a)
    (qb_mono_right (r + 2 + a) r 1)
  rwa [show r + 2 + a + (r + 1) = r + 1 + (r + 2 + a) by ring] at h

/-! ### Two equal columns -/

/-- Part `j` exceeds the next part by at least two. -/
def Gap (j : ℕ) (l : List ℕ) : Prop := l.getD (j + 1) 0 + 2 ≤ l.getD j 0

lemma boxGF_gap_small {m r j : ℕ} (hr : r < 2) : boxGF m r (Gap j) = 0 := by
  refine boxGF_false fun l hl h => ?_
  obtain ⟨-, h2, -⟩ := mem_Box.mp hl
  unfold Gap at h
  by_cases hj : j < l.length
  · have := h2 _ (List.getElem_mem hj)
    rw [List.getD_eq_getElem l 0 hj] at h
    omega
  · rw [List.getD_eq_default l 0 (not_lt.mp hj)] at h
    omega

/-- Box partitions with second part bounded by `y`. -/
lemma boxGF_head_le (m y z : ℕ) (hyz : y ≤ z) :
    boxGF m z (fun l => l.getD 0 0 ≤ y) = qb (m + y) m := by
  rw [← boxGF_true, boxGF, boxGF]
  congr 1
  ext l
  simp only [mem_filter, mem_Box, and_true]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨h1, fun x hx => ?_, h3⟩
    rcases l with _ | ⟨a, l⟩
    · simp at hx
    · rw [List.getD_cons_zero] at h4
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h4
      · exact ((List.pairwise_cons.mp h3).1 x hx).le.trans h4
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, fun x hx => (h2 x hx).trans hyz, h3⟩, ?_⟩
    rcases l with _ | ⟨a, l⟩
    · simp
    · exact h2 a (by simp)

/-- Deleting two columns of height `j + 1`. -/
lemma boxGF_gap (a j r : ℕ) :
    boxGF (j + 1 + a) (r + 2) (Gap j) =
      Qv ^ (2 * (j + 1)) * qb (j + 1 + a + r) (j + 1 + a) := by
  induction j generalizing r with
  | zero =>
    rw [show 0 + 1 + a = a + 1 by ring, boxGF_cons, ← sum_qb,
      show r + 2 + 1 = 2 + (r + 1) by ring, sum_range_add, sum_eq_zero,
      zero_add, mul_sum]
    · refine sum_congr rfl fun x _ => ?_
      rw [← boxGF_head_le a x (2 + x) (by omega), pow_add, mul_assoc]
      congr 2
      refine boxGF_congr fun l _ => ?_
      simp only [Gap, List.getD_cons_succ, List.getD_cons_zero]
      omega
    · intro x hx
      rw [boxGF_false, mul_zero]
      intro l _ h
      rw [mem_range] at hx
      simp only [Gap, List.getD_cons_succ, List.getD_cons_zero] at h
      omega
  | succ j ih =>
    have e : ∀ x : ℕ, (fun l => Gap (j + 1) (x :: l)) = Gap j := by
      intro x
      ext l
      simp only [Gap, List.getD_cons_succ]
    rw [show j + 1 + 1 + a = j + 1 + a + 1 by ring, boxGF_cons, ← sum_qb,
      show r + 2 + 1 = 2 + (r + 1) by ring, sum_range_add, sum_eq_zero,
      zero_add, mul_sum]
    · refine sum_congr rfl fun x _ => ?_
      rw [e, add_comm 2 x, ih]
      ring
    · intro x hx
      rw [e, boxGF_gap_small (mem_range.mp hx), mul_zero]

/-- The partitions with a gap at `j` are charged to `p(2j + 2, 0)`. -/
lemma gap_le_pp {m j : ℕ} (hj : j < m) (h : m ≤ 2 * j + 2) :
    NNp (pp m (2 * j + 2) 0 - boxGF m m (Gap j)) := by
  by_cases hm : m < 2
  · rw [boxGF_gap_small hm, sub_zero]
    exact NNp_pp _ _ _
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hm)
  have h1 := boxGF_gap (r + 2 - (j + 1)) j r
  rw [show j + 1 + (r + 2 - (j + 1)) = r + 2 by omega] at h1
  have h2 := NNp_mul (NNp_X_pow (2 * j + 2)) (qb_le_qb h)
  rw [h1]
  convert h2 using 1
  simp only [pp, qb_zero_right]
  rw [show r + 2 - 1 - 0 + (2 * j + 2) = r + 1 + (2 * j + 2) by omega]
  simp only [mul_zero, zero_mul, Nat.zero_div, add_zero, mul_one]
  ring

/-! ### Runs -/

lemma alt_le_aux (a : ℕ → Prop) (m : ℕ) :
    ∑ j ∈ range m, (if a j then (-1 : ℤ) ^ j else 0) ≤
      (∑ j ∈ range m, if a j ∧ ¬ a (j + 1) then (1 : ℤ) else 0) +
        if a m ∧ Odd m then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ]
    rcases Nat.even_or_odd m with h | h
    · have h1 : ¬ Odd m := Nat.not_odd_iff_even.mpr h
      have h2 : Odd (m + 1) := h.add_one
      by_cases h3 : a m <;> by_cases h4 : a (m + 1) <;>
        simp only [h1, h2, h3, h4, h.neg_one_pow, and_true, and_false,
          not_true, not_false_iff, ite_true, ite_false] at ih ⊢ <;> linarith
    · have h2 : ¬ Odd (m + 1) := Nat.not_odd_iff_even.mpr h.add_one
      by_cases h3 : a m <;> by_cases h4 : a (m + 1) <;>
        simp only [h, h2, h3, h4, h.neg_one_pow, and_true, and_false,
          not_true, not_false_iff, ite_true, ite_false] at ih ⊢ <;> linarith

/-- An alternating sum is at most the number of runs. -/
lemma alt_le (a : ℕ → Prop) (m : ℕ) (hm : ¬ a m) :
    ∑ j ∈ range m, (if a j then (-1 : ℤ) ^ j else 0) ≤
      ∑ j ∈ range m, if a j ∧ ¬ a (j + 1) then (1 : ℤ) else 0 := by
  simpa [hm] using alt_le_aux a m

lemma coeff_boxGF (m r : ℕ) (p : List ℕ → Prop) (d : ℕ) :
    (boxGF m r p).coeff d =
      ∑ l ∈ Box m r, if p l then (if d = l.sum then 1 else 0) else 0 := by
  rw [boxGF, finsetSum_coeff, sum_filter]
  simp only [coeff_X_pow]

/-- Lemma 3 of `finite.md`, before the evaluation of the bound. -/
lemma gap_sub_alt {m k c : ℕ} (hk : 2 ≤ k) (hc : k * m ≤ c) :
    NNp (∑ j ∈ (range m).filter (fun j => c < k * j + m), boxGF m m (Gap j) -
      ∑ j ∈ range m, (-1) ^ j *
        boxGF m m fun l => c - k * j < l.getD j 0) := by
  intro d
  have e : ∀ j : ℕ, ((-1 : ℤ[X]) ^ j) = C ((-1) ^ j) := by simp
  simp only [coeff_sub, finsetSum_coeff, e, coeff_C_mul, coeff_boxGF,
    mul_sum]
  rw [sum_comm, sum_comm (s := range m), ← sum_sub_distrib]
  refine sum_nonneg fun l hl => ?_
  obtain ⟨h1, h2, -⟩ := mem_Box.mp hl
  have h3 := alt_le (fun j => c - k * j < l.getD j 0) m (by
    rw [List.getD_eq_default _ _ h1.le]
    omega)
  by_cases hd : d = l.sum
  · simp only [hd, ite_true, mul_ite, mul_one, mul_zero]
    rw [sub_nonneg]
    refine (le_of_eq (sum_congr rfl fun j _ => by congr)).trans (h3.trans ?_)
    rw [sum_filter]
    refine sum_le_sum fun j hj => ?_
    rw [mem_range] at hj
    by_cases h4 : c - k * j < l.getD j 0 ∧ ¬ c - k * (j + 1) < l.getD (j + 1) 0
    · have h5 : l.getD j 0 ≤ m := by
        rw [List.getD_eq_getElem l 0 (by omega)]
        exact h2 _ (List.getElem_mem _)
      have h6 : k * (j + 1) ≤ k * m := Nat.mul_le_mul_left k hj
      have h7 : k * (j + 1) = k * j + k := by ring
      obtain ⟨h8, h9⟩ := h4
      have h10 : Gap j l := by
        unfold Gap
        omega
      rw [ite_eq_left ⟨h8, h9⟩, ite_eq_left (by omega), ite_eq_left h10]
    · rw [ite_eq_right h4]
      split_ifs <;> simp
  · simp [hd]

end Copart
