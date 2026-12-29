import Copart.Finite.Defs

/-!
# Generating functions of box partitions

`boxGF_cons` splits off the first part. With the two Pascal rules for `qb`
it gives the generating function of the whole `m × r` box (`boxGF_true`)
and of the partitions with a given part (`boxGF_row`), as used in the
proof of Lemma 2 (a) of `copart/finite.md`.
-/

open Finset Polynomial

noncomputable section

namespace Copart

open Classical

/-! ### The `Q`-binomials -/

@[simp] lemma qb_zero_right (n : ℕ) : qb n 0 = 1 := by
  cases n <;> rfl

lemma qb_succ (n r : ℕ) :
    qb (n + 1) (r + 1) = qb n r + Qv ^ (r + 1) * qb n (r + 1) := rfl

lemma qb_eq_zero {n r : ℕ} (h : n < r) : qb n r = 0 := by
  induction n generalizing r with
  | zero =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rfl
  | succ n ih =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [Nat.succ_eq_add_one, qb_succ, ih (by omega), ih (by omega)]
    simp

@[simp] lemma qb_self (n : ℕ) : qb n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [qb_succ, ih, qb_eq_zero (by omega)]; simp

/-- The other Pascal rule. -/
lemma qb_succ' (r a : ℕ) :
    qb (r + a + 1) (r + 1) = Qv ^ a * qb (r + a) r + qb (r + a) (r + 1) := by
  induction h : r + a generalizing r a with
  | zero =>
    obtain ⟨rfl, rfl⟩ : r = 0 ∧ a = 0 := by omega
    simp [qb]
  | succ n ih =>
    rcases a with _ | a
    · obtain rfl : r = n + 1 := by omega
      rw [qb_self, qb_self, qb_eq_zero (by omega)]
      simp
    rcases r with _ | r
    · have h1 := ih 0 a (by omega)
      have h2 := qb_succ n 0
      rw [qb_succ (n + 1)]
      simp only [qb_zero_right] at h1 h2 ⊢
      linear_combination Qv * h1 - h2
    · have h1 := ih r (a + 1) (by omega)
      have h2 := ih (r + 1) a (by omega)
      rw [qb_succ (n + 1)]
      linear_combination h1 + Qv ^ (r + 2) * h2 - Qv ^ (a + 1) * qb_succ n r -
        qb_succ n (r + 1)

lemma qb_symm (a b : ℕ) : qb (a + b) a = qb (a + b) b := by
  induction h : a + b generalizing a b with
  | zero =>
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    rfl
  | succ n ih =>
    rcases a with _ | a
    · obtain rfl : b = n + 1 := by omega
      simp
    rcases b with _ | b
    · obtain rfl : a = n := by omega
      simp
    have h1 := qb_succ' b (a + 1)
    rw [show b + (a + 1) = n by omega] at h1
    rw [h1, qb_succ, ih a (b + 1) (by omega), ih (a + 1) b (by omega)]
    ring

/-- `[m + 1 + r, m + 1]` by the size of the first part. -/
lemma sum_qb (m r : ℕ) :
    ∑ x ∈ range (r + 1), Qv ^ x * qb (m + x) m = qb (m + 1 + r) (m + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := qb_succ' m (r + 1)
    rw [sum_range_succ, ih, show m + 1 + (r + 1) = m + (r + 1) + 1 by ring, h,
      show m + 1 + r = m + (r + 1) by ring]
    ring

/-! ### Boxes -/

lemma mem_Box {m r : ℕ} {l : List ℕ} :
    l ∈ Box m r ↔ l.length = m ∧ (∀ x ∈ l, x ≤ r) ∧ l.Pairwise (· ≥ ·) := by
  simp only [Box, mem_filter, mem_lenLists, mem_range, Nat.lt_succ_iff,
    and_assoc]

lemma boxGF_congr {m r : ℕ} {p q : List ℕ → Prop}
    (h : ∀ l ∈ Box m r, (p l ↔ q l)) : boxGF m r p = boxGF m r q := by
  rw [boxGF, boxGF, filter_congr h]

lemma boxGF_false {m r : ℕ} {p : List ℕ → Prop} (h : ∀ l ∈ Box m r, ¬ p l) :
    boxGF m r p = 0 := by
  rw [boxGF, filter_eq_empty_iff.mpr fun l hl => h l hl, sum_empty]

lemma boxGF_zero (r : ℕ) (p : List ℕ → Prop) (h : p []) : boxGF 0 r p = 1 := by
  have e : (Box 0 r).filter p = {[]} := by
    ext l
    simp only [mem_filter, mem_Box, mem_singleton, List.length_eq_zero_iff]
    constructor
    · exact fun h => h.1.1
    · rintro rfl
      exact ⟨by simp, h⟩
  rw [boxGF, e]
  simp

/-- Splitting off the first part. -/
lemma boxGF_cons (m r : ℕ) (p : List ℕ → Prop) :
    boxGF (m + 1) r p =
      ∑ x ∈ range (r + 1), Qv ^ x * boxGF m x fun l => p (x :: l) := by
  simp only [boxGF, mul_sum]
  rw [sum_sigma']
  symm
  refine sum_bij (fun y _ => y.1 :: y.2) ?_ ?_ ?_ ?_
  · rintro ⟨x, l⟩ h
    simp only [mem_sigma, mem_range, mem_filter, mem_Box] at h
    obtain ⟨hx, ⟨h1, h2, h3⟩, h4⟩ := h
    simp only [mem_filter, mem_Box, List.length_cons, h1, List.pairwise_cons]
    refine ⟨⟨trivial, fun y hy => ?_, h2, h3⟩, h4⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · have := h2 y hy
      omega
  · rintro ⟨x, l⟩ _ ⟨x', l'⟩ _ h
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · intro l h
    simp only [mem_filter, mem_Box] at h
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
    rcases l with _ | ⟨x, l⟩
    · simp at h1
    rw [List.pairwise_cons] at h3
    refine ⟨⟨x, l⟩, ?_, rfl⟩
    simp only [mem_sigma, mem_range, mem_filter, mem_Box]
    exact ⟨Nat.lt_succ_of_le (h2 x (by simp)), ⟨by simpa using h1, h3.1, h3.2⟩,
      h4⟩
  · rintro ⟨x, l⟩ _
    simp only [List.sum_cons, pow_add]

/-- The generating function of the `m × r` box. -/
theorem boxGF_true (m r : ℕ) : boxGF m r (fun _ => True) = qb (m + r) m := by
  induction m generalizing r with
  | zero => rw [boxGF_zero r _ trivial, qb_zero_right]
  | succ m ih =>
    rw [boxGF_cons, ← sum_qb]
    exact sum_congr rfl fun x _ => by rw [ih]

/-- Partitions in the `(j + 1 + a) × (s + b)` box with part `j` equal
to `s`. -/
lemma boxGF_row_aux (a j s b : ℕ) :
    boxGF (j + 1 + a) (s + b) (fun l => l.getD j 0 = s) =
      Qv ^ (s * (j + 1)) * qb (a + s) s * qb (j + b) j := by
  induction j generalizing b with
  | zero =>
    rw [show 0 + 1 + a = a + 1 by ring, boxGF_cons]
    simp only [List.getD_cons_zero]
    rw [sum_eq_single s]
    · rw [boxGF_congr (q := fun _ => True) (by simp), boxGF_true, qb_symm]
      simp
    · intro x _ hx
      rw [boxGF_false fun _ _ => hx, mul_zero]
    · intro h
      exact absurd (mem_range.mpr (by omega)) h
  | succ j ih =>
    rw [show j + 1 + 1 + a = j + 1 + a + 1 by ring, boxGF_cons]
    simp only [List.getD_cons_succ]
    rw [show s + b + 1 = s + (b + 1) by ring, sum_range_add, sum_eq_zero,
      zero_add]
    · simp only [ih]
      rw [← sum_qb, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      ring
    · intro x hx
      rw [boxGF_false, mul_zero]
      intro l hl h
      rw [mem_range] at hx
      obtain ⟨h1, h2, -⟩ := mem_Box.mp hl
      have hj : j < l.length := by omega
      rw [List.getD_eq_getElem _ _ hj] at h
      have := h2 _ (List.getElem_mem hj)
      omega

/-- Partitions in the `m × m` box with part `j` equal to `s`. -/
theorem boxGF_row (m j s : ℕ) (hj : j < m) (hs : s ≤ m) :
    boxGF m m (fun r => r.getD j 0 = s) =
      Qv ^ (s * (j + 1)) * qb (m - 1 - j + s) s * qb (m - s + j) j := by
  have h := boxGF_row_aux (m - 1 - j) j s (m - s)
  rwa [show j + 1 + (m - 1 - j) = m by omega, show s + (m - s) = m by omega,
    add_comm j (m - s)] at h

end Copart
