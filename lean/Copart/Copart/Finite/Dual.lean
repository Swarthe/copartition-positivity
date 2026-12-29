import Copart.Finite.Gen
import Copart.Finite.Lemma8

/-!
# Sums over arrangements, and the dual form of Lemma 8

Ways to split a sum over the arrangements of a set of letters, and the
duality of `finite.md`, Section 6: reverse the word and negate `val`.
`ph` is `w` for words of odd length and `1 - w` for words of even
length, so `ph_nonneg` contains (U2) and (U3).
-/

open Finset

noncomputable section

namespace Copart

open Classical

variable {M : Type*} [AddCommMonoid M]

lemma arr_congr {U : Finset ℕ} {p q : List ℕ → Prop}
    (h : ∀ u : List ℕ, u.Nodup → u.toFinset = U → (p u ↔ q u)) :
    arr U p = arr U q := by
  ext u
  simp only [mem_arr]
  exact and_congr_right fun hu => h u hu.1 hu.2

lemma arr_eq_empty {U : Finset ℕ} {p : List ℕ → Prop}
    (h : ∀ u : List ℕ, u.Nodup → u.toFinset = U → ¬ p u) : arr U p = ∅ := by
  ext u
  simp only [mem_arr, notMem_empty, iff_false]
  exact fun hu => h u hu.1.1 hu.1.2 hu.2

lemma length_of_mem_arr {U : Finset ℕ} {p : List ℕ → Prop} {u : List ℕ}
    (h : u ∈ arr U p) : u.length = U.card := by
  obtain ⟨⟨h1, h2⟩, -⟩ := mem_arr.mp h
  rw [← h2, List.toFinset_card_of_nodup h1]

/-- Reverse the words. -/
lemma sum_arr_reverse (U : Finset ℕ) (p : List ℕ → Prop) (F : List ℕ → M) :
    ∑ u ∈ arr U p, F u =
      ∑ u ∈ arr U (fun u => p u.reverse), F u.reverse := by
  refine Finset.sum_bij' (fun u _ => u.reverse) (fun u _ => u.reverse)
    ?_ ?_ ?_ ?_ ?_ <;> simp +contextual [mem_arr]

/-- Sort the words by their first letter. -/
lemma sum_arr_cons {U : Finset ℕ} (hU : U.Nonempty) (p : List ℕ → Prop)
    (F : List ℕ → M) :
    ∑ u ∈ arr U p, F u =
      ∑ x ∈ U, ∑ u ∈ arr (U.erase x) (fun u => p (x :: u)), F (x :: u) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun a _ => a.1 :: a.2) ?_ ?_ ?_ ?_
  · rintro ⟨x, u⟩ h
    simp only [mem_sigma, mem_arr] at h ⊢
    obtain ⟨hx, ⟨hn, hu⟩, hp⟩ := h
    have : x ∉ u := fun h => by
      rw [← List.mem_toFinset, hu] at h
      exact notMem_erase x U h
    refine ⟨⟨List.nodup_cons.mpr ⟨this, hn⟩, ?_⟩, hp⟩
    rw [List.toFinset_cons, hu, insert_erase hx]
  · rintro ⟨x, u⟩ _ ⟨y, v⟩ _ h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    rfl
  · intro u hu
    obtain ⟨⟨hn, hu⟩, hp⟩ := mem_arr.mp hu
    cases u with
    | nil => simp [← hu] at hU
    | cons x u =>
      obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
      refine ⟨⟨x, u⟩, ?_, rfl⟩
      simp only [mem_sigma, mem_arr]
      refine ⟨by simp [← hu], ⟨h2, ?_⟩, hp⟩
      rw [← hu, List.toFinset_cons, erase_insert (by simpa using h1)]
  · intros
    rfl

/-- Sort the words by their last letter. -/
lemma sum_arr_concat {U : Finset ℕ} (hU : U.Nonempty) (p : List ℕ → Prop)
    (F : List ℕ → M) :
    ∑ u ∈ arr U p, F u =
      ∑ x ∈ U, ∑ u ∈ arr (U.erase x) (fun u => p (u ++ [x])),
        F (u ++ [x]) := by
  rw [sum_arr_reverse, sum_arr_cons hU]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_arr_reverse (U.erase x)]
  simp

/-- Words that consist of a word on `A` and a word on `B`. -/
lemma sum_arr_append {A B : Finset ℕ} (hAB : Disjoint A B)
    (p : List ℕ → Prop) (F : List ℕ → M)
    (h : ∀ u : List ℕ, u.Nodup → u.toFinset = A ∪ B → p u →
      ∃ v v', u = v ++ v' ∧ v.toFinset = A ∧ v'.toFinset = B) :
    ∑ u ∈ arr (A ∪ B) p, F u =
      ∑ g ∈ arr B (fun _ => True), ∑ j ∈ arr A (fun j => p (j ++ g)),
        F (j ++ g) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun a _ => a.2 ++ a.1) ?_ ?_ ?_ ?_
  · rintro ⟨g, j⟩ h
    simp only [mem_sigma, mem_arr] at h ⊢
    obtain ⟨⟨⟨h1, h2⟩, -⟩, ⟨h3, h4⟩, hp⟩ := h
    refine ⟨⟨List.nodup_append'.mpr ⟨h3, h1, ?_⟩, ?_⟩, hp⟩
    · rw [← List.disjoint_toFinset_iff_disjoint, h2, h4]
      exact hAB
    · rw [List.toFinset_append, h2, h4]
  · rintro ⟨g, j⟩ h ⟨g', j'⟩ h' e
    simp only [mem_sigma] at h h' e
    have := List.append_inj e
      ((length_of_mem_arr h.2).trans (length_of_mem_arr h'.2).symm)
    obtain ⟨rfl, rfl⟩ := this
    rfl
  · intro u hu
    obtain ⟨⟨hn, hu⟩, hp⟩ := mem_arr.mp hu
    obtain ⟨v, v', rfl, h1, h2⟩ := h u hn hu hp
    obtain ⟨h3, h4, -⟩ := List.nodup_append'.mp hn
    refine ⟨⟨v', v⟩, ?_, rfl⟩
    simp only [mem_sigma, mem_arr]
    exact ⟨⟨⟨h4, h2⟩, trivial⟩, ⟨h3, h1⟩, hp⟩
  · intros
    rfl

/-! ## Duality -/

variable (val : ℕ → ℤ) (k c : ℤ)

lemma valid_reverse (u : List ℕ) :
    Valid (fun x => -val x) k u.reverse ↔ Valid val k u := by
  unfold Valid
  rw [List.isChain_reverse]
  have : (fun x y => -val x - -val y ≤ k) = fun x y => val y - val x ≤ k := by
    ext x y
    rw [show -val x - -val y = val y - val x by ring]
  simp only [this]

/-- Formula (D). -/
lemma w_reverse (u : List ℕ) :
    w (fun x => -val x) (-c - 1) u.reverse =
      if Even u.length then w val c u else 1 - w val c u := by
  induction u with
  | nil => simp [w]
  | cons x u ih =>
    rw [List.reverse_cons, w_append, ih, List.length_reverse]
    have e : (-val x ≤ -c - 1) ↔ ¬ val x ≤ c := by omega
    simp only [w, e, List.length_cons, Nat.even_add_one]
    by_cases h : Even u.length <;> by_cases h' : val x ≤ c <;>
      simp [h, h', Odd.neg_one_pow, Nat.not_even_iff_odd.mp] <;> ring

/-- `w` for odd length, `1 - w` for even length. -/
def ph (u : List ℕ) : ℤ := if Even u.length then 1 - w val c u else w val c u

lemma ph_eq (u : List ℕ) :
    ph val c u = 1 - w (fun x => -val x) (-c - 1) u.reverse := by
  rw [w_reverse, ph]
  split_ifs <;> ring

lemma ph_cons {x : ℕ} (hx : val x ≤ c) (u : List ℕ) :
    ph val c (x :: u) = ph val c u := by
  simp only [ph, w, hx, ite_true, List.length_cons, Nat.even_add_one]
  by_cases h : Even u.length <;> simp [h]

/-- (U2) and (U3) of `finite.md`. -/
lemma ph_nonneg (hk : 0 ≤ k) (θ : ℤ) (U : Finset ℕ)
    (hθ : ∀ x ∈ U, θ ≤ val x + k) :
    0 ≤ ∑ u ∈ arr U (fun u => Valid val k u ∧ ∀ x ∈ u.head?, val x ≤ θ),
      ph val c u := by
  have h := lemma8 (fun x => -val x) k (-c - 1) (-θ) hk U
    fun x hx => by have := hθ x hx; omega
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← sub_nonneg,
    ← Finset.sum_sub_distrib, sum_arr_reverse] at h
  simp only [valid_reverse, List.getLast?_reverse, neg_le_neg_iff,
    Nat.cast_one, ← ph_eq] at h
  exact h

end Copart
