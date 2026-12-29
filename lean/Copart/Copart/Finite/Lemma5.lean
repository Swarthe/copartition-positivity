import Copart.Finite.Lemma7

/-!
# Lemma 5

The proof of `finite.md`, Section 6: Lemma 7 for `c ≤ n`, its dual for
even size and `c ≥ t - 1`, removal of the last letter for `n < t`, and
for `t ≤ n < c` and odd size the blocks, by Lemma 8 in its dual form.
-/

open Finset

noncomputable section

namespace Copart

open Classical

variable {val : ℕ → ℤ} {k c n t : ℤ}

/-- Step 2: even size and `c ≥ t - 1`. -/
lemma lemma5_even (hnt : n ≤ t + k) (htc : t - 1 ≤ c) (U : Finset ℕ)
    (hU : Even U.card) : 0 ≤ ∑ u ∈ arr U (Wd val k n t), w val c u := by
  have h := lemma7 (fun x => -val x) k (-c - 1) (-t) (-n) (by omega)
    (by omega) U
  rw [sum_arr_reverse] at h
  have e : (fun u => Wd (fun x => -val x) k (-t) (-n) u.reverse) =
      Wd val k n t := by
    ext u
    simp only [Wd, valid_reverse, List.head?_reverse, List.getLast?_reverse,
      neg_le_neg_iff]
    tauto
  rw [e] at h
  refine h.trans_eq (Finset.sum_congr rfl fun u hu => ?_)
  have h1 : Even u.length := length_of_mem_arr hu ▸ hU
  simp only [w_reverse, h1, ite_true]

/-- The sum `X` of step 5, over the parts `g` of the blocks. -/
lemma ph_tail_nonneg (hk : 0 ≤ k) (hnc : n < c) {θ : ℤ} (hθ : θ ≤ n + k)
    (U : Finset ℕ) :
    0 ≤ ∑ g ∈ arr U (fun g => (Valid val k g ∧ ∀ y ∈ g.tail, n < val y) ∧
      ∀ x ∈ g.head?, val x ≤ θ), ph val c g := by
  by_cases hU : ∀ x ∈ U, n < val x
  · rw [arr_congr (q := fun g => Valid val k g ∧ ∀ x ∈ g.head?, val x ≤ θ)]
    · refine ph_nonneg val k c hk θ U fun x hx => ?_
      have := hU x hx
      omega
    · intro g _ hg
      have : ∀ y ∈ g.tail, n < val y := fun y hy =>
        hU y (by rw [← hg]; simpa using List.mem_of_mem_tail hy)
      tauto
  push Not at hU
  obtain ⟨x, hx, hxn⟩ := hU
  rw [sum_arr_cons ⟨x, hx⟩]
  refine Finset.sum_nonneg fun y hy => ?_
  -- all letters after the first are `> n`, or there is no word
  by_cases h : (∀ z ∈ U.erase y, n < val z) ∧ val y ≤ θ
  swap
  · rw [arr_eq_empty, sum_empty]
    intro g _ hg h1
    refine h ⟨fun z hz => h1.1.2 z ?_, h1.2 y (by simp)⟩
    rw [← hg] at hz
    simpa using hz
  have hyn : val y ≤ n := by
    by_cases e : x = y
    · exact e ▸ hxn
    · exact absurd (h.1 x (mem_erase.mpr ⟨e, hx⟩)) (not_lt.mpr hxn)
  simp only [ph_cons val c (hyn.trans hnc.le)]
  rw [arr_congr
    (q := fun g => Valid val k g ∧ ∀ z ∈ g.head?, val z ≤ val y + k)]
  · refine ph_nonneg val k c hk _ _ fun z hz => ?_
    have := h.1 z hz
    omega
  · intro g _ hg
    have h1 : ∀ z ∈ g, n < val z := fun z hz => h.1 z (by
      rw [← hg]
      simpa using hz)
    have h2 : (∀ z ∈ g.head?, val z - val y ≤ k) ↔
        ∀ z ∈ g.head?, val z ≤ val y + k := by
      refine forall₂_congr fun z _ => ?_
      constructor <;> intro <;> linarith
    unfold Valid
    rw [List.isChain_cons, ← h2]
    simp only [List.tail_cons, List.head?_cons, Option.mem_def,
      Option.some.injEq, forall_eq', h.2, and_true]
    tauto

/-- Step 5: the sum over one block of odd size. -/
lemma sum_blk_odd (hk : 0 ≤ k) (htn : t ≤ n) (hnc : n < c) (U : Finset ℕ)
    (hU : Odd U.card) : 0 ≤ ∑ u ∈ arr U (Blk val k n t), w val c u := by
  rw [sum_blk htn]
  set A := U.filter fun x => val x < t
  set B := U.filter fun x => ¬ val x < t
  have hA : ∀ j : List ℕ, j.toFinset = A → ∀ y ∈ j, val y < t :=
    fun j hj y hy => by
      rw [← List.mem_toFinset, hj, mem_filter] at hy
      exact hy.2
  have hB : ∀ g : List ℕ, g.toFinset = B → ∀ y ∈ g, t ≤ val y :=
    fun g hg y hy => by
      rw [← List.mem_toFinset, hg, mem_filter] at hy
      exact not_lt.mp hy.2
  -- `w (j ++ g) = ph g`
  have e1 : ∀ g ∈ arr B (fun _ => True), ∀ j ∈ arr A
      (fun j => Blk val k n t (j ++ g)), w val c (j ++ g) = ph val c g := by
    intro g hg j hj
    have h1 : ∀ y ∈ j, val y ≤ c := fun y hy => by
      have := hA j (mem_arr.mp hj).1.2 y hy
      omega
    have h2 : Odd (j.length + g.length) := by
      rw [length_of_mem_arr hj, length_of_mem_arr hg]
      rwa [← card_union_of_disjoint (disjoint_filter_filter_not U U _),
        filter_union_filter_not_eq]
    rw [w_append, w_all h1, ph]
    rw [Nat.odd_add] at h2
    by_cases h : Even j.length
    · have h3 : ¬ Even g.length := fun h' =>
        Nat.not_odd_iff_even.mpr h (h2.mpr h')
      simp [h, h3]
    · have h3 : Even g.length := h2.mp (Nat.not_even_iff_odd.mp h)
      simp only [h, h3, ite_true, ite_false,
        (Nat.not_even_iff_odd.mp h).neg_one_pow]
      ring
  rw [Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl (e1 g hg)]
  -- sum over `j` last
  have e2 : ∑ g ∈ arr B (fun _ => True), ∑ j ∈ arr A
      (fun j => Blk val k n t (j ++ g)), ph val c g =
      ∑ j ∈ arr A (fun _ => True), ∑ g ∈ arr B
        (fun g => Blk val k n t (j ++ g)), ph val c g := by
    refine Finset.sum_comm' fun g j => ?_
    simp only [mem_arr]
    tauto
  rw [e2]
  refine Finset.sum_nonneg fun j hj => ?_
  have hjA := hA j (mem_arr.mp hj).1.2
  by_cases hB0 : B = ∅
  · rw [arr_eq_empty, sum_empty]
    intro g _ hg h
    rw [hB0, List.toFinset_eq_empty_iff] at hg
    rw [hg, List.append_nil] at h
    exact not_le.mpr (hjA _ (List.getLast_mem h.1))
      (h.2.1.2.2 _ (List.getLast?_eq_getLast_of_ne_nil h.1))
  by_cases hv : Valid val k j
  swap
  · rw [arr_eq_empty, sum_empty]
    exact fun g _ _ h => hv (List.isChain_append.mp h.2.1.1).1
  have key : ∀ θ ≤ n + k, (∀ x, val x ≤ θ ↔
      (∀ y ∈ j.getLast?, val x - val y ≤ k) ∧ (j = [] → val x ≤ n)) →
      0 ≤ ∑ g ∈ arr B (fun g => Blk val k n t (j ++ g)), ph val c g := by
    intro θ hθ h
    rw [arr_congr (q := fun g => (Valid val k g ∧ ∀ y ∈ g.tail, n < val y) ∧
      ∀ x ∈ g.head?, val x ≤ θ)]
    · exact ph_tail_nonneg hk hnc hθ B
    · intro g _ hg
      cases g with
      | nil => exact absurd hg.symm hB0
      | cons x g =>
        rw [blk_append htn hjA (hB _ hg), ← h, and_iff_right hv]
        simp
  rcases j.eq_nil_or_concat with rfl | ⟨j', y, rfl⟩
  · exact key n (by omega) (by simp)
  · have := hjA y (by simp)
    refine key (val y + k) (by omega) fun x => ?_
    simp
    omega

/-- Lemma 5 of `finite.md`. -/
theorem lemma5 (val : ℕ → ℤ) (k c n t : ℤ) (hk : 0 ≤ k) (hnt : n ≤ t + k)
    (U : Finset ℕ) :
    0 ≤ ∑ u ∈ arr U (fun u => Valid val k u ∧ (∀ x ∈ u.head?, val x ≤ n) ∧
      ∀ x ∈ u.getLast?, t ≤ val x), w val c u := by
  change 0 ≤ ∑ u ∈ arr U (Wd val k n t), w val c u
  induction hN : U.card using Nat.strong_induction_on generalizing U n t with
  | _ N ih =>
    subst hN
    by_cases h1 : Even U.card ∧ t - 1 ≤ c
    · exact lemma5_even hnt h1.2 U h1.1
    rcases lt_or_ge n t with h | h
    · refine sum_last h U (fun l hl _ => ?_) ?_
      · exact ih _ (card_erase_lt_of_mem hl) n _ (by omega) _ rfl
      · by_cases h2 : Even U.card
        · exact .inr (not_le.mp fun h3 => h1 ⟨h2, by omega⟩)
        · exact .inl (Nat.not_even_iff_odd.mp h2)
    · rcases le_or_gt c n with hc | hc
      · exact lemma7 val k c n t hnt hc U
      · have h2 : Odd U.card := Nat.not_even_iff_odd.mp fun h2 =>
          h1 ⟨h2, by omega⟩
        exact (wd_blockClass hnt).sum_nonneg val c U fun V _ hV =>
          sum_blk_odd hk h hc V (hV h2)

end Copart
