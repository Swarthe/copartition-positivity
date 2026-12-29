import Copart.Finite.Blocks
import Copart.Finite.Dual

/-!
# Blocks of the words in `W(n, t)`, and Lemma 7

`Wd` is the class `W(n, t)` of `finite.md`, with the empty word. A block
(`Blk`) is a non-empty word of `W(n, t)` without inner cut. For
`t ≤ n ≤ t + k` the words of `W(n, t)` are the free sequences of blocks,
and a block is `j ++ g` with the letters of `j` below `t` and those of
`g` at least `t`. `lemma7` is Lemma 5 for `c ≤ n`.
-/

open MvPolynomial Finset

noncomputable section

namespace Copart

open Classical

/-! ## Sums over free sequences of blocks -/

/-- If the sum of `w` over the blocks on `V` is non-negative for all
`V ⊆ U`, of odd size if `U` has odd size, so is the sum over the free
sequences of blocks on `U`. -/
lemma BlockClass.sum_nonneg {B P : List ℕ → Prop} (h : BlockClass B P)
    (val : ℕ → ℤ) (c : ℤ) (U : Finset ℕ)
    (hB : ∀ V ⊆ U, (Odd U.card → Odd V.card) →
      0 ≤ ∑ u ∈ arr V B, w val c u) :
    0 ≤ ∑ u ∈ arr U P, w val c u := by
  have hU : U ⊆ range (U.sup id + 1) := fun x hx =>
    mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))
  have hb := h.blockEq val c (U.sup id + 1)
  rw [← coeff_G _ P (w val c) hU, hb.coeff_S (ML_indU U), coeff_mul]
  refine Finset.sum_nonneg fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  obtain ⟨V, hV⟩ := ((ML_indU U).left hx).exists_indU
  have hVU : V ⊆ U := fun i hi => by
    have h1 := congrArg (fun f => f i) hx
    simp only [hV, add_apply, indU_apply, hi, ite_true] at h1
    by_contra h2
    simp [h2] at h1
  have hd := degree_of_add hx
  rw [hV, degree_indU, degree_indU] at hd
  by_cases hp : Odd U.card → Odd V.card
  · refine mul_nonneg ?_ (hb.NN_V _ ((ML_indU U).right hx))
    rw [hV, coeff_G _ B (w val c) (hVU.trans hU)]
    exact hB V hVU hp
  · push Not at hp
    rw [hb.EvenDeg_V _ ((ML_indU U).right hx), mul_zero]
    have h1 := hp.1
    rw [hd, Nat.odd_add] at h1
    by_contra h2
    exact Nat.not_odd_iff_even.mpr hp.2 (h1.mpr (Nat.not_odd_iff_even.mp h2))

/-! ## Values of `w` -/

lemma w_eq_zero {val : ℕ → ℤ} {c : ℤ} {u : List ℕ}
    (h : ∀ x ∈ u, c < val x) : w val c u = 0 := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    have h1 : ¬ val x ≤ c := not_le.mpr (h x List.mem_cons_self)
    simp [w, h1, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

lemma w_all {val : ℕ → ℤ} {c : ℤ} {u : List ℕ} (h : ∀ x ∈ u, val x ≤ c) :
    w val c u = if Even u.length then 0 else 1 := by
  induction u with
  | nil => simp [w]
  | cons x u ih =>
    have h1 : val x ≤ c := h x List.mem_cons_self
    simp only [w, h1, ite_true, List.length_cons, Nat.even_add_one,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    by_cases h : Even u.length <;> simp [h]

/-! ## The class `W(n, t)` and its blocks -/

variable (val : ℕ → ℤ) (k n t : ℤ)

/-- Valid words with first letter `≤ n` and last letter `≥ t`. -/
def Wd (u : List ℕ) : Prop := Valid val k u ∧ (∀ x ∈ u.head?, val x ≤ n) ∧
  ∀ x ∈ u.getLast?, t ≤ val x

/-- No step goes from a letter `≥ t` to a letter `≤ n`. -/
def NoCut (u : List ℕ) : Prop :=
  u.IsChain fun x y => ¬ (t ≤ val x ∧ val y ≤ n)

/-- Blocks. -/
def Blk (u : List ℕ) : Prop := u ≠ [] ∧ Wd val k n t u ∧ NoCut val n t u

variable {val k n t}

lemma exists_first_cut (u : List ℕ) (hu : u ≠ []) :
    ∃ v v', u = v ++ v' ∧ v ≠ [] ∧ NoCut val n t v ∧
      (v' ≠ [] → ∃ x ∈ v.getLast?, t ≤ val x) ∧
        ∀ y ∈ v'.head?, val y ≤ n := by
  induction u with
  | nil => exact absurd rfl hu
  | cons x u ih =>
    cases u with
    | nil => exact ⟨[x], [], by simp [NoCut]⟩
    | cons y u =>
      by_cases h : t ≤ val x ∧ val y ≤ n
      · exact ⟨[x], y :: u, by simp [NoCut, h.1, h.2]⟩
      · obtain ⟨v, v', h1, h2, h3, h4, h5⟩ := ih (by simp)
        obtain ⟨z, v, rfl⟩ := List.exists_cons_of_ne_nil h2
        obtain ⟨rfl, -⟩ := List.cons.inj h1
        refine ⟨x :: y :: v, v', by simp [h1], by simp, ?_, ?_, h5⟩
        · exact List.isChain_cons_cons.mpr ⟨h, h3⟩
        · simpa using h4

lemma uniq_aux {v v' a x' : List ℕ} (hv : v ≠ [])
    (hl : ∀ x ∈ v.getLast?, t ≤ val x) (hc : NoCut val n t (v ++ a))
    (hh : ∀ y ∈ v'.head?, val y ≤ n) (h : v' = a ++ x') : a = [] := by
  cases a with
  | nil => rfl
  | cons y a =>
    exfalso
    have h1 := (List.isChain_append.mp hc).2.2 (v.getLast hv)
      (List.getLast?_eq_getLast_of_ne_nil hv) y (by simp)
    exact h1 ⟨hl _ (List.getLast?_eq_getLast_of_ne_nil hv),
      hh y (by simp [h])⟩

lemma wd_blockClass (hnt : n ≤ t + k) :
    BlockClass (Blk val k n t) (Wd val k n t) where
  nil := by simp [Wd, Valid]
  ne v hv := hv.1
  split u _ hu hne := by
    obtain ⟨v, v', rfl, h1, h2, h3, h4⟩ :=
      exists_first_cut (val := val) (n := n) (t := t) u hne
    obtain ⟨hv, hh, hl⟩ := hu
    have hv := List.isChain_append.mp hv
    refine ⟨v, v', rfl, ⟨h1, ⟨hv.1, ?_, ?_⟩, h2⟩, hv.2.1, h4, ?_⟩
    · intro x hx
      exact hh x (by rw [List.head?_append]; simp_all)
    · intro x hx
      by_cases h : v' = []
      · exact hl x (by simpa [h] using hx)
      · obtain ⟨y, hy, hy'⟩ := h3 h
        rwa [Option.mem_unique hx hy]
    · intro x hx
      exact hl x (by rw [List.getLast?_append]; simp_all)
  join v v' _ hv hv' := by
    obtain ⟨h1, ⟨h2, h3, h4⟩, -⟩ := hv
    obtain ⟨h5, h6, h7⟩ := hv'
    refine ⟨List.isChain_append.mpr ⟨h2, h5, fun x hx y hy => ?_⟩, ?_, ?_⟩
    · have := h4 x hx
      have := h6 y hy
      linarith
    · intro x hx
      rw [List.head?_append_of_ne_nil _ h1] at hx
      exact h3 x hx
    · intro x hx
      by_cases h : v' = []
      · exact h4 x (by simpa [h] using hx)
      · rw [List.getLast?_append_of_ne_nil _ h] at hx
        exact h7 x hx
  uniq v v' x x' _ hv hv' hx hx' h := by
    rcases List.append_eq_append_iff.mp h with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
    · have := uniq_aux hv.1 hv.2.1.2.2 (h1 ▸ hx.2.2) hv'.2.1 h2
      simp [h1, this]
    · have := uniq_aux hx.1 hx.2.1.2.2 (h1 ▸ hv.2.2) hx'.2.1 h2
      simp [h1, this]

/-! ## The two parts of a block -/

lemma noCut_high {x : ℕ} {u : List ℕ} (htn : t ≤ n) (hx : t ≤ val x)
    (h : NoCut val n t (x :: u)) : ∀ y ∈ u, n < val y := by
  induction u generalizing x with
  | nil => simp
  | cons y u ih =>
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.mp h
    have h3 : n < val y := by
      by_contra h4
      exact h1 ⟨hx, not_lt.mp h4⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h3
    · exact ih (by linarith) h2 z hz

lemma noCut_split (htn : t ≤ n) {u : List ℕ} (hu : u ≠ [])
    (hl : ∀ x ∈ u.getLast?, t ≤ val x) (h : NoCut val n t u) :
    ∃ j g, u = j ++ g ∧ (∀ x ∈ j, val x < t) ∧ ∀ x ∈ g, t ≤ val x := by
  induction u with
  | nil => exact absurd rfl hu
  | cons x u ih =>
    by_cases hx : t ≤ val x
    · refine ⟨[], x :: u, rfl, by simp, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact htn.trans (noCut_high htn hx h y hy).le
    · have hne : u ≠ [] := by
        rintro rfl
        exact hx (hl x (by simp))
      obtain ⟨j, g, rfl, h1, h2⟩ := ih hne
        (fun y hy => hl y (by
          rw [← List.singleton_append, List.getLast?_append_of_ne_nil _ hne]
          exact hy)) (List.isChain_cons.mp h).2
      refine ⟨x :: j, g, rfl, fun y hy => ?_, h2⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact not_le.mp hx
      · exact h1 y hy

/-- Blocks in terms of their two parts. -/
lemma blk_append (htn : t ≤ n) {j g : List ℕ} {x : ℕ}
    (hj : ∀ x ∈ j, val x < t) (hg : ∀ y ∈ x :: g, t ≤ val y) :
    Blk val k n t (j ++ x :: g) ↔
      (Valid val k (x :: g) ∧ ∀ y ∈ g, n < val y) ∧ Valid val k j ∧
        (∀ y ∈ j.getLast?, val x - val y ≤ k) ∧ (j = [] → val x ≤ n) := by
  have hc : NoCut val n t (j ++ x :: g) ↔ ∀ y ∈ g, n < val y := by
    constructor
    · intro h
      exact noCut_high htn (hg x List.mem_cons_self)
        (List.isChain_append.mp h).2.1
    · intro h
      refine List.isChain_append.mpr ⟨?_, ?_, ?_⟩
      · refine (List.pairwise_of_forall_mem_list fun a ha b _ h => ?_).isChain
        exact absurd h.1 (not_le.mpr (hj a ha))
      · refine (List.pairwise_cons.mpr ⟨fun y hy h1 => ?_, ?_⟩).isChain
        · exact absurd h1.2 (not_le.mpr (h y hy))
        · exact List.pairwise_of_forall_mem_list fun a _ b hb h1 =>
            absurd h1.2 (not_le.mpr (h b hb))
      · intro a ha b _ h
        exact absurd h.1 (not_le.mpr (hj a (List.mem_of_mem_getLast? ha)))
  have hl : ∀ y ∈ (j ++ x :: g).getLast?, t ≤ val y := fun y hy => by
    rw [List.getLast?_append_of_ne_nil _ (by simp)] at hy
    exact hg y (List.mem_of_mem_getLast? hy)
  have hh : (∀ y ∈ (j ++ x :: g).head?, val y ≤ n) ↔
      (j = [] → val x ≤ n) := by
    cases j with
    | nil => simp
    | cons a j =>
      have := hj a List.mem_cons_self
      simp
      linarith
  have hv : Valid val k (j ++ x :: g) ↔ Valid val k j ∧
      Valid val k (x :: g) ∧ ∀ y ∈ j.getLast?, val x - val y ≤ k := by
    unfold Valid
    rw [List.isChain_append]
    simp
  have hne : j ++ x :: g ≠ [] := by simp
  rw [Blk, Wd, hc, hh, hv]
  tauto

/-- The sum over blocks, by the part `g`. -/
lemma sum_blk (htn : t ≤ n) (U : Finset ℕ) (F : List ℕ → ℤ) :
    ∑ u ∈ arr U (Blk val k n t), F u =
      ∑ g ∈ arr (U.filter fun x => ¬ val x < t) (fun _ => True),
        ∑ j ∈ arr (U.filter fun x => val x < t)
          (fun j => Blk val k n t (j ++ g)), F (j ++ g) := by
  rw [← sum_arr_append (disjoint_filter_filter_not U U _),
    filter_union_filter_not_eq]
  rw [filter_union_filter_not_eq]
  rintro u - hu ⟨h1, h2, h3⟩
  obtain ⟨j, g, rfl, h4, h5⟩ := noCut_split htn h1 h2.2.2 h3
  refine ⟨j, g, rfl, ?_, ?_⟩
  · ext x
    simp only [← hu, mem_filter, List.mem_toFinset, List.mem_append]
    refine ⟨fun h => ⟨.inl h, h4 x h⟩, fun h => h.1.resolve_right fun h' => ?_⟩
    exact absurd h.2 (not_lt.mpr (h5 x h'))
  · ext x
    simp only [← hu, mem_filter, List.mem_toFinset, List.mem_append, not_lt]
    refine ⟨fun h => ⟨.inr h, h5 x h⟩, fun h => h.1.resolve_left fun h' => ?_⟩
    exact absurd h.2 (not_le.mpr (h4 x h'))

/-! ## Lemma 7 -/

/-- Induction step for `n < t`: remove the last letter. -/
lemma sum_last {c : ℤ} (hnt : n < t) (U : Finset ℕ)
    (h : ∀ l ∈ U, t ≤ val l →
      0 ≤ ∑ u ∈ arr (U.erase l) (Wd val k n (val l - k)), w val c u)
    (hp : Odd U.card ∨ c < t) :
    0 ≤ ∑ u ∈ arr U (Wd val k n t), w val c u := by
  rcases U.eq_empty_or_nonempty with rfl | hU
  · refine Finset.sum_nonneg fun u hu => ?_
    rw [List.length_eq_zero_iff.mp (length_of_mem_arr hu)]
    simp [w]
  rw [sum_arr_concat hU]
  refine Finset.sum_nonneg fun l hl => ?_
  by_cases htl : t ≤ val l
  swap
  · rw [arr_eq_empty, sum_empty]
    exact fun u _ _ hu => htl (hu.2.2 l (by simp))
  have e : ∀ u : List ℕ, Wd val k n t (u ++ [l]) ↔
      u ≠ [] ∧ Wd val k n (val l - k) u := by
    intro u
    by_cases hu : u = []
    · subst hu
      simp only [ne_eq, not_true, false_and, iff_false]
      intro h
      have := h.2.1 l (by simp)
      linarith
    · have h1 : (∀ x ∈ u.getLast?, val l - val x ≤ k) ↔
          ∀ x ∈ u.getLast?, val l - k ≤ val x := by
        refine forall₂_congr fun x _ => ?_
        constructor <;> intro <;> linarith
      unfold Wd Valid
      rw [List.isChain_append, List.head?_append_of_ne_nil _ hu, ← h1]
      simp [hu, htl]
      tauto
  by_cases hV : U.erase l = ∅
  · rw [arr_eq_empty, sum_empty]
    intro u _ hu h1
    rw [hV, List.toFinset_eq_empty_iff] at hu
    exact ((e u).mp h1).1 hu
  rw [arr_congr (q := Wd val k n (val l - k))]
  · refine (h l hl htl).trans (Finset.sum_le_sum fun u hu => ?_)
    have h1 := length_of_mem_arr hu
    rw [card_erase_of_mem hl] at h1
    rw [w_append]
    rcases hp with hp | hp
    · have h2 : Even u.length := by
        rw [h1]
        exact Nat.Odd.sub_odd hp odd_one
      rw [h2.neg_one_pow]
      simp only [w]
      split_ifs <;> omega
    · have h2 : ¬ val l ≤ c := by omega
      simp [w, h2]
  · intro u _ hu
    rw [e, and_iff_right]
    rintro rfl
    exact hV (by simpa using hu.symm)

/-- The sum over one block for `c ≤ n`. -/
lemma sum_blk_nonneg {c : ℤ} (hcn : c ≤ n) (htn : t ≤ n) (U : Finset ℕ)
    (ih : ∀ V : Finset ℕ, V.card < U.card → ∀ n' t', c ≤ n' → n' ≤ t' + k →
      0 ≤ ∑ u ∈ arr V (Wd val k n' t'), w val c u) :
    0 ≤ ∑ u ∈ arr U (Blk val k n t), w val c u := by
  rw [sum_blk htn]
  refine Finset.sum_nonneg fun g hg => ?_
  have hgU := (mem_arr.mp hg).1.2
  have hgt : ∀ y ∈ g, t ≤ val y := fun y hy => by
    rw [← List.mem_toFinset, hgU, mem_filter] at hy
    exact not_lt.mp hy.2
  have hjt : ∀ j : List ℕ, j.toFinset = U.filter (fun x => val x < t) →
      ∀ y ∈ j, val y < t := fun j hj y hy => by
    rw [← List.mem_toFinset, hj, mem_filter] at hy
    exact hy.2
  cases g with
  | nil =>
    rw [arr_eq_empty, sum_empty]
    intro j _ hj h
    rw [List.append_nil] at h
    exact not_le.mpr (hjt j hj _ (List.getLast_mem h.1))
      (h.2.1.2.2 _ (List.getLast?_eq_getLast_of_ne_nil h.1))
  | cons x g =>
    by_cases hT : Valid val k (x :: g) ∧ ∀ y ∈ g, n < val y
    swap
    · rw [arr_eq_empty, sum_empty]
      exact fun j _ hj h => hT ((blk_append htn (hjt j hj) hgt).mp h).1
    have hwg : w val c g = 0 :=
      w_eq_zero fun y hy => hcn.trans_lt (hT.2 y hy)
    by_cases hx : val x ≤ c
    · refine Finset.sum_nonneg fun j hj => ?_
      have h1 : ∀ y ∈ j, val y ≤ c := fun y hy =>
        ((hjt j (mem_arr.mp hj).1.2 y hy).trans_le
          ((hgt x List.mem_cons_self).trans hx)).le
      rw [w_append, w_all h1, w, hwg]
      by_cases h : Even j.length
      · simp [h, hx]
      · simp [h, hx, (Nat.not_even_iff_odd.mp h).neg_one_pow]
    · have e : ∀ j, w val c (j ++ x :: g) = w val c j := fun j => by
        simp [w_append, w, hwg, hx]
      simp only [e]
      by_cases hc : c < t
      swap
      · refine Finset.sum_nonneg fun j hj => (w_bounds val c ?_).1
        intro y hy
        have := hjt j (mem_arr.mp hj).1.2 y hy
        omega
      by_cases hJ : U.filter (fun x => val x < t) = ∅
      · refine Finset.sum_nonneg fun j hj => ?_
        have := (mem_arr.mp hj).1.2
        rw [hJ, List.toFinset_eq_empty_iff] at this
        simp [this, w]
      rw [arr_congr (q := Wd val k (t - 1) (val x - k))]
      · refine ih _ ?_ _ _ (by omega) ?_
        · refine card_lt_card (filter_ssubset.mpr ⟨x, ?_, ?_⟩)
          · have : x ∈ (x :: g).toFinset := by simp
            rw [hgU] at this
            exact (mem_filter.mp this).1
          · exact not_lt.mpr (hgt x List.mem_cons_self)
        · have := hgt x List.mem_cons_self
          omega
      · intro j _ hj
        have hj0 : j ≠ [] := by
          rintro rfl
          exact hJ hj.symm
        rw [blk_append htn (hjt j hj) hgt, and_iff_right hT]
        refine and_congr_right fun _ => ?_
        rw [and_iff_left fun h => absurd h hj0, and_iff_right]
        · refine forall₂_congr fun y _ => ?_
          constructor <;> intro <;> linarith
        · intro y hy
          have := hjt j hj y (List.mem_of_mem_head? hy)
          omega

/-- Lemma 7 of `finite.md`. -/
theorem lemma7 (val : ℕ → ℤ) (k c n t : ℤ) (hnt : n ≤ t + k) (hcn : c ≤ n)
    (U : Finset ℕ) : 0 ≤ ∑ u ∈ arr U (Wd val k n t), w val c u := by
  induction hN : U.card using Nat.strong_induction_on generalizing U n t with
  | _ N ih =>
    subst hN
    rcases lt_or_ge n t with h | h
    · refine sum_last h U (fun l hl htl => ?_) (.inr (by omega))
      exact ih _ (card_erase_lt_of_mem hl) n _ (by omega) hcn _ rfl
    · refine (wd_blockClass hnt).sum_nonneg val c U fun V hV _ => ?_
      refine sum_blk_nonneg hcn h V fun V' hV' n' t' h1 h2 => ?_
      exact ih _ (hV'.trans_le (card_le_card hV)) n' t' h2 h1 _ rfl

end Copart
