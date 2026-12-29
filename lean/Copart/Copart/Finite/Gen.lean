import Copart.Main

/-!
# Classes of labelled words and their generating functions

Letters are natural numbers with an arbitrary `val : ℕ → ℤ`. `arr U p`
is the set of arrangements of `U` with property `p`; `G b p F` is the
generating function, with weight `F`, of the words without repetition on
letters `< b` with property `p`. `NN_signed` replaces Fact 1 of
`finite.md`: it bounds signed sums over free sequences of blocks.
-/

open MvPolynomial Finset

noncomputable section

namespace Copart

open Classical

/-- Arrangements of `U` with property `p`. -/
def arr (U : Finset ℕ) (p : List ℕ → Prop) : Finset (List ℕ) :=
  (Multiset.lists U.val).toFinset.filter p

lemma mem_arr {U : Finset ℕ} {p : List ℕ → Prop} {u : List ℕ} :
    u ∈ arr U p ↔ (u.Nodup ∧ u.toFinset = U) ∧ p u := by
  simp only [arr, mem_filter, Multiset.mem_toFinset, Multiset.mem_lists_iff,
    Multiset.quot_mk_to_coe]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h
    have hn : u.Nodup := by
      have := U.nodup
      rw [h] at this
      exact Multiset.coe_nodup.mp this
    refine ⟨hn, ?_⟩
    ext x
    rw [List.mem_toFinset, ← Finset.mem_val, h, Multiset.mem_coe]
  · rintro ⟨hn, rfl⟩
    rw [List.toFinset_val, hn.dedup]

/-- Generating function of the words on letters `< b` with property `p`,
weighted by `F`. -/
def G (b : ℕ) (p : List ℕ → Prop) (F : List ℕ → ℤ) : Poly :=
  ∑ u ∈ (words b).filter p, C (F u) * mon u

lemma coeff_G (b : ℕ) (p : List ℕ → Prop) (F : List ℕ → ℤ) {U : Finset ℕ}
    (hU : U ⊆ range b) : (G b p F).coeff (indU U) = ∑ u ∈ arr U p, F u := by
  have e : arr U p = ((words b).filter p).filter fun u => u.toFinset = U := by
    ext u
    simp only [mem_arr, mem_filter, mem_words]
    constructor
    · rintro ⟨⟨h1, rfl⟩, h3⟩
      exact ⟨⟨⟨h1, fun x hx => mem_range.mp (hU (List.mem_toFinset.mpr hx))⟩,
        h3⟩, rfl⟩
    · rintro ⟨⟨⟨h1, -⟩, h3⟩, h4⟩
      exact ⟨⟨h1, h4⟩, h3⟩
  rw [G, coeff_sum, e, Finset.sum_filter (s := (words b).filter p)]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hn : u.Nodup := (mem_words.mp (mem_filter.mp hu).1).1
  rw [coeff_C_mul, mon_eq, coeff_monomial]
  by_cases h : u.toFinset = U
  · have e : expo u = indU U := (expo_eq_indU hn U).mpr h
    simp [h, e]
  · have e : ¬ indU U = expo u := fun e => h ((expo_eq_indU hn U).mp e.symm)
    simp [h, e]

/-- Every multilinear exponent vector is some `indU U`. -/
lemma ML.exists_indU {m : ℕ →₀ ℕ} (hm : ML m) : ∃ U, m = indU U := by
  refine ⟨m.support, ?_⟩
  ext i
  rw [indU_apply]
  have h1 := hm i
  by_cases h : m i = 0
  · simp [h]
  · have : i ∈ m.support := Finsupp.mem_support_iff.mpr h
    simp only [this, ite_true]
    omega

lemma NN_G {b : ℕ} {p : List ℕ → Prop} {F : List ℕ → ℤ}
    (h : ∀ U ⊆ range b, 0 ≤ ∑ u ∈ arr U p, F u) : NN (G b p F) := by
  intro m hm
  obtain ⟨U, rfl⟩ := hm.exists_indU
  by_cases hU : U ⊆ range b
  · rw [coeff_G b p F hU]
    exact h U hU
  · rw [G, coeff_sum]
    refine Finset.sum_nonneg fun u hu => ?_
    obtain ⟨hn, hb⟩ := mem_words.mp (mem_filter.mp hu).1
    have e : ¬ indU U = expo u := fun e => hU fun x hx => by
      rw [← (expo_eq_indU hn U).mp e.symm, List.mem_toFinset] at hx
      exact mem_range.mpr (hb x hx)
    rw [coeff_C_mul, mon_eq, coeff_monomial]
    simp [e]

/-- Generating functions multiply when words split uniquely. -/
lemma π_G_append (b : ℕ) {p q r : List ℕ → Prop} {F H K : List ℕ → ℤ}
    (hsplit : ∀ u, u.Nodup → r u → ∃ v v', u = v ++ v' ∧ p v ∧ q v')
    (hjoin : ∀ v v', (v ++ v').Nodup → p v → q v' → r (v ++ v'))
    (huniq : ∀ v v' x x', (v ++ v').Nodup → p v → q v' → p x → q x' →
      v ++ v' = x ++ x' → v = x)
    (hK : ∀ v v', (v ++ v').Nodup → p v → q v' → K (v ++ v') = F v * H v') :
    π (G b r K) = π (G b p F) * π (G b q H) := by
  have h := pairs_prod ((words b).filter p) ((words b).filter q)
    (fun u => C (F u)) (fun u => C (H u))
  rw [G, G, G, ← h]
  congr 1
  symm
  have hnd : ∀ x ∈ (((words b).filter p) ×ˢ ((words b).filter q)).filter
      (fun x => x.1.Disjoint x.2), (x.1 ++ x.2).Nodup := by
    intro x hx
    simp only [mem_filter, mem_product, mem_words] at hx
    exact List.nodup_append'.mpr ⟨hx.1.1.1.1, hx.1.2.1.1, hx.2⟩
  refine Finset.sum_bij (fun x _ => x.1 ++ x.2) ?_ ?_ ?_ ?_
  · intro x hx
    have hn := hnd x hx
    simp only [mem_filter, mem_product, mem_words] at hx ⊢
    refine ⟨⟨hn, fun y hy => ?_⟩, hjoin _ _ hn hx.1.1.2 hx.1.2.2⟩
    rcases List.mem_append.mp hy with hy | hy
    · exact hx.1.1.1.2 y hy
    · exact hx.1.2.1.2 y hy
  · intro x hx y hy hxy
    have hn := hnd x hx
    simp only [mem_filter, mem_product] at hx hy
    have h1 := huniq _ _ _ _ hn hx.1.1.2 hx.1.2.2 hy.1.1.2 hy.1.2.2 hxy
    refine Prod.ext h1 ?_
    rw [h1] at hxy
    exact List.append_cancel_left hxy
  · intro u hu
    simp only [mem_filter, mem_words] at hu
    obtain ⟨v, v', rfl, hv, hv'⟩ := hsplit u hu.1.1 hu.2
    obtain ⟨h1, h2, h3⟩ := List.nodup_append'.mp hu.1.1
    refine ⟨(v, v'), ?_, rfl⟩
    simp only [mem_filter, mem_product, mem_words]
    exact ⟨⟨⟨⟨h1, fun x hx => hu.1.2 x (List.mem_append_left _ hx)⟩, hv⟩,
      ⟨h2, fun x hx => hu.1.2 x (List.mem_append_right _ hx)⟩, hv'⟩, h3⟩
  · intro x hx
    have hn := hnd x hx
    simp only [mem_filter, mem_product] at hx
    rw [hK _ _ hn hx.1.1.2 hx.1.2.2, mon_append, map_mul]

/-! ## Non-negative solutions of fixed-point equations -/

/-- `NN` up to total degree `< n`. -/
def NNd (n : ℕ) (p : Poly) : Prop :=
  ∀ m, ML m → m.degree < n → 0 ≤ p.coeff m

lemma NN_iff_NNd {p : Poly} : NN p ↔ ∀ n, NNd n p :=
  ⟨fun h _ m hm _ => h m hm, fun h m hm => h (m.degree + 1) m hm (by omega)⟩

lemma NNd.step {n : ℕ} {S H P T : Poly} (hP : NN P) (hP0 : P.coeff 0 = 0)
    (hH : NNd (n + 1) H) (hT : NNd n T) (h : π S = π (H + P * T)) :
    NNd (n + 1) S := by
  intro m hm hd
  have h1 := π_eq.mp h m hm
  have h0 : (S - (H + P * T)).coeff m =
      S.coeff m - (H.coeff m + (P * T).coeff m) := by simp
  rw [h0] at h1
  have h2 : 0 ≤ (P * T).coeff m := by
    rw [coeff_mul]
    refine Finset.sum_nonneg fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h0 : x.1 = 0
    · rw [h0, hP0, zero_mul]
    · refine mul_nonneg (hP _ (hm.left hx)) (hT _ (hm.right hx) ?_)
      have h3 : x.1.degree ≠ 0 := fun h => h0 ((Finsupp.degree_eq_zero_iff _).mp h)
      have h4 : m.degree = x.1.degree + x.2.degree := by
        rw [← hx, map_add]
      omega
  have := hH m hm hd
  linarith

/-- If `S = H + P S` modulo `J` with `P`, `H` non-negative and `P`
without constant term, then `S` is non-negative. -/
lemma NN_of_fix {S H P : Poly} (hP : NN P) (hP0 : P.coeff 0 = 0) (hH : NN H)
    (h : π S = π (H + P * S)) : NN S := by
  rw [NN_iff_NNd]
  intro n
  induction n with
  | zero => intro m _ h; omega
  | succ n ih => exact NNd.step hP hP0 (NN_iff_NNd.mp hH _) ih h

/-- `S = H / ((1 - E)^2 - O^2)` is non-negative. -/
lemma NN_of_signed {S H E O : Poly} (hE : NN E) (hO : NN O) (hH : NN H)
    (hE0 : E.coeff 0 = 0) (hO0 : O.coeff 0 = 0)
    (h : π (S * ((1 - E) ^ 2 - O ^ 2)) = π H) : NN S := by
  have hOO : (O * O).coeff 0 = 0 := by
    have : constantCoeff (O * O) = 0 := by
      rw [map_mul, constantCoeff_eq, hO0, zero_mul]
    simpa [constantCoeff_eq] using this
  have key : ∀ n, NNd n S ∧ NNd n ((1 - E) * S) := by
    intro n
    induction n with
    | zero => exact ⟨fun m _ h => by omega, fun m _ h => by omega⟩
    | succ n ih =>
      have h1 : NNd (n + 1) ((1 - E) * ((1 - E) * S)) := by
        refine NNd.step (hO.mul hO) hOO (NN_iff_NNd.mp hH _) ih.1 ?_
        rw [map_add, ← h, ← map_add]
        congr 1
        ring
      have h2 : NNd (n + 1) ((1 - E) * S) := by
        refine NNd.step hE hE0 h1 ih.2 ?_
        congr 1
        ring
      refine ⟨NNd.step hE hE0 h2 ih.1 ?_, h2⟩
      congr 1
      ring
  exact NN_iff_NNd.mpr fun n => (key n).1

/-- Signed sums over free sequences of blocks. `E`, `O` count the blocks
of even and odd length, `H` is the sum of `w` over one block, `N` counts
the sequences and `S` is the sum of `w` over them. -/
lemma signed_eq {S N H E O : Poly} (hN : π N = π (1 + (E + O) * N))
    (hS : π S = π (H * N + (E - O) * S)) :
    π (S * ((1 - E) ^ 2 - O ^ 2)) = π H := by
  simp only [map_mul, map_add, map_sub, map_pow, map_one] at *
  linear_combination (1 - π E - π O) * hS + π H * hN

end Copart
