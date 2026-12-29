import Copart.Finite.Fact2

/-!
# Lemma 8 of `finite.md`

The words with all letters `≤ θ + k`, valid and with last letter `≥ θ`
are the free sequences of blocks `j ++ [b]`, where `b ≥ θ`, the letters
of `j` are `< θ` and `j` is empty or ends in a letter `≥ b - k`. With
`N`, `S`, `E`, `O`, `H`, `V` as in `Blocks.lean`,
`N - S = 1 + (O^2 - E^2) V + (E + O - H) V`. The first bracket is
non-negative by `fact2`, the second by induction on the number of letters.
-/

open MvPolynomial Finset

noncomputable section

namespace Copart

open Classical

variable (val : ℕ → ℤ) (k c θ : ℤ)

/-- Valid words on letters `≤ θ + k` with last letter `≥ θ`. -/
def P8 (u : List ℕ) : Prop :=
  (∀ x ∈ u, val x ≤ θ + k) ∧ Valid val k u ∧ ∀ x ∈ u.getLast?, θ ≤ val x

/-- The last letters of blocks. -/
def T8 (b : ℕ) : Prop := θ ≤ val b ∧ val b ≤ θ + k

/-- The blocks. -/
def B8 (v : List ℕ) : Prop :=
  ∃ j b, v = j ++ [b] ∧ T8 val k θ b ∧ Kp val k θ (val b - k) j

lemma P8_split : ∀ u, P8 val k θ u → u ≠ [] →
    ∃ v v', u = v ++ v' ∧ B8 val k θ v ∧ P8 val k θ v' := by
  intro u
  induction u with
  | nil => intro _ h; exact absurd rfl h
  | cons x t ih =>
    intro hu _
    obtain ⟨h1, h2, h3⟩ := hu
    have ht : t ≠ [] → P8 val k θ t := fun hne =>
      ⟨fun y hy => h1 y (List.mem_cons_of_mem _ hy), h2.tail, fun y hy =>
        h3 y (by
          rw [List.getLast?_cons]
          rw [Option.mem_def] at hy ⊢
          simp [hy])⟩
    by_cases hx : θ ≤ val x
    · refine ⟨[x], t, rfl, ⟨[], x, rfl, ⟨hx, h1 x List.mem_cons_self⟩, ?_⟩, ?_⟩
      · exact ⟨by simp, List.isChain_nil, by simp⟩
      · rcases eq_or_ne t [] with rfl | hne
        · exact ⟨by simp, List.isChain_nil, by simp⟩
        · exact ht hne
    · have hne : t ≠ [] := by
        rintro rfl
        exact hx (h3 x (by simp))
      obtain ⟨v, v', rfl, ⟨j, b, rfl, hb, hj⟩, hv'⟩ := ih (ht hne) hne
      refine ⟨x :: (j ++ [b]), v', rfl, ⟨x :: j, b, rfl, hb, ?_⟩, hv'⟩
      have e : x :: (j ++ [b] ++ v') = (x :: j) ++ b :: v' := by simp
      rw [e, valid_append_cons] at h2
      refine ⟨?_, h2.1, fun y hy => ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact not_le.mp hx
        · exact hj.1 y hy
      · have := h2.2.1 y hy
        linarith

lemma block_uniq : ∀ (j j' : List ℕ) (b b' : ℕ) (v v' : List ℕ),
    (∀ x ∈ j, val x < θ) → (∀ x ∈ j', val x < θ) → θ ≤ val b → θ ≤ val b' →
    j ++ b :: v = j' ++ b' :: v' → j = j' ∧ b = b' := by
  intro j
  induction j with
  | nil =>
    intro j' b b' v v' _ hj' hb _ h
    cases j' with
    | nil => exact ⟨rfl, (List.cons.inj h).1⟩
    | cons y t =>
      have := (List.cons.inj h).1
      have := hj' y List.mem_cons_self
      simp_all
      omega
  | cons x j ih =>
    intro j' b b' v v' hj hj' hb hb' h
    cases j' with
    | nil =>
      have h1 : x = b' := (List.cons.inj h).1
      have := hj x List.mem_cons_self
      rw [h1] at this
      omega
    | cons y t =>
      obtain ⟨rfl, h2⟩ := List.cons.inj h
      obtain ⟨rfl, rfl⟩ := ih t b b' v v'
        (fun z hz => hj z (List.mem_cons_of_mem _ hz))
        (fun z hz => hj' z (List.mem_cons_of_mem _ hz)) hb hb' h2
      exact ⟨rfl, rfl⟩

lemma blockClass8 (hk : 0 ≤ k) : BlockClass (B8 val k θ) (P8 val k θ) where
  nil := ⟨by simp, List.isChain_nil, by simp⟩
  ne := by
    rintro v ⟨j, b, rfl, -⟩
    simp
  split := fun u _ hu hne => P8_split val k θ u hu hne
  join := by
    rintro v v' - ⟨j, b, rfl, hb, hj⟩ ⟨h1, h2, h3⟩
    have e : j ++ [b] ++ v' = j ++ b :: v' := by simp
    rw [e]
    refine ⟨fun x hx => ?_, ?_, fun x hx => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · have := hj.1 x hx
        linarith
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hb.2
        · exact h1 x hx
    · rw [valid_append_cons]
      refine ⟨hj.2.1, fun x hx => ?_, h2, fun y hy => ?_⟩
      · have := hj.2.2 x hx
        linarith
      · have := h1 y (List.mem_of_mem_head? hy)
        have := hb.1
        linarith
    · rw [List.getLast?_append, List.getLast?_cons] at hx
      cases h : v'.getLast? with
      | none =>
        simp only [h, Option.getD_none, Option.some_or, Option.mem_def,
          Option.some.injEq] at hx
        exact hx ▸ hb.1
      | some y =>
        simp only [h, Option.getD_some, Option.some_or, Option.mem_def,
          Option.some.injEq] at hx
        exact h3 x (by rw [h, hx]; rfl)
  uniq := by
    rintro v v' x x' - ⟨j, b, rfl, hb, hj⟩ - ⟨j', b', rfl, hb', hj'⟩ - h
    obtain ⟨rfl, rfl⟩ := block_uniq val θ j j' b b' v' x' hj.1 hj'.1 hb.1
      hb'.1 (by simpa using h)
    rfl

/-! ## The counts of blocks -/

/-- Counting blocks by their last letter. -/
lemma G_B8 (n : ℕ) (q q' : ℕ → Prop) (hq : ∀ l, q (l + 1) ↔ q' l) :
    G n (fun v => B8 val k θ v ∧ q v.length) (fun _ => 1) =
      ∑ b ∈ (range n).filter (T8 val k θ), MvPolynomial.X b *
        G n (fun j => Kp val k θ (val b - k) j ∧ q' j.length) fun _ => 1 := by
  simp only [G, Finset.mul_sum]
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun p _ => p.2 ++ [p.1]) ?_ ?_ ?_ ?_
  · rintro ⟨b, j⟩ h
    simp only [mem_sigma, mem_filter, mem_range, mem_words] at h ⊢
    obtain ⟨⟨hb, hT⟩, ⟨hn, hlt⟩, hK, hl⟩ := h
    refine ⟨⟨?_, ?_⟩, ⟨j, b, rfl, hT, hK⟩, ?_⟩
    · rw [List.nodup_append']
      refine ⟨hn, by simp, ?_⟩
      rw [List.disjoint_singleton]
      intro h
      have := hK.1 b h
      have := hT.1
      omega
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hlt x hx
      · rw [List.mem_singleton.mp hx]
        exact hb
    · simpa [hq] using hl
  · rintro ⟨b, j⟩ _ ⟨b', j'⟩ _ h
    obtain ⟨rfl, h2⟩ := List.append_inj' h rfl
    obtain rfl := List.singleton_inj.mp h2
    rfl
  · intro v hv
    simp only [mem_filter, mem_words] at hv
    obtain ⟨⟨hn, hlt⟩, ⟨j, b, rfl, hT, hK⟩, hl⟩ := hv
    refine ⟨⟨b, j⟩, ?_, rfl⟩
    simp only [mem_sigma, mem_filter, mem_range, mem_words]
    exact ⟨⟨hlt b (by simp), hT⟩, ⟨(List.nodup_append'.mp hn).1,
      fun x hx => hlt x (List.mem_append_left _ hx)⟩, hK,
      by simpa [hq] using hl⟩
  · rintro ⟨b, j⟩ _
    simp only [mon_append, mon_cons, mon_nil]
    ring

/-- `O^2 - E^2 ≥ 0`, by Fact 2. -/
lemma NN_OO_sub_EE (hk : 0 ≤ k) (n : ℕ) :
    NN (G n (fun v => B8 val k θ v ∧ Odd v.length) (fun _ => 1) *
        G n (fun v => B8 val k θ v ∧ Odd v.length) (fun _ => 1) -
      G n (fun v => B8 val k θ v ∧ Even v.length) (fun _ => 1) *
        G n (fun v => B8 val k θ v ∧ Even v.length) fun _ => 1) := by
  rw [G_B8 val k θ n Odd Even fun l => by simp [Nat.odd_add_one],
    G_B8 val k θ n Even Odd fun l => by simp [Nat.even_add_one],
    Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine NN.sum fun b _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine NN.sum fun b' _ => ?_
  have h := ((NN_X b).mul (NN_X b')).mul
    (fact2 val k hk θ n (val b - k) (val b' - k))
  simp only [KE, KO] at h
  convert h using 1
  ring

/-! ## The sum of `w` over one block -/

/-- Splitting off the last letter of a block. -/
lemma sum_B8 (V : Finset ℕ) (F : List ℕ → ℤ) :
    ∑ v ∈ arr V (B8 val k θ), F v = ∑ b ∈ V.filter (T8 val k θ),
      ∑ j ∈ arr (V.erase b) (Kp val k θ (val b - k)), F (j ++ [b]) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun p _ => p.2 ++ [p.1]) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨b, j⟩ h
    simp only [mem_sigma, mem_filter, mem_arr] at h ⊢
    obtain ⟨⟨hb, hT⟩, ⟨hn, hj⟩, hK⟩ := h
    have hbj : b ∉ j := by
      rw [← List.mem_toFinset, hj]
      simp
    refine ⟨⟨?_, ?_⟩, j, b, rfl, hT, hK⟩
    · rw [List.nodup_append']
      exact ⟨hn, by simp, List.disjoint_singleton.mpr hbj⟩
    · rw [List.toFinset_append, hj]
      ext x
      by_cases hx : x = b <;> simp [hx, hb]
  · rintro ⟨b, j⟩ _ ⟨b', j'⟩ _ h
    obtain ⟨rfl, h2⟩ := List.append_inj' h rfl
    obtain rfl := List.singleton_inj.mp h2
    rfl
  · intro v hv
    rw [mem_arr] at hv
    obtain ⟨⟨hn, rfl⟩, j, b, rfl, hT, hK⟩ := hv
    obtain ⟨h1, -, h2⟩ := List.nodup_append'.mp hn
    rw [List.disjoint_singleton] at h2
    refine ⟨⟨b, j⟩, ?_, rfl⟩
    simp only [mem_sigma, mem_filter, mem_arr]
    refine ⟨⟨by simp, hT⟩, ⟨h1, ?_⟩, hK⟩
    ext x
    by_cases hx : x = b
    · simp [hx, h2]
    · simp [hx]

/-- The statement of Lemma 8 for the letter set `U`, for all bounds. -/
def Le8 (U : Finset ℕ) : Prop := ∀ θ : ℤ, (∀ x ∈ U, val x ≤ θ + k) →
  0 ≤ ∑ u ∈ arr U (fun u => Valid val k u ∧ ∀ x ∈ u.getLast?, θ ≤ val x),
    (1 - w val c u)

/-- `H ≤ E + O`, from Lemma 8 for smaller letter sets. -/
lemma one_block (V : Finset ℕ) (ih : ∀ b ∈ V, Le8 val k c (V.erase b)) :
    0 ≤ ∑ v ∈ arr V (B8 val k θ), (1 - w val c v) := by
  rw [sum_B8]
  refine Finset.sum_nonneg fun b hb => ?_
  obtain ⟨hbV, hT⟩ := mem_filter.mp hb
  by_cases hs : val b ≤ c ∧ Even (V.erase b).card
  · refine Finset.sum_nonneg fun j hj => ?_
    obtain ⟨⟨hn, hj⟩, hK⟩ := mem_arr.mp hj
    have he : Even j.length := by
      rw [← List.toFinset_card_of_nodup hn, hj]
      exact hs.2
    have h1 : ∀ l : List ℕ, (∀ x ∈ l, val x ≤ c) →
        w val c l = if Even l.length then 0 else 1 := by
      intro l
      induction l with
      | nil => simp [w]
      | cons x l ih =>
        intro h
        rw [w, ih fun y hy => h y (List.mem_cons_of_mem _ hy),
          ite_eq_left (h x List.mem_cons_self), List.length_cons]
        by_cases h2 : Even l.length <;> simp [h2, Nat.even_add_one]
    rw [w_append, h1 j fun x hx => by
      have := hK.1 x hx
      have := hT.1
      linarith [hs.1]]
    simp [w, he, hs.1]
  · have h1 : ∀ j ∈ arr (V.erase b) (Kp val k θ (val b - k)),
        1 - w val c j ≤ 1 - w val c (j ++ [b]) := by
      intro j hj
      obtain ⟨⟨hn, hj⟩, -⟩ := mem_arr.mp hj
      rw [w_append]
      by_cases hc : val b ≤ c
      · have he : Odd j.length := by
          rw [← List.toFinset_card_of_nodup hn, hj, ← Nat.not_even_iff_odd]
          exact fun h => hs ⟨hc, h⟩
        simp only [w, he.neg_one_pow, hc, ite_true]
        linarith
      · simp [w, hc]
    refine le_trans ?_ (Finset.sum_le_sum h1)
    by_cases hV : ∀ x ∈ V.erase b, val x < θ
    · refine le_of_le_of_eq (ih b hbV (val b - k) fun x hx => ?_)
        (Finset.sum_congr ?_ fun _ _ => rfl)
      · have := hV x hx
        have := hT.1
        linarith
      · ext u
        rw [mem_arr, mem_arr]
        refine and_congr_right fun hu => ?_
        exact ⟨fun h => ⟨fun x hx =>
          hV x (hu.2 ▸ List.mem_toFinset.mpr hx), h⟩, fun h => h.2⟩
    · refine le_of_eq (Finset.sum_eq_zero fun u hu => ?_).symm
      obtain ⟨⟨-, hu⟩, hK⟩ := mem_arr.mp hu
      exact absurd (fun x hx => hK.1 x (List.mem_toFinset.mp (hu ▸ hx))) hV

/-! ## Lemma 8 -/

lemma NNd.mul_NN {n : ℕ} {p q : Poly} (hp : NNd n p) (hq : NN q) :
    NNd n (p * q) := fun m hm hd => by
  rw [coeff_mul]
  refine Finset.sum_nonneg fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have := degree_of_add hx
  exact mul_nonneg (hp _ (hm.left hx) (by omega)) (hq _ (hm.right hx))

lemma le8_step (hk : 0 ≤ k) (U : Finset ℕ)
    (ih : ∀ V : Finset ℕ, V.card < U.card → Le8 val k c V) :
    Le8 val k c U := by
  intro θ hθ
  let n := U.sup id + 1
  have hU : U ⊆ range n := fun x hx =>
    mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))
  have hb := (blockClass8 val k θ hk).blockEq val c n
  have hlin : ∀ (p : List ℕ → Prop) (V : Finset ℕ), V ⊆ range n →
      (G n p (fun _ => 1) - G n p (w val c)).coeff (indU V) =
        ∑ u ∈ arr V p, (1 - w val c u) := fun p V hV => by
    have : (G n p (fun _ => 1) - G n p (w val c)).coeff (indU V) =
      (G n p fun _ => 1).coeff (indU V) -
        (G n p (w val c)).coeff (indU V) := by simp
    rw [this, coeff_G n p _ hV, coeff_G n p _ hV, Finset.sum_sub_distrib]
  have hEOH : NNd (U.card + 1) (G n (B8 val k θ) (fun _ => 1) -
      G n (B8 val k θ) (w val c)) := by
    intro m hm hd
    obtain ⟨V, rfl⟩ := hm.exists_indU
    rw [BlockClass.degree_indU] at hd
    by_cases hV : V ⊆ range n
    · rw [hlin _ _ hV]
      refine one_block val k c θ V fun b hb => ih _ ?_
      have := Finset.card_erase_lt_of_mem hb
      omega
    · have h0 : ∀ F, (G n (B8 val k θ) F).coeff (indU V) = 0 := fun F => by
        rw [G, coeff_sum]
        refine Finset.sum_eq_zero fun u hu => ?_
        obtain ⟨hn, hlt⟩ := mem_words.mp (mem_filter.mp hu).1
        rw [coeff_C_mul, mon_eq, coeff_monomial, ite_eq_right, mul_zero]
        intro e
        refine hV fun x hx => mem_range.mpr (hlt x ?_)
        rwa [← List.mem_toFinset, (expo_eq_indU hn V).mp e.symm]
      have : (G n (B8 val k θ) (fun _ => 1) -
          G n (B8 val k θ) (w val c)).coeff (indU V) =
        (G n (B8 val k θ) fun _ => 1).coeff (indU V) -
          (G n (B8 val k θ) (w val c)).coeff (indU V) := by simp
      rw [this, h0, h0, sub_zero]
  have h1 := π_eq.mp hb.N_sub_S (indU U) (ML_indU U)
  rw [BlockClass.G_even_add_odd] at h1
  have h2 := (hEOH.mul_NN hb.NN_V) (indU U) (ML_indU U)
    (by rw [BlockClass.degree_indU]; omega)
  have h3 := (NN_one.add ((NN_OO_sub_EE val k θ hk n).mul hb.NN_V))
    (indU U) (ML_indU U)
  have h4 : ∀ p q r : Poly, (p - (q + r)).coeff (indU U) =
      p.coeff (indU U) - (q.coeff (indU U) + r.coeff (indU U)) := by simp
  rw [h4, hlin _ _ hU] at h1
  have h5 : arr U (fun u => Valid val k u ∧ ∀ x ∈ u.getLast?, θ ≤ val x) =
      arr U (P8 val k θ) := by
    ext u
    rw [mem_arr, mem_arr]
    refine and_congr_right fun hu => ?_
    exact ⟨fun h => ⟨fun x hx =>
      hθ x (hu.2 ▸ List.mem_toFinset.mpr hx), h⟩, fun h => h.2⟩
  rw [h5]
  linarith

/-- **Lemma 8 of `finite.md`.** -/
theorem lemma8 (val : ℕ → ℤ) (k c θ : ℤ) (hk : 0 ≤ k) (U : Finset ℕ)
    (hθ : ∀ x ∈ U, val x ≤ θ + k) :
    ∑ u ∈ arr U (fun u => Valid val k u ∧ ∀ x ∈ u.getLast?, θ ≤ val x),
        w val c u ≤
      ((arr U fun u => Valid val k u ∧ ∀ x ∈ u.getLast?, θ ≤ val x).card : ℤ) := by
  have key : ∀ n, ∀ V : Finset ℕ, V.card < n → Le8 val k c V := by
    intro n
    induction n with
    | zero => intro V h; omega
    | succ n ih =>
      exact fun V hV => le8_step val k c hk V fun V' h => ih V' (by omega)
  have h := key (U.card + 1) U (by omega) θ hθ
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  linarith

end Copart
