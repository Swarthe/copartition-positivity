import Copart.Finite.Defs
import Copart.Finite.BoxGF
import Copart.Finite.Lemma5

/-!
# Proposition 6 of `finite.md`

`prop6`: `T_c ≥ 0` for `c < k m`. By Lemma 2, `T_c` is the sum of
`Q^|r| w_c(nu r)` over the partitions `r` in the `m × m` box, plus
non-negative terms (`T_eq`). The words `nu r` with given letters are the
arrangements in `W(m, k (m - 1))` (`image_nu_box`), so the sum is
non-negative by Lemma 5, transferred to integer words in `lemma5Z`.
-/

open Finset Polynomial

noncomputable section

namespace Copart

open Classical

/-! ### Non-negative polynomials -/

/-- The polynomials with non-negative coefficients. -/
def nnSub : Subsemiring ℤ[X] where
  carrier := {f | NNp f}
  zero_mem' d := by simp
  one_mem' d := by
    rw [coeff_one]
    split_ifs <;> norm_num
  add_mem' {f g} hf hg d := by
    rw [coeff_add]
    exact add_nonneg (hf d) (hg d)
  mul_mem' {f g} hf hg d := by
    rw [coeff_mul]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hf _) (hg _)

lemma mem_nnSub {f : ℤ[X]} : f ∈ nnSub ↔ NNp f := Iff.rfl

lemma Qv_mem : Qv ∈ nnSub := fun d => by
  rw [coeff_X]
  split_ifs <;> norm_num

lemma qb_mem : ∀ n r, qb n r ∈ nnSub
  | _, 0 => by simp [qb]
  | 0, _ + 1 => by simp [qb]
  | n + 1, r + 1 => by
    rw [qb]
    exact add_mem (qb_mem n r) (mul_mem (pow_mem Qv_mem _) (qb_mem n (r + 1)))

lemma pp_mem (m s j : ℕ) : pp m s j ∈ nnSub :=
  mul_mem (mul_mem (pow_mem Qv_mem _) (qb_mem _ _)) (qb_mem _ _)

/-! ### Lemma 5 for integer words -/

/-- Arrangements of `V` in `W(n, t)`. -/
def WZ (k n t : ℤ) (V : Multiset ℤ) : Finset (List ℤ) :=
  (Multiset.lists V).toFinset.filter fun l =>
    ValidZ k l ∧ (∀ x ∈ l.head?, x ≤ n) ∧ ∀ x ∈ l.getLast?, t ≤ x

lemma mem_WZ {k n t : ℤ} {V : Multiset ℤ} {l : List ℤ} :
    l ∈ WZ k n t V ↔ (l : Multiset ℤ) = V ∧ ValidZ k l ∧
      (∀ x ∈ l.head?, x ≤ n) ∧ ∀ x ∈ l.getLast?, t ≤ x := by
  simp only [WZ, mem_filter, Multiset.mem_toFinset, Multiset.mem_lists_iff,
    Multiset.quot_mk_to_coe]
  exact and_congr_left fun _ => eq_comm

/-- Lemma 5 for words of integers. -/
theorem lemma5Z (k c n t : ℤ) (hk : 0 ≤ k) (hnt : n ≤ t + k) (V : Multiset ℤ) :
    0 ≤ ∑ l ∈ WZ k n t V, wZ c l := by
  obtain ⟨s, rfl⟩ : ∃ s : List ℤ, (s : Multiset ℤ) = V := Quot.exists_rep V
  let val : ℕ → ℤ := fun i => s.getD i 0
  have hs : (List.range s.length).map val = s := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [val, h2]
  have hA : ∀ u : List ℕ, u ∈ arr (range s.length) (fun u => Valid val k u ∧
      (∀ x ∈ u.head?, val x ≤ n) ∧ ∀ x ∈ u.getLast?, t ≤ val x) ↔
      (u : Multiset ℕ) = (range s.length).val ∧ u.map val ∈ WZ k n t s := by
    intro u
    have hu : (u.Nodup ∧ u.toFinset = range s.length) ↔
        (u : Multiset ℕ) = (range s.length).val := by
      constructor
      · rintro ⟨h1, h2⟩
        rw [← h2, List.toFinset_val, h1.dedup]
      · intro h
        have h1 : u.Nodup := by
          have := (range s.length).nodup
          rw [← h] at this
          exact Multiset.coe_nodup.mp this
        refine ⟨h1, Finset.val_injective ?_⟩
        rw [List.toFinset_val, h1.dedup, h]
    rw [mem_arr, hu, mem_WZ, valid_iff_validZ]
    refine and_congr_right fun h => ?_
    have h1 : ((u.map val : List ℤ) : Multiset ℤ) = s := by
      rw [← Multiset.map_coe, h, Finset.range_val, ← Multiset.coe_range,
        Multiset.map_coe, hs]
    simp [h1, List.head?_map, List.getLast?_map]
  have h5 := lemma5 val k c n t hk hnt (range s.length)
  rw [← Finset.sum_fiberwise_of_maps_to fun u hu => ((hA u).mp hu).2] at h5
  have hfib : ∀ l ∈ WZ k n t s, ∑ u ∈ (arr (range s.length)
      (fun u => Valid val k u ∧ (∀ x ∈ u.head?, val x ≤ n) ∧
        ∀ x ∈ u.getLast?, t ≤ val x)).filter (fun u => u.map val = l),
        w val c u = ((Fib val (range s.length) s).card : ℤ) * wZ c l := by
    intro l hl
    have e : (arr (range s.length)
      (fun u => Valid val k u ∧ (∀ x ∈ u.head?, val x ≤ n) ∧
        ∀ x ∈ u.getLast?, t ≤ val x)).filter (fun u => u.map val = l) =
        Fib val (range s.length) l := by
      ext u
      rw [mem_filter, hA, mem_Fib]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2 ▸ hl⟩, h2⟩
    have e2 : ∀ u ∈ Fib val (range s.length) l, w val c u = wZ c l :=
      fun u hu => by rw [w_eq_wZ, ((mem_Fib val).mp hu).2]
    rw [e, Finset.sum_congr rfl e2, Finset.sum_const, nsmul_eq_mul,
      card_Fib_perm val (Multiset.coe_eq_coe.mp (mem_WZ.mp hl).1)]
  rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum] at h5
  have hK : 0 < ((Fib val (range s.length) s).card : ℤ) := by
    have : List.range s.length ∈ Fib val (range s.length) s :=
      (mem_Fib val).mpr ⟨by rw [Finset.range_val, Multiset.coe_range], hs⟩
    exact_mod_cast Finset.card_pos.mpr ⟨_, this⟩
  exact (mul_nonneg_iff_of_pos_left hK).mp h5

/-! ### Box partitions as words -/

lemma nu_mem_WZ {k : ℤ} {m : ℕ} (hm : 1 ≤ m) {r : List ℕ} (hr : r ∈ Box m m) :
    nu k r ∈ WZ k m (k * ((m - 1 : ℕ) : ℤ)) (nu k r : List ℤ) := by
  obtain ⟨hlen, hle, hp⟩ := mem_Box.mp hr
  have hpg := List.pairwise_iff_getElem.mp hp
  refine mem_WZ.mpr ⟨rfl, ?_, ?_, ?_⟩
  · rw [ValidZ, List.isChain_iff_getElem]
    intro i hi
    have hi' : i + 1 < r.length := by simpa using hi
    rw [getElem_nu k r i (by omega), getElem_nu k r (i + 1) hi']
    have h2 : (r[i + 1] : ℤ) ≤ r[i] := by
      exact_mod_cast hpg i (i + 1) (by omega) hi' (by omega)
    push_cast
    linarith
  · intro x hx
    have h0 : 0 < r.length := by omega
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simpa using h0),
      getElem_nu k r 0 h0] at hx
    obtain rfl := Option.some.inj hx
    have : (r[0] : ℤ) ≤ m := by exact_mod_cast hle _ (List.getElem_mem h0)
    simpa using this
  · intro x hx
    have h0 : m - 1 < r.length := by omega
    rw [List.getLast?_eq_getElem?, length_nu, hlen,
      List.getElem?_eq_getElem (by simpa using h0), getElem_nu k r _ h0] at hx
    obtain rfl := Option.some.inj hx
    simp

lemma exists_nu_of_mem_WZ {k : ℤ} {m : ℕ} (hm : 1 ≤ m) {r0 : List ℕ}
    (hr0 : r0 ∈ Box m m) {l : List ℤ}
    (hl : l ∈ WZ k m (k * ((m - 1 : ℕ) : ℤ)) (nu k r0 : List ℤ)) :
    ∃ r ∈ Box m m, r.sum = r0.sum ∧ nu k r = l := by
  obtain ⟨hV, hv, hh, hla⟩ := mem_WZ.mp hl
  have hperm : l.Perm (nu k r0) := Multiset.coe_eq_coe.mp hV
  have hlen0 := (mem_Box.mp hr0).1
  have hlen : l.length = m := by rw [hperm.length_eq, length_nu, hlen0]
  have hDget : ∀ i (h : i < l.length),
      (sh k 0 l)[i]'(by simpa using h) = l[i] - k * (i : ℤ) := by
    intro i h
    rw [getElem_sh k 0 l i h]
    simp
  have hchain : (sh k 0 l).IsChain (· ≥ ·) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hi' : i + 1 < l.length := by simpa using hi
    rw [hDget i (by omega), hDget (i + 1) hi']
    have := (List.isChain_iff_getElem.mp hv) i hi'
    push_cast
    linarith
  have hDp : (sh k 0 l).Pairwise (· ≥ ·) := List.isChain_iff_pairwise.mp hchain
  have hmono : ∀ i j (hj : j < (sh k 0 l).length) (hij : i ≤ j),
      (sh k 0 l)[j] ≤ (sh k 0 l)[i] := by
    intro i j hj hij
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hDp i j (by omega) hj hlt
  have hbd : ∀ x ∈ sh k 0 l, 0 ≤ x ∧ x ≤ m := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi' : i < l.length := by simpa using hi
    have h0 : 0 < l.length := by omega
    have h1 : m - 1 < l.length := by omega
    constructor
    · refine le_trans ?_ (hmono i (m - 1) (by simpa using h1) (by omega))
      rw [hDget _ h1]
      have := hla l[m - 1] (by
        rw [List.getLast?_eq_getElem?, hlen, List.getElem?_eq_getElem h1]
        rfl)
      linarith
    · refine le_trans (hmono 0 i hi (Nat.zero_le _)) ?_
      rw [hDget _ h0]
      have := hh l[0] (by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0]
        rfl)
      simpa using this
  have hcast := map_toNat_cast fun x hx => (hbd x hx).1
  refine ⟨(sh k 0 l).map Int.toNat,
    mem_Box.mpr ⟨by simp [hlen], ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := (hbd y hy).2
    omega
  · exact hDp.map Int.toNat fun a b hab => Int.toNat_le_toNat hab
  · have e1 : ((((sh k 0 l).map Int.toNat).sum : ℕ) : ℤ) = (sh k 0 l).sum := by
      rw [Nat.cast_list_sum, hcast]
    have e2 := sum_sh k 0 l
    have e3 := sum_nu k r0
    rw [hlen] at e2
    rw [hlen0, ← hperm.sum_eq] at e3
    have : ((((sh k 0 l).map Int.toNat).sum : ℕ) : ℤ) = (r0.sum : ℤ) := by
      rw [e1, e2, e3]
      ring
    exact_mod_cast this
  · rw [nu, hcast, sh_neg_sh]

/-- The words `nu r` with the letters of `nu r0` are the arrangements in
`W(m, k (m - 1))`. -/
lemma image_nu_box {k : ℤ} {m : ℕ} (hm : 1 ≤ m) {r0 : List ℕ}
    (hr0 : r0 ∈ Box m m) :
    (((Box m m).filter fun r => r.sum = r0.sum).image (nu k)).filter
        (fun l : List ℤ => (l : Multiset ℤ) = (nu k r0 : List ℤ)) =
      WZ k m (k * ((m - 1 : ℕ) : ℤ)) (nu k r0 : List ℤ) := by
  ext l
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨r, ⟨hr, -⟩, rfl⟩, hV⟩
    exact hV ▸ nu_mem_WZ hm hr
  · intro hl
    obtain ⟨r, h1, h2, h3⟩ := exists_nu_of_mem_WZ hm hr0 hl
    exact ⟨⟨r, ⟨h1, h2⟩, h3⟩, (mem_WZ.mp hl).1⟩

lemma box_sum_nonneg {k : ℤ} (hk : 0 ≤ k) {m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k * m)
    (c : ℤ) (d : ℕ) :
    0 ≤ ∑ r ∈ (Box m m).filter (fun r => r.sum = d), wZ c (nu k r) := by
  rw [← Finset.sum_image (f := wZ c) (g := nu k) ((nu_injective k).injOn),
    ← Finset.sum_fiberwise_of_maps_to
      (g := fun l : List ℤ => (l : Multiset ℤ))
      (fun l hl => Finset.mem_image_of_mem _ hl)]
  refine Finset.sum_nonneg fun V hV => ?_
  obtain ⟨l0, hl0, rfl⟩ := mem_image.mp hV
  obtain ⟨r0, hr0, rfl⟩ := mem_image.mp hl0
  obtain ⟨hB, rfl⟩ := mem_filter.mp hr0
  rw [image_nu_box hm hB]
  refine lemma5Z k c m _ hk ?_ _
  have : ((m - 1 : ℕ) : ℤ) = m - 1 := by omega
  rw [this]
  linarith

/-! ### Proposition 6 -/

lemma boxGF_add_not (m r : ℕ) (p : List ℕ → Prop) :
    boxGF m r p + boxGF m r (fun l => ¬ p l) = qb (m + r) m := by
  simp only [← boxGF_true, boxGF, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : p l <;> simp [h]

/-- For `j < m`, `u(j, l)` counts the box partitions with
`r_(j+1) ≤ l`, up to a term of sign `(-1)^j`. -/
lemma u_eq {m : ℕ} {u : ℕ → ℕ → ℤ[X]} (hu : Lemma2 m u) {j : ℕ} (hj : j < m)
    (l : ℕ) : ∃ f ∈ nnSub,
      (-1) ^ j * u j l =
        (-1) ^ j * boxGF m m (fun r => r.getD j 0 ≤ l) + f := by
  have h := boxGF_add_not m m fun r => r.getD j 0 ≤ l
  rw [← two_mul] at h
  rcases Nat.lt_or_ge l m with hl | hl
  · refine ⟨0, zero_mem _, ?_⟩
    simp only [not_le] at h
    rw [hu.a j l hj hl, ← h]
    ring
  · refine ⟨∑ s ∈ Ico (m + j + 1) (l + 1), pp m s j,
      sum_mem fun s _ => pp_mem m s j, ?_⟩
    have h0 : boxGF m m (fun r => ¬ r.getD j 0 ≤ l) = 0 := by
      rw [boxGF, Finset.sum_filter]
      refine Finset.sum_eq_zero fun r hr => ite_eq_right ?_
      obtain ⟨hlen, hle, -⟩ := mem_Box.mp hr
      rw [not_not, List.getD_eq_getElem _ _ (by omega)]
      exact (hle _ (List.getElem_mem _)).trans hl
    rw [h0, add_zero] at h
    rw [hu.b j l hj hl, h, mul_add, ← mul_assoc, ← mul_pow]
    simp

lemma wZ_nu {k m c : ℕ} (hk : 1 ≤ k) (hc : c < k * m) {r : List ℕ}
    (hr : r.length = m) :
    wZ c (nu k r) = ∑ j ∈ range (c / k + 1),
      if r.getD j 0 ≤ c - k * j then (-1 : ℤ) ^ j else 0 := by
  have hq : c / k < m := Nat.div_lt_of_lt_mul hc
  rw [wZ_eq_sum, length_nu, hr]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono hq) ?_ ?_
  · intro j hj
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hj
    have h1 := mem_range.mp h1
    have h2 : c / k < j := by simpa using h2
    have h3 : c < k * j := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hk).mp h2
    rw [List.getD_eq_getElem _ _ (by simpa [hr] using h1),
      getElem_nu _ r j (by omega), ite_eq_right]
    have h4 : (c : ℤ) < k * j := by exact_mod_cast h3
    have h5 : (0 : ℤ) ≤ r[j]'(by omega) := Nat.cast_nonneg _
    linarith
  · intro j hj
    have hj : j ≤ c / k := by simpa [Nat.lt_succ_iff] using hj
    have h3 : k * j ≤ c := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hk).mp hj
    have hjr : j < r.length := by omega
    rw [List.getD_eq_getElem _ _ hjr,
      List.getD_eq_getElem _ _ (by simpa using hjr), getElem_nu _ r j hjr]
    have : ((r[j] : ℤ) + k * j ≤ c) ↔ r[j] ≤ c - k * j := by
      rw [Nat.le_sub_iff_add_le h3]
      norm_cast
    simp only [this]

/-- `T_c` as a sum over box partitions, up to non-negative terms. -/
lemma T_eq {m k c : ℕ} (hk : 1 ≤ k) (hc : c < k * m)
    {u : ℕ → ℕ → ℤ[X]} (hu : Lemma2 m u) : ∃ f ∈ nnSub,
      Tc k u c = ∑ r ∈ Box m m, C (wZ c (nu k r)) * Qv ^ r.sum + f := by
  have hq : c / k < m := Nat.div_lt_of_lt_mul hc
  choose! f hf hfe using fun j (hj : j < m) => u_eq hu hj (c - k * j)
  refine ⟨∑ j ∈ range (c / k + 1), f j, sum_mem fun j hj =>
    hf j (by have := mem_range.mp hj; omega), ?_⟩
  rw [Tc, Finset.sum_congr rfl fun j hj =>
    hfe j (by have := mem_range.mp hj; omega), Finset.sum_add_distrib]
  congr 1
  have e : ∀ r ∈ Box m m, C (wZ c (nu k r)) * Qv ^ r.sum =
      ∑ j ∈ range (c / k + 1),
        if r.getD j 0 ≤ c - k * j then (-1) ^ j * Qv ^ r.sum else 0 := by
    intro r hr
    rw [wZ_nu hk hc (mem_Box.mp hr).1, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [boxGF, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

/-- **Proposition 6 of `finite.md`.** -/
theorem prop6 {m k c : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hc : c < k * m)
    {u : ℕ → ℕ → ℤ[X]} (hu : Lemma2 m u) : NNp (Tc k u c) := by
  obtain ⟨f, hf, h⟩ := T_eq hk hc hu
  rw [h]
  refine nnSub.add_mem (fun d => ?_) hf
  rw [finsetSum_coeff]
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  refine le_of_le_of_eq (box_sum_nonneg (k := k) (by linarith) hm
    (le_mul_of_one_le_left (Nat.cast_nonneg m) hk') c d) ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [coeff_C_mul, coeff_X_pow]
  simp only [eq_comm (a := d)]
  split_ifs <;> simp

end Copart
