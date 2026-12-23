import Copart.Fibre

/-!
# Proposition 3 of `proof.md`

For every multiset `V` of integers, the sum of `wZ` over the class
`X k V` is non-negative. The labelled elements are the positions of the
sorted list of `V`; `theorem9` gives the sum over labelled words, and
each word of `X k V` has the same positive number of labellings.
-/

open Finset

noncomputable section

namespace Copart

open Classical

lemma prop3_aux (val : ℕ → ℤ) (hval : Monotone val) (k c : ℤ) (hk : 0 ≤ k)
    (n : ℕ) (hn : 0 < n) (V : Multiset ℤ)
    (hV : (((List.range n).map val : List ℤ) : Multiset ℤ) = V) :
    0 ≤ ∑ l ∈ X k V, wZ c l := by
  have hmemV : ∀ y, y ∈ V ↔ ∃ i, i < n ∧ val i = y := by
    intro y
    rw [← hV, Multiset.mem_coe, List.mem_map]
    simp [List.mem_range]
  have hmax : ∀ y ∈ V, y ≤ val (n - 1) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := (hmemV y).mp hy
    exact hval (by omega)
  have hmaxmem : val (n - 1) ∈ V := (hmemV _).mpr ⟨n - 1, by omega, rfl⟩
  have ha_iff : ∀ j, j < n → (lo val 0 (n - 1) ≤ j ↔ val (n - 1) ≤ val j) := by
    intro j hj
    rcases Nat.eq_or_lt_of_le (show j ≤ n - 1 by omega) with rfl | hlt
    · exact ⟨fun _ => le_rfl, fun _ => lo_le val 0 _⟩
    · rw [lo_le_iff val 0 hval hlt]
      constructor <;> intro h <;> linarith
  have han : lo val 0 (n - 1) < n := by
    have := lo_le val 0 (n - 1)
    omega
  have hsp : Span val k (lo val 0 (n - 1)) n := by
    intro y _ hyn
    have h1 := (ha_iff _ han).mp le_rfl
    have h2 := hval (show y ≤ n - 1 by omega)
    linarith
  have hperm : ∀ u : List ℕ, (u : Multiset ℕ) = (range n).val →
      ((u.map val : List ℤ) : Multiset ℤ) = V := by
    intro u hu
    rw [← Multiset.map_coe, hu, Finset.range_val, ← Multiset.coe_range,
      Multiset.map_coe, hV]
  have hA : ∀ u : List ℕ,
      u ∈ (O val k (lo val 0 (n - 1)) n).filter (fun u => u.toFinset = range n) ↔
        (u : Multiset ℕ) = (range n).val ∧ u.map val ∈ X k V := by
    intro u
    rw [mem_filter, mem_O, mem_X]
    constructor
    · rintro ⟨⟨⟨hnd, hlt⟩, hv, hl⟩, htf⟩
      have hu : (u : Multiset ℕ) = (range n).val := by
        rw [← htf, List.toFinset_val, hnd.dedup]
      refine ⟨hu, hperm u hu, (valid_iff_validZ val k u).mp hv, ?_⟩
      intro x hx y hy
      rw [List.getLast?_map] at hx
      obtain ⟨j, hj, rfl⟩ := Option.mem_map.mp hx
      have hjn : j < n := hlt j (List.mem_of_mem_getLast? hj)
      exact (hmax y hy).trans ((ha_iff j hjn).mp (hl j hj))
    · rintro ⟨hu, -, hv, hl⟩
      have hmem : ∀ x, x ∈ u ↔ x < n := fun x => by
        rw [← Multiset.mem_coe, hu, Finset.mem_val, Finset.mem_range]
      refine ⟨⟨⟨?_, fun x hx => (hmem x).mp hx⟩,
        (valid_iff_validZ val k u).mpr hv, ?_⟩, ?_⟩
      · have := (range n).nodup
        rw [← hu] at this
        exact Multiset.coe_nodup.mp this
      · intro j hj
        have hjn : j < n := (hmem j).mp (List.mem_of_mem_getLast? hj)
        refine (ha_iff j hjn).mpr (hl (val j) ?_ _ hmaxmem)
        rw [List.getLast?_map]
        exact Option.mem_map_of_mem val hj
      · ext x
        rw [List.mem_toFinset, hmem, Finset.mem_range]
  have h9 := theorem9 val k c hval hk (lo val 0 (n - 1)) n hsp (range n)
  have hmaps : ∀ u ∈ (O val k (lo val 0 (n - 1)) n).filter
      (fun u => u.toFinset = range n), u.map val ∈ X k V :=
    fun u hu => ((hA u).mp hu).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps] at h9
  have hfib : ∀ l ∈ X k V,
      ∑ u ∈ ((O val k (lo val 0 (n - 1)) n).filter
          (fun u => u.toFinset = range n)).filter (fun u => u.map val = l),
        w val c u =
      ((Fib val (range n) ((List.range n).map val)).card : ℤ) * wZ c l := by
    intro l hl
    have e : ((O val k (lo val 0 (n - 1)) n).filter
        (fun u => u.toFinset = range n)).filter (fun u => u.map val = l) =
        Fib val (range n) l := by
      ext u
      rw [mem_filter, hA, mem_Fib]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2 ▸ hl⟩, h2⟩
    have e2 : ∀ u ∈ Fib val (range n) l, w val c u = wZ c l := fun u hu => by
      rw [w_eq_wZ, ((mem_Fib val).mp hu).2]
    rw [e, Finset.sum_congr rfl e2, Finset.sum_const, nsmul_eq_mul,
      card_Fib_perm val (Multiset.coe_eq_coe.mp ((mem_X.mp hl).1.trans hV.symm))]
  rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum] at h9
  have hK : 0 < ((Fib val (range n) ((List.range n).map val)).card : ℤ) := by
    have : List.range n ∈ Fib val (range n) ((List.range n).map val) :=
      (mem_Fib val).mpr ⟨by rw [Finset.range_val, Multiset.coe_range], rfl⟩
    exact_mod_cast Finset.card_pos.mpr ⟨_, this⟩
  exact (mul_nonneg_iff_of_pos_left hK).mp h9

/-- **Proposition 3 of `proof.md`.** For a multiset `V` of integers and
`k ≥ 0`, the signed count of entries `≤ c`, summed over the
rearrangements of `V` with every ascent `≤ k` that end in a greatest
element of `V`, is non-negative. -/
theorem prop3 (k c : ℤ) (hk : 0 ≤ k) (V : Multiset ℤ) :
    0 ≤ ∑ l ∈ X k V, wZ c l := by
  have hsV : ((V.sort (· ≤ ·) : List ℤ) : Multiset ℤ) = V := Multiset.sort_eq V _
  generalize hs : V.sort (· ≤ ·) = s at hsV
  have hp : s.Pairwise (· ≤ ·) := hs ▸ Multiset.pairwise_sort V (· ≤ ·)
  rcases Nat.eq_zero_or_pos s.length with h0 | hpos
  · refine Finset.sum_nonneg fun l hl => ?_
    have h1 : s = [] := List.length_eq_zero_iff.mp h0
    have h2 : (l : Multiset ℤ) = 0 := by
      rw [(mem_X.mp hl).1, ← hsV, h1]
      rfl
    have h3 : l = [] := by simpa using h2
    simp [h3, wZ]
  · have mono_s : ∀ p q (hp' : p < s.length) (hq : q < s.length), p ≤ q →
        s[p] ≤ s[q] := by
      intro p q hp' hq hpq
      rcases Nat.eq_or_lt_of_le hpq with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hp p q hp' hq hlt
    have hget : ∀ i (hi : i < s.length),
        s.getD (min i (s.length - 1)) 0 = s[i] := by
      intro i hi
      have e : min i (s.length - 1) = i := by omega
      rw [e, List.getD_eq_getElem _ _ hi]
    refine prop3_aux (fun i => s.getD (min i (s.length - 1)) 0) ?_ k c hk
      s.length hpos V ?_
    · intro i j hij
      have hi : min i (s.length - 1) < s.length := by omega
      have hj : min j (s.length - 1) < s.length := by omega
      show s.getD (min i (s.length - 1)) 0 ≤ s.getD (min j (s.length - 1)) 0
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      exact mono_s _ _ hi hj (by omega)
    · rw [← hsV]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range]
        exact hget i h2

end Copart
