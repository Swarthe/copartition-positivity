import Copart.Main

/-!
# Words on integers and fibres of the labelling

`wZ`, `ValidZ` are the signed count and validity for lists of integers.
`X k V` is the class `X(V)` of `proof.md`, Section 2. `Fib val U l` is
the set of arrangements `u` of `U` with `u.map val = l`; its cardinality
depends only on `U` and the multiset of `l` (`card_Fib_perm`).
-/

open Finset

noncomputable section

namespace Copart

open Classical

/-- Signed count of the entries `≤ c`, as `w` but for integer words. -/
def wZ (c : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: l => (if x ≤ c then 1 else 0) - wZ c l

/-- Every ascent is at most `k`. -/
def ValidZ (k : ℤ) (l : List ℤ) : Prop := l.IsChain fun x y => y - x ≤ k

/-- Rearrangements of `V` with every ascent `≤ k` whose last entry is a
greatest element of `V`. -/
def X (k : ℤ) (V : Multiset ℤ) : Finset (List ℤ) :=
  (Multiset.lists V).toFinset.filter fun l =>
    ValidZ k l ∧ ∀ x ∈ l.getLast?, ∀ y ∈ V, y ≤ x

lemma mem_X {k : ℤ} {V : Multiset ℤ} {l : List ℤ} :
    l ∈ X k V ↔ (l : Multiset ℤ) = V ∧ ValidZ k l ∧
      ∀ x ∈ l.getLast?, ∀ y ∈ V, y ≤ x := by
  simp only [X, mem_filter, Multiset.mem_toFinset, Multiset.mem_lists_iff,
    Multiset.quot_mk_to_coe]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, h2⟩

variable (val : ℕ → ℤ)

lemma w_eq_wZ (c : ℤ) (u : List ℕ) : w val c u = wZ c (u.map val) := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [w, wZ, ih]

lemma valid_iff_validZ (k : ℤ) (u : List ℕ) :
    Valid val k u ↔ ValidZ k (u.map val) := by
  rw [Valid, ValidZ, List.isChain_map]

/-- Arrangements of `U` whose value word is `l`. -/
def Fib (U : Finset ℕ) (l : List ℤ) : Finset (List ℕ) :=
  (Multiset.lists U.val).toFinset.filter fun u => u.map val = l

lemma mem_Fib {U : Finset ℕ} {l : List ℤ} {u : List ℕ} :
    u ∈ Fib val U l ↔ (u : Multiset ℕ) = U.val ∧ u.map val = l := by
  simp only [Fib, mem_filter, Multiset.mem_toFinset, Multiset.mem_lists_iff,
    Multiset.quot_mk_to_coe]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, h2⟩

lemma Fib_cons (U : Finset ℕ) (x : ℤ) (l : List ℤ) :
    Fib val U (x :: l) = (U.filter fun i => val i = x).biUnion fun i =>
      (Fib val (U.erase i) l).image (List.cons i) := by
  ext u
  simp only [mem_Fib, mem_biUnion, mem_filter, mem_image]
  constructor
  · rintro ⟨hU, hm⟩
    cases u with
    | nil => simp at hm
    | cons i t =>
      simp only [List.map_cons, List.cons.injEq] at hm
      refine ⟨i, ⟨?_, hm.1⟩, t, ⟨?_, hm.2⟩, rfl⟩
      · rw [← Finset.mem_val, ← hU]
        simp
      · rw [Finset.erase_val, ← hU]
        simp
  · rintro ⟨i, ⟨hi, hx⟩, t, ⟨ht, hm⟩, rfl⟩
    refine ⟨?_, by simp [hx, hm]⟩
    rw [← Multiset.cons_coe, ht, Finset.erase_val,
      Multiset.cons_erase (Finset.mem_val.mpr hi)]

lemma card_Fib_cons (U : Finset ℕ) (x : ℤ) (l : List ℤ) :
    (Fib val U (x :: l)).card =
      ∑ i ∈ U.filter (fun i => val i = x), (Fib val (U.erase i) l).card := by
  rw [Fib_cons, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ =>
      Finset.card_image_of_injective _ (List.cons_injective)
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu hv
    simp only [mem_image] at hu hv
    obtain ⟨t, _, rfl⟩ := hu
    obtain ⟨t', _, h⟩ := hv
    exact hij (List.cons.inj h).1.symm

lemma card_Fib_swap (U : Finset ℕ) (x y : ℤ) (l : List ℤ) :
    (Fib val U (y :: x :: l)).card = (Fib val U (x :: y :: l)).card := by
  rw [card_Fib_cons, card_Fib_cons]
  simp only [card_Fib_cons]
  rw [Finset.sum_comm' (s' := fun j => (U.erase j).filter fun i => val i = y)
    (t' := U.filter fun j => val j = x)]
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.erase_right_comm]
  · intro i j
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨hi, hy⟩, ⟨hji, hj⟩, hx⟩
      exact ⟨⟨⟨fun e => hji e.symm, hi⟩, hy⟩, hj, hx⟩
    · rintro ⟨⟨⟨hij, hi⟩, hy⟩, hj, hx⟩
      exact ⟨⟨hi, hy⟩, ⟨fun e => hij e.symm, hj⟩, hx⟩

/-- The number of labelled arrangements over a value word depends only
on the multiset of the word. -/
lemma card_Fib_perm {l l' : List ℤ} (h : l.Perm l') :
    ∀ U : Finset ℕ, (Fib val U l).card = (Fib val U l').card := by
  induction h with
  | nil => intro U; rfl
  | cons x _ ih =>
    intro U
    rw [card_Fib_cons, card_Fib_cons]
    exact Finset.sum_congr rfl fun i _ => ih _
  | swap x y l => intro U; exact card_Fib_swap val U x y l
  | trans _ _ ih1 ih2 => intro U; rw [ih1, ih2]

end Copart
