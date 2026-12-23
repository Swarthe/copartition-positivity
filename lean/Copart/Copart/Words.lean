import Copart.Multilinear

/-!
# Words with bounded ascents

The elements are the natural numbers with a weakly increasing
`val : ℕ → ℤ`. A word is a list without repetitions; it is `Valid` if
every ascent of `val` is at most `k`. `O a b` is the set of valid words
with all letters `< b` and last letter `≥ a`: the `[a, b)`-rooted words
of `proof.md`, Section 3.
-/

open Finset

noncomputable section

namespace Copart

open Classical

variable (val : ℕ → ℤ) (k c : ℤ)

/-- Every ascent of `val` along the word is at most `k`. -/
def Valid (u : List ℕ) : Prop := u.IsChain fun x y => val y - val x ≤ k

/-- The last letter, if any, is at least `a`. -/
def LastGE (a : ℕ) (u : List ℕ) : Prop := ∀ x ∈ u.getLast?, a ≤ x

/-- Signed count of the letters with `val ≤ c`: odd positions count
`+1`, even positions `-1`. -/
def w : List ℕ → ℤ
  | [] => 0
  | x :: l => (if val x ≤ c then 1 else 0) - w l

lemma w_append (u v : List ℕ) :
    w val c (u ++ v) = w val c u + (-1) ^ u.length * w val c v := by
  induction u with
  | nil => simp [w]
  | cons x u ih =>
    simp only [List.cons_append, w, ih, List.length_cons, pow_succ]
    ring

lemma w_bounds {u : List ℕ} (h : ∀ x ∈ u, val x ≤ c) :
    0 ≤ w val c u ∧ w val c u ≤ 1 := by
  induction u with
  | nil => simp [w]
  | cons x u ih =>
    have h1 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h2 : val x ≤ c := h x List.mem_cons_self
    simp only [w, h2, ite_true]
    omega

/-- Words without repetitions on letters `< b`. -/
def words (b : ℕ) : Finset (List ℕ) :=
  (range b).powerset.biUnion fun U => (Multiset.lists U.val).toFinset

lemma mem_words {b : ℕ} {u : List ℕ} :
    u ∈ words b ↔ u.Nodup ∧ ∀ x ∈ u, x < b := by
  simp only [words, mem_biUnion, mem_powerset, Multiset.mem_toFinset,
    Multiset.mem_lists_iff]
  constructor
  · rintro ⟨U, hU, h⟩
    have h1 : ∀ x, x ∈ u ↔ x ∈ U := fun x => by
      rw [← Finset.mem_val, h]
      simp
    refine ⟨?_, fun x hx => Finset.mem_range.mp (hU ((h1 x).mp hx))⟩
    have := U.nodup
    rw [h] at this
    simpa using this
  · rintro ⟨hn, hb⟩
    refine ⟨u.toFinset, fun x hx => ?_, ?_⟩
    · exact Finset.mem_range.mpr (hb x (List.mem_toFinset.mp hx))
    · simp [List.toFinset_val, hn.dedup]

/-- Valid words on letters `< b` whose last letter is `≥ a`. -/
def O (a b : ℕ) : Finset (List ℕ) :=
  (words b).filter fun u => Valid val k u ∧ LastGE a u

lemma mem_O {a b : ℕ} {u : List ℕ} :
    u ∈ O val k a b ↔
      (u.Nodup ∧ ∀ x ∈ u, x < b) ∧ Valid val k u ∧ LastGE a u := by
  simp [O, mem_words]

lemma nil_mem_O (a b : ℕ) : [] ∈ O val k a b := by
  simp [mem_O, Valid, LastGE]

lemma O_of_le {a b : ℕ} (h : b ≤ a) : O val k a b = {[]} := by
  ext u
  rw [Finset.mem_singleton]
  constructor
  · intro hu
    rw [mem_O] at hu
    rcases u.eq_nil_or_concat with rfl | ⟨l, x, rfl⟩
    · rfl
    · have h1 : a ≤ x := hu.2.2 x (by simp)
      have h2 : x < b := hu.1.2 x (by simp)
      omega
  · rintro rfl
    exact nil_mem_O val k a b

/-- The least index in the window below `b`. -/
def lo (b : ℕ) : ℕ :=
  Nat.find (p := fun x => val b - val x ≤ k ∨ b ≤ x) ⟨b, Or.inr le_rfl⟩

lemma lo_spec (b : ℕ) :
    val b - val (lo val k b) ≤ k ∨ b ≤ lo val k b :=
  Nat.find_spec (p := fun x => val b - val x ≤ k ∨ b ≤ x) ⟨b, Or.inr le_rfl⟩

lemma lo_le (b : ℕ) : lo val k b ≤ b :=
  Nat.find_min' _ (Or.inr le_rfl)

lemma lo_le_iff (hval : Monotone val) {b x : ℕ} (hx : x < b) :
    lo val k b ≤ x ↔ val b - val x ≤ k := by
  constructor
  · intro h
    rcases lo_spec val k b with h1 | h1
    · have := hval h
      linarith
    · omega
  · intro h
    exact Nat.find_min' _ (Or.inl h)

lemma val_lo (hk : 0 ≤ k) (b : ℕ) : val b - val (lo val k b) ≤ k := by
  rcases lo_spec val k b with h | h
  · exact h
  · have : lo val k b = b := le_antisymm (lo_le val k b) h
    rw [this]
    simpa using hk

/-! ## Splitting a word at its greatest letter -/

lemma lastGE_append_cons {a b : ℕ} (hab : a ≤ b) (u1 u2 : List ℕ) :
    LastGE a (u1 ++ b :: u2) ↔ LastGE a u2 := by
  unfold LastGE
  rw [List.getLast?_append, List.getLast?_cons]
  cases h : u2.getLast? with
  | none => simp [hab]
  | some y => simp

lemma valid_append_cons (u1 u2 : List ℕ) (b : ℕ) :
    Valid val k (u1 ++ b :: u2) ↔
      Valid val k u1 ∧ (∀ x ∈ u1.getLast?, val b - val x ≤ k) ∧
        Valid val k u2 ∧ ∀ y ∈ u2.head?, val y - val b ≤ k := by
  unfold Valid
  rw [List.isChain_split, List.isChain_append,
    List.isChain_cons (x := b) (l := u2)]
  simp only [List.isChain_singleton, true_and, List.head?_cons, Option.mem_def,
    Option.some.injEq, forall_eq']
  tauto

lemma mem_O_of_notMem {a b : ℕ} {u : List ℕ} (hb : b ∉ u) :
    u ∈ O val k a (b + 1) ↔ u ∈ O val k a b := by
  simp only [mem_O]
  constructor
  · rintro ⟨⟨hn, hlt⟩, h⟩
    refine ⟨⟨hn, fun x hx => ?_⟩, h⟩
    have h1 := hlt x hx
    have h2 : x ≠ b := fun e => hb (e ▸ hx)
    omega
  · rintro ⟨⟨hn, hlt⟩, h⟩
    exact ⟨⟨hn, fun x hx => Nat.lt_succ_of_lt (hlt x hx)⟩, h⟩

lemma notMem_of_mem_O {a b : ℕ} {u : List ℕ} (h : u ∈ O val k a b) : b ∉ u :=
  fun hb => lt_irrefl b (((mem_O val k).mp h).1.2 b hb)

/-- A word containing `b` as its greatest letter is `u1 ++ b :: u2`
with `u1` rooted in the window of `b`. -/
lemma cons_mem_O (hval : Monotone val) (hk : 0 ≤ k) {a b : ℕ} (hab : a ≤ b)
    (u1 u2 : List ℕ) :
    u1 ++ b :: u2 ∈ O val k a (b + 1) ↔
      u1 ∈ O val k (lo val k b) b ∧ u2 ∈ O val k a b ∧ u1.Disjoint u2 := by
  simp only [mem_O, lastGE_append_cons hab, valid_append_cons]
  constructor
  · rintro ⟨⟨hn, hlt⟩, ⟨hv1, hj, hv2, -⟩, hl⟩
    rw [List.nodup_append] at hn
    obtain ⟨hn1, hn2, hd⟩ := hn
    rw [List.nodup_cons] at hn2
    have hb1 : b ∉ u1 := fun h => hd b h b List.mem_cons_self rfl
    have hlt1 : ∀ x ∈ u1, x < b := fun x hx => by
      have h1 := hlt x (List.mem_append_left _ hx)
      have h2 : x ≠ b := fun e => hb1 (e ▸ hx)
      omega
    have hlt2 : ∀ x ∈ u2, x < b := fun x hx => by
      have h1 := hlt x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
      have h2 : x ≠ b := fun e => hn2.1 (e ▸ hx)
      omega
    refine ⟨⟨⟨hn1, hlt1⟩, hv1, fun x hx => ?_⟩, ⟨⟨hn2.2, hlt2⟩, hv2, hl⟩, ?_⟩
    · exact (lo_le_iff val k hval (hlt1 x (List.mem_of_mem_getLast? hx))).mpr
        (hj x hx)
    · exact List.disjoint_left.mpr fun x h1 h2 =>
        hd x h1 x (List.mem_cons_of_mem _ h2) rfl
  · rintro ⟨⟨⟨hn1, hlt1⟩, hv1, hl1⟩, ⟨⟨hn2, hlt2⟩, hv2, hl2⟩, hd⟩
    have hb1 : b ∉ u1 := fun h => lt_irrefl b (hlt1 b h)
    have hb2 : b ∉ u2 := fun h => lt_irrefl b (hlt2 b h)
    refine ⟨⟨?_, ?_⟩, ⟨hv1, fun x hx => ?_, hv2, fun y hy => ?_⟩, hl2⟩
    · rw [List.nodup_append, List.nodup_cons]
      refine ⟨hn1, ⟨hb2, hn2⟩, fun x hx y hy e => ?_⟩
      subst e
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hb1 hx
      · exact List.disjoint_left.mp hd hx hy
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact Nat.lt_succ_of_lt (hlt1 x hx)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hlt2 x hx)
    · exact (lo_le_iff val k hval (hlt1 x (List.mem_of_mem_getLast? hx))).mp
        (hl1 x hx)
    · have h1 : val y ≤ val b := hval (hlt2 y (List.mem_of_mem_head? hy)).le
      linarith

/-- Pairs of disjoint words: a word rooted in the window of `b` and an
`[a, b)`-rooted word. -/
def pairs (a b : ℕ) : Finset (List ℕ × List ℕ) :=
  ((O val k (lo val k b) b) ×ˢ (O val k a b)).filter fun p => p.1.Disjoint p.2

/-- Recursion for sums over `O a (b + 1)`: the words without `b`, and
the words `u1 ++ b :: u2`. -/
lemma sum_O_succ (hval : Monotone val) (hk : 0 ≤ k) {a b : ℕ} (hab : a ≤ b)
    {M : Type*} [AddCommMonoid M] (Φ : List ℕ → M) :
    ∑ u ∈ O val k a (b + 1), Φ u =
      ∑ u ∈ O val k a b, Φ u + ∑ p ∈ pairs val k a b, Φ (p.1 ++ b :: p.2) := by
  rw [← Finset.sum_filter_add_sum_filter_not (O val k a (b + 1)) (fun u => b ∉ u)]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact (mem_O_of_notMem val k h2).mp h1
    · intro h
      have hb := notMem_of_mem_O val k h
      exact ⟨(mem_O_of_notMem val k hb).mpr h, hb⟩
  · symm
    refine Finset.sum_bij (fun p _ => p.1 ++ b :: p.2) ?_ ?_ ?_ fun _ _ => rfl
    · intro p hp
      rw [pairs, Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_filter]
      exact ⟨(cons_mem_O val k hval hk hab _ _).mpr ⟨hp.1.1, hp.1.2, hp.2⟩,
        by simp⟩
    · intro p hp q hq h
      rw [pairs, Finset.mem_filter, Finset.mem_product] at hp
      have h1 := (List.append_cons_inj_of_notMem
        (notMem_of_mem_O val k hp.1.1) (notMem_of_mem_O val k hp.1.2)).mp h
      exact Prod.ext h1.1 h1.2.2
    · intro u hu
      rw [Finset.mem_filter] at hu
      obtain ⟨s, t, rfl⟩ := List.append_of_mem (not_not.mp hu.2)
      have h1 := (cons_mem_O val k hval hk hab s t).mp hu.1
      refine ⟨(s, t), ?_, rfl⟩
      rw [pairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨h1.1, h1.2.1⟩, h1.2.2⟩

end Copart
