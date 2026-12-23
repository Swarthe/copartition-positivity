import Copart.Prop3

/-!
# Partitions as lists and the shift `nu`

A partition of `n` is written as a weakly decreasing list of length `L`
with sum `n` (zeros allowed); `R L n` is the set of these lists.
`nu k r` adds `k * i` to the entry at position `i`, as in `proof.md`,
Section 2, and `sh k 0` subtracts it again.
-/

open Finset

noncomputable section

namespace Copart

open Classical

/-- Subtract `k * (a + i)` from the entry at position `i`. -/
def sh (k : ℤ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | a, y :: t => (y - k * a) :: sh k (a + 1) t

@[simp] lemma length_sh (k : ℤ) (a : ℕ) (l : List ℤ) :
    (sh k a l).length = l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons y t ih => simp [sh, ih]

lemma getElem_sh (k : ℤ) (a : ℕ) (l : List ℤ) (i : ℕ) (h : i < l.length) :
    (sh k a l)[i]'(by simpa using h) = l[i] - k * ((a + i : ℕ) : ℤ) := by
  induction l generalizing a i with
  | nil => simp at h
  | cons y t ih =>
    cases i with
    | zero => simp [sh]
    | succ i =>
      simp only [sh, List.getElem_cons_succ]
      rw [ih (a + 1) i (by simpa using h)]
      have e : a + 1 + i = a + (i + 1) := by omega
      rw [e]

lemma sh_neg_sh (k : ℤ) (a : ℕ) (l : List ℤ) : sh (-k) a (sh k a l) = l := by
  induction l generalizing a with
  | nil => rfl
  | cons y t ih => simp [sh, ih]

lemma sh_sh_neg (k : ℤ) (a : ℕ) (l : List ℤ) : sh k a (sh (-k) a l) = l := by
  have := sh_neg_sh (-k) a l
  rwa [neg_neg] at this

lemma sum_sh (k : ℤ) (a : ℕ) (l : List ℤ) :
    (sh k a l).sum = l.sum - k * ∑ i ∈ range l.length, ((a + i : ℕ) : ℤ) := by
  induction l generalizing a with
  | nil => simp [sh]
  | cons y t ih =>
    have e : ∀ i : ℕ, ((a + (i + 1) : ℕ) : ℤ) = ((a + 1 + i : ℕ) : ℤ) := by
      intro i
      congr 1
      omega
    simp only [sh, List.sum_cons, List.length_cons, ih, Finset.sum_range_succ', e]
    push_cast
    ring

lemma map_toNat_cast {l : List ℤ} (h : ∀ x ∈ l, 0 ≤ x) :
    (l.map Int.toNat).map (fun m : ℕ => (m : ℤ)) = l := by
  induction l with
  | nil => rfl
  | cons y t ih =>
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨Int.toNat_of_nonneg (h y (by simp)),
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- Add `k * i` to the entry at position `i`. -/
def nu (k : ℤ) (r : List ℕ) : List ℤ := sh (-k) 0 (r.map fun m : ℕ => (m : ℤ))

@[simp] lemma length_nu (k : ℤ) (r : List ℕ) : (nu k r).length = r.length := by
  simp [nu]

lemma getElem_nu (k : ℤ) (r : List ℕ) (i : ℕ) (h : i < r.length) :
    (nu k r)[i]'(by simpa using h) = (r[i] : ℤ) + k * (i : ℤ) := by
  simp only [nu]
  rw [getElem_sh (-k) 0 _ i (by simpa using h)]
  simp

lemma nu_injective (k : ℤ) : Function.Injective (nu k) := by
  intro r r' h
  have h1 := congrArg (sh k 0) h
  simp only [nu, sh_sh_neg] at h1
  exact List.map_injective_iff.mpr Nat.cast_injective h1

lemma sum_nu (k : ℤ) (r : List ℕ) :
    (nu k r).sum = (r.sum : ℤ) + k * ∑ i ∈ range r.length, ((0 + i : ℕ) : ℤ) := by
  simp only [nu, sum_sh, List.length_map, Nat.cast_list_sum]
  ring

/-- Lists of length `L` with entries in `S`. -/
def lenLists (S : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | L + 1 => (S ×ˢ lenLists S L).image fun p => p.1 :: p.2

lemma mem_lenLists {S : Finset ℕ} {L : ℕ} {r : List ℕ} :
    r ∈ lenLists S L ↔ r.length = L ∧ ∀ x ∈ r, x ∈ S := by
  induction L generalizing r with
  | zero =>
    simp only [lenLists, Finset.mem_singleton]
    constructor
    · rintro rfl
      simp
    · rintro ⟨h, -⟩
      exact List.length_eq_zero_iff.mp h
  | succ L ih =>
    simp only [lenLists, mem_image, mem_product, Prod.exists]
    constructor
    · rintro ⟨x, t, ⟨hx, ht⟩, rfl⟩
      obtain ⟨h1, h2⟩ := ih.mp ht
      refine ⟨by simp [h1], fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact h2 y hy
    · rintro ⟨h1, h2⟩
      cases r with
      | nil => simp at h1
      | cons x t =>
        exact ⟨x, t, ⟨h2 x (by simp), ih.mpr ⟨by simpa using h1,
          fun y hy => h2 y (List.mem_cons_of_mem _ hy)⟩⟩, rfl⟩

/-- Partitions of `n` as weakly decreasing lists of length `L`. -/
def R (L n : ℕ) : Finset (List ℕ) :=
  (lenLists (range (n + 1)) L).filter fun r => r.Pairwise (· ≥ ·) ∧ r.sum = n

lemma mem_R {L n : ℕ} {r : List ℕ} :
    r ∈ R L n ↔ r.length = L ∧ r.Pairwise (· ≥ ·) ∧ r.sum = n := by
  simp only [R, mem_filter, mem_lenLists, mem_range]
  constructor
  · rintro ⟨⟨h1, -⟩, h2, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, fun x hx => ?_⟩, h2, h3⟩
    have := List.le_sum_of_mem hx
    omega

/-- In a weakly decreasing list, a positive entry at position `i` forces
the sum to be at least `i + 1`. -/
lemma index_lt_sum {r : List ℕ} (hp : r.Pairwise (· ≥ ·)) (i : ℕ)
    (h : i < r.length) (h1 : 1 ≤ r[i]) : i + 1 ≤ r.sum := by
  induction r generalizing i with
  | nil => simp at h
  | cons x t ih =>
    rw [List.pairwise_cons] at hp
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at h1
      simp only [List.sum_cons]
      omega
    | succ i =>
      simp only [List.getElem_cons_succ] at h1
      have h2 := ih hp.2 i (by simpa using h) h1
      have h3 : x ≥ t[i]'(by simpa using h) := hp.1 _ (List.getElem_mem _)
      simp only [List.sum_cons]
      omega

lemma wZ_append (c : ℤ) (u v : List ℤ) :
    wZ c (u ++ v) = wZ c u + (-1) ^ u.length * wZ c v := by
  induction u with
  | nil => simp [wZ]
  | cons x u ih =>
    simp only [List.cons_append, wZ, ih, List.length_cons, pow_succ]
    ring

/-- `wZ` as an alternating sum over positions. -/
lemma wZ_eq_sum (c : ℤ) (l : List ℤ) :
    wZ c l = ∑ a ∈ range l.length, if l.getD a 0 ≤ c then (-1 : ℤ) ^ a else 0 := by
  induction l with
  | nil => simp [wZ]
  | cons y t ih =>
    have e : ∀ a : ℕ, (if t.getD a 0 ≤ c then (-1 : ℤ) ^ (a + 1) else 0) =
        -(if t.getD a 0 ≤ c then (-1 : ℤ) ^ a else 0) := by
      intro a
      split_ifs
      · ring
      · ring
    simp only [wZ, List.length_cons, Finset.sum_range_succ', List.getD_cons_succ,
      List.getD_cons_zero, pow_zero, e, Finset.sum_neg_distrib, ih]
    ring

end Copart
