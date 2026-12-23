import Copart.Section2

/-!
# The result for `Nat.Partition`

`rows p` lists the parts of `p : n.Partition` in weakly decreasing
order. Padding with zeros gives a bijection onto `R L n` for `L ≥ n`,
which turns `section2` into `partition_sum_nonneg`: for `k ≥ 1`,

  `∑_{p ⊢ n} ∑_{a ≤ c} (-1)^a [p_a + k a ≤ c] ≥ 0`,

where `p_a` is the `a`-th largest part (from `a = 0`, zero beyond the
number of parts). The terms with `a > c` vanish, so the inner sum is the
signed count `w_c(pi)` of `proof.md`.
-/

open Finset

noncomputable section

namespace Copart

open Classical

variable {n : ℕ}

/-- The parts of a partition in weakly decreasing order. -/
def rows (p : n.Partition) : List ℕ := p.parts.sort (· ≥ ·)

lemma coe_rows (p : n.Partition) : ((rows p : List ℕ) : Multiset ℕ) = p.parts :=
  Multiset.sort_eq _ _

lemma rows_pairwise (p : n.Partition) : (rows p).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

lemma rows_pos (p : n.Partition) : ∀ x ∈ rows p, 0 < x := fun x hx =>
  p.parts_pos (by rw [← coe_rows]; exact hx)

lemma rows_sum (p : n.Partition) : (rows p).sum = n := by
  rw [← Multiset.sum_coe, coe_rows, p.parts_sum]

lemma rows_length_le (p : n.Partition) : (rows p).length ≤ n := by
  have := List.length_le_sum_of_one_le (rows p) (fun x hx => rows_pos p x hx)
  rwa [rows_sum] at this

/-- The parts padded with zeros to length `L`. -/
def pad (L : ℕ) (p : n.Partition) : List ℕ :=
  rows p ++ List.replicate (L - (rows p).length) 0

lemma pad_mem {L : ℕ} (hL : n ≤ L) (p : n.Partition) : pad L p ∈ R L n := by
  have h := rows_length_le p
  rw [mem_R]
  refine ⟨?_, ?_, ?_⟩
  · simp only [pad, List.length_append, List.length_replicate]
    omega
  · rw [pad, List.pairwise_append]
    refine ⟨rows_pairwise p, List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
    intro a _ b hb
    rw [List.eq_of_mem_replicate hb]
    exact Nat.zero_le a
  · simp [pad, rows_sum]

lemma pad_filter (L : ℕ) (p : n.Partition) :
    (pad L p).filter (fun x => decide (0 < x)) = rows p := by
  rw [pad, List.filter_append,
    List.filter_eq_self.mpr (fun x hx => by simpa using rows_pos p x hx),
    List.filter_eq_nil_iff.mpr
      (fun x hx => by simp [List.eq_of_mem_replicate hx]),
    List.append_nil]

lemma pad_injective (L : ℕ) {p q : n.Partition} (h : pad L p = pad L q) :
    p = q := by
  apply Nat.Partition.ext
  rw [← coe_rows p, ← coe_rows q, ← pad_filter L p, ← pad_filter L q, h]

lemma exists_pad {L : ℕ} (hL : n ≤ L) {r : List ℕ} (hr : r ∈ R L n) :
    ∃ p : n.Partition, pad L p = r := by
  obtain ⟨hlen, hp, hsum⟩ := mem_R.mp hr
  have hperm : (r.filter (fun x => decide (0 < x)) ++
      r.filter (fun x => !decide (0 < x))).Perm r := List.filter_append_perm _ r
  generalize hf : r.filter (fun x => decide (0 < x)) = f at hperm
  generalize hg' : r.filter (fun x => !decide (0 < x)) = g at hperm
  have hg : g = List.replicate g.length 0 :=
    List.eq_replicate_iff.mpr ⟨rfl, fun b hb => by
      rw [← hg'] at hb
      have := (List.mem_filter.mp hb).2
      simpa using this⟩
  have hfsum : f.sum = n := by
    have := hperm.sum_eq
    rw [List.sum_append, hg, List.sum_replicate] at this
    simpa [hsum] using this
  have hfpos : ∀ i ∈ f, 0 < i := fun i hi => by
    rw [← hf] at hi
    simpa using (List.mem_filter.mp hi).2
  refine ⟨⟨(f : Multiset ℕ), fun {i} hi => hfpos i (Multiset.mem_coe.mp hi),
    by rw [Multiset.sum_coe, hfsum]⟩, ?_⟩
  generalize hpdef : (⟨(f : Multiset ℕ), fun {i} hi => hfpos i (Multiset.mem_coe.mp hi),
    by rw [Multiset.sum_coe, hfsum]⟩ : n.Partition) = p
  have h1 : (rows p).Perm f := by
    apply Multiset.coe_eq_coe.mp
    rw [coe_rows, ← hpdef]
  have hlenfg : f.length + g.length = L := by
    rw [← List.length_append, hperm.length_eq, hlen]
  have h2 : (pad L p).Perm r := by
    have e : L - (rows p).length = g.length := by
      rw [h1.length_eq]
      omega
    rw [pad, e, ← hg]
    exact (h1.append_right g).trans hperm
  exact List.Perm.eq_of_pairwise (fun a b _ _ hab hba => le_antisymm hba hab)
    (mem_R.mp (pad_mem hL p)).2.1 hp h2

lemma sum_partition_eq {M : Type*} [AddCommMonoid M] {L : ℕ} (hL : n ≤ L)
    (F : List ℕ → M) :
    ∑ p : n.Partition, F (pad L p) = ∑ r ∈ R L n, F r :=
  Finset.sum_bij (fun p _ => pad L p) (fun p _ => pad_mem hL p)
    (fun _ _ _ _ h => pad_injective L h)
    (fun r hr => by
      obtain ⟨p, hp⟩ := exists_pad hL hr
      exact ⟨p, Finset.mem_univ _, hp⟩)
    (fun _ _ => rfl)

lemma getD_pad (L : ℕ) (p : n.Partition) (a : ℕ) :
    (pad L p).getD a 0 = (rows p).getD a 0 := by
  rw [pad]
  by_cases h : a < (rows p).length
  · exact List.getD_append _ _ _ _ h
  · have h' : (rows p).length ≤ a := not_lt.mp h
    rw [List.getD_append_right _ _ _ _ h', List.getD_eq_default (rows p) 0 h']
    by_cases h2 : a - (rows p).length <
        (List.replicate (L - (rows p).length) 0).length
    · rw [List.getD_eq_getElem _ _ h2]
      simp
    · exact List.getD_eq_default _ _ (not_lt.mp h2)

/-- **Non-negativity of the signed count over partitions.** For `k ≥ 1`
and all `n`, `c`, the sum over the partitions `p` of `n` of
`∑_{a ≤ c} (-1)^a [p_a + k a ≤ c]` is non-negative, where `p_a` is the
`a`-th largest part of `p` (counting from `a = 0`, and `0` beyond the
number of parts). By identity (1) of `proof.md` this sum is the
coefficient of `z^c Q^n` in `Xi_k`. -/
theorem partition_sum_nonneg (k : ℤ) (hk : 1 ≤ k) (n c : ℕ) :
    0 ≤ ∑ p : n.Partition, ∑ a ∈ range (c + 1),
      if ((rows p).getD a 0 : ℤ) + k * a ≤ c then (-1 : ℤ) ^ a else 0 := by
  have h := section2 (k := k) (L := 2 * n + c + 1) (n := n) hk (by omega) (c : ℤ)
  rw [← sum_partition_eq (by omega) (fun r => ∑ a ∈ range (2 * n + c + 1),
    if (r.getD a 0 : ℤ) + k * a ≤ c then (-1 : ℤ) ^ a else 0)] at h
  refine le_of_le_of_eq h (Finset.sum_congr rfl fun p _ => ?_)
  simp only [getD_pad]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro a _ ha
  rw [Finset.mem_range, not_lt] at ha
  have h1 : (0 : ℤ) ≤ ((rows p).getD a 0 : ℤ) := Nat.cast_nonneg _
  have h2 : (a : ℤ) ≤ k * a := le_mul_of_one_le_left (Nat.cast_nonneg a) hk
  have h3 : (c : ℤ) + 1 ≤ a := by exact_mod_cast ha
  split_ifs with hle
  · exfalso
    linarith
  · rfl

end Copart
