import Copart.Finite.Blocks
import Copart.Fibre

/-!
# Fact 2 of `finite.md`

For an arbitrary `val`, `Kp val k θ d` is the class of valid words on
letters with `val < θ` that are empty or end in a letter with `val ≥ d`.
`fact2` says that `E_d E_d' - O_d O_d'` is non-negative, with `E`, `O` the
even and odd parts of the counts. The letters are sorted by a permutation
`σ`, which reduces the claim to Lemma 6 and (8) of `proof.md`.
-/

open MvPolynomial Finset

noncomputable section

namespace Copart

open Classical

/-- Valid words on letters `< θ`, empty or with last letter `≥ d`. -/
def Kp (val : ℕ → ℤ) (k θ d : ℤ) (u : List ℕ) : Prop :=
  (∀ x ∈ u, val x < θ) ∧ Valid val k u ∧ ∀ x ∈ u.getLast?, d ≤ val x

/-! ## Renaming letters -/

lemma rename_mon (σ : ℕ → ℕ) (u : List ℕ) :
    rename σ (mon u) = mon (u.map σ) := by
  induction u with
  | nil => simp
  | cons x u ih => simp [ih]

lemma NN.rename {p : Poly} (hp : NN p) (σ : Equiv.Perm ℕ) :
    NN (rename σ p) := by
  intro m hm
  have e : m = Finsupp.mapDomain σ (Finsupp.mapDomain σ.symm m) := by
    rw [← Finsupp.mapDomain_comp]
    simp
  rw [e, coeff_rename_mapDomain _ σ.injective]
  refine hp _ fun i => ?_
  rw [Finsupp.mapDomain_equiv_apply]
  exact hm _

/-! ## Sorting the letters -/

/-- A permutation of the letters `< b` that sorts `val`. -/
lemma exists_sort (val : ℕ → ℤ) (b : ℕ) : ∃ σ : Equiv.Perm ℕ,
    (∀ x, σ x < b ↔ x < b) ∧
      ∀ x y, x ≤ y → y < b → val (σ x) ≤ val (σ y) := by
  let s := Tuple.sort fun i : Fin b => val i
  let σ : Equiv.Perm ℕ := s.viaEmbedding Fin.valEmbedding
  have h1 : ∀ i : Fin b, σ i = s i := fun i =>
    Equiv.Perm.viaEmbedding_apply s Fin.valEmbedding i
  have h2 : ∀ x, ¬ x < b → σ x = x := fun x hx =>
    Equiv.Perm.viaEmbedding_apply_of_notMem s Fin.valEmbedding x (by
      rintro ⟨i, rfl⟩
      exact hx i.2)
  refine ⟨σ, fun x => ?_, fun x y hxy hy => ?_⟩
  · by_cases hx : x < b
    · have := h1 ⟨x, hx⟩
      simp only at this
      simp only [this, hx, iff_true]
      exact (s ⟨x, hx⟩).2
    · rw [h2 x hx]
  · have hx : x < b := lt_of_le_of_lt hxy hy
    have h3 := h1 ⟨x, hx⟩
    have h4 := h1 ⟨y, hy⟩
    simp only at h3 h4
    rw [h3, h4]
    exact Tuple.monotone_sort (fun i : Fin b => val i)
      (show (⟨x, hx⟩ : Fin b) ≤ ⟨y, hy⟩ from hxy)

/-- The least letter `< b` with `val ≥ d`, or `b`. -/
def cut (val : ℕ → ℤ) (b : ℕ) (d : ℤ) : ℕ :=
  Nat.find (p := fun x => d ≤ val x ∨ b ≤ x) ⟨b, Or.inr le_rfl⟩

lemma cut_le (val : ℕ → ℤ) (b : ℕ) (d : ℤ) : cut val b d ≤ b :=
  Nat.find_min' _ (Or.inr le_rfl)

lemma cut_le_iff {val : ℕ → ℤ} (hval : Monotone val) {b x : ℕ} (d : ℤ)
    (hx : x < b) : cut val b d ≤ x ↔ d ≤ val x := by
  constructor
  · intro h
    rcases Nat.find_spec (p := fun x => d ≤ val x ∨ b ≤ x)
      ⟨b, Or.inr le_rfl⟩ with h1 | h1
    · exact h1.trans (hval h)
    · have : b ≤ cut val b d := h1
      omega
  · exact fun h => Nat.find_min' _ (Or.inl h)

/-- The words of `Kp` are the rooted words of `Words.lean` after sorting. -/
lemma G_Kp (val : ℕ → ℤ) (k θ : ℤ) (b : ℕ) :
    ∃ (σ : Equiv.Perm ℕ) (val' : ℕ → ℤ), Monotone val' ∧
      ∀ (f : ℕ → ℤ) (d : ℤ), G b (Kp val k θ d) (fun u => f u.length) =
        rename σ (W val' k (fun u => C (f u.length))
          (cut val' b d) (cut val' b θ)) := by
  obtain ⟨σ, hσ, hs⟩ := exists_sort val b
  let val' : ℕ → ℤ := fun x => val (σ (min x (b - 1)))
  have hv : ∀ x, x < b → val' x = val (σ x) := fun x hx => by
    show val (σ (min x (b - 1))) = _
    rw [min_eq_left (by omega)]
  have hm : Monotone val' := fun x y hxy => by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · show val (σ (min x (0 - 1))) ≤ val (σ (min y (0 - 1)))
      simp
    · exact hs _ _ (by omega) (by omega)
  refine ⟨σ, val', hm, fun f d => ?_⟩
  have key : ∀ u : List ℕ, u ∈ O val' k (cut val' b d) (cut val' b θ) ↔
      u.map σ ∈ (words b).filter (Kp val k θ d) := by
    intro u
    rw [mem_O, mem_filter, mem_words, Kp]
    have hlt : (∀ x ∈ u, x < cut val' b θ) ↔
        (∀ x ∈ u, x < b) ∧ ∀ x ∈ u, val (σ x) < θ := by
      rw [← forall₂_and]
      refine forall₂_congr fun x _ => ?_
      by_cases hx : x < b
      · rw [← not_le, cut_le_iff hm θ hx, hv x hx]
        simp [hx]
      · have := cut_le val' b θ
        simp only [hx, false_and, iff_false]
        omega
    rw [hlt, List.nodup_map_iff σ.injective]
    simp only [List.forall_mem_map, hσ, List.getLast?_map]
    by_cases hb : ∀ x ∈ u, x < b
    · have e : (u.map σ).map val = u.map val' := by
        rw [List.map_map]
        exact List.map_congr_left fun x hx => (hv x (hb x hx)).symm
      rw [valid_iff_validZ val', valid_iff_validZ val, e]
      have hl : LastGE (cut val' b d) u ↔
          ∀ x ∈ u.getLast?.map σ, d ≤ val x := by
        rw [LastGE]
        constructor
        · intro h x hx
          obtain ⟨y, hy, rfl⟩ := Option.mem_map.mp hx
          have hyb := hb y (List.mem_of_mem_getLast? hy)
          rw [← hv y hyb]
          exact (cut_le_iff hm d hyb).mp (h y hy)
        · intro h y hy
          have hyb := hb y (List.mem_of_mem_getLast? hy)
          rw [cut_le_iff hm d hyb, hv y hyb]
          exact h _ (Option.mem_map_of_mem σ hy)
      rw [hl]
      tauto
    · tauto
  rw [G, W, map_sum]
  symm
  refine Finset.sum_bij (fun u _ => u.map σ) (fun u hu => ?_) ?_ ?_ ?_
  · simpa using (key u).mp hu
  · exact fun u _ v _ h => List.map_injective_iff.mpr σ.injective h
  · intro v hv
    refine ⟨v.map σ.symm, (key _).mpr ?_, ?_⟩
    · simpa [List.map_map] using hv
    · simp [List.map_map]
  · intro u _
    simp [rename_mon]

/-! ## Fact 2 -/

lemma EvenDeg.mul_odd {p q : Poly} (hp : EvenDeg p) (hq : OddDeg q) :
    OddDeg (p * q) := fun m hm he => by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [degree_of_add hx, Nat.even_add] at he
  rcases Nat.even_or_odd x.1.degree with h | h
  · rw [hq _ (hm.right hx) (he.mp h), mul_zero]
  · rw [hp _ (hm.left hx) h, zero_mul]

/-- From `K_d^- K_d' ≥ 0` to its even part. -/
lemma NN_even_part {E O E' O' : Poly} (hE : EvenDeg E) (hO : OddDeg O)
    (hE' : EvenDeg E') (hO' : OddDeg O') (h : NN ((E - O) * (E' + O'))) :
    NN (E * E' - O * O') := by
  intro m hm
  rcases Nat.even_or_odd m.degree with he | ho
  · have h1 := h m hm
    have e : (E - O) * (E' + O') =
        (E * E' - O * O') + (E * O' - E' * O) := by ring
    have h2 : (E * O' - E' * O).coeff m = 0 := by
      have : (E * O' - E' * O).coeff m =
        (E * O').coeff m - (E' * O).coeff m := by simp
      rw [this, hE.mul_odd hO' m hm he, hE'.mul_odd hO m hm he, sub_zero]
    have h3 : ((E * E' - O * O') + (E * O' - E' * O)).coeff m =
      (E * E' - O * O').coeff m + (E * O' - E' * O).coeff m := by simp
    rw [e, h3, h2, add_zero] at h1
    exact h1
  · rw [((hE.mul hE').sub (hO.mul hO')) m hm ho]

lemma NN_Km_mul_K (val : ℕ → ℤ) (k : ℤ) (hk : 0 ≤ k) (θ : ℤ) (b : ℕ)
    {d d' : ℤ} (hd : d' ≤ d) :
    NN (G b (Kp val k θ d) (fun u => (-1) ^ u.length) *
      G b (Kp val k θ d') fun _ => 1) := by
  obtain ⟨σ, v, hv, h⟩ := G_Kp val k θ b
  have hNN : ∀ b a, NN (N v k b a) := fun b a =>
    NN.of_π (NN.sum fun u _ => NN_one.mul (NN_mon u))
      (bridge v k 0 hv hk b a).1
  rw [h (fun n => (-1) ^ n) d, h (fun _ => 1) d', ← map_mul]
  refine NN.rename ?_ σ
  have e1 : (fun u : List ℕ => (C ((-1) ^ u.length) : Poly)) = FM := by
    funext u
    simp [FM]
  have e2 : (fun _ : List ℕ => (C 1 : Poly)) = FN := by
    funext u
    simp [FN]
  rw [e1, e2]
  generalize ha : cut v b d = a
  generalize ha' : cut v b d' = a'
  generalize cut v b θ = t
  have haa : a' ≤ a := by
    rw [← ha, ← ha']
    refine Nat.find_min' _ ?_
    rcases Nat.find_spec (p := fun x => d ≤ v x ∨ b ≤ x)
      ⟨b, Or.inr le_rfl⟩ with h1 | h1
    · exact Or.inl (hd.trans h1)
    · exact Or.inr h1
  have hN : NN (Nm v k t a * N v k t a') := by
    by_cases hat : a ≤ t
    · rw [N_split v k haa hat, ← mul_assoc, mul_comm (Nm v k t a)]
      exact (NN_N_mul_Nm v k hv hk t a).mul (hNN _ _)
    · rw [Nm_of_le v k (by omega), one_mul]
      exact hNN _ _
  refine hN.of_π ?_
  rw [map_mul, map_mul, (bridge v k 0 hv hk t a).2.1,
    (bridge v k 0 hv hk t a').1]

/-- The even part of `K_d`. -/
def KE (val : ℕ → ℤ) (k θ : ℤ) (b : ℕ) (d : ℤ) : Poly :=
  G b (fun u => Kp val k θ d u ∧ Even u.length) fun _ => 1

/-- The odd part of `K_d`. -/
def KO (val : ℕ → ℤ) (k θ : ℤ) (b : ℕ) (d : ℤ) : Poly :=
  G b (fun u => Kp val k θ d u ∧ Odd u.length) fun _ => 1

/-- **Fact 2 of `finite.md`**, for an arbitrary `val`. -/
theorem fact2 (val : ℕ → ℤ) (k : ℤ) (hk : 0 ≤ k) (θ : ℤ) (b : ℕ)
    (d d' : ℤ) : NN (KE val k θ b d * KE val k θ b d' -
      KO val k θ b d * KO val k θ b d') := by
  wlog hd : d' ≤ d generalizing d d'
  · have := this d' d (by omega)
    rwa [mul_comm (KE val k θ b d), mul_comm (KO val k θ b d)]
  have hE : ∀ d, EvenDeg (KE val k θ b d) := fun d m hm ho =>
    BlockClass.coeff_G_parity hm fun u _ hu e =>
      Nat.not_even_iff_odd.mpr ho (e ▸ hu.2)
  have hO : ∀ d, OddDeg (KO val k θ b d) := fun d m hm ho =>
    BlockClass.coeff_G_parity hm fun u _ hu e =>
      Nat.not_even_iff_odd.mpr hu.2 (e ▸ ho)
  refine NN_even_part (hE d) (hO d) (hE d') (hO d') ?_
  rw [KE, KO, KE, KO, BlockClass.G_even_sub_odd, BlockClass.G_even_add_odd]
  exact NN_Km_mul_K val k hk θ b hd

end Copart
