import Copart.Finite.Gen

/-!
# Free sequences of blocks

`N`, `M`, `S` are the sums of `1`, `(-1)^length` and `w` over the free
sequences of blocks, `E`, `O` count the blocks of even and odd length and
`H` is the sum of `w` over one block. The equations `BlockEq` give, with
`V = N M`, that `V` is non-negative with only even degrees and `S = H V`
modulo `J`. `BlockClass.blockEq` derives the equations for words.
-/

open MvPolynomial Finset

noncomputable section

namespace Copart

open Classical

/-! ## Parity of degrees -/

/-- Only multilinear monomials of even degree occur. -/
def EvenDeg (p : Poly) : Prop := ∀ m, ML m → Odd m.degree → p.coeff m = 0

/-- Only multilinear monomials of odd degree occur. -/
def OddDeg (p : Poly) : Prop := ∀ m, ML m → Even m.degree → p.coeff m = 0

lemma degree_of_add {a b m : ℕ →₀ ℕ} (h : a + b = m) :
    m.degree = a.degree + b.degree := by rw [← h, map_add]

lemma EvenDeg.mul {p q : Poly} (hp : EvenDeg p) (hq : EvenDeg q) :
    EvenDeg (p * q) := fun m hm ho => by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [degree_of_add hx, Nat.odd_add] at ho
  rcases Nat.even_or_odd x.1.degree with h | h
  · have h2 : Odd x.2.degree := by
      by_contra h3
      exact (Nat.not_odd_iff_even.mpr h) (ho.mpr (Nat.not_odd_iff_even.mp h3))
    rw [hq _ (hm.right hx) h2, mul_zero]
  · rw [hp _ (hm.left hx) h, zero_mul]

lemma OddDeg.mul {p q : Poly} (hp : OddDeg p) (hq : OddDeg q) :
    EvenDeg (p * q) := fun m hm ho => by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [degree_of_add hx, Nat.odd_add] at ho
  rcases Nat.even_or_odd x.1.degree with h | h
  · rw [hp _ (hm.left hx) h, zero_mul]
  · rw [hq _ (hm.right hx) (ho.mp h), mul_zero]

lemma EvenDeg.add {p q : Poly} (hp : EvenDeg p) (hq : EvenDeg q) :
    EvenDeg (p + q) := fun m hm ho => by
  have : (p + q).coeff m = p.coeff m + q.coeff m := by simp
  rw [this, hp m hm ho, hq m hm ho, add_zero]

lemma EvenDeg.sub {p q : Poly} (hp : EvenDeg p) (hq : EvenDeg q) :
    EvenDeg (p - q) := fun m hm ho => by
  have : (p - q).coeff m = p.coeff m - q.coeff m := by simp
  rw [this, hp m hm ho, hq m hm ho, sub_zero]

lemma EvenDeg_one : EvenDeg 1 := fun m _ ho => by
  have h : ¬ m = 0 := by
    rintro rfl
    simp at ho
  rw [coeff_one]
  simp [h]

/-- A solution of `S = H + P S` with `H`, `P` even is even. -/
lemma EvenDeg_of_fix {S H P : Poly} (hP : EvenDeg P) (hP0 : P.coeff 0 = 0)
    (hH : EvenDeg H) (h : π S = π (H + P * S)) : EvenDeg S := by
  have key : ∀ n, ∀ m, ML m → m.degree < n → Odd m.degree →
      S.coeff m = 0 := by
    intro n
    induction n with
    | zero => intro m _ h; omega
    | succ n ih =>
      intro m hm hd ho
      have h1 := π_eq.mp h m hm
      have h0 : (S - (H + P * S)).coeff m =
          S.coeff m - (H.coeff m + (P * S).coeff m) := by simp
      rw [h0, hH m hm ho] at h1
      have h2 : (P * S).coeff m = 0 := by
        rw [coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have h4 := degree_of_add hx
        rcases Nat.even_or_odd x.1.degree with h | h
        · by_cases h5 : x.1 = 0
          · rw [h5, hP0, zero_mul]
          · have h3 : x.1.degree ≠ 0 := fun h =>
              h5 ((Finsupp.degree_eq_zero_iff _).mp h)
            rw [ih _ (hm.right hx) (by omega) ?_, mul_zero]
            rw [h4, Nat.odd_add'] at ho
            exact ho.mpr h
        · rw [hP _ (hm.left hx) h, zero_mul]
      linarith
  exact fun m hm ho => key (m.degree + 1) m hm (by omega) ho

/-! ## The equations and their solution -/

/-- The fixed-point equations of free sequences of blocks, modulo `J`. -/
structure BlockEq (N M S E O H : Poly) : Prop where
  hN : π N = π (1 + (E + O) * N)
  hM : π M = π (1 + (E - O) * M)
  hS : π S = π (H * N + (E - O) * S)
  hE : NN E
  hO : NN O
  hE0 : E.coeff 0 = 0
  hEe : EvenDeg E
  hOo : OddDeg O

namespace BlockEq

variable {N M S E O H : Poly}

lemma hO0 (h : BlockEq N M S E O H) : O.coeff 0 = 0 :=
  h.hOo 0 (fun _ => by simp) (by simp)

/-- `V ((1 - E)^2 - O^2) = 1`. -/
lemma V_eq (h : BlockEq N M S E O H) :
    π (N * M * ((1 - E) ^ 2 - O ^ 2)) = π 1 := by
  have h1 := h.hN
  have h2 := h.hM
  simp only [map_mul, map_add, map_sub, map_pow, map_one] at *
  linear_combination (π M * (1 - π E + π O)) * h1 + h2

/-- `S = H V`. -/
lemma S_eq (h : BlockEq N M S E O H) : π S = π (H * (N * M)) := by
  have h1 := h.hM
  have h2 := h.hS
  simp only [map_mul, map_add, map_sub, map_one] at *
  linear_combination π M * h2 - π S * h1

lemma NN_V (h : BlockEq N M S E O H) : NN (N * M) :=
  NN_of_signed h.hE h.hO NN_one h.hE0 h.hO0 h.V_eq

lemma EvenDeg_V (h : BlockEq N M S E O H) : EvenDeg (N * M) := by
  refine EvenDeg_of_fix (H := 1) (P := E + E - E * E + O * O)
    (((h.hEe.add h.hEe).sub (h.hEe.mul h.hEe)).add (h.hOo.mul h.hOo)) ?_
    EvenDeg_one ?_
  · have h1 : constantCoeff E = 0 := by rw [constantCoeff_eq, h.hE0]
    have h2 : constantCoeff O = 0 := by rw [constantCoeff_eq, h.hO0]
    have : constantCoeff (E + E - E * E + O * O) = 0 := by simp [h1, h2]
    simpa [constantCoeff_eq] using this
  · have := h.V_eq
    simp only [map_mul, map_add, map_sub, map_pow, map_one] at *
    linear_combination this

lemma NN_S (h : BlockEq N M S E O H) (hH : NN H) : NN S :=
  (hH.mul h.NN_V).of_π h.S_eq

lemma coeff_S (h : BlockEq N M S E O H) {m : ℕ →₀ ℕ} (hm : ML m) :
    S.coeff m = (H * (N * M)).coeff m := by
  have h1 := π_eq.mp h.S_eq m hm
  have h2 : (S - H * (N * M)).coeff m =
      S.coeff m - (H * (N * M)).coeff m := by simp
  linarith

/-- In odd degree only the odd part of `H` matters. -/
lemma S_nonneg_odd (h : BlockEq N M S E O H) {m : ℕ →₀ ℕ} (hm : ML m)
    (ho : Odd m.degree)
    (hH : ∀ m, ML m → Odd m.degree → 0 ≤ H.coeff m) : 0 ≤ S.coeff m := by
  rw [h.coeff_S hm, coeff_mul]
  refine Finset.sum_nonneg fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [degree_of_add hx, Nat.odd_add'] at ho
  rcases Nat.even_or_odd x.2.degree with h1 | h1
  · refine mul_nonneg (hH _ (hm.left hx) ?_) (h.NN_V _ (hm.right hx))
    by_contra h2
    exact (Nat.not_odd_iff_even.mpr h1) (ho.mpr (Nat.not_odd_iff_even.mp h2))
  · rw [h.EvenDeg_V _ (hm.right hx) h1, mul_zero]

/-- The identity behind Lemma 8. -/
lemma N_sub_S (h : BlockEq N M S E O H) : π (N - S) =
    π (1 + (O * O - E * E) * (N * M) + (E + O - H) * (N * M)) := by
  have h1 := h.S_eq
  have h2 := h.V_eq
  have h3 := h.hM
  simp only [map_mul, map_add, map_sub, map_pow, map_one] at *
  linear_combination (-1) * h1 + h2 - π N * h3

end BlockEq

/-! ## Classes of words -/

lemma G_add (b : ℕ) (p : List ℕ → Prop) (F H : List ℕ → ℤ) :
    G b p (fun u => F u + H u) = G b p F + G b p H := by
  simp only [G, ← Finset.sum_add_distrib, map_add, add_mul]

lemma G_congr {b : ℕ} {p q : List ℕ → Prop} {F H : List ℕ → ℤ}
    (h : ∀ u, u.Nodup → (p u ↔ q u)) (hF : ∀ u, u.Nodup → p u → F u = H u) :
    G b p F = G b q H := by
  rw [G, G]
  refine Finset.sum_congr ?_ fun u hu => ?_
  · exact Finset.filter_congr fun u hu => h u (mem_words.mp hu).1
  · rw [mem_filter, mem_words] at hu
    rw [hF u hu.1.1 ((h u hu.1.1).mpr hu.2)]

/-- Splitting a sum by a property. -/
lemma G_split (b : ℕ) (p q : List ℕ → Prop) (F : List ℕ → ℤ) :
    G b p F = G b (fun u => p u ∧ q u) F + G b (fun u => p u ∧ ¬ q u) F := by
  rw [G, ← Finset.sum_filter_add_sum_filter_not _ q, Finset.filter_filter,
    Finset.filter_filter]
  congr 1 <;> exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

lemma G_nil {b : ℕ} {p : List ℕ → Prop} (F : List ℕ → ℤ) (hp : p []) :
    G b (fun u => p u ∧ u = []) F = C (F []) := by
  refine (Finset.sum_congr (s₂ := {[]}) ?_ fun _ _ => rfl).trans (by simp)
  ext u
  simp only [mem_filter, mem_words, mem_singleton]
  constructor
  · exact fun h => h.2.2
  · rintro rfl
    exact ⟨⟨List.nodup_nil, by simp⟩, hp, rfl⟩

/-- `P` is the class of free sequences of blocks from `B`, as far as
words without repetition go. -/
structure BlockClass (B P : List ℕ → Prop) : Prop where
  nil : P []
  ne : ∀ v, B v → v ≠ []
  split : ∀ u, u.Nodup → P u → u ≠ [] → ∃ v v', u = v ++ v' ∧ B v ∧ P v'
  join : ∀ v v', (v ++ v').Nodup → B v → P v' → P (v ++ v')
  uniq : ∀ v v' x x', (v ++ v').Nodup → B v → P v' → B x → P x' →
    v ++ v' = x ++ x' → v = x

namespace BlockClass

variable {B P : List ℕ → Prop}

/-- Splitting off the first block. -/
lemma π_step (h : BlockClass B P) (b : ℕ) {F H K : List ℕ → ℤ}
    (hK : ∀ v v', (v ++ v').Nodup → B v → P v' → K (v ++ v') = F v * H v') :
    π (G b (fun u => P u ∧ ¬ u = []) K) = π (G b B F) * π (G b P H) := by
  refine π_G_append b ?_ ?_ h.uniq hK
  · exact fun u hu hP => h.split u hu hP.1 hP.2
  · exact fun v v' hn hv hv' =>
      ⟨h.join v v' hn hv hv', fun e => h.ne v hv (List.append_eq_nil_iff.mp e).1⟩

/-- The first block. -/
def first (B P : List ℕ → Prop) (u : List ℕ) : List ℕ :=
  if h : ∃ v v', u = v ++ v' ∧ B v ∧ P v' then h.choose else []

lemma first_eq (h : BlockClass B P) {v v' : List ℕ} (hn : (v ++ v').Nodup)
    (hv : B v) (hv' : P v') : first B P (v ++ v') = v := by
  have h1 : ∃ x x', v ++ v' = x ++ x' ∧ B x ∧ P x' := ⟨v, v', rfl, hv, hv'⟩
  rw [first, dite_eq_left h1]
  obtain ⟨x', h2, h3, h4⟩ := h1.choose_spec
  exact (h.uniq _ _ _ _ hn hv hv' h3 h4 h2).symm

lemma G_even_add_odd (B : List ℕ → Prop) (b : ℕ) :
    G b (fun u => B u ∧ Even u.length) (fun _ => 1) +
      G b (fun u => B u ∧ Odd u.length) (fun _ => 1) = G b B fun _ => 1 := by
  rw [G_split b B (fun u => Even u.length)]
  simp only [Nat.not_even_iff_odd]

lemma G_even_sub_odd (B : List ℕ → Prop) (b : ℕ) :
    G b (fun u => B u ∧ Even u.length) (fun _ => 1) -
      G b (fun u => B u ∧ Odd u.length) (fun _ => 1) =
      G b B fun u => (-1) ^ u.length := by
  have h1 : G b (fun u => B u ∧ Even u.length) (fun u => (-1) ^ u.length) =
      G b (fun u => B u ∧ Even u.length) fun _ => 1 :=
    G_congr (fun _ _ => Iff.rfl) fun u _ hu => hu.2.neg_one_pow
  have h2 : G b (fun u => B u ∧ ¬ Even u.length) (fun u => (-1) ^ u.length) =
      G b (fun u => B u ∧ Odd u.length) fun _ => -1 :=
    G_congr (fun _ _ => by rw [Nat.not_even_iff_odd])
      fun u _ hu => (Nat.not_even_iff_odd.mp hu.2).neg_one_pow
  rw [G_split b B (fun u => Even u.length), h1, h2]
  simp [G, sub_eq_add_neg]

lemma degree_indU (U : Finset ℕ) : (indU U).degree = U.card := by
  simp [indU, map_sum]

/-- A sum over words of one parity of length only has degrees of that
parity. -/
lemma coeff_G_parity {b : ℕ} {p : List ℕ → Prop} {F : List ℕ → ℤ}
    {m : ℕ →₀ ℕ} (hm : ML m)
    (h : ∀ u, u.Nodup → p u → u.length ≠ m.degree) :
    (G b p F).coeff m = 0 := by
  obtain ⟨U, rfl⟩ := hm.exists_indU
  rw [G, coeff_sum]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [mem_filter, mem_words] at hu
  rw [coeff_C_mul, mon_eq, coeff_monomial, ite_eq_right, mul_zero]
  intro e
  have h1 := (expo_eq_indU hu.1.1 U).mp e.symm
  refine h u hu.1.1 hu.2 ?_
  rw [degree_indU, ← h1, List.toFinset_card_of_nodup hu.1.1]

/-- The equations for the generating functions of a class of words. -/
theorem blockEq (h : BlockClass B P) (val : ℕ → ℤ) (c : ℤ) (b : ℕ) :
    BlockEq (G b P fun _ => 1) (G b P fun u => (-1) ^ u.length)
      (G b P (w val c)) (G b (fun u => B u ∧ Even u.length) fun _ => 1)
      (G b (fun u => B u ∧ Odd u.length) fun _ => 1) (G b B (w val c)) where
  hN := by
    have h1 := h.π_step b (F := fun _ => 1) (H := fun _ => 1)
      (K := fun _ => 1) (by simp)
    rw [G_even_add_odd, map_add, map_mul, ← h1, ← map_add]
    congr 1
    conv_lhs => rw [G_split b P (· = []), G_nil _ h.nil]
    simp
  hM := by
    have h1 := h.π_step b (F := fun u => (-1) ^ u.length)
      (H := fun u => (-1) ^ u.length) (K := fun u => (-1) ^ u.length)
      (by simp [pow_add])
    rw [G_even_sub_odd, map_add, map_mul, ← h1, ← map_add]
    congr 1
    conv_lhs => rw [G_split b P (· = []), G_nil _ h.nil]
    simp
  hS := by
    have h1 := h.π_step b (F := w val c) (H := fun _ => 1)
      (K := fun u => w val c (first B P u))
      (fun v v' hn hv hv' => by simp [h.first_eq hn hv hv'])
    have h2 := h.π_step b (F := fun u => (-1) ^ u.length) (H := w val c)
      (K := fun u => w val c u - w val c (first B P u))
      (fun v v' hn hv hv' => by simp [h.first_eq hn hv hv', w_append])
    rw [G_even_sub_odd, map_add, map_mul, map_mul, ← h1, ← h2, ← map_add,
      ← G_add]
    congr 1
    conv_lhs => rw [G_split b P (· = []), G_nil _ h.nil]
    simp [w]
  hE := NN.sum fun u _ => (NN_C zero_le_one).mul (NN_mon u)
  hO := NN.sum fun u _ => (NN_C zero_le_one).mul (NN_mon u)
  hE0 := by
    refine coeff_G_parity (fun _ => by simp) fun u _ hu => ?_
    simpa using h.ne u hu.1
  hEe := fun m hm ho => coeff_G_parity hm fun u _ hu e =>
    Nat.not_even_iff_odd.mpr ho (e ▸ hu.2)
  hOo := fun m hm ho => coeff_G_parity hm fun u _ hu e =>
    Nat.not_even_iff_odd.mpr hu.2 (e ▸ ho)

end BlockClass

end Copart
