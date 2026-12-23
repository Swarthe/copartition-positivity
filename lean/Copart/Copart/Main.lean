import Copart.Words

/-!
# Theorem 9 of `proof.md`

`N`, `Nm`, `S` are the generating functions `N_I`, `N_I^-`, `S_I` for
the interval `I = [a, b)`, defined by the recursion that splits off the
greatest element (formulas (4) to (7) of `proof.md`). `bridge` shows
that modulo squares they are the sums over words. `NN_S` is the
induction of Theorem 9 and `theorem9` restates it for words.
-/

open MvPolynomial Finset

noncomputable section

namespace Copart

open Classical

variable (val : ℕ → ℤ) (k c : ℤ)

/-! ## The recursive generating functions -/

/-- `N_I` for `I = [a, b)`. -/
def N : ℕ → ℕ → Poly
  | 0, _ => 1
  | b + 1, a => if a ≤ b then N b a * (1 + X b * N b (lo val k b)) else 1

/-- `N_I^-`, the image of `N_I` under `x ↦ -x`. -/
def Nm : ℕ → ℕ → Poly
  | 0, _ => 1
  | b + 1, a => if a ≤ b then Nm b a * (1 - X b * Nm b (lo val k b)) else 1

/-- The indicator of `val b ≤ c`. -/
def ind (b : ℕ) : Poly := C (if val b ≤ c then 1 else 0)

/-- `S_I` for `I = [a, b)`. -/
def S : ℕ → ℕ → Poly
  | 0, _ => 0
  | b + 1, a =>
    if a ≤ b then
      X b * (S b (lo val k b) + ind val c b * Nm val k b (lo val k b)) * N val k b a
        + (1 - X b * Nm val k b (lo val k b)) * S b a
    else 0

lemma N_succ {a b : ℕ} (h : a ≤ b) :
    N val k (b + 1) a = N val k b a * (1 + X b * N val k b (lo val k b)) := by
  rw [N]
  simp only [h, ↓reduceIte]

lemma Nm_succ {a b : ℕ} (h : a ≤ b) :
    Nm val k (b + 1) a = Nm val k b a * (1 - X b * Nm val k b (lo val k b)) := by
  rw [Nm]
  simp only [h, ↓reduceIte]

lemma S_succ {a b : ℕ} (h : a ≤ b) :
    S val k c (b + 1) a =
      X b * (S val k c b (lo val k b) + ind val c b * Nm val k b (lo val k b))
          * N val k b a
        + (1 - X b * Nm val k b (lo val k b)) * S val k c b a := by
  rw [S]
  simp only [h, ↓reduceIte]

lemma N_of_le {a b : ℕ} (h : b ≤ a) : N val k b a = 1 := by
  cases b with
  | zero => rfl
  | succ b =>
    rw [N]
    simp only [show ¬ a ≤ b by omega, ↓reduceIte]

lemma Nm_of_le {a b : ℕ} (h : b ≤ a) : Nm val k b a = 1 := by
  cases b with
  | zero => rfl
  | succ b =>
    rw [Nm]
    simp only [show ¬ a ≤ b by omega, ↓reduceIte]

lemma S_of_le {a b : ℕ} (h : b ≤ a) : S val k c b a = 0 := by
  cases b with
  | zero => rfl
  | succ b =>
    rw [S]
    simp only [show ¬ a ≤ b by omega, ↓reduceIte]

/-- Formula (8) of `proof.md` for `N`. -/
lemma N_split {a' a b : ℕ} (h : a' ≤ a) (hb : a ≤ b) :
    N val k b a' = N val k b a * N val k a a' := by
  induction b, hb using Nat.le_induction with
  | base => rw [N_of_le val k le_rfl, one_mul]
  | succ b hb ih =>
    rw [N_succ val k (h.trans hb), N_succ val k hb, ih]
    ring

lemma Nm_split {a' a b : ℕ} (h : a' ≤ a) (hb : a ≤ b) :
    Nm val k b a' = Nm val k b a * Nm val k a a' := by
  induction b, hb using Nat.le_induction with
  | base => rw [Nm_of_le val k le_rfl, one_mul]
  | succ b hb ih =>
    rw [Nm_succ val k (h.trans hb), Nm_succ val k hb, ih]
    ring

/-- Formula (8) of `proof.md` for `S`. -/
lemma S_split {a' a b : ℕ} (h : a' ≤ a) (hb : a ≤ b) :
    S val k c b a' =
      S val k c b a * N val k a a' + Nm val k b a * S val k c a a' := by
  induction b, hb using Nat.le_induction with
  | base => rw [S_of_le val k c le_rfl, Nm_of_le val k le_rfl]; ring
  | succ b hb ih =>
    rw [S_succ val k c (h.trans hb), S_succ val k c hb, Nm_succ val k hb, ih,
      N_split val k h hb]
    ring

/-! ## Sums over words -/

/-- Weighted generating function of the `[a, b)`-rooted words. -/
def W (F : List ℕ → Poly) (a b : ℕ) : Poly := ∑ u ∈ O val k a b, F u * mon u

def FN : List ℕ → Poly := fun _ => 1

def FM : List ℕ → Poly := fun u => (-1) ^ u.length

def FS : List ℕ → Poly := fun u => C (w val c u)

lemma W_of_le (F : List ℕ → Poly) {a b : ℕ} (h : b ≤ a) : W val k F a b = F [] := by
  rw [W, O_of_le val k h]
  simp

lemma W_succ (hval : Monotone val) (hk : 0 ≤ k) (F : List ℕ → Poly) {a b : ℕ}
    (hab : a ≤ b) :
    W val k F a (b + 1) = W val k F a b +
      ∑ p ∈ pairs val k a b, F (p.1 ++ b :: p.2) * (mon p.1 * (X b * mon p.2)) := by
  rw [W, sum_O_succ val k hval hk hab]
  simp only [mon_append, mon_cons]
  rfl

/-- Modulo squares, sums over disjoint pairs are products. -/
lemma pairs_prod (P Q : Finset (List ℕ)) (F G : List ℕ → Poly) :
    π (∑ p ∈ (P ×ˢ Q).filter (fun p => p.1.Disjoint p.2),
        F p.1 * G p.2 * (mon p.1 * mon p.2)) =
      π (∑ u ∈ P, F u * mon u) * π (∑ v ∈ Q, G v * mon v) := by
  have h1 : (∑ u ∈ P, F u * mon u) * (∑ v ∈ Q, G v * mon v) =
      ∑ p ∈ P ×ˢ Q, F p.1 * G p.2 * (mon p.1 * mon p.2) := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  rw [← map_mul, h1,
    ← Finset.sum_filter_add_sum_filter_not (P ×ˢ Q) (fun p => p.1.Disjoint p.2),
    map_add]
  have h2 : π (∑ p ∈ (P ×ˢ Q).filter (fun p => ¬ p.1.Disjoint p.2),
      F p.1 * G p.2 * (mon p.1 * mon p.2)) = 0 :=
    π_eq_zero.mpr (J.sum_mem fun p hp =>
      J.mul_mem_left _ (mon_mul_mem_J (Finset.mem_filter.mp hp).2))
  rw [h2, add_zero]

lemma π_pairs (F G : List ℕ → Poly) (a b : ℕ) :
    π (∑ p ∈ pairs val k a b, F p.1 * G p.2 * (mon p.1 * mon p.2)) =
      π (W val k F (lo val k b) b) * π (W val k G a b) :=
  pairs_prod _ _ F G

/-- Modulo squares, the recursive generating functions are the sums over
words (Lemma 5 of `proof.md`). -/
theorem bridge (hval : Monotone val) (hk : 0 ≤ k) : ∀ b a,
    π (N val k b a) = π (W val k FN a b) ∧
    π (Nm val k b a) = π (W val k FM a b) ∧
    π (S val k c b a) = π (W val k (FS val c) a b) := by
  intro b
  induction b with
  | zero =>
    intro a
    simp [N, Nm, S, W_of_le val k _ (Nat.zero_le a), FN, FM, FS, w]
  | succ b ih =>
    intro a
    by_cases hab : a ≤ b
    · obtain ⟨iN, iM, iS⟩ := ih a
      obtain ⟨jN, jM, jS⟩ := ih (lo val k b)
      have pNN := π_pairs val k FN FN a b
      have pMN := π_pairs val k FM FN a b
      have pMM := π_pairs val k FM FM a b
      have pSN := π_pairs val k (FS val c) FN a b
      have pMS := π_pairs val k FM (FS val c) a b
      refine ⟨?_, ?_, ?_⟩
      · rw [N_succ val k hab, W_succ val k hval hk FN hab]
        have e : ∑ p ∈ pairs val k a b,
            FN (p.1 ++ b :: p.2) * (mon p.1 * (X b * mon p.2)) =
            X b * ∑ p ∈ pairs val k a b, FN p.1 * FN p.2 * (mon p.1 * mon p.2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [FN]
          ring
        rw [e]
        simp only [map_add, map_mul, map_one, pNN, iN, jN]
        ring
      · rw [Nm_succ val k hab, W_succ val k hval hk FM hab]
        have e : ∑ p ∈ pairs val k a b,
            FM (p.1 ++ b :: p.2) * (mon p.1 * (X b * mon p.2)) =
            -(X b * ∑ p ∈ pairs val k a b,
              FM p.1 * FM p.2 * (mon p.1 * mon p.2)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [FM, List.length_append, List.length_cons, pow_add, pow_one]
          ring
        rw [e]
        simp only [map_add, map_mul, map_sub, map_neg, map_one, pMM, iM, jM]
        ring
      · rw [S_succ val k c hab, W_succ val k hval hk (FS val c) hab]
        have e1 : ∀ p : List ℕ × List ℕ,
            FS val c (p.1 ++ b :: p.2) * (mon p.1 * (X b * mon p.2)) =
              X b * (FS val c p.1 * FN p.2 * (mon p.1 * mon p.2))
              + X b * ind val c b * (FM p.1 * FN p.2 * (mon p.1 * mon p.2))
              - X b * (FM p.1 * FS val c p.2 * (mon p.1 * mon p.2)) := by
          intro p
          simp only [FS, FN, FM, ind, w_append, w, map_add, map_mul, map_sub,
            map_pow, map_neg, map_one]
          ring
        rw [Finset.sum_congr rfl fun p _ => e1 p, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum]
        simp only [map_add, map_mul, map_sub, map_one, pSN, pMN, pMS, iN, iS,
          jM, jS]
        ring
    · have h : b + 1 ≤ a := by omega
      rw [N_of_le val k h, Nm_of_le val k h, S_of_le val k c h,
        W_of_le val k _ h, W_of_le val k _ h, W_of_le val k _ h]
      simp [FN, FM, FS, w]

/-! ## Non-negativity -/

lemma NN_N_sub_Nm (hval : Monotone val) (hk : 0 ≤ k) (b a : ℕ) :
    NN (N val k b a - Nm val k b a) := by
  obtain ⟨hN, hM, -⟩ := bridge val k 0 hval hk b a
  have h : π (N val k b a - Nm val k b a) =
      π (W val k FN a b - W val k FM a b) := by
    rw [map_sub, map_sub, hN, hM]
  refine NN.of_π ?_ h
  have e : W val k FN a b - W val k FM a b =
      ∑ u ∈ O val k a b, C (1 - (-1) ^ u.length) * mon u := by
    simp only [W, FN, FM, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [map_sub, map_pow, map_neg, map_one]
    ring
  rw [e]
  refine NN.sum fun u _ => (NN_C ?_).mul (NN_mon u)
  rcases Nat.even_or_odd u.length with h | h <;> simp [h.neg_one_pow]

/-- Lemma 6 of `proof.md`. -/
lemma NN_N_mul_Nm (hval : Monotone val) (hk : 0 ≤ k) : ∀ b a,
    NN (N val k b a * Nm val k b a) := by
  intro b
  induction b with
  | zero =>
    intro a
    simpa [N, Nm] using NN_one
  | succ b ih =>
    intro a
    by_cases hab : a ≤ b
    · rw [N_succ val k hab, Nm_succ val k hab]
      refine NN.congr ((ih a).mul (NN_one.add ((NN_X b).mul
        (NN_N_sub_Nm val k hval hk b (lo val k b))))) ?_
      have key : N val k b a * (1 + X b * N val k b (lo val k b)) *
            (Nm val k b a * (1 - X b * Nm val k b (lo val k b))) -
          N val k b a * Nm val k b a *
            (1 + X b * (N val k b (lo val k b) - Nm val k b (lo val k b))) =
          -(N val k b a * Nm val k b a * N val k b (lo val k b) *
            Nm val k b (lo val k b)) * X b ^ 2 := by
        ring
      rw [key]
      exact J.mul_mem_left _ (X_sq_mem b)
    · have h : b + 1 ≤ a := by omega
      rw [N_of_le val k h, Nm_of_le val k h]
      simpa using NN_one

/-- Lemma 7 of `proof.md`: if all letters are small, `w` is `0` or `1`. -/
lemma NN_W_FS_of_small (a b : ℕ) (h : ∀ x, x < b → val x ≤ c) :
    NN (W val k (FS val c) a b) :=
  NN.sum fun u hu => (NN_C (w_bounds val c fun x hx =>
    h x (((mem_O val k).mp hu).1.2 x hx)).1).mul (NN_mon u)

/-- The interval `[a, b)` has `val`-span at most `k`. -/
def Span (a b : ℕ) : Prop := ∀ y, a ≤ y → y < b → val y - val a ≤ k

/-- Theorem 9 of `proof.md`, for the recursive generating functions. -/
theorem NN_S (hval : Monotone val) (hk : 0 ≤ k) : ∀ b a,
    Span val k a b → NN (S val k c b a) := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hsp
    cases b with
    | zero => simpa [S] using NN_zero
    | succ b =>
      by_cases hab : a ≤ b
      · by_cases hc : val b ≤ c
        · exact NN.of_π (NN_W_FS_of_small val k c a (b + 1) fun x hx =>
            (hval (by omega : x ≤ b)).trans hc)
            (bridge val k c hval hk (b + 1) a).2.2
        · have hlo : lo val k b ≤ a := by
            rcases Nat.eq_or_lt_of_le hab with rfl | hlt
            · exact lo_le val k _
            · exact (lo_le_iff val k hval hlt).mpr (hsp b hab (by omega))
          have key : S val k c (b + 1) a = S val k c b a + X b *
              (S val k c b a * (N val k b (lo val k b) - Nm val k b (lo val k b))
                + N val k b a * Nm val k b a * S val k c a (lo val k b)) := by
            rw [S_succ val k c hab, S_split val k c hlo hab,
              N_split val k hlo hab, Nm_split val k hlo hab]
            simp only [ind, hc, ite_false, map_zero]
            ring
          rw [key]
          have h1 : NN (S val k c b a) :=
            ih b (by omega) a fun y hy hyb => hsp y hy (by omega)
          have h2 : NN (S val k c a (lo val k b)) :=
            ih a (by omega) (lo val k b) fun y hy hya => by
              have h3 := val_lo val k hk b
              have h4 := hval (by omega : y ≤ b)
              linarith
          exact h1.add ((NN_X b).mul ((h1.mul (NN_N_sub_Nm val k hval hk _ _)).add
            ((NN_N_mul_Nm val k hval hk b a).mul h2)))
      · rw [S_of_le val k c (by omega)]
        exact NN_zero

/-- **Theorem 9 of `proof.md`.** Let `val : ℕ → ℤ` be weakly increasing,
`k ≥ 0`, and let `[a, b)` have `val`-span at most `k`. For every finite
set `U`, the sum of `w` over the arrangements `u` of `U` with every
ascent of `val` at most `k`, all letters `< b` and last letter `≥ a`, is
non-negative. -/
theorem theorem9 (hval : Monotone val) (hk : 0 ≤ k) (a b : ℕ)
    (hsp : Span val k a b) (U : Finset ℕ) :
    0 ≤ ∑ u ∈ (O val k a b).filter (fun u => u.toFinset = U), w val c u := by
  have h := NN.of_π (NN_S val k c hval hk b a hsp)
    (bridge val k c hval hk b a).2.2.symm
  have h1 := h (indU U) (ML_indU U)
  have h2 : (W val k (FS val c) a b).coeff (indU U) =
      ∑ u ∈ (O val k a b).filter (fun u => u.toFinset = U), w val c u := by
    rw [W, coeff_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hn : u.Nodup := ((mem_O val k).mp hu).1.1
    rw [FS, coeff_C_mul, mon_eq, coeff_monomial]
    by_cases hU : u.toFinset = U
    · have e : indU U = expo u := ((expo_eq_indU hn U).mpr hU).symm
      simp only [hU, e, ↓reduceIte, mul_one]
    · have e : ¬ indU U = expo u := fun e => hU ((expo_eq_indU hn U).mp e.symm)
      simp only [hU, e, ↓reduceIte, mul_zero]
  rw [← h2]
  exact h1

end Copart
