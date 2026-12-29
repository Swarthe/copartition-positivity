import Copart.Shift

/-!
# Definitions for the finite version (`copart/finite.md`)

Polynomials in `Q` are elements of `ℤ[X]`; the variable is `Qv` (the name
`Copart.X` is taken).
-/

open Finset Polynomial

noncomputable section

namespace Copart

open Classical

/-- The variable `Q`. -/
abbrev Qv : ℤ[X] := Polynomial.X

/-- Non-negative coefficients. -/
def NNp (f : ℤ[X]) : Prop := ∀ d, 0 ≤ f.coeff d

/-- The `Q`-binomial `[n, r]` for `n, r ≥ 0`. -/
def qb : ℕ → ℕ → ℤ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, r + 1 => qb n r + Qv ^ (r + 1) * qb n (r + 1)

/-- Partitions in the `m × r` box: weakly decreasing lists of length `m`
with entries `≤ r`. -/
def Box (m r : ℕ) : Finset (List ℕ) :=
  (lenLists (range (r + 1)) m).filter fun l => l.Pairwise (· ≥ ·)

/-- Generating function of the box partitions with property `p`. -/
def boxGF (m r : ℕ) (p : List ℕ → Prop) : ℤ[X] :=
  ∑ l ∈ (Box m r).filter p, Qv ^ l.sum

/-- `p(s, j)` of `finite.md`, for `j < m` and `m + j < s`. -/
def pp (m s j : ℕ) : ℤ[X] :=
  Qv ^ (s + m * j + j * (j + 1) / 2) * qb (m - 1 - j + s) s * qb (s - m - 1) j

/-- The four cases of Lemma 2 of `finite.md`. -/
structure Lemma2 (m : ℕ) (u : ℕ → ℕ → ℤ[X]) : Prop where
  a : ∀ j l, j < m → l < m →
    u j l = qb (2 * m) m - boxGF m m fun r => l < r.getD j 0
  b : ∀ j l, j < m → m ≤ l →
    u j l = qb (2 * m) m + (-1) ^ j * ∑ s ∈ Ico (m + j + 1) (l + 1), pp m s j
  c : ∀ j l, l < m → m ≤ j →
    u j l = qb (2 * m) m + (-1) ^ l * ∑ s ∈ Ico (m + l + 1) (j + 1), pp m s l
  d : ∀ j l, m ≤ j → m ≤ l → u j l = qb (2 * m) m

/-- `T_c`, from the coefficients `u`. -/
def Tc (k : ℕ) (u : ℕ → ℕ → ℤ[X]) (c : ℕ) : ℤ[X] :=
  ∑ j ∈ range (c / k + 1), (-1) ^ j * u j (c - k * j)

/-- `(-z^k; Q)_(n+1) (z; Q)_(m+1)` in `ℤ[Q]⟦z⟧`. -/
def denF (k n m : ℕ) : PowerSeries ℤ[X] :=
  (∏ i ∈ range (n + 1), (1 + PowerSeries.C (Qv ^ i) * PowerSeries.X ^ k)) *
    ∏ i ∈ range (m + 1), (1 - PowerSeries.C (Qv ^ i) * PowerSeries.X)

/-- `(-z^(k+1) Q; Q)_r` in `ℤ[Q]⟦z⟧`. -/
def numF (k r : ℕ) : PowerSeries ℤ[X] :=
  ∏ i ∈ range r,
    (1 + PowerSeries.C (Qv ^ (i + 1)) * PowerSeries.X ^ (k + 1))

end Copart
