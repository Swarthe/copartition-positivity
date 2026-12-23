# Lean formalisation of the Burson–Eichhorn proof

State: complete. Conjecture 5.1 is the theorem `Copart.burson_eichhorn`
(axioms: propext, Classical.choice, Quot.sound; no `sorry`). The whole of
`../copart/proof.md` is formalised, with the two-variable Theorem 1
stated after the substitution `z = q^b`, `Q = q^m` (`Xi_identity`,
`NNs_Xi`) instead of in `Z[[z,Q]]`.

## Layout

- `Copart/`: the Lake project (Lean 4, Mathlib).
  - `Copart/Multilinear.lean`: the ideal `J` of polynomials without
    multilinear monomials, the quotient map `π`, non-negativity `NN`,
    monomials of words.
  - `Copart/Words.lean`: valid words, the sets `O a b` of
    `[a, b)`-rooted words, splitting a word at its greatest letter.
  - `Copart/Main.lean`: recursive generating functions `N`, `Nm`, `S`,
    `bridge` (they are the sums over words modulo squares), `NN_S`,
    `theorem9`.
  - `Copart/Fibre.lean`: the classes `X k V` of integer lists, and the
    number of labellings of a list (invariant under permutation).
  - `Copart/Prop3.lean`: `prop3`, Proposition 3.
  - `Copart/Shift.lean`: partitions as weakly decreasing lists of fixed
    length (`R L n`), the shift `nu`, `wZ` as an alternating sum.
  - `Copart/Section2.lean`: `section2`, the sum over `R L n`.
  - `Copart/Partition.lean`: `partition_sum_nonneg`, the same for
    Mathlib's `Nat.Partition`.
  - `Copart/Rows.lean`: `Cy y a n = ∑_{p ⊢ n} y^(p_a)` and its
    recurrence `Cy_rec`, from the bijection "add 1 to the first `a + 1`
    parts".
  - `Copart/Series.lean`: infinite sums and products in `ℤ⟦X⟧`: `Phi`,
    `Poch`, `PochInf`, non-negative series `NNs`.
  - `Copart/QBinomial.lean`: `qseries_identity`, identity (1) for
    general `x`, `y`.
  - `Copart/Conjecture.lean`: `Xi`, `Xi_identity`, `burson_eichhorn`,
    `burson_eichhorn_exists`, convergence of the products.
  - `check/`: `axioms.lean` (axioms of the main theorems) and
    `sanity.lean` (small examples for the definitions).

## Build

Uses the global elan (toolchain pinned in `Copart/lean-toolchain`).

    cd Copart
    lake exe cache get                 # prebuilt Mathlib
    lake build
    lake env lean check/axioms.lean

If `~/.cache/mathlib` is read-only (sandbox), set `MATHLIB_CACHE_DIR`
to a writable directory before `lake exe cache get`.

## Statements

`burson_eichhorn`: for positive `a`, `b`, `m` with `b ∣ a` and any
`F : ℤ⟦X⟧` with

    F * ∏' j, ((1 + X ^ (a + m * j)) * (1 - X ^ (b + m * j)))
      = ∏' j, (1 + X ^ (a + b + m * j))

all coefficients of `F` are `≥ 0`. The products are Mathlib's `∏'` in
the coefficientwise topology (`PowerSeries.WithPiTopology`); they
converge (`multipliable_den`, `multipliable_num`) and such an `F` exists
(`burson_eichhorn_exists`).

`qseries_identity`: for `Q`, `x` with zero constant coefficient and any
`y`, `(∑' a, cc Q y a * x^a) * (x;Q)_∞ * (yQ;Q)_∞ = (xyQ;Q)_∞`, where
`cc Q y a = ∑_π Q^|π| y^(π_a)`.

`partition_sum_nonneg`: for `k ≥ 1` and all `n`, `c`,

    0 ≤ ∑ p : n.Partition, ∑ a ∈ range (c + 1),
      if (rows p).getD a 0 + k * a ≤ c then (-1) ^ a else 0

where `rows p` lists the parts of `p` in weakly decreasing order.

`prop3`: for `k ≥ 0` and a multiset `V` of integers, the sum of `wZ c`
over the rearrangements of `V` with every ascent `≤ k` that end in a
greatest element is `≥ 0`.

`theorem9`: for weakly increasing `val : ℕ → ℤ`, `k ≥ 0`, and `a`, `b`
with `val y - val a ≤ k` for all `a ≤ y < b`: for every finite `U ⊆ ℕ`,
the sum of `w val c u` over the lists `u` without repetition with letter
set `U`, all letters `< b`, last letter `≥ a` and every step
`val (next) - val (current) ≤ k`, is `≥ 0`. Here `w` counts the letters
with `val ≤ c`, `+1` at odd and `-1` at even positions.

## Differences from the written proof

- Elements are natural numbers; an interval is `[a, b)`.
- The ring `Z[x_e]/(x_e^2)` is `MvPolynomial ℕ ℤ ⧸ J`.
- Words are split at their greatest letter instead of at all records,
  so Lemma 4 becomes `cons_mem_O` and `sum_O_succ`.
- Lemma 7 and `N - N^- ≥ 0` are read off the sums over words.
- Proposition 3 labels the sorted list of `V` by positions; the number
  of labellings of a rearrangement is shown constant by adjacent swaps
  instead of being computed as a product of factorials.
- Section 2 uses any length `L > 2n` (no parity condition) and takes
  `L = 2n + c + 1`, so the terms beyond position `c` vanish.
- Identity (1) is not derived from the q-binomial theorem and Euler's
  identity. The bijection in `Rows.lean` gives
  `(1 - Q^(a+1)) c_(a+1) = (1 - y Q^(a+1)) c_a`; this yields the
  functional equation under `x ↦ xQ`, which is iterated and passed to
  the limit. The normalisation `c_0 (yQ;Q)_∞ = 1` comes from the same
  recurrence at `y = 0` and the limit `a → ∞`.
- There is no ring `Z[[z,Q]]`: `z`, `Q`, `x`, `y` are elements of
  `ℤ⟦X⟧` with zero constant coefficient, and all sums are `∑'`.
