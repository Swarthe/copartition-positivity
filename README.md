# Non-negativity of the copartition products of Burson and Eichhorn

Proofs, with a complete Lean 4 formalisation, of the two conjectures in
H. E. Burson and D. Eichhorn, *On the positivity of infinite products
connected to partitions with even parts below odd parts and
copartitions* ([arXiv:2209.13784](https://arxiv.org/abs/2209.13784)).

**Conjecture 5.1.** For positive integers $`a`$, $`b`$, $`m`$ with $`b\mid a`$, the series

```math
\frac{(-q^{a+b};q^m)_\infty}{(-q^a;q^m)_\infty\,(q^b;q^m)_\infty},
\qquad (x;q)_\infty=\prod_{n\ge0}(1-xq^n),
```

has non-negative coefficients.

**Conjecture 5.3.** For positive integers $`a`$, $`b`$, $`m`$, $`N`$, $`M`$
with $`b\mid a`$, $`a+b=m`$ and $`N\le M`$, the series

```math
\frac{(-q^m;q^m)_{N+M-1}}{(-q^a;q^m)_N\,(q^b;q^m)_M},
\qquad (x;q)_r=\prod_{n=0}^{r-1}(1-xq^n),
```

has non-negative coefficients.

Both follow from a stronger statement: for $`k\ge1`$ and $`0\le n\le m`$ the
two-variable series

```math
\frac{(-z^{k+1}Q;Q)_{n+m}}{(-z^k;Q)_{n+1}\,(z;Q)_{m+1}}
```

has non-negative coefficients. The written proofs have not been peer
reviewed.

## Contents

- `copart/paper.pdf`: the proof of both conjectures as a 7-page note, source
  in `paper.tex`.
- `copart/finite.md`: the same proof in Markdown, readable on GitHub.
- `copart/proof.md`: an earlier, direct proof of Conjecture 5.1 (the paper of
  version 1.0).
- `copart/NOTES.md`: ideas of the proofs, literature check, what is left
  open and what was tried before.
- `lean/`: the formalisation, see `lean/README.md`.

## Lean formalisation

The conjectures are the theorems `Copart.burson_eichhorn` (5.1) and
`Copart.burson_eichhorn_finite` (5.3), proved without `sorry` and using only the axioms `propext`, `Classical.choice` and
`Quot.sound`. To check it:

    cd lean/Copart
    lake exe cache get
    lake build
    lake env lean check/axioms.lean

Mathlib takes about 8 GB of disk space.

## Numerical checks

The proofs do not depend on these scripts. `check.py` needs numpy; the
others need only Python 3.

    python3 copart/check.py
    python3 copart/ident.py 2 6 15
    python3 copart/bound.py 2 5 6
    python3 copart/check_finite.py

## Use of AI

The proofs, the Lean code, the scripts and the text were produced with
Claude (Anthropic).

## Licence

Code (Python and Lean): Apache 2.0, see `LICENSE`. Text (Markdown, LaTeX
and PDF files): CC BY 4.0, see `LICENSE-text`.
