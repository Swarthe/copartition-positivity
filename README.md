# Non-negativity of the copartition products of Burson and Eichhorn

A proof, with a complete Lean 4 formalisation, of Conjecture 5.1 in
H. E. Burson and D. Eichhorn, *On the positivity of infinite products
connected to partitions with even parts below odd parts and
copartitions* ([arXiv:2209.13784](https://arxiv.org/abs/2209.13784)):
for positive integers $`a`$, $`b`$, $`m`$ with $`b\mid a`$, the series

```math
\frac{(-q^{a+b};q^m)_\infty}{(-q^a;q^m)_\infty\,(q^b;q^m)_\infty},
\qquad (x;q)_\infty=\prod_{n\ge0}(1-xq^n),
```

has non-negative coefficients.

The proof gives more: for every $`k\ge1`$ the two-variable series

```math
\frac{(-z^{k+1}Q;Q)_\infty}{(-z^k;Q)_\infty\,(z;Q)_\infty}
```

has non-negative coefficients. The conjecture is the case $`a=kb`$,
$`z=q^b`$, $`Q=q^m`$, after multiplying by $`1+q^{a+b}`$.

The finite version, Conjecture 5.3 of the same paper, is not settled
here. The written proof has not been peer reviewed.

## Contents

- `copart/paper.pdf`: the proof as a 5-page note, source in `paper.tex`.
- `copart/proof.md`: the same proof in Markdown, readable on GitHub.
- `copart/NOTES.md`: idea of the proof, literature check, what is left
  open and what was tried before.
- `lean/`: the formalisation, see `lean/README.md`.

## Lean formalisation

The conjecture is the theorem `Copart.burson_eichhorn`, proved without
`sorry` and using only the axioms `propext`, `Classical.choice` and
`Quot.sound`. To check it:

    cd lean/Copart
    lake exe cache get
    lake build
    lake env lean check/axioms.lean

Mathlib takes about 8 GB of disk space.

## Numerical checks

The proof does not depend on these scripts. `check.py` needs numpy; the
others need only Python 3.

    python3 copart/check.py
    python3 copart/ident.py 2 6 15
    python3 copart/bound.py 2 5 6

## Use of AI

The proof, the Lean code, the scripts and the text were produced with
Claude (Anthropic).

## Licence

Code (Python and Lean): Apache 2.0, see `LICENSE`. Text (Markdown, LaTeX
and PDF files): CC BY 4.0, see `LICENSE-text`.
