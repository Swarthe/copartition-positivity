# Burson–Eichhorn Conjecture 5.1: state

Status: proved, see `proof.md` (Theorem 1 there is stronger than the
conjecture). The whole proof is machine-checked in Lean: the conjecture
is `Copart.burson_eichhorn` in `../lean/`.

Source: Burson and Eichhorn, arXiv:2209.13784, Conjecture 5.1. Listed as
open in Li, arXiv:2609.16913 (September 2026), which proves the case
$`a\equiv b\pmod m`$ and the coefficients below $`q^{a+2m}`$.

Literature check, 23 December 2026: no proof found in the arXiv listings
for copartitions, by web search, or in the GitHub trackers
the-omega-institute/trureturing and lefttosolve2/open-math-agents. The
first tracker has an entry on Conjecture 5.3 only (issue 8368, open).

## Files

- `paper.tex`, `paper.pdf`: the proof as a LaTeX note (build with
  `latexmk -pdf -outdir=build paper.tex`, then copy the PDF).
- `proof.md`: the same proof in Markdown with GitHub maths, for reading on
  GitHub. Keep it in step with `paper.tex`.
- `check.py`: series, expansion over partitions and per-class sums.
- `ident.py`: brute-force check of Lemma 8 (`python3 ident.py k n
  trials seed`).
- `bound.py`: Theorem 9 on all small multisets, and its failure beyond
  the hypothesis (`python3 bound.py k VMAX SMAX`).
- `../lean/`: complete Lean 4 formalisation (see its README).
- `explore/`: numerics for Conjecture 5.3 (below), not needed for the
  proof. `fin.py` uses `biv.py`; `python3 fin2.py N M C`.

## Idea of the proof

The coefficient of $`z^c`$ in the two-variable product is a signed count,
over partitions $`\pi`$, of the entries $`\nu_a=\pi_a+k(a-1)`$ that are at
most $`c`$. Rearranging the $`\nu_a`$ keeps the partition property as long
as every ascent is at most $`k`$ and the last entry stays last, and the
signed sum over each rearrangement class is already $`\ge0`$. Such words are
forests (parent = next greater letter to the right), so their generating
functions over subsets factor, and removing the greatest root gives a
recursion with non-negative terms once the roots are allowed to range
over any interval of values of length at most $`k`$.

## Not done

- Conjecture 5.3 of the same paper (finite products, $`a+b=m`$). The
  two-variable lift
  $`(-z^{k+1};Q)_{2N-1}/\bigl((-z^k;Q)_N(z;Q)_N\bigr)`$ is
  non-negative numerically (`explore/fin.py`), but its expansion is not
  of the signed form used here (`explore/fin2.py`).
- A combinatorial proof of Proposition 3. In all small cases tried
  ($`k\le3`$, up to 6 entries) each small entry ($`\le c`$) at an even position
  can be matched to one at an adjacent odd position, by keeping the word,
  swapping the entry with a large neighbour, or moving one other entry
  across it. The first two moves alone are not enough. No general
  matching is known.

## Tried before the proof, does not work

- Pairing consecutive terms of the alternating sums for $`\Xi_k`$ or for
  its coefficients in $`z`$: the paired differences have negative coefficients.
- Removing the factors $`1/(1-z^{2k}Q^m)`$ from $`\Xi_k`$ for all $`m`$, or
  for all $`m\ge2k`$: the rest has negative coefficients.
- Refining by the number of parts or by the largest part.
- Splitting a class $`X(V)`$ further, by fixing the parents of some of the
  entries in the forest.
- Monotonicity in the position: the number of words with a small entry at
  position $`i`$ is not decreasing in $`i`$, nor from odd $`i`$ to $`i+1`$.
