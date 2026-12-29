# Burson–Eichhorn Conjectures 5.1 and 5.3: state

Status: both proved, 5.1 in `proof.md` and 5.3, which implies 5.1, in
`finite.md`. Both are machine-checked in Lean: `Copart.burson_eichhorn` and
`Copart.burson_eichhorn_finite` in `../lean/`.

Source: Burson and Eichhorn, arXiv:2209.13784. Both listed as open in Li,
arXiv:2609.16913 (September 2026), which proves 5.1 for
$`a\equiv b\pmod m`$ and below $`q^{a+2m}`$, and 5.3 for $`N=1`$ and for
$`a=b`$.

Literature check, 23 December 2026 (for 5.3 repeated on 29 December): no
proof found in the arXiv listings
for copartitions, by web search, or in the GitHub trackers
the-omega-institute/trureturing and lefttosolve2/open-math-agents. The
first tracker has an entry on Conjecture 5.3 only (issue 8368, open).

## Files

- `paper.tex`, `paper.pdf`: both conjectures as one LaTeX note, by the proof
  in `finite.md` (build with `latexmk -pdf -outdir=build paper.tex`, then copy
  the PDF). Version 1.0 of the note had the proof in `proof.md`.
- `proof.md`: direct proof of Conjecture 5.1, in Markdown with GitHub maths.
- `check.py`: series, expansion over partitions and per-class sums.
- `ident.py`: brute-force check of Lemma 8 (`python3 ident.py k n
  trials seed`).
- `bound.py`: Theorem 9 on all small multisets, and its failure beyond
  the hypothesis (`python3 bound.py k VMAX SMAX`).
- `../lean/`: complete Lean 4 formalisation (see its README).
- `finite.md`: proof of Conjecture 5.3 (finite products, $`a+b=m`$), with
  checks in `check_finite.py`; in Lean as `Copart.burson_eichhorn_finite`.
  Keep it in step with `paper.tex`.
- `explore/`: numerics for Conjecture 5.3, not needed for the proofs.
  `fin.py` uses `biv.py`; `python3 fin2.py N M C`.

## Idea of the proof of Conjecture 5.1

The coefficient of $`z^c`$ in the two-variable product is a signed count,
over partitions $`\pi`$, of the entries $`\nu_a=\pi_a+k(a-1)`$ that are at
most $`c`$. Rearranging the $`\nu_a`$ keeps the partition property as long
as every ascent is at most $`k`$ and the last entry stays last, and the
signed sum over each rearrangement class is already $`\ge0`$. Such words are
forests (parent = next greater letter to the right), so their generating
functions over subsets factor, and removing the greatest root gives a
recursion with non-negative terms once the roots are allowed to range
over any interval of values of length at most $`k`$.

## Idea of the proof of Conjecture 5.3

With $`N=n+1`$, $`M=m+1`$ only $`n=m`$ matters. The coefficients of the
two-variable product are again signed counts, now over partitions in the
$`m\times m`$ box, plus explicit correction terms. For $`c\ge km`$ the
signed counts cancel up to a small remainder, which the positive correction
terms outweigh. For $`c\lt km`$ the corrections are non-negative, and the
signed counts split into rearrangement classes as before. The words are cut
into blocks that can be put in any order, so the signed sum over all words
is the sum over single blocks times a non-negative series.

## Not done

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
