# Proof of Conjecture 5.1 of Burson and Eichhorn

Notation: (x; q)_inf = prod_{n>=0} (1 - x q^n), (q)_n = prod_{i=1..n}
(1 - q^i). A power series (in one or two variables) is *non-negative*,
written >= 0, if all its coefficients are.

**Conjecture** (Burson, Eichhorn, arXiv:2209.13784, Conjecture 5.1). For
positive integers a, b, m with b | a,

    F_{a,b,m}(q) = (-q^(a+b); q^m)_inf / ((-q^a; q^m)_inf (q^b; q^m)_inf)

has non-negative coefficients.

**Theorem 1.** For every integer k >= 1 the series

    Xi_k(z,Q) = (-z^(k+1) Q; Q)_inf / ((-z^k; Q)_inf (z; Q)_inf)

in Z[[z,Q]] is non-negative.

Theorem 1 implies the conjecture. Write a = kb. Then

    F_{a,b,m}(q) = (1 + q^(a+b)) Xi_k(q^b, q^m),

because (-z^(k+1); Q)_inf = (1 + z^(k+1)) (-z^(k+1) Q; Q)_inf. The
substitution z = q^b, Q = q^m is well defined on Z[[z,Q]] (b, m >= 1) and
preserves non-negativity. Theorem 1 also shows that the smaller series
F_{a,b,m}(q) / (1 + q^(a+b)) is non-negative.

Throughout, k >= 1 is fixed.

## 1. Expansion over partitions

A partition pi = (pi_1 >= pi_2 >= ...) is padded with zeros, and
|pi| = sum pi_a. Put nu_a(pi) = pi_a + k(a-1) for a >= 1.

**Lemma 2.** (1 - z) Xi_k = sum_pi Q^|pi| sum_{a>=1} (-1)^(a-1)
z^(nu_a(pi)).

*Proof.* (1 - z) Xi_k = (-z^(k+1) Q; Q)_inf / ((-z^k; Q)_inf (zQ; Q)_inf).
The q-binomial theorem sum_n (A; Q)_n t^n / (Q)_n = (At; Q)_inf /
(t; Q)_inf with t = zQ, A = -z^k gives

    (-z^(k+1) Q; Q)_inf / (zQ; Q)_inf = sum_s (-z^k; Q)_s z^s Q^s / (Q)_s.

Dividing by (-z^k; Q)_inf and expanding 1 / (-z^k Q^s; Q)_inf =
sum_j (-z^k)^j Q^(sj) / (Q)_j (Euler),

    (1 - z) Xi_k = sum_{s,j>=0} (-1)^j z^(s+kj) Q^(s(j+1)) / ((Q)_s (Q)_j).

The double sum converges in Z[[z,Q]]: a monomial z^c Q^d only receives
contributions from the finitely many (s, j) with s + kj = c.
Q^(s(j+1)) / ((Q)_s (Q)_j) is the generating function of the partitions
pi with pi_(j+1) = s: the s x (j+1) rectangle, a partition with at most
j parts to its right, and a partition with parts <= s below it. With
a = j + 1 this is the claim. ∎

For c >= 0 put w_c(pi) = sum_{a>=1} (-1)^(a-1) [nu_a(pi) <= c], a finite
sum since nu_a >= k(a-1). Dividing Lemma 2 by 1 - z,

    [z^c] Xi_k = sum_pi Q^|pi| w_c(pi).                              (1)

So Theorem 1 says: for all n, c >= 0, sum_{pi partition of n} w_c(pi)
>= 0.

## 2. From partitions to words

Fix n, c >= 0 and an even integer L >= n + 1. For a partition pi of n let
nu = (nu_1, ..., nu_L), nu_a = pi_a + k(a-1). Then

- (i) nu_(a+1) - nu_a <= k for 1 <= a < L;
- (ii) nu_L = k(L-1), since pi has at most n < L parts;
- (iii) nu_a <= k(L-1) for all a <= L. Indeed for a <= n, pi_a <= n/a
  <= n + 1 - a (as a(n+1-a) - n = (a-1)(n-a) >= 0), so pi_a <= L - a <=
  k(L-a); for a > n, pi_a = 0;
- (iv) sum_a nu_a = n + kL(L-1)/2.

Conversely an integer sequence nu of length L with (i), (ii), (iv)
defines pi_a = nu_a - k(a-1), which is weakly decreasing with pi_L = 0,
hence a partition of n. So pi -> nu is a bijection from the partitions
of n onto the set X_n of integer sequences of length L with (i), (ii),
(iv), and every such sequence satisfies (iii).

For a finite sequence u put w_c(u) = sum_i (-1)^(i-1) [u_i <= c]. Then

    w_c(pi) = w_c(nu) + tau,   tau = sum_{a>L} (-1)^(a-1) [k(a-1) <= c].

The terms of tau have signs +, -, +, ... (L is even) and the indicator
is non-increasing in a, so tau is 0 or 1. Hence it suffices to prove

    sum_{nu in X_n} w_c(nu) >= 0.                                    (2)

Group X_n by the multiset V of entries. By (ii) and (iii), max V =
k(L-1) and nu_L = max V. Conversely any rearrangement of V satisfying (i)
and ending in max V satisfies (ii) and (iv), so lies in X_n. Thus X_n is
the disjoint union, over the multisets V that occur, of

    X(V) = { rearrangements u of V : every ascent u_(i+1) - u_i is
             <= k, and the last entry is max V },

and (2) follows from:

**Proposition 3.** For every non-empty finite multiset V of integers and
every integer c,
sum_{u in X(V)} w_c(u) >= 0.

## 3. Words on labelled elements

Fix an integer c for the rest of the proof. Let E = {e_1 < e_2 < ... <
e_h} be a finite totally ordered set with a weakly increasing map
val: E -> Z. A *word* is an arrangement
u = u_1 ... u_l of a subset supp(u) of E (each element used once); |u| =
l. It is *valid* if val(u_(i+1)) - val(u_i) <= k for all i. Put

    w(u) = sum_i (-1)^(i-1) [val(u_i) <= c].

For words u, v with disjoint supports,

    w(uv) = w(u) + (-1)^|u| w(v).                                    (3)

A letter of u is a *record* if it is greater (in E) than every letter to
its right. The records of a non-empty word, read from left to right, are
r_1 > r_2 > ... > r_j with r_1 = max supp(u) and r_j the last letter.

An *interval* is a set of consecutive elements of E, possibly empty. For
an interval I, a word is *I-rooted* if all its records lie in I. (The
empty word is I-rooted for every I; it is the only emptyset-rooted
word.) A *tree word with root e* is a valid word whose only record is e,
that is, whose last letter e is its greatest letter. For e in E let

    W(e) = { x in E : x < e, val(x) >= val(e) - k },

an interval (val is weakly increasing) whose elements are the largest
elements below e.

**Lemma 4.** (a) u -> ue is a bijection from the valid W(e)-rooted words
onto the tree words with root e.

(b) Let I be an interval. (t_1, ..., t_j) -> t_1 t_2 ... t_j is a
bijection from the sequences of tree words with pairwise disjoint
supports whose roots r_1 > ... > r_j all lie in I (j >= 0) onto the
valid I-rooted words.

*Proof.* (a) Let u be valid and W(e)-rooted. Every letter of u is at
most the first record, which is < e, so e is not in supp(u) and e is the
only record of ue. If u is non-empty its last letter x is a record, so
val(e) - val(x) <= k and ue is valid. Conversely let ue be a tree word.
Then u is valid with all letters < e. If u is non-empty, its last
letter x has val(x) >= val(e) - k, and every record y of u satisfies
x <= y < e, hence val(y) >= val(x) >= val(e) - k and y is in W(e).

(b) Let u = t_1 ... t_j be such a concatenation. Each junction goes from
r_i to the first letter y of t_(i+1); y <= r_(i+1) < r_i, so val(y) <=
val(r_i) and the step is valid. All letters of t_i' with i' > i are
<= r_i' < r_i, so r_i is a record of u; any other letter of t_i is
smaller than r_i, which lies to its right, so it is not a record. Hence
the records of u are r_1, ..., r_j, and u is I-rooted. Conversely, cut a
valid I-rooted word u after each of its records r_1 > ... > r_j. The
block t_i ending in r_i is valid. If some letter x of t_i other than r_i
were > r_i, the greatest letter among x and the letters to its right in
u would be a record of u that is > r_i and lies to the right of
r_(i-1), which is impossible. So t_i is a tree word with root r_i. The
two maps are mutually inverse. ∎

## 4. Generating functions

Let A = Z[x_e : e in E] / (x_e^2 : e in E), with basis x^U = prod_{e in
U} x_e, U a subset of E. An element is non-negative if its coefficients
in this basis are; sums and products of non-negative elements are
non-negative. Let f -> f^- be the ring automorphism x_e -> -x_e. If
f >= 0 then f - f^- >= 0 (it is twice the odd-degree part of f).

Since x^U x^U' = 0 unless U and U' are disjoint, products in A enumerate
tuples of words with pairwise disjoint supports. For an interval I and
e in E define

    N_I = sum x^supp(u),        S_I = sum w(u) x^supp(u),

both over the valid I-rooted words u, and

    T_e = sum x^supp(t),        H_e = sum w(t) x^supp(t),

both over the tree words t with root e. Note N_I >= 0, N_emptyset = 1,
S_emptyset = 0, and N_I^- = sum (-1)^|u| x^supp(u).

**Lemma 5.** For every e in E and every interval I:

    T_e = x_e N_W(e),                                                (4)
    H_e = x_e ( S_W(e) + [val(e) <= c] N_W(e)^- ),                   (5)
    N_I = prod_{e in I} (1 + T_e),                                   (6)
    S_I = sum_{e in I} ( prod_{f in I, f > e} (1 + T_f^-) ) H_e
                       ( prod_{f in I, f < e} (1 + T_f) ).           (7)

*Proof.* (4) and (5) follow from Lemma 4(a) and w(ue) = w(u) + (-1)^|u|
[val(e) <= c]. (6) is Lemma 4(b): each e in I is either not a root
(factor 1) or the root of a tree word (factor T_e). For (7), by (3),
w(t_1 ... t_j) = sum_i (-1)^(|t_1| + ... + |t_(i-1)|) w(t_i). In the
term for i, put e = r_i: it contributes H_e, each f in I with f > e
contributes 1 or (-1)^|t| x^supp(t) summed over tree words t with root
f, that is 1 + T_f^-, and each f < e contributes 1 + T_f. ∎

If an interval I is the disjoint union of intervals I_1 and I_2 with
every element of I_1 greater than every element of I_2, then (6) and (7)
give

    N_I = N_I1 N_I2,     S_I = S_I1 N_I2 + N_I1^- S_I2.              (8)

**Lemma 6.** For every interval I, N_I N_I^- >= 0.

*Proof.* By (4) and (6), N_I N_I^- = prod_{e in I} (1 + x_e N_W(e))
(1 - x_e N_W(e)^-), and since x_e^2 = 0 each factor equals
1 + x_e (N_W(e) - N_W(e)^-) >= 0. ∎

**Lemma 7.** If val(e) <= c for all e in I, then S_I = (N_I - N_I^-)/2
>= 0.

*Proof.* Every letter of an I-rooted word is <= max I, so all letters
have val <= c and w(u) = [|u| odd]. ∎

**Lemma 8.** Let I be a non-empty interval, M = max I, and suppose
val(M) - val(min I) <= k. Put I' = I - {M} and J = W(M) - I'. Then I' is
contained in W(M), J is an interval all of whose elements are smaller
than those of I', and

    S_I = S_I' + x_M ( S_I' (N_W(M) - N_W(M)^-) + N_I' N_I'^- S_J )
          + [val(M) <= c] x_M N_W(M)^- N_I'.

*Proof.* Every x in I' satisfies x < M and val(x) >= val(min I) >=
val(M) - k, so I' is contained in W(M); W(M) and I' are intervals with
the same greatest element (if I' is non-empty), so J consists of the
elements of W(M) below min I. By (7), splitting off e = M and using (6),

    S_I = H_M N_I' + (1 + T_M^-) S_I',     1 + T_M^- = 1 - x_M N_W(M)^-.

By (8) for W(M) = I' u J, S_W(M) = S_I' N_J + N_I'^- S_J and N_W(M) =
N_I' N_J. Substituting into (5):

    H_M N_I' = x_M ( S_I' N_W(M) + N_I' N_I'^- S_J )
               + [val(M) <= c] x_M N_W(M)^- N_I'.

Adding (1 - x_M N_W(M)^-) S_I' gives the formula. ∎

**Theorem 9.** Let I be an interval with val(max I) - val(min I) <= k
(or I empty). Then S_I >= 0.

*Proof.* S_emptyset = 0. For non-empty I we use induction on the
position p of max I in E, the statement for p being: S_I >= 0 for all
intervals I with max I = e_p and val(max I) - val(min I) <= k. Let I be
such an interval and M = max I. If val(M) <= c, Lemma 7 applies. Otherwise
Lemma 8 gives

    S_I = S_I' + x_M ( S_I' (N_W(M) - N_W(M)^-) + N_I' N_I'^- S_J ).

I' and J are intervals, each empty or with greatest element < M. I' is a
subset of I, and the elements of J have val in [val(M) - k, val(M)], so
both satisfy the hypothesis and S_I' >= 0, S_J >= 0 by induction (J
need not be contained in I, which is why the induction runs over all
intervals).
N_W(M) - N_W(M)^- >= 0 because N_W(M) >= 0, and N_I' N_I'^- >= 0 by
Lemma 6. ∎

## 5. Proof of Proposition 3 and Theorem 1

Let V be a multiset of h >= 1 integers. Take E = {e_1 < ... < e_h} with
val(e_1) <= ... <= val(e_h) the elements of V in weakly increasing
order, and I = {e : val(e) = max V}, an interval with val(max I) -
val(min I) = 0 <= k. A word u with supp(u) = E is I-rooted if and only
if its last letter lies in I: its first record is e_h = max I, and its
records decrease to the last letter. So the coefficient of x^E in S_I is
the sum of w(u) over the valid words u on E whose last letter has val
max V. Replacing letters by their values maps these words onto X(V);
each element of X(V) has exactly prod_v m_v! preimages (m_v the
multiplicity of v in V), and validity and w depend only on the values.
Hence

    [x^E] S_I = ( prod_v m_v! ) sum_{u in X(V)} w_c(u),

and the left side is >= 0 by Theorem 9. This proves Proposition 3, hence
(2), hence by (1) Theorem 1. ∎

## Remarks

- Theorem 9 is sharp in the hypothesis: for E with values 0, 3, k = 2,
  I = E and c = 0, the only valid word is (3, 0) and w = -1.
- (6), (7), (8) and Lemmas 6 and 7 hold for arbitrary subsets I of E.
  That I is an interval of span <= k is used only in Lemma 8, to get I'
  inside W(M).
- The proof gives more than the conjecture: non-negativity holds in two
  variables, without the factor 1 + q^(a+b), and separately on each
  class X(V).
- `check.py` verifies Theorem 1, identity (1) and Proposition 3
  numerically for small cases, `ident.py` verifies Lemma 8 by brute
  force, and `bound.py` tests Theorem 9 in the form "last letter >=
  theta" on all small multisets. None of these is part of the proof.
