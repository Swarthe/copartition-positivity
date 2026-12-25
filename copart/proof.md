# Proof of Conjecture 5.1 of Burson and Eichhorn

The same proof as in `paper.pdf`, with the same numbering of results and
formulas. The section numbers here are the ones the Lean files refer to; they
are one lower than in the PDF.

Write $`(x;q)_\infty=\prod_{n\ge0}(1-xq^n)`$ and $`(q)_n=\prod_{i=1}^n(1-q^i)`$.
A power series in one or two variables is *non-negative*, written $`\ge0`$, if
all its coefficients are.

**Conjecture** (Burson and Eichhorn,
[arXiv:2209.13784](https://arxiv.org/abs/2209.13784), Conjecture 5.1). For
positive integers $`a`$, $`b`$, $`m`$ with $`b\mid a`$, the series

```math
F_{a,b,m}(q)=\frac{(-q^{a+b};q^m)_\infty}{(-q^a;q^m)_\infty\,(q^b;q^m)_\infty}
```

has non-negative coefficients.

Li ([arXiv:2609.16913](https://arxiv.org/abs/2609.16913)) proved the case
$`a\equiv b\pmod m`$ and the non-negativity of the coefficients of $`q^n`$ for
$`n\lt a+2m`$. We prove the conjecture in full, as a consequence of the
following result.

**Theorem 1.** For every integer $`k\ge1`$ the series

```math
\Xi_k(z,Q)=\frac{(-z^{k+1}Q;Q)_\infty}{(-z^k;Q)_\infty\,(z;Q)_\infty}
\in\mathbb{Z}[[z,Q]]
```

is non-negative.

Theorem 1 implies the conjecture. Write $`a=kb`$. Then

```math
F_{a,b,m}(q)=(1+q^{a+b})\,\Xi_k(q^b,q^m),
```

because $`(-z^{k+1};Q)_\infty=(1+z^{k+1})(-z^{k+1}Q;Q)_\infty`$. The
substitution $`z=q^b`$, $`Q=q^m`$ is well defined on $`\mathbb{Z}[[z,Q]]`$,
since $`b,m\ge1`$, and preserves non-negativity. In particular the smaller
series $`F_{a,b,m}(q)/(1+q^{a+b})`$ is already non-negative.

**Idea of the proof.** The coefficient of $`z^c`$ in $`\Xi_k`$ is a signed
count, over partitions $`\pi`$, of the numbers $`\nu_a=\pi_a+k(a-1)`$ that are
at most $`c`$. Rearranging the $`\nu_a`$ again gives a partition as long as
every ascent is at most $`k`$ and the last entry stays last, and the signed sum
over each class of rearrangements is already non-negative. The rearrangements
have a forest structure, in which the parent of an entry is the next greater
entry to its right. Their generating functions therefore factor, and removing
the greatest root gives a recursion with non-negative terms, once the roots may
range over any interval of values of length at most $`k`$.

Throughout, $`k\ge1`$ is fixed, and $`[\,P\,]`$ is $`1`$ if $`P`$ holds and
$`0`$ otherwise.

## 1. Expansion over partitions

A partition $`\pi=(\pi_1\ge\pi_2\ge\cdots)`$ is padded with zeros, and
$`\lvert\pi\rvert=\sum_a\pi_a`$. Put $`\nu_a(\pi)=\pi_a+k(a-1)`$ for $`a\ge1`$.

**Lemma 2.** We have

```math
(1-z)\,\Xi_k=\sum_\pi Q^{\lvert\pi\rvert}\sum_{a\ge1}(-1)^{a-1}z^{\nu_a(\pi)}.
```

*Proof.* We have
$`(1-z)\,\Xi_k =(-z^{k+1}Q;Q)_\infty/\bigl((-z^k;Q)_\infty(zQ;Q)_\infty\bigr)`$.
The $`q`$-binomial theorem
$`\sum_n(A;Q)_n\,t^n/(Q)_n=(At;Q)_\infty/(t;Q)_\infty`$ with $`t=zQ`$ and
$`A=-z^k`$ gives

```math
\frac{(-z^{k+1}Q;Q)_\infty}{(zQ;Q)_\infty}
=\sum_{s\ge0}\frac{(-z^k;Q)_s\,z^sQ^s}{(Q)_s}.
```

Divide by $`(-z^k;Q)_\infty`$ and use Euler's expansion
$`1/(-z^kQ^s;Q)_\infty=\sum_j(-z^k)^jQ^{sj}/(Q)_j`$ to get

```math
(1-z)\,\Xi_k
=\sum_{s,j\ge0}(-1)^jz^{s+kj}\,\frac{Q^{s(j+1)}}{(Q)_s(Q)_j}.
```

The double sum converges in $`\mathbb{Z}[[z,Q]]`$: a monomial $`z^cQ^d`$ only
receives contributions from the finitely many $`(s,j)`$ with $`s+kj=c`$. The
series $`Q^{s(j+1)}/((Q)_s(Q)_j)`$ is the generating function of the partitions
$`\pi`$ with $`\pi_{j+1}=s`$, which consist of a rectangle of $`j+1`$ rows of
length $`s`$, a partition with at most $`j`$ parts to its right, and a partition
with parts at most $`s`$ below it. With $`a=j+1`$ this is the claim. ∎

For $`c\ge0`$ put $`w_c(\pi)=\sum_{a\ge1}(-1)^{a-1}[\,\nu_a(\pi)\le c\,]`$, a
finite sum since $`\nu_a\ge k(a-1)`$. Dividing Lemma 2 by $`1-z`$ gives

```math
[z^c]\,\Xi_k=\sum_\pi Q^{\lvert\pi\rvert}\,w_c(\pi).
\tag{1}
```

So Theorem 1 says that $`\sum_{\lvert\pi\rvert=n}w_c(\pi)\ge0`$ for all
$`n,c\ge0`$.

## 2. From partitions to words

Fix $`n,c\ge0`$ and an even integer $`L\ge n+1`$. For a partition $`\pi`$ of
$`n`$ let $`\nu=(\nu_1,\dots,\nu_L)`$ with $`\nu_a=\pi_a+k(a-1)`$. Then:

- (i) $`\nu_{a+1}-\nu_a\le k`$ for $`1\le a\lt L`$;
- (ii) $`\nu_L=k(L-1)`$, since $`\pi`$ has at most $`n\lt L`$ parts;
- (iii) $`\nu_a\le k(L-1)`$ for all $`a\le L`$. Indeed, for $`a\le n`$ we have
  $`\pi_a\le n/a\le n+1-a`$, as $`a(n+1-a)-n=(a-1)(n-a)\ge0`$, so
  $`\pi_a\le L-a\le k(L-a)`$; for $`a\gt n`$ we have $`\pi_a=0`$;
- (iv) $`\sum_a\nu_a=n+kL(L-1)/2`$.

Conversely, an integer sequence $`\nu`$ of length $`L`$ with (i), (ii) and (iv)
defines $`\pi_a=\nu_a-k(a-1)`$, which is weakly decreasing with $`\pi_L=0`$,
hence a partition of $`n`$. So $`\pi\mapsto\nu`$ is a bijection from the
partitions of $`n`$ onto the set $`X_n`$ of integer sequences of length $`L`$
with (i), (ii) and (iv), and every such sequence satisfies (iii).

For a finite sequence $`u`$ put $`w_c(u)=\sum_i(-1)^{i-1}[\,u_i\le c\,]`$. Then

```math
w_c(\pi)=w_c(\nu)+\tau,\qquad
\tau=\sum_{a\gt L}(-1)^{a-1}[\,k(a-1)\le c\,].
```

The terms of $`\tau`$ have signs $`+,-,+,\dots`$, as $`L`$ is even, and the
indicator is non-increasing in $`a`$, so $`\tau\in\{0,1\}`$. Hence it suffices
to prove

```math
\sum_{\nu\in X_n}w_c(\nu)\ge0.
\tag{2}
```

Group $`X_n`$ by the multiset $`V`$ of entries. By (ii) and (iii),
$`\max V=k(L-1)`$ and $`\nu_L=\max V`$. Conversely, any rearrangement of $`V`$
that satisfies (i) and ends in $`\max V`$ satisfies (ii) and (iv), so it lies in
$`X_n`$. Thus $`X_n`$ is the disjoint union, over the multisets $`V`$ that
occur, of the sets

```math
X(V)=\{u \text{ a rearrangement of } V:\
  u_{i+1}-u_i\le k \text{ for all } i,\
  \text{last entry } \max V\},
```

and (2) follows from the next statement.

**Proposition 3.** For every non-empty finite multiset $`V`$ of integers and
every integer $`c`$, $`\sum_{u\in X(V)}w_c(u)\ge0`$.

## 3. Words on labelled elements

Fix an integer $`c`$ for the rest of the proof. Let
$`E=\{e_1\lt e_2\lt\dots\lt e_h\}`$ be a finite totally ordered set with a
weakly increasing map $`\mathrm{val}\colon E\to\mathbb{Z}`$. A *word* is an
arrangement $`u=u_1\cdots u_l`$ of a subset $`\mathrm{supp}(u)`$ of $`E`$, each
element being used once, and $`\lvert u\rvert=l`$. It is *valid* if
$`\mathrm{val}(u_{i+1})-\mathrm{val}(u_i)\le k`$ for all $`i`$. Put

```math
w(u)=\sum_i(-1)^{i-1}[\,\mathrm{val}(u_i)\le c\,].
```

For words $`u`$, $`v`$ with disjoint supports,

```math
w(uv)=w(u)+(-1)^{\lvert u\rvert}w(v).
\tag{3}
```

A letter of $`u`$ is a *record* if it is greater (in $`E`$) than every letter to
its right. The records of a non-empty word, read from left to right, are
$`r_1\gt r_2\gt\dots\gt r_j`$, with $`r_1=\max\mathrm{supp}(u)`$ and $`r_j`$ the
last letter.

An *interval* is a set of consecutive elements of $`E`$, possibly empty. For an
interval $`I`$, a word is $`I`$-*rooted* if all its records lie in $`I`$. The
empty word is $`I`$-rooted for every $`I`$, and it is the only
$`\emptyset`$-rooted word. A *tree word* with root $`e`$ is a valid word whose
only record is $`e`$, that is, whose last letter $`e`$ is its greatest letter.
For $`e\in E`$ let

```math
W(e)=\{x\in E: x\lt e,\ \mathrm{val}(x)\ge\mathrm{val}(e)-k\}.
```

Since $`\mathrm{val}`$ is weakly increasing, this is an interval, and it
consists of the largest elements below $`e`$.

**Lemma 4.** (a) The map $`u\mapsto ue`$ is a bijection from the valid
$`W(e)`$-rooted words onto the tree words with root $`e`$.

(b) Let $`I`$ be an interval. The map
$`(t_1,\dots,t_j)\mapsto t_1t_2\cdots t_j`$ is a bijection from the sequences of
tree words with pairwise disjoint supports whose roots $`r_1\gt\dots\gt r_j`$
all lie in $`I`$ $`(j\ge0)`$ onto the valid $`I`$-rooted words.

*Proof.* (a) Let $`u`$ be valid and $`W(e)`$-rooted. Every letter of $`u`$ is at
most the first record, which is $`\lt e`$, so $`e\notin\mathrm{supp}(u)`$ and
$`e`$ is the only record of $`ue`$. If $`u`$ is non-empty, its last letter $`x`$
is a record, so $`\mathrm{val}(e)-\mathrm{val}(x)\le k`$ and $`ue`$ is valid.
Conversely, let $`ue`$ be a tree word. Then $`u`$ is valid with all letters
$`\lt e`$. If $`u`$ is non-empty, its last letter $`x`$ has
$`\mathrm{val}(x)\ge\mathrm{val}(e)-k`$, and every record $`y`$ of $`u`$
satisfies $`x\le y\lt e`$. Hence
$`\mathrm{val}(y)\ge\mathrm{val}(x)\ge\mathrm{val}(e)-k`$ and $`y\in W(e)`$.

(b) Let $`u=t_1\cdots t_j`$ be such a concatenation. Each junction goes from
$`r_i`$ to the first letter $`y`$ of $`t_{i+1}`$, and $`y\le r_{i+1}\lt r_i`$,
so $`\mathrm{val}(y)\le\mathrm{val}(r_i)`$ and the step is valid. All letters of
$`t_{i'}`$ with $`i'\gt i`$ are at most $`r_{i'}\lt r_i`$, so $`r_i`$ is a
record of $`u`$. Any other letter of $`t_i`$ is smaller than $`r_i`$, which lies
to its right, so it is not a record. Hence the records of $`u`$ are
$`r_1,\dots,r_j`$, and $`u`$ is $`I`$-rooted.

Conversely, cut a valid $`I`$-rooted word $`u`$ after each of its records
$`r_1\gt\dots\gt r_j`$. The block $`t_i`$ ending in $`r_i`$ is valid. If some
letter $`x`$ of $`t_i`$ other than $`r_i`$ were greater than $`r_i`$, the
greatest letter among $`x`$ and the letters to its right in $`u`$ would be a
record of $`u`$ that is greater than $`r_i`$ and, for $`i\gt1`$, lies to the
right of $`r_{i-1}`$, which is impossible. So $`t_i`$ is a tree word with root
$`r_i`$. The two maps are mutually inverse. ∎

## 4. Generating functions

Let $`A=\mathbb{Z}[x_e:e\in E]/(x_e^2:e\in E)`$, with basis
$`x^U=\prod_{e\in U}x_e`$ for $`U\subseteq E`$. An element of $`A`$ is
non-negative if its coefficients in this basis are. Sums and products of
non-negative elements are non-negative. Let $`f\mapsto f^-`$ be the ring
automorphism with $`x_e\mapsto-x_e`$. If $`f\ge0`$ then $`f-f^-\ge0`$, since it
is twice the odd-degree part of $`f`$.

As $`x^Ux^{U'}=0`$ unless $`U`$ and $`U'`$ are disjoint, products in $`A`$
enumerate tuples of words with pairwise disjoint supports. For an interval $`I`$
and $`e\in E`$ define

```math
N_I=\sum_u x^{\mathrm{supp}(u)},\quad
S_I=\sum_u w(u)\,x^{\mathrm{supp}(u)},\quad
T_e=\sum_t x^{\mathrm{supp}(t)},\quad H_e=\sum_t w(t)\,x^{\mathrm{supp}(t)},
```

where $`u`$ runs over the valid $`I`$-rooted words and $`t`$ over the tree words
with root $`e`$. Note that $`N_I\ge0`$, $`N_\emptyset=1`$, $`S_\emptyset=0`$ and
$`N_I^-=\sum_u(-1)^{\lvert u\rvert}x^{\mathrm{supp}(u)}`$.

**Lemma 5.** For every $`e\in E`$ and every interval $`I`$,

```math
T_e=x_e\,N_{W(e)},
\tag{4}
```

```math
H_e=x_e\bigl(S_{W(e)}+[\,\mathrm{val}(e)\le c\,]\,N_{W(e)}^-\bigr),
\tag{5}
```

```math
N_I=\prod_{e\in I}(1+T_e),
\tag{6}
```

```math
S_I=\sum_{e\in I}\Bigl(\,\prod_{\substack{f\in I\\f\gt e}}(1+T_f^-)\Bigr)
  H_e\Bigl(\,\prod_{\substack{f\in I\\f\lt e}}(1+T_f)\Bigr).
\tag{7}
```

*Proof.* (4) and (5) follow from Lemma 4(a) and
$`w(ue)=w(u)+(-1)^{\lvert u\rvert}[\,\mathrm{val}(e)\le c\,]`$. (6) is Lemma
4(b): each $`e\in I`$ is either not a root (factor $`1`$) or the root of a tree
word (factor $`T_e`$). For (7), (3) gives

```math
w(t_1\cdots t_j)
=\sum_i(-1)^{\lvert t_1\rvert+\dots+\lvert t_{i-1}\rvert}\,w(t_i).
```

In the term for $`i`$ put $`e=r_i`$. It contributes $`H_e`$. Each $`f\in I`$
with $`f\gt e`$ contributes $`1`$ or the sum of
$`(-1)^{\lvert t\rvert}x^{\mathrm{supp}(t)}`$ over the tree words $`t`$ with
root $`f`$, that is, $`1+T_f^-`$ in total. Each $`f\in I`$ with $`f\lt e`$
contributes $`1+T_f`$. ∎

If an interval $`I`$ is the disjoint union of intervals $`I_1`$ and $`I_2`$ with
every element of $`I_1`$ greater than every element of $`I_2`$, then (6) and (7)
give

```math
N_I=N_{I_1}N_{I_2},\qquad S_I=S_{I_1}N_{I_2}+N_{I_1}^-S_{I_2}.
\tag{8}
```

**Lemma 6.** For every interval $`I`$, $`N_IN_I^-\ge0`$.

*Proof.* By (4) and (6),
$`N_IN_I^-=\prod_{e\in I}(1+x_eN_{W(e)})(1-x_eN_{W(e)}^-)`$. Since $`x_e^2=0`$,
each factor equals $`1+x_e(N_{W(e)}-N_{W(e)}^-)\ge0`$. ∎

**Lemma 7.** If $`\mathrm{val}(e)\le c`$ for all $`e\in I`$, then
$`S_I=(N_I-N_I^-)/2\ge0`$.

*Proof.* Every letter of a non-empty $`I`$-rooted word is at most $`\max I`$, so
all letters have $`\mathrm{val}\le c`$ and
$`w(u)=[\,\lvert u\rvert\text{ odd}\,]`$. ∎

**Lemma 8.** Let $`I`$ be a non-empty interval, $`M=\max I`$, and suppose
$`\mathrm{val}(M)-\mathrm{val}(\min I)\le k`$. Put $`I'=I\setminus\{M\}`$ and
$`J=W(M)\setminus I'`$. Then $`I'\subseteq W(M)`$, $`J`$ is an interval all of
whose elements are smaller than those of $`I'`$, and

```math
\begin{aligned}
  S_I={}&S_{I'}+x_M\bigl(S_{I'}(N_{W(M)}-N_{W(M)}^-)
    +N_{I'}N_{I'}^-S_J\bigr)\\ &{}+[\,\mathrm{val}(M)\le c\,]\,x_M\,N_{W(M)}^-N_{I'}.
\end{aligned}
```

*Proof.* Every $`x\in I'`$ satisfies $`x\lt M`$ and
$`\mathrm{val}(x)\ge\mathrm{val}(\min I)\ge\mathrm{val}(M)-k`$, so
$`I'\subseteq W(M)`$. If $`I'`$ is non-empty, $`W(M)`$ and $`I'`$ are intervals
with the same greatest element, so $`J`$ consists of the elements of $`W(M)`$
below $`\min I`$. By (7), splitting off $`e=M`$, and (6),

```math
S_I=H_MN_{I'}+(1+T_M^-)S_{I'},\qquad 1+T_M^-=1-x_MN_{W(M)}^-.
```

By (8) for $`W(M)=I'\cup J`$ we have $`S_{W(M)}=S_{I'}N_J+N_{I'}^-S_J`$ and
$`N_{W(M)}=N_{I'}N_J`$. Substituting into (5),

```math
H_MN_{I'}=x_M\bigl(S_{I'}N_{W(M)}+N_{I'}N_{I'}^-S_J\bigr)
+[\,\mathrm{val}(M)\le c\,]\,x_M\,N_{W(M)}^-N_{I'}.
```

Adding $`(1-x_MN_{W(M)}^-)S_{I'}`$ gives the formula. ∎

**Theorem 9.** Let $`I`$ be an interval that is empty or satisfies
$`\mathrm{val}(\max I)-\mathrm{val}(\min I)\le k`$. Then $`S_I\ge0`$.

*Proof.* $`S_\emptyset=0`$. For non-empty $`I`$ we use induction on the position
$`p`$ of $`\max I`$ in $`E`$, the statement for $`p`$ being that $`S_I\ge0`$ for
all intervals $`I`$ with $`\max I=e_p`$ and
$`\mathrm{val}(\max I)-\mathrm{val}(\min I)\le k`$. Let $`I`$ be such an
interval and $`M=\max I`$. If $`\mathrm{val}(M)\le c`$, then Lemma 7 applies.
Otherwise Lemma 8 gives

```math
S_I=S_{I'}
+x_M\bigl(S_{I'}(N_{W(M)}-N_{W(M)}^-)+N_{I'}N_{I'}^-S_J\bigr).
```

Both $`I'`$ and $`J`$ are intervals, each empty or with greatest element
$`\lt M`$. Moreover $`I'\subseteq I`$, and the elements of $`J`$ have
$`\mathrm{val}`$ in $`[\mathrm{val}(M)-k,\mathrm{val}(M)]`$, so both satisfy the
hypothesis, and $`S_{I'}\ge0`$ and $`S_J\ge0`$ by induction. (The set $`J`$ need
not be contained in $`I`$, which is why the induction runs over all intervals.)
Finally $`N_{W(M)}-N_{W(M)}^-\ge0`$ because $`N_{W(M)}\ge0`$, and
$`N_{I'}N_{I'}^-\ge0`$ by Lemma 6. ∎

*Remark.* The bound $`k`$ in Theorem 9 cannot be dropped: for $`E`$ with values
$`0,3`$, $`k=2`$, $`I=E`$ and $`c=0`$, the only valid word on all of $`E`$ is
$`(3,0)`$, and it has $`w=-1`$.

## 5. Proof of Proposition 3 and Theorem 1

Let $`V`$ be a multiset of $`h\ge1`$ integers. Take $`E=\{e_1\lt\dots\lt e_h\}`$
with $`\mathrm{val}(e_1)\le\dots\le\mathrm{val}(e_h)`$ the elements of $`V`$ in
weakly increasing order, and let $`I=\{e:\mathrm{val}(e)=\max V\}`$, an interval
with $`\mathrm{val}(\max I)-\mathrm{val}(\min I)=0\le k`$. A word $`u`$ with
$`\mathrm{supp}(u)=E`$ is $`I`$-rooted if and only if its last letter lies in
$`I`$, because its first record is $`e_h=\max I`$ and its records decrease to
the last letter. So the coefficient of $`x^E`$ in $`S_I`$ is the sum of $`w(u)`$
over the valid words $`u`$ on $`E`$ whose last letter has $`\mathrm{val}`$ equal
to $`\max V`$. Replacing letters by their values maps these words onto $`X(V)`$.
Each element of $`X(V)`$ has exactly $`\prod_vm_v!`$ preimages, where $`m_v`$ is
the multiplicity of $`v`$ in $`V`$, and validity and $`w`$ depend only on the
values. Hence

```math
[x^E]\,S_I=\Bigl(\prod_vm_v!\Bigr)\sum_{u\in X(V)}w_c(u),
```

and the left side is non-negative by Theorem 9. This proves Proposition 3, hence
(2), and by (1) also Theorem 1. ∎

## Remarks

- (6), (7), (8) and Lemmas 6 and 7 hold for arbitrary subsets $`I`$ of $`E`$.
  That $`I`$ is an interval of span at most $`k`$ is used only in Lemma 8, to
  get $`I'\subseteq W(M)`$.
- The proof gives more than the conjecture: non-negativity holds in two
  variables, without the factor $`1+q^{a+b}`$, and separately on each class
  $`X(V)`$.
- `check.py` verifies Theorem 1, formula (1) and Proposition 3 numerically for
  small cases, `ident.py` verifies Lemma 8 by brute force, and `bound.py` tests
  Theorem 9 in the form "last letter at least $`\theta`$" on all small
  multisets. None of these is part of the proof.
