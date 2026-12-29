# Proof of Conjecture 5.3 of Burson and Eichhorn

Status: complete proof, also machine-checked in Lean (theorem
`burson_eichhorn_finite`, files in `../lean/Copart/Copart/Finite/`); not
peer reviewed. `check_finite.py` checks the main steps numerically.
`paper.tex` has the same proof with other numbers and some other names.

Notation: $`(x;Q)_r=\prod_{i=0}^{r-1}(1-xQ^i)`$. A series is non-negative
($`\ge0`$) if all its coefficients are; $`f\le g`$ is meant coefficientwise.
$`[P]`$ is 1 if $`P`$ holds and 0 otherwise. For $`b\ge0`$ and any integer
$`a`$,

```math
\binom{a}{b}_Q=\prod_{i=1}^{b}\frac{1-Q^{a-b+i}}{1-Q^i},
```

written $`\langle a,b\rangle`$ below. So
$`\langle a,b\rangle=0`$ for $`0\le a\lt b`$.

**Theorem** (Burson, Eichhorn, arXiv:2209.13784, Conjecture 5.3). Let $`a`$,
$`b`$, $`M'`$, $`N`$, $`M`$ be positive integers with $`b\mid a`$,
$`a+b=M'`$ and $`N\le M`$. Then

```math
\frac{(-q^{M'};q^{M'})_{N+M-1}}{(-q^a;q^{M'})_N\,(q^b;q^{M'})_M}\ge0.
```

**Theorem 1.** For $`k\ge1`$ and $`0\le n\le m`$, with $`y=z^k`$,

```math
A_{n,m}=\frac{(-yzQ;Q)_{n+m}}{(-y;Q)_{n+1}\,(z;Q)_{m+1}}\ge0
\quad\text{in }\mathbb{Z}[[z,Q]].
```

Theorem 1 implies the conjecture: with $`a=kb`$, $`z=q^b`$, $`Q=q^{M'}`$,
$`N=n+1`$, $`M=m+1`$ we have $`yz=q^{a+b}=Q`$, and the product is
$`(1+yz)A_{n,m}`$. For $`n\lt m`$,

```math
A_{n,m}=A_{n,n}\prod_{i=n+1}^{m}\frac{1+yzQ^{n+i}}{1-zQ^i},
```

so only $`n=m`$ is needed. Two cases are immediate. For $`k=1`$,
$`A_{m,m}=(-z^2Q;Q)_{2m}/(z^2;Q^2)_{m+1}\ge0`$. For $`m=0`$,
$`A_{0,0}=1/((1+y)(1-z))`$, and its coefficient of $`z^c`$ is
$`[\lfloor c/k\rfloor\text{ even}]`$. So let $`k\ge2`$ and $`m\ge1`$ from
section 2 on, and put

```math
T_c=[z^c]A_{m,m},\qquad q=\lfloor c/k\rfloor,\qquad C=\langle2m,m\rangle.
```

Section 3 proves $`T_c\ge0`$ for $`c\ge km`$, sections 4 to 6 for
$`c\lt km`$.

## 1. Expansion

**Lemma 1.** For $`n,m\ge0`$ and independent $`y`$, $`z`$,

```math
(1-z)A_{n,m}=\sum_{s,j\ge0}(-y)^jz^s\,t_{n,m}(s,j),\qquad
t_{n,m}(s,j)=Q^{s(j+1)}\langle m-1-j+s,s\rangle\langle n-s+j,j\rangle.
\tag{1}
```

*Proof.* Define $`t_{n,m}`$ by this formula for all integers $`n`$, $`m`$, and
let $`B_{n,m}=\sum(-y)^jz^s\,t_{n,m}(s,j)`$, a series over $`\mathbb{Q}(Q)`$.
For every integer $`a`$ and $`b\ge1`$ we have Pascal's rule

```math
\langle a,b\rangle=\langle a-1,b\rangle+Q^{a-b}\langle a-1,b-1\rangle.
```

Apply it to the first bracket, or to the second:

```math
B_{n,m}=B_{n,m-1}+zQ^mB_{n-1,m},\qquad
B_{n,m}=B_{n-1,m}-yQ^nB_{n,m-1}.
\tag{2}
```

The exponents agree since $`(s-1)(j+1)+m=s(j+1)+(m-1-j)`$ and
$`sj+n=s(j+1)+(n-s)`$. Eliminating $`B_{n,m-1}`$, respectively
$`B_{n-1,m}`$,

```math
(1+yQ^n)B_{n,m}=(1+yzQ^{n+m})B_{n-1,m},\qquad
(1-zQ^m)B_{n,m}=(1+yzQ^{n+m})B_{n,m-1}.
```

For $`n\ge1`$, respectively $`m\ge1`$, the series $`(1-z)A_{n,m}`$ satisfies
the same relations. So it suffices that
$`B_{0,0}=1/(1+y)=(1-z)A_{0,0}`$. We have $`t_{0,0}(0,j)=1`$. For
$`s\ge1`$, $`t_{0,0}(s,j)=Q^{s(j+1)}\langle s-1-j,s\rangle\langle j-s,j\rangle`$
is 0: the first bracket for $`j\lt s`$, the second for $`j\ge s`$. ∎

## 2. The coefficients in two variables

Now $`n=m`$, and $`y`$, $`z`$ are independent. Put
$`u(j,l)=(-1)^j[y^jz^l]A_{m,m}`$. By (1),

```math
u(j,l)=\sum_{s=0}^{l}t(s,j),\qquad
t(s,j)=Q^{s(j+1)}\langle m-1-j+s,s\rangle\langle m-s+j,j\rangle.
```

*Symmetry.* $`A_{m,m}(y,z)=A_{m,m}(-z,-y)`$, so $`u(j,l)=u(l,j)`$.

For $`0\le j\lt m`$ and $`s\ge m+j+1`$ put

```math
p(s,j)=Q^{s+mj+j(j+1)/2}\langle m-1-j+s,s\rangle\langle s-m-1,j\rangle\ge0.
```

**Lemma 2.**

- (a) If $`j,l\lt m`$, then $`u(j,l)=C-f(j,l)`$, where $`f(j,l)`$ is the
  generating function of the partitions $`\lambda`$ in the $`m\times m`$ box
  (at most $`m`$ parts, all $`\le m`$) with $`\lambda_{j+1}\gt l`$.
- (b) If $`j\lt m\le l`$, then
  $`u(j,l)=C+(-1)^j\sum_{s=m+j+1}^{l}p(s,j)`$.
- (c) If $`l\lt m\le j`$, then
  $`u(j,l)=C+(-1)^l\sum_{s=m+l+1}^{j}p(s,l)`$.
- (d) If $`j,l\ge m`$, then $`u(j,l)=C`$.

*Proof.* Let $`j\lt m`$. For $`s\le m`$, $`t(s,j)`$ is the generating
function of the box partitions with $`\lambda_{j+1}=s`$: a rectangle with
$`j+1`$ rows of length $`s`$, at most $`j`$ parts $`\le m-s`$ to its right, at
most $`m-1-j`$ parts $`\le s`$ below. This gives (a), and $`u(j,m)=C`$. For
$`m\lt s\le m+j`$ the second bracket has top in $`[0,j-1]`$, so $`t=0`$. For
$`s=m+j+1+i`$, $`i\ge0`$, the top is $`-(i+1)`$ and

```math
\langle-(i+1),j\rangle=(-1)^jQ^{-(i+1)j-j(j-1)/2}\langle i+j,j\rangle,
\qquad i+j=s-m-1.
```

The exponent is $`s(j+1)-(s-m-j)j-j(j-1)/2=s+mj+j(j+1)/2`$, so
$`t(s,j)=(-1)^jp(s,j)`$. This gives (b), and (c) by symmetry.

(d) Let $`j\ge m`$. For $`s\gt j-m`$ the first bracket has top
$`s-(j-m)-1`$ in $`[0,s-1]`$, so $`t(s,j)=0`$. Hence $`u(j,l)`$ does not
depend on $`l`$ for $`l\ge j-m`$. For $`j=m`$ this gives
$`u(m,l)=u(m,0)=t(0,m)=C`$ for all $`l\ge0`$. Let $`j\gt m`$, and assume (d)
for $`(j-1,j-1)`$. Then $`u(j,j)=u(j,j-1)=u(j-1,j)=u(j-1,j-1)=C`$, by
independence of $`l`$, symmetry, and independence for $`j-1`$. For
$`l\ge j`$ we get $`u(j,l)=u(j,j)=C`$, and $`l\lt j`$ follows by symmetry. ∎

## 3. The case c ≥ km

Now $`y=z^k`$, $`k\ge2`$ and $`c\ge km`$. Then $`q\ge m`$ and
$`T_c=\sum_{j=0}^{q}(-1)^ju(j,c-kj)`$, so Lemma 2 gives

```math
T_c=[q\text{ even}]\,C-D+P+P',
\tag{3}
```

```math
D=\sum_{j\lt m}(-1)^jf(j,c-kj)\qquad(f(j,l)=0\text{ for }l\ge m),
```

```math
P=\sum_{j\lt m}\ \sum_{s=m+j+1}^{c-kj}p(s,j),\qquad
P'=\sum_j(-1)^{j+l}\sum_{s=m+l+1}^{j}p(s,l),
```

where in $`P'`$ $`j`$ runs over $`m\le j\le q`$ with $`l=c-kj\lt m`$. $`D`$
is the generating function of the box partitions $`\lambda`$, weighted by
$`d(\lambda)=\sum_{j\in J}(-1)^j`$ with

```math
J=J(\lambda)=\{\,0\le j\le m-1:\lambda_{j+1}\gt c-kj\,\}.
```

**Lemma 3.** $`D\le\sum_hQ^{2h}\langle2m-2,m\rangle`$, $`h`$ over the integers
with $`(c+1-m)/k+1\le h\le m`$. All these $`h`$ have $`2h\ge m+3`$.

*Proof.* Split $`J`$ into maximal runs of consecutive integers. A run
contributes $`-1`$, 0 or 1 to $`d(\lambda)`$, so $`d(\lambda)`$ is at most the
number of runs. Let $`j`$ be the last element of a run and $`h=j+1`$. Then
$`\lambda_h\ge c-kj+1`$, and $`\lambda_{h+1}\le c-k(j+1)`$: for $`h\lt m`$
because $`j+1`$ is not in $`J`$, and for $`h=m`$ because
$`\lambda_{m+1}=0\le c-km`$. So $`\lambda_h-\lambda_{h+1}\ge k+1\ge3`$: the
diagram of $`\lambda`$ has at least two columns of height exactly $`h`$.
Moreover $`m\ge\lambda_h\ge c-kj+1`$, so $`h\ge(c+1-m)/k+1`$. Different runs
have different $`h`$. Thus $`d(\lambda)`$ is at most the number of $`h`$ in
the range for which $`\lambda`$ has at least 2 columns of height $`h`$.

For fixed $`h`$, deleting two columns of height $`h`$ is a bijection from the
box partitions with at least two such columns onto the partitions with at
most $`m`$ parts, all $`\le m-2`$, with generating function
$`\langle2m-2,m\rangle`$ (if $`m=1`$ there are none). Sum over $`h`$. Finally
$`h\ge(km+1-m)/k+1=m+1-(m-1)/k\ge(m+3)/2`$. ∎

**Proposition 4.** $`T_c\ge[q\text{ even}]\,C\ge0`$ for $`c\ge km`$.

*Proof.* By (3) it suffices to charge $`D`$ and the negative terms of
$`P'`$ to different terms $`p(s,j)`$ of $`P`$.

*Terms of P'.* The values $`l=c-kj`$ are distinct for distinct $`j`$ and lie
in $`[0,m-1]`$, and the inner sum is non-empty only if $`j\ge m+l+1`$. The
terms are $`\pm p(s,l)`$, $`m+l+1\le s\le j`$. In $`P`$, $`p(s,l)`$ occurs for
$`m+l+1\le s\le c-kl`$, and $`c-kl=l+k(j-l)\ge j`$. So each term of $`P'`$ is
charged to the equal term of $`P`$, and no term of $`P`$ is used twice.

*Terms of D.* The terms of $`P`$ with $`j=0`$ are
$`p(s,0)=Q^s\langle m-1+s,s\rangle`$, $`m+1\le s\le c`$. For $`h`$ as in
Lemma 3 take $`s=2h`$. Then $`m+3\le2h\le2m\le km\le c`$, and
$`\langle2m-2,m\rangle\le\langle m-1+s,s\rangle`$: the left side counts
partitions with at most $`m-2`$ parts, all $`\le m`$, the right side those
with at most $`m-1`$ parts, all $`\le s`$, and $`s\ge m`$. So
$`Q^{2h}\langle2m-2,m\rangle\le p(2h,0)`$.

*No conflict.* $`P'`$ uses terms $`p(s,0)`$ only when $`l=0`$, that is
$`c=kj`$ with $`j\ge m+1`$, and then $`s\le j`$. But

```math
2h\ge\frac{2(c+1-m)}{k}+2=2j+2-\frac{2(m-1)}{k}\ge2j+2-(m-1)\gt j,
```

so the terms used by $`D`$ have $`s\gt j`$. Hence $`P+P'-D\ge0`$. ∎

## 4. Words

A word is a finite sequence of integers; it is valid if every ascent is
$`\le k`$. Letters are labelled (distinct copies of equal values) and ordered
compatibly with their values; labelling multiplies the number of words with
given letters by a constant. "Arrangement of $`J`$" means a valid word using
exactly the letters $`J`$; the empty word is the only arrangement of the
empty set. For an integer $`c`$ put

```math
w(u)=w_c(u)=\sum_i(-1)^{i-1}[u_i\le c],
```

so $`w(uv)=w(u)+(-1)^{|u|}w(v)`$, and $`w(u)=[|u|\text{ odd}]`$ if all letters
are $`\le c`$. Let $`W(n,t)`$ be the set of valid non-empty words with first
letter $`\le n`$ and last letter $`\ge t`$.

**Lemma 5 (words).** If $`n\le t+k`$, then for every non-empty finite
multiset $`V`$ of integers and every integer $`c`$ the sum of $`w_c`$ over the
arrangements of $`V`$ in $`W(n,t)`$ is $`\ge0`$.

**Proposition 6.** $`T_c\ge0`$ for $`c\lt km`$.

*Proof from Lemma 5.* By (1), $`T_c=\sum_{s+kj\le c}(-1)^jt(s,j)`$, where
$`j\lt m`$ because $`c\lt km`$. By the proof of Lemma 2, the terms with
$`s\gt m`$ are 0 or $`p(s,j)\ge0`$. For $`s\le m`$, $`t(s,j)`$ is the
generating function of the box partitions with $`\lambda_{j+1}=s`$. With
$`\nu_a=\lambda_a+k(a-1)`$ for $`1\le a\le m`$ these terms add up to

```math
\sum_\lambda Q^{|\lambda|}\,w_c(\nu_1\cdots\nu_m).
```

The map $`\lambda\mapsto\nu`$ is a bijection from the box partitions onto the
words of length $`m`$ in $`W(m,k(m-1))`$: weakly decreasing means that every
ascent of $`\nu`$ is $`\le k`$, $`\lambda_1\le m`$ means $`\nu_1\le m`$, and
$`\lambda_m\ge0`$ means $`\nu_m\ge k(m-1)`$. Since $`|\lambda|`$ depends only
on the sum of the letters, the sum splits into sums over all arrangements of
a multiset $`V`$ in $`W(m,k(m-1))`$. As $`m\le km=k(m-1)+k`$, Lemma 5
applies. ∎

With Proposition 4 this proves Theorem 1. It remains to prove Lemma 5.

Let $`A=\mathbb{Z}[x_e]/(x_e^2)`$ over a finite set of letters, and
$`x^J=\prod_{e\in J}x_e`$. A class of words without repeated letters is
counted by the sum of $`x^J`$ over its words, $`J`$ being the set of letters.

**Fact 1 (sequences of blocks).** Let $`\mathcal{P}`$ be a class of words
without repeated letters that contains the empty word and consists exactly
of the concatenations of words with pairwise disjoint letter sets ("blocks")
from a class of non-empty words, with unique factorisation. In $`A`$ let
$`N`$ count the words of $`\mathcal{P}`$, let $`E`$ and $`O`$ count the blocks
of even and odd length, and let $`S`$ and $`H`$ be the sums of $`w`$ over
$`\mathcal{P}`$ and over the blocks. Then there is a $`Z\ge0`$, with terms of
even degree only, such that $`S=HZ`$ and $`Z((1-E)^2-O^2)=1`$.

*Proof.* Let $`M`$ count the words $`u`$ of $`\mathcal{P}`$ with sign
$`(-1)^{|u|}`$. Splitting off the first block gives

```math
N=1+(E+O)N,\qquad M=1+(E-O)M,\qquad S=HN+(E-O)S.
```

So $`N=1/(1-E-O)`$, $`M=1/(1-E+O)`$ and $`S=HNM`$; put $`Z=NM`$. Then
$`Z=R^2/(1-R^2O^2)`$ with $`R=1/(1-E)`$, so $`Z\ge0`$, and only even degrees
occur. ∎

So $`S\ge0`$ if $`H\ge0`$. In odd degree only the blocks of odd length
matter: the odd part of $`S`$ is the odd part of $`H`$ times $`Z`$.

**Fact 2 (pairs).** Let $`C`$ be a finite set of letters. For an integer
$`d`$ let $`K_d=\sum_JK_d(J)x^J`$, where $`K_d(J)`$ is the number of
arrangements of $`J\subseteq C`$ that are empty or end in a letter
$`\ge d`$. Write $`K_d=E_d+O_d`$ (even and odd degree). Then
$`E_dE_{d'}-O_dO_{d'}\ge0`$ for all $`d`$, $`d'`$.

*Proof.* Let $`K_{d,\lt e}`$ be $`K_d`$ for the letters below $`e`$ only. Then

```math
K_d=\prod_{e\in C,\ e\ge d}(1+x_eK_{e-k,\lt e}).
```

To see this let $`M`$ be the greatest letter. If $`M\lt d`$, both sides are 1.
Otherwise the words containing $`M`$ are the words $`uMv`$ on letters below
$`M`$, with $`u`$ empty or ending in a letter $`\ge M-k`$, and $`v`$ empty or
ending in a letter $`\ge d`$. So
$`K_d=K_{d,\lt M}(1+x_MK_{M-k,\lt M})`$; use induction on $`|C|`$.

The claim is symmetric, so let $`d\ge d'`$. Then $`K_{d'}=K_dL`$ with
$`L\ge0`$. Let $`f^-`$ be the image of $`f`$ under $`x_e\mapsto-x_e`$. As
$`x_e^2=0`$,

```math
K_dK_d^-=\prod_{e\ge d}\bigl(1+x_e(K_{e-k,\lt e}-K_{e-k,\lt e}^-)\bigr)\ge0,
```

since $`f-f^-`$ is twice the odd part of $`f`$. So $`K_d^-K_{d'}\ge0`$, and
its even part is $`E_dE_{d'}-O_dO_{d'}`$. ∎

## 5. Lemma 5 for c ≤ n

**Lemma 7.** Lemma 5 holds for $`c\le n`$.

*Proof.* Induction on $`|V|`$.

*Case 1:* $`t\gt n`$. The last letter $`l\ge t\gt n\ge c`$ does not count. The
rest $`u'`$ is non-empty ($`l\gt n`$ is not a permitted first letter) and lies
in $`W(n,l-k)`$, and $`n\lt l=(l-k)+k`$. Apply induction for each $`l`$.

*Case 2:* $`t\le n\le t+k`$. Cut a word after position $`i`$ if $`u_i\ge t`$
and $`u_{i+1}\le n`$. The pieces ("blocks") lie in $`W(n,t)`$ and have no
inner cut. Conversely, any sequence of blocks is a word in $`W(n,t)`$, since
$`n\le t+k`$, and its cuts are the junctions. By Fact 1 it suffices that the
sum of $`w`$ over the blocks with a given letter set is $`\ge0`$. A block is
$`jg`$, where $`j`$ consists of the letters $`\lt t`$ and $`g`$ of the letters
$`\ge t`$: once a letter $`\ge t`$ is reached, every later letter of the block
is $`\gt n\ge t`$. So $`g`$ is non-empty and all its letters but the first are
$`\gt n`$. Fix the word $`g`$.

- If $`g_1\le c`$, then all letters of $`j`$ are $`\le c`$, and
  $`w(jg)=[|j|\text{ odd}]+(-1)^{|j|}=[|j|\text{ even}]\ge0`$, since the
  letters of $`g`$ after the first are $`\gt n\ge c`$.
- If $`g_1\gt c`$, no letter of $`g`$ counts and $`w(jg)=w(j)`$, where $`j`$
  is empty or a valid word with last letter $`\ge g_1-k`$. If all letters of
  $`j`$ are $`\le c`$, then $`w(j)=[|j|\text{ odd}]`$. Otherwise use induction
  with $`n'=\max j`$ and $`t'=g_1-k`$: $`n'\lt t\le g_1=t'+k`$ and
  $`c\lt n'`$.

So the sum of $`w(jg)`$ over the possible words $`j`$ is $`\ge0`$. ∎

## 6. Lemma 5 in general

**Lemma 8.** Let $`V`$ be a non-empty multiset, $`\theta\ge\max V-k`$, and
$`\Psi(V,\theta)`$ the set of arrangements of $`V`$ with last letter
$`\ge\theta`$. Then for every $`c`$, the sum of $`w_c`$ over
$`\Psi(V,\theta)`$ is at most $`|\Psi(V,\theta)|`$.

*Proof.* Induction on $`|V|`$. Let $`B`$ be the set of letters
$`b\ge\theta`$ of $`V`$, and $`C=V\setminus B`$.

*Blocks.* Cut a word after each letter of $`B`$. If it ends in a letter of
$`B`$, the pieces have the form $`jb`$ with $`b\in B`$ and $`j`$ an arrangement
of a subset of $`C`$, empty or with last letter $`\ge b-k`$. Conversely such
pieces, on disjoint letter sets, may be concatenated in any order: the step
after $`b`$ goes to a letter $`\le\max V\le\theta+k\le b+k`$. So the
arrangements of subsets of $`V`$ that are empty or end in a letter
$`\ge\theta`$ form a class as in Fact 1. Let $`K_b(J)`$ be the number of
arrangements of $`J`$ that are empty or end in a letter $`\ge b-k`$, and
$`L_b(J)`$ the sum of $`w`$ over them.

*Induction hypothesis.* $`L_b(J)\le K_b(J)`$ for all $`J\subseteq C`$: for
$`J`$ empty it is $`0\le1`$; otherwise $`|J|\lt|V|`$ and
$`b-k\ge\theta-k\gt\max J-k`$, so the lemma applies to $`J`$ with bound
$`b-k`$.

*One block.* The blocks $`jb`$ with letters $`J\cup\{b\}`$ contribute
$`H_b(J)=L_b(J)+(-1)^{|J|}[b\le c]K_b(J)`$ to $`H`$ and $`K_b(J)`$ to $`E+O`$.
We have $`H_b(J)\le K_b(J)`$: if $`b\gt c`$ or $`|J|`$ is odd, then
$`H_b\le L_b\le K_b`$. If $`b\le c`$ and $`|J|`$ is even, all letters of $`J`$
are $`\lt\theta\le b\le c`$, so $`L_b=0`$ and $`H_b=K_b`$. Hence
$`E+O-H\ge0`$.

*Pairs of blocks.* Write $`E_b`$, $`O_b`$ for the even and odd parts of
$`K_b=\sum_JK_b(J)x^J`$. A block $`jb`$ is odd iff $`|j|`$ is even, so
$`O=\sum_bx_bE_b`$ and $`E=\sum_bx_bO_b`$, and by Fact 2 (with $`d=b-k`$,
$`d'=b'-k`$)

```math
O^2-E^2=\sum_{b,b'}x_bx_{b'}(E_bE_{b'}-O_bO_{b'})\ge0.
```

*Conclusion.* With $`Z`$ from Fact 1, $`N=(1-E+O)Z`$ and $`S=HZ`$. Since
$`1-E+O-H=((1-E)^2-O^2)+(O^2-E^2)+(E+O-H)`$,

```math
N-S=1+(O^2-E^2)Z+(E+O-H)Z\ge0,
```

and the coefficient of the full letter set is $`|\Psi|-\sum_\Psi w`$. ∎

**Dual form.** Reverse a word $`u`$ of length $`l`$ and negate its letters:
$`u^*_i=-u_{l+1-i}`$. This preserves validity, and with $`c^*=-c-1`$

```math
w_{c^*}(u^*)=\sum_j(-1)^{l-j}[u_j\gt c].
\tag{D}
```

This is $`w_c(u)`$ for $`l`$ even and $`1-w_c(u)`$ for $`l`$ odd, because
$`\sum_j(-1)^{l-j}=[l\text{ odd}]`$. Let $`\Phi(G,\theta)`$ be the set of
arrangements of $`G`$ with first letter $`\le\theta`$, where
$`\theta\le\min G+k`$. It corresponds to $`\Psi(-G,-\theta)`$, and
$`-\theta\ge\max(-G)-k`$. So Lemma 8 gives, for every $`c`$ and non-empty
$`G`$:

- (U2) the sum of $`1-w_c`$ over $`\Phi(G,\theta)`$ is $`\ge0`$ if $`|G|`$ is
  even;
- (U3) the sum of $`w_c`$ over $`\Phi(G,\theta)`$ is $`\ge0`$ if $`|G|`$ is
  odd.

**Proof of Lemma 5.** Induction on $`|V|`$. For $`|V|=1`$ the only word has
$`w\ge0`$.

*Step 1:* $`c\le n`$. Lemma 7.

*Step 2:* $`|V|`$ even, $`c\ge t-1`$. By (D) the sum equals the sum of
$`w_{c^*}`$ over the arrangements of $`-V`$ in $`W(-t,-n)`$. Here
$`-t\le-n+k`$ and $`c^*=-c-1\le-t`$, so step 1 applies.

*Step 3:* $`n\lt t`$, $`|V|`$ odd, $`|V|\ge3`$. Let $`l`$ be the last letter,
$`l\ge t\gt n`$, and $`u=u'l`$. Here $`u'`$ runs over the arrangements of
$`V\setminus\{l\}`$ in $`W(n,l-k)`$. As $`|u'|`$ is even,
$`w(u)=w(u')+[l\le c]\ge w(u')`$. Since $`n\lt l=(l-k)+k`$, the induction
hypothesis applies for each $`l`$.

*Step 4:* $`n\lt c\lt t-1`$, $`|V|`$ even. As in step 3, but
$`l\ge t\gt c`$, so $`w(u)=w(u')`$.

What is left ($`c\gt n`$): $`|V|`$ odd and $`t\le n\lt c`$.

*Step 5:* $`t\le n\lt c`$, $`|V|`$ odd. Define blocks $`jg`$ as in the proof
of Lemma 7. As $`|V|`$ is odd, Fact 1 shows that it suffices that for every
set of odd size, split as $`J`$ (letters $`\lt t`$) and $`G`$ (letters
$`\ge t`$, non-empty), the sum of $`w(jg)`$ over its blocks is $`\ge0`$. All
letters of $`J`$ are $`\lt t\le n\lt c`$, so $`w(j)=[|J|\text{ odd}]`$. Hence
$`w(jg)=w(g)`$ if $`|J|`$ is even ($`|G|`$ odd), and $`w(jg)=1-w(g)`$ if
$`|J|`$ is odd ($`|G|`$ even).

Fix $`j`$. Then $`g`$ runs over the arrangements of $`G`$ with
$`g_1\le\theta`$ and all other letters $`\gt n`$, where $`\theta=n`$ if $`j`$ is
empty, and otherwise $`\theta`$ is the last letter of $`j`$ plus $`k`$, so
$`\theta\lt t+k\le n+k`$. Let $`X`$ be the sum over these $`g`$ of $`w(g)`$ if
$`|G|`$ is odd, and of $`1-w(g)`$ if $`|G|`$ is even. We show $`X\ge0`$.

- (a) All letters of $`G`$ are $`\gt n`$. Then $`g`$ runs over
  $`\Phi(G,\theta)`$, and $`\theta\le n+k\lt\min G+k`$. Use (U3), (U2).
- (b) Exactly one letter $`x`$ of $`G`$ is $`\le n`$. Then $`g=xg'`$. If
  $`x\gt\theta`$, $`X=0`$. Otherwise $`g'`$ runs over the arrangements of
  $`G'=G\setminus\{x\}`$ with first letter $`\le x+k`$, and
  $`w(g)=1-w(g')`$ because $`x\le n\lt c`$. If $`G'`$ is empty, $`X=1`$.
  Otherwise $`x+k\le n+k\lt\min G'+k`$, so $`g'`$ runs over
  $`\Phi(G',x+k)`$. For $`|G|`$ odd $`X=\sum(1-w(g'))\ge0`$ by (U2); for
  $`|G|`$ even $`X=\sum w(g')\ge0`$ by (U3).
- (c) At least two letters of $`G`$ are $`\le n`$: there is no $`g`$ and
  $`X=0`$.

Steps 1 to 5 cover all cases: for $`c\gt n`$, either $`n\lt t`$ ($`|V|`$ odd:
step 3; $`|V|`$ even: step 2 or 4) or $`t\le n\lt c`$ ($`|V|`$ odd: step 5;
$`|V|`$ even: step 2, as $`c\ge t`$). ∎

## Remarks

- Letting $`n`$, $`m`$ tend to infinity gives Theorem 1 of `proof.md` again.
  Lemma 7 with $`n=\max V`$ is also a shorter proof of Proposition 3 there.
  (For Theorem 9 first separate equal values, since an interval may split a
  tie.)
- Literature check, 29 December 2026: no proof or counterexample found on
  arXiv, by web search or in the tracker the-omega-institute/trureturing
  (issue 8368, open). Li, arXiv:2609.16913, lists the conjecture as open and
  proves $`N=1`$, $`a=b`$ and the reduction to $`N=M`$. MathSciNet and zbMATH
  were not searched.
- The condition $`n\le m`$ is needed: for every $`k`$ the coefficient of
  $`z^kQ`$ in $`A_{1,0}`$ is $`-1`$.
