"""Numerical checks for finite.md: Theorem 1, formula (1), Lemma 2,
Lemma 3 with the charging in Proposition 4, Lemma 5 and Lemma 8.
Usage: python3 check_finite.py [KMAX MMAX LMAX]   (default 3 4 5)"""
import sys
from collections import Counter
from itertools import combinations_with_replacement, permutations


def add(f, g, s=1, e=0):
    """f + s Q^e g, polynomials in Q as dictionaries."""
    h = Counter(f)
    for d, x in g.items():
        h[d + e] += s * x
    return {d: x for d, x in h.items() if x}


def nonneg(f):
    return all(x >= 0 for x in f.values())


def qb(a, b):
    """The q-binomial [a, b] of finite.md, any integer a, b >= 0."""
    if a < 0:
        f = qb(b - a - 1, b)
        return {d + a * b - b * (b - 1) // 2: (-1) ** b * x
                for d, x in f.items()}
    row = [{0: 1}] + [{} for _ in range(b)]
    for i in range(1, a + 1):
        for j in range(min(i, b), 0, -1):
            row[j] = add(row[j - 1], row[j], 1, j)
    return row[b]


def mul(f, g):
    h = Counter()
    for d, x in f.items():
        for e, y in g.items():
            h[d + e] += x * y
    return {d: x for d, x in h.items() if x}


def shift(f, e):
    return {d + e: x for d, x in f.items()}


def t(n, m, s, j):
    return shift(mul(qb(m - 1 - j + s, s), qb(n - s + j, j)), s * (j + 1))


def coeffs(n, m, S):
    """[z^s y^j] A_{n,m} for s, j <= S, from the product."""
    f = {(0, 0): {0: 1}}

    def get(s, j):
        return f.get((s, j), {})
    for i in range(1, n + m + 1):
        f = {(s, j): add(get(s, j), get(s - 1, j - 1), 1, i)
             for s in range(S + 1) for j in range(S + 1)}
    for i in range(n + 1):
        for s in range(S + 1):
            for j in range(1, S + 1):
                f[s, j] = add(get(s, j), get(s, j - 1), -1, i)
    for i in range(m + 1):
        for j in range(S + 1):
            for s in range(1, S + 1):
                f[s, j] = add(get(s, j), get(s - 1, j), 1, i)
    return f


def check_expansion(nmax, S):
    for n in range(nmax + 1):
        for m in range(nmax + 1):
            a = coeffs(n, m, S)
            for j in range(S + 1):
                tot = {}
                for s in range(S + 1):
                    tot = add(tot, t(n, m, s, j), (-1) ** j)
                    assert tot == a[s, j], ("(1)", n, m, s, j)


def boxes(m):
    return ([*reversed(x)] for x in
            combinations_with_replacement(range(m + 1), m))


def p(m, s, j):
    e = s + m * j + j * (j + 1) // 2
    return shift(mul(qb(m - 1 - j + s, s), qb(s - m - 1, j)), e)


def check_tail(k, m):
    S = k * (m + 3) + m
    a = coeffs(m, m, S)
    cc = qb(2 * m, m)
    for j in range(S + 1):
        for l in range(S + 1):
            u = {d: (-1) ** j * x for d, x in a[l, j].items()}
            if j < m and l < m:
                g = {}
                for x in boxes(m):
                    if x[j] <= l:
                        g = add(g, {sum(x): 1})
            else:
                g, lo = cc, min(j, l)
                if lo < m:
                    for s in range(m + lo + 1, max(j, l) + 1):
                        g = add(g, p(m, s, lo), (-1) ** lo)
            assert u == g, ("Lemma 2", m, j, l)
    for c in range(S + 1):
        T = {}
        for j in range(c // k + 1):
            T = add(T, a[c - k * j, j])
        assert nonneg(T), ("Theorem 1", k, m, c)
        if c < k * m or k == 1:
            continue
        if c // k % 2 == 0:
            T = add(T, cc, -1)
        assert nonneg(T), ("Proposition 4", k, m, c)
        D, M = {}, {}
        for x in boxes(m):
            d = sum((-1) ** j for j in range(m) if x[j] > c - k * j)
            D = add(D, {sum(x): 1}, d)
        used = [2 * h for h in range(1, m + 1) if k * (h - 1) >= c + 1 - m]
        for e in used:
            M = add(M, qb(2 * m - 2, m), 1, e)
            assert m < e <= c
            assert nonneg(add(p(m, e, 0), qb(2 * m - 2, m), -1, e))
        assert nonneg(add(M, D, -1)), ("Lemma 3", k, m, c)
        if c % k == 0:
            assert not used or min(used) > c // k


def check_words(k, size, R):
    for V in combinations_with_replacement(range(R + 1), size):
        if V[0]:
            break
        W = Counter(u for u in permutations(V)
                    if all(y - x <= k for x, y in zip(u, u[1:])))
        for c in range(R + 1):
            by = Counter()
            num = Counter()
            for u, mult in W.items():
                x = sum((-1) ** i for i, v in enumerate(u) if v <= c)
                by[u[0], u[-1]] += x * mult
                num[u[-1]] += mult
            for b in range(-k, R + 1):
                for n in range(R + 1):
                    if n <= b + k:
                        s = sum(x for (f, l), x in by.items()
                                if f <= n and l >= b)
                        assert s >= 0, ("Lemma 5", k, V, c, n, b)
                if b >= V[-1] - k:
                    s = sum(x for (f, l), x in by.items() if l >= b)
                    assert s <= sum(x for l, x in num.items() if l >= b), (
                        "Lemma 8", k, V, c, b)


if __name__ == "__main__":
    K, M, L = map(int, sys.argv[1:4]) if len(sys.argv) > 3 else (3, 4, 5)
    check_expansion(3, 7)
    print("formula (1): ok")
    for k in range(1, K + 1):
        for m in range(1, M + 1):
            check_tail(k, m)
        print("k=%d: Theorem 1, Lemma 2, Lemma 3, Proposition 4 ok" % k)
        for size in range(1, L + 1):
            check_words(k, size, k + 3)
        print("k=%d: Lemma 5, Lemma 8 ok" % k)
