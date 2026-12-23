"""Numerical checks for proof.md (none is part of the proof).

1. Xi_k(z,Q) = (-z^(k+1) Q;Q)_inf / ((-z^k;Q)_inf (z;Q)_inf) has
   non-negative coefficients up to z^ZMAX Q^DMAX.
2. [z^c] Xi_k = sum over partitions pi of Q^|pi| w_c(pi)   (identity (1)).
3. Each class X(V) of Section 2 has non-negative signed sum.
4. F_{a,b,m}(q) >= 0 up to q^QMAX for all b | a <= AMAX, m <= AMAX.
Usage: python3 check.py [ZMAX DMAX QMAX AMAX]
"""
import sys
from collections import defaultdict
import numpy as np

ZMAX, DMAX, QMAX, AMAX = (list(map(int, sys.argv[1:5])) + [0] * 4)[:4]
ZMAX, DMAX = ZMAX or 40, DMAX or 22
QMAX, AMAX = QMAX or 400, AMAX or 12


def xi(k):
    f = np.zeros((ZMAX + 1, DMAX + 1), dtype=object)
    f[0, 0] = 1

    def times(a, n, s):
        # multiply by (1 + s z^a Q^n)
        if a <= ZMAX and n <= DMAX:
            g = f.copy()
            f[a:, n:] += s * g[:ZMAX + 1 - a, :DMAX + 1 - n]

    def over(a, n, s):
        # divide by (1 - s z^a Q^n)
        for i in range(a, ZMAX + 1):
            f[i, n:] += s * f[i - a, :DMAX + 1 - n]

    for n in range(DMAX + 1):
        if n >= 1:
            times(k + 1, n, 1)
        over(k, n, -1)
        over(1, n, 1)
    return f


def partitions(n, mx=None):
    mx = n if mx is None else mx
    if n == 0:
        yield ()
        return
    for p in range(min(n, mx), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest


def by_partitions(k):
    g = np.zeros((ZMAX + 1, DMAX + 1), dtype=object)
    classes = neg = 0
    for n in range(DMAX + 1):
        L = n + 1 + (n + 1) % 2
        cls = defaultdict(lambda: np.zeros(ZMAX + 1, dtype=object))
        for pi in partitions(n):
            w = np.zeros(ZMAX + 2, dtype=object)
            a = 0
            while True:
                nu = (pi[a] if a < len(pi) else 0) + k * a
                if nu > ZMAX:
                    break
                w[nu] += (-1) ** a
                a += 1
            w = np.cumsum(w)[:ZMAX + 1]
            g[:, n] += w
            nus = [(pi[a] if a < len(pi) else 0) + k * a for a in range(L)]
            assert max(nus) == nus[-1] == k * (L - 1)
            wl = np.zeros(ZMAX + 2, dtype=object)
            for a, nu in enumerate(nus):
                if nu <= ZMAX:
                    wl[nu] += (-1) ** a
            cls[tuple(sorted(nus))] += np.cumsum(wl)[:ZMAX + 1]
        classes += len(cls)
        neg += sum(1 for v in cls.values() if (v < 0).any())
    return g, classes, neg


for k in range(1, 7):
    f = xi(k)
    g, classes, neg = by_partitions(k)
    print("k=%d  min coeff of Xi_k: %s  expansion matches: %s  "
          "classes: %d, negative: %d"
          % (k, f.min(), bool((f == g).all()), classes, neg))

worst = 0
cases = 0
for m in range(1, AMAX + 1):
    for a in range(1, AMAX + 1):
        for b in range(1, a + 1):
            if a % b:
                continue
            h = [0] * (QMAX + 1)
            h[0] = 1
            for e in range(a + b, QMAX + 1, m):
                for i in range(QMAX, e - 1, -1):
                    h[i] += h[i - e]
            for e in range(a, QMAX + 1, m):
                for i in range(e, QMAX + 1):
                    h[i] -= h[i - e]
            for e in range(b, QMAX + 1, m):
                for i in range(e, QMAX + 1):
                    h[i] += h[i - e]
            worst = min(worst, min(h))
            cases += 1
print("F_{a,b,m}: %d triples with b | a, min coefficient %d" % (cases, worst))
