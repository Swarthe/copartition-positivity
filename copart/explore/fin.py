"""Finite products related to Conjecture 5.3 (a + b = m, N <= M).
D_{k,N}(x) = (-x^(k+1); x^(k+1))_(2N-1)
             / ((-x^k; x^(k+1))_N (x; x^(k+1))_N).
Two-variable lift: G_N(z,Q) = prod_{n=0..2N-2} (1 + z^(k+1) Q^n)
                 / prod_{n=0..N-1} (1 + z^k Q^n)(1 - z Q^n)."""
import biv
from biv import one, mul_factor, neg

biv.Z, biv.D = 40, 40
for k in (1, 2, 3, 4):
    out = []
    for N in range(1, 7):
        f = one()
        for n in range(N):
            mul_factor(f, 1, n, -1, -1)
            mul_factor(f, k, n, 1, -1)
        for n in range(2 * N - 1):
            mul_factor(f, k + 1, n, 1, 1)
        ng = neg(f)
        out.append((N, ng[0] if ng else "ok"))
    print("two-variable k=%d" % k, out)

X = 600
for k in (1, 2, 3, 4, 5):
    out = []
    for N in range(1, 9):
        h = [0] * (X + 1)
        h[0] = 1
        for j in range(1, 2 * N):
            e = (k + 1) * j
            for i in range(X, e - 1, -1):
                h[i] += h[i - e]
        for j in range(N):
            e = k + (k + 1) * j
            for i in range(e, X + 1):
                h[i] -= h[i - e]
            e = 1 + (k + 1) * j
            for i in range(e, X + 1):
                h[i] += h[i - e]
        out.append(min(h))
    print("one-variable D_{k,N} k=%d min coeffs N=1..8:" % k, out)
