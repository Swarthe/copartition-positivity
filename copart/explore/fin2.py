"""Coefficients [z^n y^j] of (1-z) G, G = (-zy;Q)_C / ((-y;Q)_N (z;Q)_M),
as polynomials in Q (y stands for z^k)."""
import sys
import sympy as sp

Q = sp.symbols("Q")
N, M, C = map(int, sys.argv[1:4])
ZD, YD = 5, 5


def mul(f, g):
    h = {}
    for (a, b), c in f.items():
        for (a2, b2), c2 in g.items():
            if a + a2 <= ZD and b + b2 <= YD:
                h[a + a2, b + b2] = h.get((a + a2, b + b2), 0) + c * c2
    return {key: sp.expand(v) for key, v in h.items() if v != 0}


f = {(0, 0): sp.Integer(1)}
for n in range(C):
    f = mul(f, {(0, 0): 1, (1, 1): Q ** n})
for n in range(N):
    f = mul(f, {(0, j): (-1) ** j * Q ** (n * j) for j in range(YD + 1)})
for n in range(int(sys.argv[4]) if len(sys.argv) > 4 else 1, M):
    f = mul(f, {(i, 0): Q ** (n * i) for i in range(ZD + 1)})
for n in range(ZD + 1):
    for j in range(YD + 1):
        c = f.get((n, j), 0)
        print(n, j, sp.factor(c))
