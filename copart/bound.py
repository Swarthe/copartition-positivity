"""Theorem 9 of proof.md in the form: U a multiset of integers,
orderings with every ascent <= k and last element >= theta.  The
signed count of elements <= c is >= 0 whenever theta >= max(U) - k.
Usage: python3 bound.py k VMAX SMAX"""
import sys
from itertools import combinations_with_replacement
from collections import defaultdict

k, VMAX, SMAX = map(int, sys.argv[1:4])


def arrs(U):
    """distinct words; DFS with ascent bound."""
    cnt = defaultdict(int)
    for v in U:
        cnt[v] += 1
    vals = sorted(cnt)
    out = []
    word = []

    def rec():
        if len(word) == len(U):
            out.append(tuple(word))
            return
        for v in vals:
            if cnt[v] and (not word or v - word[-1] <= k):
                cnt[v] -= 1
                word.append(v)
                rec()
                word.pop()
                cnt[v] += 1
    rec()
    return out


bad = defaultdict(int)
tot = defaultdict(int)
for size in range(1, SMAX + 1):
    for U in combinations_with_replacement(range(VMAX + 1), size):
        if U[0] != 0:
            continue
        A = arrs(U)
        M = U[-1]
        for theta in range(0, M + 1):
            At = [a for a in A if a[-1] >= theta]
            cls = (theta > M - k) - (theta < M - k)
            for c in range(M):
                s = sum(sum((-1) ** i for i, v in enumerate(a) if v <= c)
                        for a in At)
                tot[cls] += 1
                bad[cls] += s < 0
for cls, name in ((1, ">"), (0, "="), (-1, "<")):
    print("theta %s M-k: cases %d, negative %d" % (name, tot[cls], bad[cls]))
