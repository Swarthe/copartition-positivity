"""Brute-force check of Lemma 8 of proof.md.

Elements are (value, label) pairs in lexicographic order, indexed
0..n-1.  For an index interval I = [lo, hi] and a subset U, Ord_I(U) is
the set of orderings of U with value ascents <= k, max(U) <= hi and
last element >= lo.  N_I(U) = #Ord_I(U), S_I(U) = sum of w_c.
W'' is the interval J of Lemma 8.

Identity, for M = hi in U, I' = [lo, hi-1], W'' = [lo'', lo-1] with
lo'' the least index of value >= val(M) - k:
  S_I(U) = sum over U - M = U1 + U2 of
           2 [|U2| odd] S_I'(U1) N_W(M)(U2) + Z_I'(U1) S_W''(U2)
           + [val(M) <= c] (-1)^|U2| N_W(M)(U2) N_I'(U1),
  Z_I'(U1) = sum over U1 = A + B of (-1)^|B| N_I'(A) N_I'(B) >= 0.
Usage: python3 ident.py k n trials [seed]
"""
import sys
import random
from itertools import permutations
from functools import lru_cache

k = int(sys.argv[1])
n = int(sys.argv[2])
TRIALS = int(sys.argv[3])
random.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 1)


def run(vals, c):
    full = (1 << n) - 1

    @lru_cache(None)
    def stats(mask, lo, hi):
        """(N, S) over orderings of mask with roots in [lo, hi]."""
        el = [i for i in range(n) if mask >> i & 1]
        if not el:
            return 1, 0
        if el[-1] > hi or lo > hi:
            return 0, 0
        N = S = 0
        for p in permutations(el):
            if p[-1] < lo:
                continue
            if any(vals[p[i + 1]] - vals[p[i]] > k
                   for i in range(len(p) - 1)):
                continue
            N += 1
            S += sum((-1) ** i for i, e in enumerate(p) if vals[e] <= c)
        return N, S

    def subsets(mask):
        s = mask
        while True:
            yield s
            if not s:
                return
            s = (s - 1) & mask

    cnt = 0
    for hi in range(n):
        for lo in range(hi + 1):
            if vals[hi] - vals[lo] > k:
                continue
            l2 = min(i for i in range(n) if vals[i] >= vals[hi] - k)
            for rest in subsets((1 << hi) - 1):
                U = rest | 1 << hi
                lhs = stats(U, lo, hi)[1]
                rhs = 0
                for U1 in subsets(rest):
                    U2 = rest ^ U1
                    odd = bin(U2).count("1") % 2
                    if vals[hi] <= c:
                        rhs += ((-1) ** odd * stats(U2, l2, hi - 1)[0]
                                * stats(U1, lo, hi - 1)[0])
                    if odd:
                        rhs += (2 * stats(U1, lo, hi - 1)[1]
                                * stats(U2, l2, hi - 1)[0])
                    Z = sum((-1) ** bin(U1 ^ A).count("1")
                            * stats(A, lo, hi - 1)[0]
                            * stats(U1 ^ A, lo, hi - 1)[0]
                            for A in subsets(U1))
                    assert Z >= 0, (vals, c, lo, hi, U1, Z)
                    rhs += Z * stats(U2, l2, lo - 1)[1]
                assert lhs == rhs, (vals, c, lo, hi, U, lhs, rhs)
                assert lhs >= 0
                cnt += 1
    return cnt


tot = 0
for _ in range(TRIALS):
    vals = sorted(random.randint(0, 2 * k + 3) for _ in range(n))
    c = random.randint(vals[0] - 1, vals[-1])
    tot += run(vals, c)
print("k=%d n=%d identities checked: %d, all hold" % (k, n, tot))
