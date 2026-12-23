"""Bivariate series in (z, Q), truncated; products of (1 + s z^a Q^n)^e."""
import sys

Z, D = 48, 70


def one():
    f = [[0] * (D + 1) for _ in range(Z + 1)]
    f[0][0] = 1
    return f


def mul_factor(f, a, n, s, e):
    """Multiply f by (1 + s z^a Q^n)^e, e = +1 or -1, in place."""
    if a == 0 and n == 0:
        raise ValueError
    if e == 1:
        for i in range(Z, a - 1, -1):
            fi, fa = f[i], f[i - a]
            for d in range(D, n - 1, -1):
                fi[d] += s * fa[d - n]
    else:
        for i in range(a, Z + 1):
            fi, fa = f[i], f[i - a]
            for d in range(n, D + 1):
                fi[d] -= s * fa[d - n]
    return f


def neg(f):
    out = [(i, d, f[i][d]) for i in range(Z + 1) for d in range(D + 1)
           if f[i][d] < 0]
    out.sort(key=lambda t: (t[0] + t[1], t[0]))
    return out


def phi(k, r_num=0, r_beta=0, r_alpha=0, num=True):
    f = one()
    for n in range(D + 1):
        if n >= r_alpha:
            mul_factor(f, 1, n, -1, -1)
        if n >= r_beta:
            mul_factor(f, k, n, 1, -1)
        if num and n >= r_num:
            mul_factor(f, k + 1, n, 1, 1)
    return f


if __name__ == "__main__":
    for k in range(2, 6):
        print("k =", k)
        for name, kw in [
            ("Phi", {}),
            ("num from Q^1", {"r_num": 1}),
            ("num from Q^2", {"r_num": 2}),
            ("num from Q^3", {"r_num": 3}),
            ("no numerator", {"num": False}),
            ("alpha from Q^1", {"r_alpha": 1}),
            ("beta from Q^1", {"r_beta": 1}),
        ]:
            ng = neg(phi(k, **kw))
            print("  %-16s" % name, "nonneg" if not ng else
                  "first negatives (zdeg, Qdeg, val): %s" % ng[:3])
