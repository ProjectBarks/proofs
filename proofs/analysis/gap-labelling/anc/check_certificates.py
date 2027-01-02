"""Check the finite certificates used in the paper.

1. Each determinant of two normals divides the odd integer M in O.
2. The residue condition that makes the parity of a corner value split
   into one term per line.
3. The weighted sum of the relations cancels all alternating symbols and
   has odd total charge.

Only exact integer arithmetic and the standard library are used.
"""
from itertools import combinations, permutations, product


# Elements of O = Z[s, r], s^3 = s + 1, r^2 = 2. Index i + 3j is s^i r^j.
def cmul(a, b):
    return [a[0]*b[0] + a[1]*b[2] + a[2]*b[1],
            a[0]*b[1] + a[1]*b[0] + a[1]*b[2] + a[2]*b[1] + a[2]*b[2],
            a[0]*b[2] + a[1]*b[1] + a[2]*b[0] + a[2]*b[2]]


def add(x, y):
    return [p + q for p, q in zip(x, y)]


def sub(x, y):
    return [p - q for p, q in zip(x, y)]


def mul(x, y):
    a, b, c, d = x[:3], x[3:], y[:3], y[3:]
    return add(cmul(a, c), [2*v for v in cmul(b, d)]) + add(cmul(a, d), cmul(b, c))


def det(g, h):
    return sub(mul(g[0], h[1]), mul(g[1], h[0]))


ZERO = [0]*6
ONE = [1, 0, 0, 0, 0, 0]
BASIS = [[int(i == j) for j in range(6)] for i in range(6)]

SLOPES = [[0, 0, 0, 1, 1, 0], [1, 0, 0, 1, 0, 0], [0, 1, 0, 1, 1, 1],
          [1, 1, 0, 0, 0, 0], [0, 0, 1, 0, 1, 1], [1, 0, 1, 0, 1, 1],
          [0, 1, 1, 0, 0, 0], [1, 1, 1, 1, 1, 1]]
NORMAL = [(sub(ZERO, t), ONE) for t in SLOPES] + [(ONE, ZERO)]

M = 1017000775
T1, T2, T3 = [0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 1, 1], [0, 0, 0, 1, 1, 1]
TAU = [ZERO, ZERO, T1, T2, T2, ZERO, T1, T2, T2]
OMEGA = [T2]*8 + [T3]


def cadj(x):
    a, b, c = x[:3]
    return [a*a + 2*a*c - b*b - b*c + c*c, -a*b + c*c, -a*c + b*b - c*c]


def conj(x):
    return x[:3] + [-v for v in x[3:]]


def adjugate(x):
    return mul(conj(x), cadj(mul(x, conj(x))) + [0, 0, 0])


def norm(x):
    return mul(x, adjugate(x))[0]


def A(i, j):
    base = (ONE, ZERO) if i == 8 else (ZERO, ONE)
    return det(base, (NORMAL[j][1], sub(ZERO, NORMAL[j][0])))


def rho(d):
    return [0, 0, 0, d[3], d[4] + d[5], d[4]]


def check_arithmetic():
    assert M % 2 == 1
    assert all(A(i, i) == sub(ZERO, ONE) for i in range(9))
    # lambda(d e^2) = lambda(rho(d) e) modulo 2.
    for d in BASIS:
        for e in product((0, 1), repeat=6):
            e = list(e)
            assert (mul(d, mul(e, e))[3] - mul(rho(d), e)[3]) % 2 == 0
    for i, j in permutations(range(9), 2):
        D = det(NORMAL[i], NORMAL[j])
        n = norm(D)
        assert mul(D, adjugate(D)) == [n, 0, 0, 0, 0, 0]
        assert n != 0 and M % n == 0
        res = sub(add(add(rho(mul(D, A(i, j))), mul(TAU[i], A(i, j))), TAU[j]),
                  mul(D, OMEGA[i]))
        assert all(v % 2 == 0 for v in res)
    print("arithmetic: 72 ordered pairs checked")


# Weights of the relations for families 1..7 and triples a < b < c
# in lexicographic order.
WEIGHTS = [
    [0, -23, 22, -7, -3, -33, 17, -4, 13, -5, -26, 14, -8, 31, -18, 1, -13, 2, -16, 0],
    [0, 4, -24, 17, 2, 13, -14, 13, 3, 3, -4, -22, 12, 3, -3, -2, -6, 8, 8, 0],
    [0, -33, 21, 10, 55, 9, -40, -18, 10, -1, -1, -8, -6, -10, 8, 7, 9, -10, 10, 0],
    [0, -24, -35, 28, -10, 31, -7, -21, -28, -11, 3, 20, 18, -17, 8, -6, 19, -16, -27, 0],
    [0, 14, 7, -13, -18, -41, 4, 17, 9, 3, -28, -38, -21, 5, -2, 18, -5, 32, 36, 0],
    [0, -15, 32, -20, -28, -15, 37, 7, 7, -8, 5, 57, -23, 15, -19, -6, -11, 9, 1, 0],
    [0, 74, -23, -20, -28, 10, 26, 46, -25, 11, 30, -18, 21, -21, -4, -32, -15, 3, -1, 0],
]
TRIPLES = list(combinations(range(6), 3))
MATE = [3, 5, 4, 0, 2, 1]


def partner(k):
    return (MATE[k] + 6) if k < 6 else MATE[k-6]


def coords(i, a):
    """Coordinates of e_a (1, t_i) in the frame e_k (1, t_0), (0, e_k)."""
    e = BASIS[a]
    return e + mul(e, sub(SLOPES[i], SLOPES[0]))


def charge(A_, B_, C_):
    total = 0
    for k in range(12):
        p = partner(k)
        total += A_[k]*((1 - sum(C_) + C_[k])*B_[p]
                        + C_[p]*(1 - sum(B_) + B_[k] + B_[p]))
    return total


def check_cycle():
    for k, l in product(range(12), repeat=2):
        def frame(m):
            e = BASIS[m % 6]
            return (e, mul(e, SLOPES[0])) if m < 6 else (ZERO, e)
        assert det(frame(k), frame(l))[3] % 2 == (l == partner(k))
    # Triples inside one half of the frame carry no symbol.
    wedge = {t: 0 for t in combinations(range(12), 3) if t[0] < 6 <= t[2]}
    total = 0
    for i in range(1, 8):
        V = [coords(i, a) for a in range(6)]
        assert all(sum(1 for v in x[6:] if v) >= 2 for x in V)
        for (a, b, c), w in zip(TRIPLES, WEIGHTS[i-1]):
            A_, B_, C_ = V[a], V[b], V[c]
            total += w*charge(A_, B_, C_)
            for (k, l, m) in wedge:
                vol = 0
                for (x, y, z), sg in [((k, l, m), 1), ((l, m, k), 1), ((m, k, l), 1),
                                      ((k, m, l), -1), ((m, l, k), -1), ((l, k, m), -1)]:
                    vol += sg*A_[x]*C_[y]*B_[z]
                wedge[(k, l, m)] += w*vol
    assert all(v == 0 for v in wedge.values())
    assert total % 2 == 1
    print("cycle: all 180 mixed wedge components vanish; total charge is odd")


if __name__ == "__main__":
    check_arithmetic()
    check_cycle()
