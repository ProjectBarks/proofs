"""Exact integer check of the n = 4 tables and of the finite checks of the Lean proof (own code, no Lean)."""
from itertools import permutations, product

CELLS = list(product(range(4), repeat=2))
line = lambda s, t: s[0] == t[0] or s[1] == t[1]
tr = lambda W: [list(r) for r in zip(*W)]


def minors(x, y):
    ar = lambda i, j, k: (x[j] - x[i]) * (y[k] - y[i]) - (y[j] - y[i]) * (x[k] - x[i])
    return [ar(1, 2, 3), -ar(0, 2, 3), ar(0, 1, 3), -ar(0, 1, 2)]


def two_two(L):
    return sum(v > 0 for v in L) == 2 and sum(v < 0 for v in L) == 2


def split(x):
    return any(x[i] == x[j] and x[k] == x[l] and x[i] != x[k] for i, j, k, l in [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)])


PAIRS = [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)] + [(a, b, c, b) for b in range(4) for a in range(4) for c in range(4) if len({a, b, c}) == 3]


def ok(W):
    for V in (W, tr(W)):
        for a, b, c, d in PAIRS:
            x, y = [r[a] - r[b] for r in V], [r[c] - r[d] for r in V]
            if two_two(minors(x, y)) or (not any(y) and split(x)) or (not any(x) and split(y)):
                return True
    return False


def mat(d):
    return [[d.get((i, j), 0) for j in range(4)] for i in range(4)]


# Finite check 1 and 2
p = [(s, t) for s in CELLS for t in CELLS if s != t and line(s, t)]
print("check 1:", len(p), all(ok(mat({s: a, t: a})) for s, t in p for a in (1, -1)))
D2 = [(0, 0), (1, 1)]
q = [u for u in CELLS if u not in D2 and (line(u, D2[0]) or line(u, D2[1]))]
print("check 2:", len(q), all(ok(mat({D2[0]: a, D2[1]: a, u: a})) for u in q for a in (1, -1)))
# Finite check 3
D = [(0, 0), (1, 1), (2, 2)]
O = [c for c in CELLS if c not in D]
trip = [(s, t, u) for s in O for t in O for u in O if not line(s, t) and not line(u, s) and not line(u, t)]
bad = [t for t in trip if not ok(mat({**{c: 1 for c in D}, **{c: -1 for c in t}}))]
four = [(t, v) for t in bad for v in O if v not in t]
good = all(any(ok(mat({**{c: a for c in D}, **{c: -1 for c in (*t, v)}})) for a in (0, 1)) for t, v in four)
print("check 3: ordered triples", len(trip), "sets", len({frozenset(t) for t in trip}), "not decided by three cells:", {frozenset(t) for t in bad}, "with a fourth cell:", len(four), good)

# The hand table. (largest cells, weight, smallest cells, points, pairs, expected l up to a positive factor or None for type I)
T = [
    ("11 12", 1, "", "c", "12 34", None), ("11 12 21", 1, "", "r", "13 43", None), ("11 12 23", 1, "", "c", "13 43", None),
    ("11 22 33", 1, "12 21 34", "c", "12 34", (-1, -1, 1, 1)), ("11 22 33", 1, "12 21 44", "r", "13 24", (1, 3, -2, -2)),
    ("11 22 33", 1, "12 23 34", "r", "12 14", (-1, -2, 1, 2)), ("11 22 33", 1, "12 23 44", "r", "13 24", (-1, 3, 2, -4)),
    ("11 22 33", 1, "12 24 41", "r", "12 34", (-1, -3, 3, 1)), ("11 22 33", 1, "12 24 43", "r", "12 34", (-2, -4, 5, 1)),
    ("11 22 33", 1, "12 34 43", "r", "12 34", (-1, -2, 1, 2)), ("11 22 33", 0, "12 23 31 13", "r", "12 34", (-1, 1, -1, 1)),
    ("11 22 33", 1, "12 23 31 14", "c", "14 23", (-1, 5, 2, -6)), ("11 22 33", 0, "12 23 31 44", "r", "12 34", (-1, 1, -1, 1))]
ps = lambda s: [(int(c[0]) - 1, int(c[1]) - 1) for c in s.split()]
for big, w, small, pts, pr, l in T:
    W = mat({**{c: w for c in ps(big)}, **{c: -1 for c in ps(small)}})
    V = W if pts == "r" else tr(W)
    (a, b), (c, d) = ps(pr)
    x, y = [r[a] - r[b] for r in V], [r[c] - r[d] for r in V]
    if l is None:
        print(big, "type I", split(x) and not any(y), x)
    else:
        L = minors(x, y)
        prop = all(L[i] * l[j] == L[j] * l[i] for i in range(4) for j in range(4))
        print(big, w, "|", small, "| L =", L, "two and two:", two_two(L), "multiple of the table:", prop)

# Completeness of case B in the table: every set is equivalent to one of the table under permutations of 1, 2, 3 and transposition.
def orbit(cells):
    for s in permutations(range(3)):
        s = (*s, 3)
        m = [(s[i], s[j]) for i, j in cells]
        yield frozenset(m)
        yield frozenset((j, i) for i, j in m)


sets3 = {frozenset(t) for t in trip}
tab3 = [frozenset(ps(r[2])) for r in T[3:10]] + [frozenset(ps("12 23 31"))]
cov = [set(orbit(t)) for t in tab3]
print("three smallest cells: sets", len(sets3), "classes", len(cov), "disjoint", sum(map(len, cov)) == len(set().union(*cov)), "all", set().union(*cov) == sets3)
base = frozenset(ps("12 23 31"))
full = {(base, v) for v in O if v not in base}
stab = [(s, t) for s in permutations(range(3)) for t in (0, 1)]
def act(s, t, c):
    i, j = ((*s, 3)[c[0]], (*s, 3)[c[1]])
    return (j, i) if t else (i, j)
st = [(s, t) for s, t in stab if frozenset(act(s, t, c) for c in base) == base]
reach = {(base, act(s, t, v)) for s, t in st for v in ps("13 14 44")}
print("fourth smallest: cells", len(full), "symmetries", len(st), "all reached", reach == full)
