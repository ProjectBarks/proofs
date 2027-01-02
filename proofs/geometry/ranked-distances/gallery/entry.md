---
title: Every ranking of distances, in one dimension less
short: Ranked distances
topic: Geometry
importance: 60.5
source: >-
  Maldonado, Raggi and Roldán-Pensado, [Total orders realizable as the distances between two sets of points](https://arxiv.org/abs/2304.05535), last sentence of Section 5. Also Problem 6.4 of a [2026 paper](https://arxiv.org/abs/2608.15853) by these authors and Martínez-Sandoval
checked: Three Lean 4 proofs, one for each row of the table, all passed an audit by five AI reviewers. For three points per group this page lists fewer cases than the Lean proof. A separate program checked that list
sound:
  small:
    - "Rank the nine +5.2"  # all nine distances ranked
    - "points in each +0.7"  # n-1 dimensions needed, n known to suffice
    - "Look at the largest +0"  # each gold point has its own farthest blue point
    - "Such a tiny weight +0.7"  # the repair leaves the ranking untouched
  payoff:
    - "Then all 16 distances +0.7"  # all 16 distances are equal
    - "Only two results +0.7"  # only two column results appear
    - "So stretch the +1.4"  # stretched table is balanced
    - "For four and +0.7"  # every four-by-four ranking can be balanced
    - "For five and +1.5"  # the remaining four columns are balanced
  big:
    - "Move every point +2.7"  # small moves produce the ranking
    - "The smallest number may +1.4"  # tiny weight closes the gap at -6
  fail:
    - "But on a line +3.4"  # only two ends can be farthest
  finale: "So every size +0.7"  # n-1 dimensions suffice for every size
---

Yes. Take two groups of $n\ge2$ points and rank all $n^2$ distances from one group to the other in any way you like. Some placement of the points in $\gold{n-1}$ dimensions has exactly this ranking. It was already known that some rankings need at least $n-1$ dimensions, so this is the exact answer. An [earlier proof](https://projectdiderot.com/papers/f5c51bac-07d1-4e1f-b9c0-6a3b1c949899) by other AI agents appeared in November 2026. This is a different proof, checked in Lean.

## Background

Put three shops and three houses on a map and measure the way from each house to each shop. Sort the nine distances from shortest to longest. This gives a *ranking* of the nine pairs.

Now go in the other direction. Somebody hands you a ranking, and you must place the points so that it comes out. A ranking can ask for a lot at once, because moving one point changes many distances. More dimensions give more freedom. So each kind of network has a number: the least dimension in which every ranking of its links can occur as a ranking of lengths.

Questions like this come up when only comparisons are known, such as "this pair is more alike than that pair", and one wants to draw the items as points.

## Question

What is this number for two groups of $n$ points each, when only distances between the groups count? Víctor Almendra-Hernández and Leonardo Martínez-Sandoval proved that it is either $n-1$ or $n$ and asked which one. Their paper appeared in 2022.

In 2023 Gerardo Maldonado, Miguel Raggi and Edgardo Roldán-Pensado settled all cases in which the two groups have different sizes. They left equal sizes open and, in a May 2024 revision, conjectured that $n-1$ is always enough. A computer search had confirmed this for $n=3$. In 2026 the question was still listed as open for every $n\ge4$. Are $n-1$ dimensions always enough?

## Figure

The moves of the points in space and the sums under the tables come from the formulas of the proof.

```manim
from gallery import *

# Three and three points in the plane, chosen so that the nine distances are well apart.
P3 = np.array([[-2.4, 0.1], [0.7, -0.1], [-2.4, 1.6]])
Q3 = np.array([[1.0, 1.8], [2.4, -1.6], [2.0, -0.1]])


def ranks(values):
    return np.argsort(np.argsort(values, axis=None)).reshape(values.shape) + 1


R3 = ranks(np.linalg.norm(P3[:, None] - Q3[None], axis=2))

# A ranking of four and four, its weights and the pole of each gold point.
M = np.array([[1, 7, 14, 15], [12, 16, 4, 5], [10, 3, 13, 2], [9, 8, 11, 6]])
L = np.array([1, 1, -1, -1])
W = [1, -1, 1, -1]
assert sorted(M.flat) == list(range(1, 17)) and list(L @ M) == [-6, 12, -6, 12]


def placement():
    """Start and direction of every point, by the formulas of Lemma 2. Here r = 1 and z = 0."""
    s = M - M.mean()
    c = L @ s
    A, B = c[0] * L / 4, c[1] * L / 4
    rho, xi = (A + B) / 2, (B - A) / 2
    p = np.array([[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0]], float)
    f = np.array([0, 0, 1.0])
    q = np.array([w * f for w in W])
    dp = rho[:, None] * p + xi[:, None] * f
    dq = []
    for j, w in enumerate(W):
        y = rho - w * xi - s[:, j]
        g = (y[0] + y[1]) / 2
        assert abs(g - (y[2] + y[3]) / 2) < 1e-9
        dq.append((y / 2) @ p - w * g * f)
    dq = np.array(dq)
    for i in range(4):
        for j in range(4):
            assert abs((p[i] - q[j]) @ (dp[i] - dq[j]) - s[i, j]) < 1e-9
    return p, q, dp, dq


START_P, START_Q, DIR_P, DIR_Q = placement()
EPS = 0.066
END_P, END_Q = START_P + EPS * DIR_P, START_Q + EPS * DIR_Q
assert np.allclose(np.linalg.norm(START_P[:, None] - START_Q[None], axis=2), np.sqrt(2))
assert (ranks(np.linalg.norm(END_P[:, None] - END_Q[None], axis=2)) == M).all()


def flat(v, at, s=2.1):
    """Parallel projection of a point in space."""
    a = 0.42
    x, y = v[0] * np.cos(a) - v[1] * np.sin(a), v[0] * np.sin(a) + v[1] * np.cos(a)
    return at + s * P(x, 0.92 * v[2] + 0.36 * y)


# Two tables with the same ranking. Only the second one is balanced.
BENT_R = [[10, 2, 11, 15], [5, 12, 9, 7], [3, 1, 8, 4], [14, 16, 6, 13]]
BENT_N = [[17, 5, 19, 27], [11, 20, 16, 13], [6, 1, 15, 9], [26, 28, 12, 23]]


# The thirteen patterns of Lemma 5: cells with 1 and cells with -1.
TOP = "11 22 33"
PATTERNS = [("11 12", ""), ("11 12 21", ""), ("11 12 23", "")]
PATTERNS += [(TOP, low) for low in ("12 21 34", "12 21 44", "12 23 34", "12 23 44", "12 24 41", "12 24 43", "12 34 43")]
PATTERNS += [("", "12 23 31 13"), (TOP, "12 23 31 14"), ("", "12 23 31 44")]
assert len(PATTERNS) == 13


def pattern(high, low, at, h=0.36):
    g = VGroup()
    for i in range(4):
        for j in range(4):
            k = f"{i + 1}{j + 1}"
            color = TEAL if k in high else RED if k in low else FAINT
            g.add(cell(h * 0.88, h * 0.88, color, at + h * P(j - 1.5, 1.5 - i)))
    return g


def cube(at, a=1.0):
    d = P(0.6, 0.5) * a
    f = [at + a * P(x, y) - d / 2 for x, y in ((-1, -1), (1, -1), (1, 1), (-1, 1))]
    b = [v + d for v in f]
    return VGroup(*[edge(f[i], f[(i + 1) % 4], DIM, 3) for i in range(4)], *[edge(b[i], b[(i + 1) % 4], DIM, 3) for i in range(4)], *[edge(f[i], b[i], DIM, 3) for i in range(4)])


class Table:
    """Rows are blue points, columns are gold points."""

    def __init__(self, data, at, step=0.95, size=44, wide=None):
        self.n, self.m = len(data), len(data[0])
        self.at, self.h, self.w = at, step, wide or step
        self.box = VGroup(*[cell(self.w * 0.93, step * 0.93, FAINT, self.pos(i, j)) for i in range(self.n) for j in range(self.m)])
        self.num = {(i, j): math(str(data[i][j]), size, INK, self.pos(i, j)) for i in range(self.n) for j in range(self.m)}
        self.rows = VGroup(*[node(self.pos(i, -0.85), BLUE, 0.14) for i in range(self.n)])
        self.cols = VGroup(*[node(self.pos(-0.85, j), GOLD, 0.14) for j in range(self.m)])
        self.frame = VGroup(self.box, self.rows, self.cols)
        self.nums = VGroup(*self.num.values())

    def pos(self, i, j):
        return self.at + P(self.w * (j - (self.m - 1) / 2), self.h * ((self.n - 1) / 2 - i))


class AnyRanking(ProofScene):
    def clear_all(self):
        return [FadeOut(m) for m in list(self.mobjects) if isinstance(m, VMobject)]

    def build(self):
        self.chapter("Two groups")
        self.say("Take some blue points and equally many gold points. Measure from each blue to each gold point.")
        off = P(-3.1, -0.6)
        bp = [off + P(*v) * 1.15 for v in P3]
        gp = [off + P(*v) * 1.15 for v in Q3]
        bd, gd = [node(v, BLUE, 0.17) for v in bp], [node(v, GOLD, 0.17) for v in gp]
        ln = {(i, j): edge(bp[i], gp[j], DIM, 3) for i in range(3) for j in range(3)}
        self.play(*[FadeIn(d) for d in bd + gd], run_time=0.6)
        self.play(LaggedStart(*[FadeIn(x) for x in ln.values()], lag_ratio=0.1), run_time=1.2)
        self.bring_to_front(*bd, *gd)
        self.wait(1.6)
        self.say("Rank the nine distances. The shortest gets 1, the longest gets 9.")
        t = Table(R3.tolist(), P(3.7, -0.6), 1.2, 56)
        self.play(FadeIn(t.frame), run_time=0.5)
        for k in range(1, 10):
            c = tuple(int(v) for v in np.argwhere(R3 == k)[0])
            self.bring_to_front(ln[c], *bd, *gd)
            self.play(ln[c].animate.set_stroke(TEAL, 7), FadeIn(t.num[c]), run_time=0.35)
            self.play(ln[c].animate.set_stroke(DIM, 3), run_time=0.15)
        self.wait(2.2)

        self.chapter("The question")
        self.say("Now turn it around. Write any ranking into the table. Are there points that match it?", *[FadeOut(x) for x in [*ln.values(), *bd, *gd]], run_time=0.7)
        new = [[7, 1, 4], [9, 5, 2], [3, 8, 6]]
        assert sorted(sum(new, [])) == list(range(1, 10))
        t2 = Table(new, P(3.7, -0.6), 1.2, 56)
        t2.nums.set_color(TEAL)
        q = math("?", 150, TEAL, P(-3.1, -0.6))
        self.play(FadeOut(t.nums), FadeIn(t2.nums), run_time=0.6)
        self.play(FadeIn(q), run_time=0.5)
        self.wait(2.4)
        self.say("That depends on how many dimensions there are. A line is tight, space has more room.", FadeOut(q))
        y = 1.6
        tight = VGroup(edge(P(-6.2, y), P(-0.6, y), DIM, 4), *[node(P(-5.8 + 0.95 * k, y), BLUE if k % 2 == 0 else GOLD, 0.15) for k in range(6)], words("1 dimension", 38, DIM, P(-3.4, y + 0.7)))
        o = P(-3.4, -1.2)
        room = VGroup(cube(o, 1.15), *[node(o + P(a, b), BLUE if k < 3 else GOLD, 0.15) for k, (a, b) in enumerate(((-0.9, 0.4), (0.3, -0.8), (-0.3, -0.1), (0.8, 0.8), (0.9, -0.2), (-0.2, 0.9)))], words("3 dimensions", 38, DIM, P(-3.4, -3.2)))
        self.play(FadeIn(tight), run_time=0.6)
        self.play(FadeIn(room), run_time=0.6)
        self.wait(2.4)
        self.say("With $n$ points in each group, $n-1$ dimensions are needed, and $n$ were known to be enough.", *self.clear_all(), run_time=0.7)
        xs = [-4.1, 0.1, 4.1]
        head = VGroup(words("points per group", 40, DIM, P(xs[0], 2.0)), words("needed", 40, GOLD, P(xs[1], 2.0)), words("known to suffice", 40, DIM, P(xs[2], 2.0)))
        body = VGroup(*[math(str(v), 64, c, P(x, 0.95 - 1.05 * k)) for k, n in enumerate((4, 5, 10, 100)) for x, v, c in zip(xs, (n, n - 1, n), (INK, GOLD, INK))])
        self.play(FadeIn(head), LaggedStart(*[FadeIn(b) for b in body], lag_ratio=0.06), run_time=1.3)
        self.wait(2.2)
        self.say("Maldonado, Raggi and Roldán-Pensado guessed that the smaller number is always enough.", *[body[k].animate.set_opacity(0.3) for k in range(2, 12, 3)], head[2].animate.set_opacity(0.3))
        frame = RoundedRectangle(2.2, 5.5, 0.15).set_stroke(GOLD, 4).set_fill(opacity=0).move_to(P(xs[1], -0.2))
        self.play(ShowCreation(frame), FadeIn(words("enough?", 44, GOLD, P(xs[1], -3.45))), run_time=0.7)
        self.wait(2.6)

        self.chapter("Too few")
        self.say("Why not fewer? Try three and three on a line, with this ranking.", *self.clear_all(), run_time=0.7)
        cyc = [[1, 6, 8], [2, 4, 9], [3, 5, 7]]
        for j in range(3):
            assert all(cyc[i][j] < cyc[(i + 1) % 3][j] for i in range(3) if (i + 1) % 3 != j)
        far = [max(range(3), key=lambda i: cyc[i][j]) for j in range(3)]
        assert sorted(far) == [0, 1, 2]
        t = Table(cyc, P(3.7, -0.6), 1.2, 56)
        self.play(FadeIn(t.frame), FadeIn(t.nums), run_time=0.7)
        self.wait(1.6)
        self.say("Look at the largest number in each column. Each gold point has a different farthest blue point.", *[t.num[far[j], j].animate.set_color(RED).scale(1.25) for j in range(3)])
        self.wait(2.8)
        self.say("But on a line the farthest blue point is always one of the two ends. Three are impossible.")
        y = -0.6
        line = edge(P(-6.3, y), P(-0.4, y), DIM, 4)
        bs = [node(P(x, y), BLUE, 0.19) for x in (-5.7, -3.6, -1.0)]
        self.play(FadeIn(line), *[FadeIn(b) for b in bs], run_time=0.5)
        g = node(P(-4.6, y), GOLD, 0.17)
        arc = edge(P(-4.6, y), P(-1.0, y), RED, 6, -1.2)
        self.play(FadeIn(g), FadeIn(arc), run_time=0.5)
        self.wait(0.9)
        arc2 = edge(P(-2.2, y), P(-5.7, y), RED, 6, 1.2)
        self.play(g.animate.move_to(P(-2.2, y)), FadeOut(arc), FadeIn(arc2), run_time=0.8)
        ends = VGroup(words("end", 40, RED, P(-5.7, y - 0.7)), words("end", 40, RED, P(-1.0, y - 0.7)), words("only 2 ends", 44, RED, P(-3.35, y - 1.9)))
        self.play(FadeIn(ends), bs[1].animate.set_opacity(0.35), run_time=0.5)
        self.wait(2.2)

        self.chapter("Equal start")
        self.say("Now four and four in space. First put the blue points on a circle and the gold ones at two poles.", *self.clear_all(), run_time=0.7)
        o = P(-3.3, -0.65)
        ring = Polygon(*[flat([np.cos(u), np.sin(u), 0], o) for u in np.linspace(0, TAU, 60, endpoint=False)]).set_stroke(DIM, 3).set_fill(opacity=0)
        bl = [node(flat(v, o), BLUE, 0.17) for v in START_P]
        go = [node(flat(v, o), GOLD, 0.17) for v in START_Q]
        tie = {(i, j): edge(flat(START_P[i], o), flat(START_Q[j], o), DIM, 3) for i in range(4) for j in range(4)}
        self.play(FadeIn(ring), *[FadeIn(b) for b in bl], run_time=0.7)
        self.play(*[FadeIn(b) for b in go], run_time=0.5)
        two = VGroup(words("2 gold points", 36, GOLD, o + P(2.3, 1.95)), words("2 gold points", 36, GOLD, o + P(2.3, -1.95)))
        self.play(FadeIn(two), run_time=0.4)
        self.wait(1.8)
        self.say("Then all 16 distances are equal.", *[FadeIn(x) for x in tie.values()])
        self.bring_to_front(*bl, *go)
        eq = Table([["="] * 4 for _ in range(4)], P(3.6, -0.6))
        self.play(FadeIn(eq.frame), FadeIn(eq.nums), run_time=0.6)
        self.wait(2.6)

        self.chapter("Nudge")
        self.say("Move every point a little. Now the small moves alone decide the ranking.", FadeOut(two))
        t = Table(M.tolist(), P(3.6, -0.6))
        self.play(
            *[Transform(tie[i, j], edge(flat(END_P[i], o), flat(END_Q[j], o), DIM, 3)) for i, j in tie],
            *[b.animate.move_to(flat(v, o)) for b, v in zip(bl, END_P)],
            *[b.animate.move_to(flat(v, o)) for b, v in zip(go, END_Q)],
            FadeOut(eq.nums), run_time=2.0)
        self.bring_to_front(*bl, *go)
        self.play(LaggedStart(*[FadeIn(x) for x in t.nums], lag_ratio=0.05), run_time=1.0)
        lo, hi = [tuple(int(v) for v in np.argwhere(M == k)[0]) for k in (1, 16)]
        self.bring_to_front(tie[lo], tie[hi], *bl, *go)
        key = VGroup(words("shortest", 38, TEAL, P(2.6, -3.3)), words("longest", 38, RED, P(4.7, -3.3)))
        self.play(tie[lo].animate.set_stroke(TEAL, 8), t.num[lo].animate.set_color(TEAL), tie[hi].animate.set_stroke(RED, 8), t.num[hi].animate.set_color(RED), FadeIn(key), run_time=0.6)
        self.poster()
        self.wait(2.8)

        self.chapter("Balance")
        self.say("Which rankings can this reach? Add the top two rows, subtract the bottom two.", *self.clear_all(), run_time=0.7)
        t = Table(M.tolist(), P(-2.0, -0.2), 1.0, 48, 1.3)
        self.play(FadeIn(t.frame), FadeIn(t.nums), run_time=0.6)
        sg = VGroup(*[math("+" if L[i] > 0 else "-", 56, BLUE, t.pos(i, -1.45)) for i in range(4)])
        self.play(FadeIn(sg), run_time=0.4)
        sums = L @ M
        sm = [math(str(int(v)), 56, TEAL if v == sums[0] else RED, t.pos(4.15, j)) for j, v in enumerate(sums)]
        self.play(LaggedStart(*[FadeIn(x) for x in sm], lag_ratio=0.3), run_time=1.2)
        self.wait(2.0)
        self.say("Only two results appear. That is the condition: one result for each of the two poles.")
        up = VGroup(row(math("-6", 52, TEAL), words("one pole", 42, TEAL), buff=0.4), row(math("12", 52, RED), words("other pole", 42, RED), buff=0.4)).arrange(DOWN, buff=0.6, aligned_edge=RIGHT).move_to(P(4.0, -0.2))
        self.play(FadeIn(up), run_time=0.5)
        self.wait(2.4)
        self.say("Other tables may need other weights. These must add up to 0, with at least two of each sign.", FadeOut(up))
        others = [(2, 1, -1, -2), (3, -1, 1, -3)]
        assert all(sum(w) == 0 and sum(v > 0 for v in w) == 2 for w in others)
        ex = VGroup(words("other weights", 40, DIM, P(4.2, t.pos(-0.85, 0)[1])), *[math(f"{v:+d}", 52, BLUE, P(3.5 + 1.4 * k, t.pos(i, 0)[1])) for k, w in enumerate(others) for i, v in enumerate(w)])
        self.play(FadeIn(ex), run_time=0.6)
        self.wait(2.8)

        self.chapter("Same ranking")
        R = np.array(BENT_R)
        N = np.array(BENT_N)
        assert (ranks(N) == R).all() and len(set(L @ R)) == 4 and len(set(L @ N)) == 2
        self.say("Here four different results appear. But only the ranking counts, not the numbers.", *self.clear_all(), run_time=0.7)
        ta, tb = Table(R.tolist(), P(-3.2, -0.3), 0.95, 44, 1.1), Table(N.tolist(), P(4.1, -0.3), 0.95, 44, 1.1)
        sg = VGroup(*[math("+" if L[i] > 0 else "-", 52, BLUE, ta.pos(i, -1.4)) for i in range(4)])
        sa = VGroup(*[math(str(int(v)), 52, DIM, ta.pos(4.15, j)) for j, v in enumerate(L @ R)])
        s0 = (L @ N)[0]
        sb = VGroup(*[math(str(int(v)), 52, TEAL if v == s0 else RED, tb.pos(4.15, j)) for j, v in enumerate(L @ N)])
        self.play(FadeIn(ta.frame), FadeIn(ta.nums), FadeIn(sg), run_time=0.6)
        self.play(FadeIn(sa), run_time=0.5)
        self.wait(2.2)
        self.say("So stretch the numbers without changing their ranking. Now the table is balanced.")
        ar = math(r"\to", 70, DIM, P(-0.1, -0.3))
        self.play(FadeIn(ar), FadeIn(tb.frame), FadeIn(tb.nums), run_time=0.7)
        self.play(FadeIn(sb), run_time=0.5)
        self.wait(2.6)
        self.say("For four and four, every ranking can be balanced. Thirteen patterns of the largest and smallest entries cover all cases.", *self.clear_all(), run_time=0.7)
        pats = VGroup(*[pattern(a, b, P((k - 3) * 1.95, 1.5) if k < 7 else P((k - 9.5) * 1.95, -0.6)) for k, (a, b) in enumerate(PATTERNS)])
        key = row(words("largest entries", 40, TEAL), words("smallest entries", 40, RED), buff=1.2, at=P(0, -2.5))
        self.play(LaggedStart(*[FadeIn(p) for p in pats], lag_ratio=0.12), FadeIn(key), run_time=1.6)
        self.wait(3.0)

        self.chapter("One more")
        self.say("For five and five, take out the row and the column of the smallest number. The rest is balanced.", *self.clear_all(), run_time=0.7)
        A, B, x = np.array([5.5, 12.5, 3.5, 8.5]), np.array([2.5, 10.5, 6.5, 13.5]), 0.01
        v = -6 - L @ B
        e = -v * x
        z = -1 / x + B[1]
        lam = np.array([1, 1 - e, -1, -1, e])
        big = np.zeros((5, 5))
        big[:4, :4], big[4, :4], big[:4, 4], big[4, 4] = M, A, B, z
        old = big.copy()
        big[0, :4] -= e * (A - M[1])
        assert abs(v - 1) < 1e-9 and abs(z + 89.5) < 1e-9 and (ranks(big) == ranks(old)).all()
        assert abs(lam.sum()) < 1e-9 and np.allclose(lam @ big, [-6, 12, -6, 12, -6])

        def show(u):
            return str(int(u)) if u == int(u) else str(u)

        data = [[show(float(old[i, j])) for j in range(5)] for i in range(5)]
        data[4][4] = "0"
        t = Table(data, P(-1.3, -0.35), 0.98, 42, 1.3)
        edgecells = [(i, j) for i in range(5) for j in range(5) if 4 in (i, j)]
        for c in edgecells:
            t.num[c].set_color(GOLD)
            t.box[5 * c[0] + c[1]].set_fill("#242424", 1)
        t.num[4, 4].set_color(RED)
        self.play(FadeIn(t.frame), FadeIn(t.nums), run_time=0.8)
        sg = [math(s, 48, BLUE, t.pos(i, -1.6)) for i, s in enumerate(("1", "1", "-1", "-1"))]
        sm = [math(str(int(s)), 48, TEAL if s == -6 else RED, t.pos(5.1, j)) for j, s in enumerate(L @ M)]
        self.play(*[FadeIn(q) for q in sg + sm], run_time=0.6)
        self.wait(2.2)
        self.say("The last column gives $-7$ instead of $-6$. A small gap is left.")
        bad = math("-7", 48, INK, t.pos(5.1, 4))
        self.play(FadeIn(bad), run_time=0.5)
        self.wait(2.2)
        self.say("The smallest number may be as low as we like. So a tiny weight on it closes the gap.")
        low, tiny = math("-89.5", 38, RED, t.pos(4, 4)), math("-0.01", 42, BLUE, t.pos(4, -1.7))
        ok = math("-6", 48, TEAL, t.pos(5.1, 4))
        self.play(FadeOut(t.num[4, 4]), FadeIn(low), FadeIn(tiny), run_time=0.7)
        self.play(FadeOut(bad), FadeIn(ok), run_time=0.6)
        self.wait(2.2)
        self.say("Such a tiny weight changes the other columns so little that it can be repaired without touching the ranking.")
        fixed = math("1.01", 42, BLUE, t.pos(1, -1.65))
        note = VGroup(words("small fixes", 40, TEAL), words("in rows 1 and 2", 40, TEAL), words("keep the ranking", 40, TEAL)).arrange(DOWN, buff=0.3).move_to(P(4.5, 1.1))
        self.play(FadeOut(sg[1]), FadeIn(fixed), *[t.num[0, j].animate.set_color(TEAL) for j in range(4)], FadeIn(note), run_time=0.7)
        self.wait(3.2)

        self.chapter("Answer")
        self.say("So every size from four on works, one after the other. Two and three are checked directly.", *self.clear_all(), run_time=0.7)
        xs = [-2.6, 2.6]
        head = VGroup(words("points per group", 42, DIM, P(xs[0], 2.0)), words("dimensions", 42, GOLD, P(xs[1], 2.0)))
        rows = [("2", "1"), ("3", "2"), ("4", "3"), ("5", "4"), ("n", "n-1")]
        body = [VGroup(math(a, 62, INK, P(xs[0], 1.0 - 0.98 * k)), math(b, 62, GOLD, P(xs[1], 1.0 - 0.98 * k))) for k, (a, b) in enumerate(rows)]
        self.play(FadeIn(head), LaggedStart(*[FadeIn(b) for b in body], lag_ratio=0.3), run_time=1.8)
        self.wait(2.4)
        self.say("Any ranking of the distances between $n$ and $n$ points fits into $n-1$ dimensions. No smaller dimension holds them all.")
        self.play(body[4].animate.scale(1.35), *[b.animate.set_opacity(0.45) for b in body[:4]], run_time=0.6)
        self.wait(3.0)
```

## Proof

<!-- scene: Two groups -->

### Part | The claim

### Definition | Tables

Let $n\ge2$. An *order* is a total order $\prec$ on the pairs $(i,j)$ with $1\le i,j\le n$. A real $n\times n$ matrix $M$ *has* this order if $M_{ij}<M_{kl}$ holds exactly when $(i,j)\prec(k,l)$. The entries are then different. An order is *realizable in $\mathbb R^d$* if the matrix of the distances $|\blue{p_i}-\gold{q_j}|$ has it, for some points $\blue{p_1},\dots,\blue{p_n},\gold{q_1},\dots,\gold{q_n}$ of $\mathbb R^d$.

Renaming rows or columns does not matter. Transposing $M$ exchanges the $\blue{p_i}$ and the $\gold{q_j}$, so it does not matter either.

### Theorem

Every order is realizable in $\mathbb R^{\gold{n-1}}$, by $2n$ points such that no $n$ of them lie on one hyperplane and all distances between any two of the $2n$ points are different. If $m\le n-2$, some order is not realizable in $\mathbb R^m$.

<!-- scene: Equal start -->

### Part | From a balanced matrix to points

For $n\ge4$ we start from points whose distances are all equal and move them slightly. Whether this works depends on a linear condition on a matrix, which we call being balanced. We check that condition for $n=4$ and pass it on to larger $n$. The cases $n=2$ and $n=3$ are done directly.

<!-- scene: Nudge -->

### Lemma | Small moves

Let $P_i,P_i',Q_j,Q_j'$ be vectors in $\mathbb R^d$ and $c$ a number with
$$|P_i-Q_j|^2=c,\qquad\langle P_i-Q_j,\;P_i'-Q_j'\rangle=M_{ij}\qquad\text{for all }i,j,$$
where the entries of $M$ are different. Then the order of $M$ is realizable in $\mathbb R^d$.

#### Proof
For $\varepsilon>0$ take $\blue{p_i}=P_i+\varepsilon P_i'$ and $\gold{q_j}=Q_j+\varepsilon Q_j'$. Then
$$|\blue{p_i}-\gold{q_j}|^2=c+2\varepsilon M_{ij}+\varepsilon^2|P_i'-Q_j'|^2.$$
For small $\varepsilon$ the middle term decides every comparison.

<!-- scene: Which rankings .. Only two results -->

### Definition | Balanced

A matrix $M$ is *balanced* if there are weights $\ell_1,\dots,\ell_n$ for the rows, a sign $w_j=\pm1$ for each column and two numbers $c_+,c_-$ such that

- (i) $\sum_i\ell_i=0$, no $\ell_i$ is $0$, at least two are positive and at least two are negative;
- (ii) $\sum_i\ell_iM_{ij}$ is $\teal{c_+}$ for every column with $w_j=1$ and $\red{c_-}$ for every column with $w_j=-1$.

An order is *good* if a matrix that has it, or the transpose of such a matrix, is balanced. If an order is good, so is the reversed order, because $-M$ is balanced when $M$ is.

<!-- scene: Equal start -->

### Lemma | Sphere and poles

Every good order is realizable in $\mathbb R^{n-1}$.

#### Proof
Let $M$ be balanced, let $K$ be the set of rows with $\ell_i>0$ and $K'$ the set with $\ell_i<0$, with $k\ge2$ and $k'\ge2$ elements. Scale $\ell$, $\teal{c_+}$ and $\red{c_-}$ by one positive factor so that $\ell$ sums to $1$ over $K$ and to $-1$ over $K'$, and let $t_i=|\ell_i|$.

*The sphere.* Let $e_i$ be the unit vectors of $\mathbb R^n$, $s=\sum_K\sqrt{t_i}\,e_i$ and $s'=\sum_{K'}\sqrt{t_i}\,e_i$. These are orthogonal unit vectors. Put $a_i=e_i/\sqrt{t_i}-s$ for $i\in K$ and $a_i=e_i/\sqrt{t_i}-s'$ for $i\in K'$. Then

- $\langle a_i,a_j\rangle=\tfrac1{t_i}[i=j]-1$ if $i,j$ are in the same set, and $0$ otherwise;
- $\sum_Kt_ia_i=0$ and $\sum_{K'}t_ia_i=0$;
- all $a_i$ and the unit vector $f=(s+s')/\sqrt2$ lie in the space orthogonal to $s-s'$. It has dimension $\gold{n-1}$. And $f$ is orthogonal to all $a_i$.

Let $h=\sqrt{(k-1)/(k'-1)}$, let $u_i=a_i$ on $K$ and $u_i=h\,a_i$ on $K'$, and
$$z=\tfrac12\sum_K(1-kt_i)\,a_i+\tfrac h2\sum_{K'}(1-k't_i)\,a_i.$$
For $i\in K$ we get $2\langle a_i,z\rangle=\frac1{t_i}-k$, so $|u_i|^2-2\langle u_i,z\rangle=k-1$. For $i\in K'$ the same expression is $h^2(k'-1)=k-1$. So all $u_i$ have the same distance $r>0$ from $z$, with $r^2=k-1+|z|^2$. Put
$$P_i=u_i-z,\qquad Q_j=w_jf.$$
Then $|P_i-Q_j|^2=r^2+1$ for all $i,j$: the $P_i$ lie on a sphere and the $Q_j$ at two poles.

<!-- scene: Nudge -->

*The moves.* Choose vectors $\rho,\xi\in\mathbb R^n$ such that $\sum_i\ell_i(\rho_i-w\,\xi_i)$ is $\teal{c_+}$ for $w=1$ and $\red{c_-}$ for $w=-1$. This is possible because no $\ell_i$ is $0$. For a column $j$ let $y_i=\rho_i-w_j\xi_i-M_{ij}$. By (ii), $\sum_i\ell_iy_i=0$, so $\sum_Kt_iy_i=\sum_{K'}t_iy_i$. Call this number $g_j$ and let
$$H_j=\sum_Kt_iy_ia_i+\tfrac1h\sum_{K'}t_iy_ia_i.$$
The products above give $\langle u_i,H_j\rangle=y_i-g_j$ for every $i$. Now put
$$P_i'=\tfrac{\rho_i}{r^2}P_i+\xi_if,\qquad Q_j'=H_j-w_j\bigl(g_j+\langle z,H_j\rangle\bigr)f.$$
Since $f$ is orthogonal to $P_i$ and $H_j$,
$$\begin{aligned}\langle P_i-Q_j,P_i'-Q_j'\rangle&=\rho_i-\langle u_i-z,H_j\rangle-w_j\xi_i-g_j-\langle z,H_j\rangle\\&=\rho_i-w_j\xi_i-y_i=M_{ij}.\end{aligned}$$
Lemma 1 finishes the proof. For the transpose of $M$, exchange the two groups.

<!-- scene: For five and five -->

### Part | All sizes from four on

### Lemma | One more

If all orders of size $n$ are good, so are all orders of size $n+1$.

#### Proof
Take an order of size $n+1$. Rename so that its smallest pair is $(n+1,n+1)$. The rest, without the last row and column, is good. So some balanced matrix $N$, with weights $\ell$, signs $w$ and sums $c_+,c_-$, has its order or the transposed one. In the second case transpose the whole order. Choose a matrix with the full order and stretch its entries by an increasing map so that they agree with $N$ in the old cells. Let $A_j$ be the new entries in the last row and $B_i$ those in the last column, for $i,j\le n$.

<!-- scene: The last column .. Such a tiny weight -->

Fix two rows with positive weight, say rows $1$ and $2$. Let $v=c_+-\sum_i\ell_iB_i$. If $v=0$, change $B_1$ by a tiny amount, so that $v\ne0$. For $x>0$ let $\red{e}=-vx$ and make these changes:

- The last row gets the weight $\red{e}$, and row $2$ gets $\ell_2-\red{e}$.
- In row $1$, replace $N_{1j}$ by $N_{1j}-\red{e}\,(A_j-N_{2j})/\ell_1$ for $j\le n$.
- The last column gets the sign $+1$, and the corner gets the entry $-\frac1x+B_2$.

The weights still have sum $0$. In an old column the sum changes by $-\red{e}(A_j-N_{2j})-\red{e}N_{2j}+\red{e}A_j=0$. In the last column it is
$$\sum_i\ell_iB_i-\red{e}B_2+\red{e}\Bigl(-\frac1x+B_2\Bigr)=\sum_i\ell_iB_i+v=c_+.$$
The weight $\red{e}$ is not $0$, so the new matrix is balanced if $x$ is small enough for the old weights to keep their signs. For small $x$ the entries outside the corner change so little that their order stays, and the corner is smaller than all of them. So the new matrix has the given order.

<!-- scene: Here four different .. So stretch -->

### Part | Four and four

### Definition | Signed minors

For $x,y\in\mathbb R^4$ let $L(x,y)\in\mathbb R^4$ be the vector of signed $3\times3$ minors of the matrix with rows $(1,1,1,1)$, $x$ and $y$: entry $i$ is $(-1)^{i+1}$ times the determinant without column $i$. It is orthogonal to all three rows.

We use it for two pairs of columns $(a,b)$ and $(c,d)$ of a $4\times4$ matrix $W$, either disjoint or with exactly one common column. Let $x_i=W_{ia}-W_{ib}$ and $y_i=W_{ic}-W_{id}$.

### Lemma | Small tables

Let $W$ be an integer $4\times4$ matrix such that $(i,j)\prec(k,l)$ implies $W_{ij}\le W_{kl}$. The order $\prec$ is good if one of these holds for two pairs of columns as above:

- (i) $L(x,y)$ has two positive and two negative entries;
- (ii) $y=0$, and the entries of $x$ are two equal pairs with two different values.

The same is true with rows in place of columns.

#### Proof
Let $N_{ij}=2^{r}$, where $r$ is the rank of $(i,j)$ in the order. For every $\varepsilon>0$ the matrix $W+\varepsilon N$ has the order $\prec$. It is enough that for small $\varepsilon$ its vector $\ell=L(x,y)$ has two positive and two negative entries. Indeed, $\ell$ has sum $0$ and gives equal sums in columns $a$ and $b$, and in $c$ and $d$. If the pairs are disjoint, take $w=1$ on $a,b$ and $w=-1$ on $c,d$. If they share a column, take $w=1$ on the three columns and $w=-1$ on the fourth.

In case (i) the signs stay for small $\varepsilon$. In case (ii) let $y'_i=N_{ic}-N_{id}$, so $\ell=\varepsilon L(x',y')$ with $x'\to x$. If for example $x_1=x_2$, $x_3=x_4$ and $g=x_3-x_1$, then
$$L(x,y')=\bigl(g(y_4'-y_3'),\,-g(y_4'-y_3'),\,g(y_1'-y_2'),\,-g(y_1'-y_2')\bigr).$$
The numbers $y_i'$ are different, because different pairs of different powers of $2$ have different sums. So there are two entries of each sign, also for small $\varepsilon$.

<!-- scene: For four and four -->

### Lemma | Four and four

Every order of size $4$ is good.

#### Proof
Write $ij$ for the pair $(i,j)$. Two pairs are *in line* if they share the row or the column. We look at the largest and the smallest pairs, choose a matrix $W$ and apply Lemma 4. Entries of $W$ that are not named are $0$, and $L$ is given up to a positive factor. Renaming, transposing and reversing the order are allowed.

*The two largest are in line, or the third largest is in line with one of them.* Let $W=1$ on these two or three pairs. Up to symmetry there are three cases, all of kind (ii) with $y=0$:
$$\begin{array}{c|c|c}
W=1\text{ on}&\text{lines compared}&x\\\hline
11,12&\text{rows }(1,2),(3,4)&1,1,0,0\\
11,12,21&\text{columns }(1,3),(4,3)&1,1,0,0\\
11,12,23&\text{rows }(1,3),(4,3)&1,1,0,0
\end{array}$$

*The same for the smallest.* Reverse the order.

*Otherwise* no two of the three largest are in line, and no two of the three smallest. Rename so that the three largest are $11,22,33$, and let $W=1$ there. Up to symmetry there are eight sets of three smallest pairs. For seven of them let $W=-1$ on the set:
$$\begin{array}{c|c|c}
W=-1\text{ on}&\text{lines compared}&L\\\hline
12,21,34&\text{rows }(1,2),(3,4)&-1,-1,1,1\\
12,21,44&\text{columns }(1,3),(2,4)&1,3,-2,-2\\
12,23,34&\text{columns }(1,2),(1,4)&-1,-2,1,2\\
12,23,44&\text{columns }(1,3),(2,4)&-1,3,2,-4\\
12,24,41&\text{columns }(1,2),(3,4)&-1,-3,3,1\\
12,24,43&\text{columns }(1,2),(3,4)&-2,-4,5,1\\
12,34,43&\text{columns }(1,2),(3,4)&-1,-2,1,2
\end{array}$$
The eighth set is $12,23,31$. Here we also use the fourth smallest pair, which has three places up to symmetry. Let $W=-1$ on the four smallest pairs and $W=g$ on $11,22,33$:
$$\begin{array}{c|c|c|c}
\text{fourth}&g&\text{lines compared}&L\\\hline
13&0&\text{columns }(1,2),(3,4)&-1,1,-1,1\\
14&1&\text{rows }(1,4),(2,3)&-1,5,2,-6\\
44&0&\text{columns }(1,2),(3,4)&-1,1,-1,1
\end{array}$$
These thirteen cases cover all orders of size $4$.

<!-- scene: So every size -->

### Part | The two smallest sizes

### Lemma | Two and two

Every order of size $2$ is realizable on a line.

#### Proof
Rename so that $11$ is the smallest pair, and transpose if necessary so that $12\prec21$. Then $22$ has three places.
$$\begin{array}{c|c|c}
\text{order}&\blue{p_1},\blue{p_2}&\gold{q_1},\gold{q_2}\\\hline
11\prec22\prec12\prec21&0,3&0,2\\
11\prec12\prec22\prec21&0,3&0,1\\
11\prec12\prec21\prec22&1,3&1,0
\end{array}$$
In each case the four distances are $0,1,2,3$ in the order that is asked for. Two points coincide here, and Lemma 10 moves them apart.

### Lemma | Opposite corners

Let $n=3$. Suppose that in some two rows and two columns, the largest and the smallest of the four pairs lie opposite each other. Then the order is realizable in the plane.

#### Proof
Rename so that $11$ is the largest and $22$ the smallest of $11,12,21,22$. Take a matrix $M$ with the order. Since $M_{12}+M_{21}-M_{22}$ is larger than $M_{12}$ and $M_{21}$, we can stretch the numbers above $\max(M_{12},M_{21})$ so that $M_{11}$ becomes $M_{12}+M_{21}-M_{22}$. The order stays, and now $M_{11}+M_{22}=M_{12}+M_{21}$.

Let $u=(1,1,-1)$, $P_i=(u_i,0)$ and $Q_j=(0,u_j)$. Then $|P_i-Q_j|^2=2$. With
$$\begin{aligned}A&=(M_{11},M_{21},0),&B&=(M_{13},M_{23},M_{33}),\\C&=(0,M_{12}-M_{11},0),&D&=(M_{31},M_{32},0)\end{aligned}$$
put $P_i'=\tfrac12\bigl(u_i(A_i+B_i),\,B_i-A_i\bigr)$ and $Q_j'=\tfrac12\bigl(D_j-C_j,\,u_j(C_j+D_j)\bigr)$. The product $\langle P_i-Q_j,P_i'-Q_j'\rangle$ is $A_i$ or $B_i$, for $u_j=1$ or $-1$, plus $C_j$ or $D_j$, for $u_i=1$ or $-1$. In all nine cells this is $M_{ij}$. Lemma 1 finishes the proof.

### Lemma | Triangle

Let $n=3$ and let $W$ be a matrix such that $(i,j)\prec(k,l)$ implies $W_{ij}\le W_{kl}$. Let $v(W)$ be the cross product of column $2$ minus column $1$ and column $3$ minus column $1$. If each $|v_i|$ is less than the sum of the other two, then the order is realizable in the plane.

#### Proof
This is the case $n=3$ of the criterion in the [earlier proof](https://projectdiderot.com/papers/f5c51bac-07d1-4e1f-b9c0-6a3b1c949899) posted on Diderot.

Let $M$ have the order. For small $\varepsilon>0$ the matrix $N=W+\varepsilon M$ has it too, and $(a,b,c)=v(N)$ still has the property. So $|a|,|b|,|c|$ are the sides of a triangle, and there are unit vectors in the plane with
$$aP_1+bP_2+cP_3=0,$$
where $P_1$ and $P_2$ are not parallel. Since $v(N)$ is orthogonal to the differences of the columns, $g=aN_{1j}+bN_{2j}+cN_{3j}$ does not depend on $j$.

Let $Q_j=0$, $P_1'=P_2'=0$, $P_3'=\frac gcP_3$, and let $Q_j'$ be the vector with $-\langle P_1,Q_j'\rangle=N_{1j}$ and $-\langle P_2,Q_j'\rangle=N_{2j}$. Then $|P_i-Q_j|=1$. Rows $1$ and $2$ of Lemma 1 hold by choice. In row $3$,
$$\frac gc-\langle P_3,Q_j'\rangle=\frac{g+\langle aP_1+bP_2,Q_j'\rangle}c=\frac{g-aN_{1j}-bN_{2j}}c=N_{3j}.$$
Lemma 1 finishes the proof.

### Lemma | Three and three

Every order of size $3$ is realizable in the plane.

#### Proof
If some two rows and two columns are as in Lemma 7, we are done. Otherwise, after renaming and perhaps transposing, Lemma 8 applies with one of these four matrices:
$$\begin{array}{c|cccc}
W&\begin{pmatrix}0&0&1\\0&1&0\\0&1&1\end{pmatrix}&\begin{pmatrix}0&0&1\\0&1&1\\1&0&1\end{pmatrix}&\begin{pmatrix}0&0&1\\0&3&1\\1&3&1\end{pmatrix}&\begin{pmatrix}0&0&1\\0&3&1\\3&1&1\end{pmatrix}\\\\
|v(W)|&1,1,1&1,1,1&2,2,3&4,2,3
\end{array}$$
This is a finite check. Of the $9!$ orders, $2304$ are not covered by Lemma 7. Up to renaming and transposing these are only $32$ orders, and each of them fits one of the four matrices. The Lean proof uses the same two lemmas but goes through the cases in a longer search.

### Part | Finishing the proof

### Lemma | General position

If an order is realizable in $\mathbb R^{n-1}$, it is realizable there by $2n$ points such that no $n$ of them lie on one hyperplane and all distances between any two of them are different.

#### Proof
Let $x_1,\dots,x_{2n}$ be the points $\blue{p_i},\gold{q_j}$ in any sequence. Let $y_s=(v,v^2,\dots,v^{n-1})$ with $v=2^s$, and move each point toward $y_s$: $x_s(t)=x_s+t\,(y_s-x_s)$. Both conditions say that finitely many polynomials in $t$ are not $0$. We check this at $t=1$, where $x_s(1)=y_s$.

- *Hyperplanes.* For $n$ points take the determinant with rows $(1,x_s(t))$. At $t=1$ it is a Vandermonde determinant of different numbers, so it is not $0$.
- *Distances.* For two pairs of points take the difference of the squared distances. At $t=1$ all distances are different. Indeed, $|y_s-y_r|$ for $r<s$ grows when $r$ gets smaller, and it is always less than $|y_s|$. And for $s'>s$ every coordinate of $y_{s'}-y_r$ with $r<s'$ is at least as large as that of $y_s$.

So all but finitely many $t$ satisfy both conditions. For small $t>0$ the order of the distances $|\blue{p_i}-\gold{q_j}|$ is unchanged.

<!-- scene: Too few -->

### Lemma | No fewer dimensions

Count rows and columns in a circle, so $n+1$ means $1$. Take an order with $(i,j)\prec(i+1,j)$ whenever $i+1\ne j$. It is not realizable in $\mathbb R^m$ if $m\le n-2$.

#### Proof
Such an order exists: in column $j$ go once around from $(j,j)$ to $(j-1,j)$, and take the columns one after the other. This order and the statement are due to Almendra-Hernández and Martínez-Sandoval. Their proof uses Helly's theorem. The proof below is different.

Suppose points in $\mathbb R^m$ realize it. Let $D_{ij}=|\blue{p_i}-\gold{q_j}|^2$ and $A_{ij}=D_{i+1,j}-D_{ij}$. Then $A_{ij}>0$ if $i+1\ne j$, and $\sum_iA_{ij}=0$ for every $j$.

As $n>m+1$, there are numbers $\mu_j$, not all $0$, with $\sum_j\mu_j=0$ and $\sum_j\mu_j\gold{q_j}=0$. Then $\sum_j\mu_jD_{ij}=\sum_j\mu_j|\gold{q_j}|^2$ is the same for all $i$, so $\sum_j\mu_jA_{ij}=0$ for every $i$. Let $s_j=1$ if $\mu_j>0$ and $s_j=-1$ otherwise. By the two zero sums,
$$T=\sum_{i,j}\mu_j\,(s_{i+1}-s_j)\,A_{ij}=0.$$
But no term is positive. For $i+1=j$ it is $0$. Otherwise $A_{ij}>0$, and $\mu_j(s_{i+1}-s_j)\le0$ by the choice of $s_j$. And one term is negative: take $j$ with $\mu_j>0$ and $i$ with $\mu_{i+1}<0$. So $T<0$, a contradiction.

<!-- scene: Any ranking of -->

### Conclusion

For $n=2$ and $n=3$ use Lemmas 6 and 9. By Lemma 5 all orders of size $4$ are good, by induction with Lemma 3 all orders of every size $n\ge4$ are good, and by Lemma 2 they are realizable in $\mathbb R^{\gold{n-1}}$. Lemma 10 adds the two extra properties, and Lemma 11 shows that no smaller dimension is enough for all orders.
