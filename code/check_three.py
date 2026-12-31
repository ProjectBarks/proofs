# Copyright 2026 Brandon Barker. Licensed under the Apache License, Version 2.0; see LICENSE.
"""Exact version of the finite search for n = 3, written from the description in PROOF.md, section 8.
The Lean proof does not depend on this script."""
from itertools import permutations
from collections import Counter
CELLS = [(i, j) for i in range(3) for j in range(3)]
MIN = [((i, j), (i, l), (k, j), (k, l)) for i in range(3) for k in range(3) for j in range(3) for l in range(3) if i != k and j != l]
def opposite(seq):
    R = {c: seq.index(c) if c in seq else 9 for c in CELLS}
    return any(R[a] < R[b] < R[d] and R[a] < R[c] < R[d] for a, b, c, d in MIN)
def tri(W):
    u, v = [W[i][0] - W[i][1] for i in range(3)], [W[i][0] - W[i][2] for i in range(3)]
    L = [abs(u[1]*v[2]-u[2]*v[1]), abs(u[2]*v[0]-u[0]*v[2]), abs(u[0]*v[1]-u[1]*v[0])]
    return 2 * max(L) < sum(L)
def weights(seq):
    n, kinds = len(seq), set()
    for s in range(n):
        for x in (1, 2):
            W = [[(x if (i, j) in seq[:s] else 0) + (1 if (i, j) in seq else 0) for j in range(3)] for i in range(3)]
            if tri(W): kinds.add("W")
            if tri([list(r) for r in zip(*W)]): kinds.add("W transposed")
    return {0: None, 1: "only " + min(kinds, default=""), 2: "W and W transposed"}[len(kinds)]
cnt, depth = Counter(), Counter()
def go(seq):
    cnt["nodes"] += 1
    if opposite(seq): cnt["opposite"] += 1; depth[len(seq)] += 1; return True
    if len(seq) > 2 and (w := weights(seq)): cnt[w] += 1; depth[len(seq)] += 1; return True
    if len(seq) == 9: print("OPEN", seq); return False
    return all([go(seq + [c]) for c in CELLS if c not in seq])
print("all closed:", go([(0, 0)]), dict(cnt), "leaves by number of known cells:", dict(sorted(depth.items())))
full = sum(not opposite([(0, 0), *p]) for p in permutations(CELLS[1:]))
print("orders without such a minor:", 9 * full)
