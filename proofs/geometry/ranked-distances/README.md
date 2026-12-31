# Every ranking of distances, in one dimension less

Lean proof · Statement proved · Likely new · Geometry · [Open in the gallery](https://projectbarks.github.io/proofs/ranked-distances/) · [All proofs](../../../README.md)

## Question

Take two groups of $n$ points each and consider only the distances between the groups. What is the least dimension in which every ranking of these distances can occur? Víctor Almendra-Hernández and Leonardo Martínez-Sandoval proved that it is either $n-1$ or $n$ and asked which one. Their paper appeared in 2022.

In 2023 Gerardo Maldonado, Miguel Raggi and Edgardo Roldán-Pensado settled all cases in which the two groups have different sizes. They left equal sizes open and, in a May 2024 revision, conjectured that $n-1$ is always enough. A computer search had confirmed this for $n=3$. In 2026 the question was still listed as open for every $n\ge4$. Are $n-1$ dimensions always enough?

**Source:** Maldonado, Raggi and Roldán-Pensado, [Total orders realizable as the distances between two sets of points](https://arxiv.org/abs/2304.05535), last sentence of Section 5. Also Problem 6.4 of a [2026 paper](https://arxiv.org/abs/2608.15853) by these authors and Martínez-Sandoval

## Result

Yes. Take two groups of $n\ge2$ points and rank all $n^2$ distances from one group to the other in any way you like. Some placement of the points in ${n-1}$ dimensions has exactly this ranking. It was already known that some rankings need at least $n-1$ dimensions, so this is the exact answer.

### Why it matters

It settles the one case left open for complete bipartite graphs: together with published theorems, the dimension needed for all rankings of the distances between n and m points is now known for all n and m. Such rankings are the data used in multidimensional scaling and ordinal embedding.

## How it was checked

**AI audit only**. Three Lean 4 proofs, one for each row of the table, all passed an audit by five AI reviewers. For three points per group this page lists fewer cases than the Lean proof. A separate program checked that list.

| Statement proved | How it was checked |
|---|---|
| (i) For every $n\ge2$, every total order on the $n\times n$ pairs is the order of the distances $\|p_i-q_j\|$ for some points $p_1,\dots,p_n,q_1,\dots,q_n$ in $\mathbb R^{n-1}$, no $n$ of which lie on one hyperplane. | Lean 4 proof, replayed by 5 independent checkers. For $n=3$ the Lean proof uses a longer case search than the one shown on this page. |
| (ii) The same holds with the further requirement that all distances among the $2n$ points are different, including those within each group. | Separate Lean 4 proof, replayed by 5 independent checkers. |
| (iii) For every $n\ge2$, $n-1$ is the least dimension in which every such order is realized by $2n$ distinct points, that is, $R(K_{n,n})=n-1$. | Separate Lean 4 proof, replayed by 5 independent checkers. The lower bound, first proved by Almendra-Hernández and Martínez-Sandoval, is proved again in Lean. This statement asks only for distinct points, without the hyperplane condition. |

**Earlier work:** No earlier proof found as of December 29, 2026. [Almendra-Hernández and Martínez-Sandoval](https://arxiv.org/abs/2111.08895) proved that fewer than $n-1$ dimensions are not enough (posted 2021, published 2022). For $n=4$, [Wu and Peng](https://zenodo.org/records/24710694) realized at least 98.8% of all rankings on December 1, 2026, using a similar method of small moves from points on a circle and at two poles. They called the question still open.

**Key sources read in full:**

- V. H. Almendra-Hernández and L. Martínez-Sandoval, [On prescribing total preorders and linear orders to pairwise distances of points in Euclidean space](https://arxiv.org/abs/2111.08895v2), arXiv:2111.08895 (2021); published in Computational Geometry 107 (2022), 101898
- G. L. Maldonado, M. Raggi and E. Roldán-Pensado, [Total orders realizable as the distances between two sets of points](https://arxiv.org/abs/2304.05535v4), Discrete Applied Mathematics 378 (2026), 755–761; arXiv:2304.05535
- G. L. Maldonado, L. Martínez-Sandoval, M. Raggi and E. Roldán-Pensado, [Disconnected graphs and extremal bounds for realizable distance orders](https://arxiv.org/abs/2608.15853v3), arXiv:2608.15853 (2026)

## Files

- [proof.md](proof.md): the written proof
- Lean proof: [statement](lean/Challenge.lean), [proof](lean/Solution.lean)
- Further Lean proof (all distances): [statement](lean/companions/all-distances/Challenge.lean), [proof](lean/companions/all-distances/Solution.lean), [written version](lean/companions/all-distances/proof.md)
- Further Lean proof (exact dimension): [statement](lean/companions/exact-dimension/Challenge.lean), [proof](lean/companions/exact-dimension/Solution.lean), [written version](lean/companions/exact-dimension/proof.md)
- [code](code): scripts and data cited in the proof
- [gallery](gallery): the gallery entry and the record of its checks
