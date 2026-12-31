# Realizable distance orders for balanced complete bipartite graphs

A Lean 4 proof that, for every $n \ge 2$, every total order on the $n^2$ distances between two groups of $n$ points is realized by some placement in $\mathbb{R}^{n-1}$, and that no smaller dimension suffices: $R(K_{n,n}) = n-1$.

## Abstract

Let $G$ be a graph. An injective placement of its vertices in $\mathbb{R}^d$ with pairwise distinct edge lengths orders the edges by length. Following [3], $R(G)$ is the least $d$ such that every total order on the edges of $G$ arises in this way. For the complete bipartite graph $K_{n,n}$ the edges are the pairs $(i,j)$ between two groups of points $p_1,\dots,p_n$ and $q_1,\dots,q_n$.

The question of which orders of distances can be realized in a given dimension has come up in several fields, as [3, Section 1.1] recounts. Shepard [6] studied it in nonmetric multidimensional scaling. Bilu and Linial [9] studied it for monotone embeddings of finite metric spaces, and their parameter $d(n,\ell_2)$ is $R(K_n)$. Ordinal embedding [10] uses distance comparisons to recover geometry. According to [3, Problem 6.3], the value of $R(K_n)$ is still open for $n \ge 7$.

Almendra-Hernández and Martínez-Sandoval [1] introduced the bipartite version in 2021, proved $n-1 \le R(K_{n,m}) \le n$ for $2 \le n \le m$, and asked which value is correct. Explaining why their argument for the complete graph could not be adapted directly to the bipartite case, they wrote: "The problem is that the naïve construction does not offer a way to compare the minimal distances obtained for constructions corresponding to different $q_i$'s" [1, p. 14]. In 2023 Maldonado, Raggi and Roldán-Pensado [2] proved $R(K_{n,m}) = n$ for $2 \le n < m$. On the balanced case they wrote: "An exhaustive computer analysis shows this to be true when $n\le 3$, but we have not been able to prove it for larger values of $n$" [2, p. 2]. In May 2024 they conjectured that $n-1$ suffices. In 2026 the question was listed again as Problem 6.4 of [3], which notes that for complete bipartite graphs the earlier papers "settle every case except the balanced one". With the present result and the published theorems, $R(K_{n,m})$ is known for all $n, m \ge 2$.

The proof starts from a configuration in which all distances between the groups are equal and moves the points slightly, so that the first-order changes of the squared distances follow the prescribed order. For $n \ge 4$ one group lies on a sphere and the other at two antipodal poles on the orthogonal axis. This works whenever some matrix in the given order, or its transpose, admits nonzero weights of sum zero, at least two of each sign, for which the weighted column sums take at most two values, one per pole. Every $4\times 4$ order admits such a matrix, which is checked on small integer matrices through the signs of $3\times 3$ minors. An induction that removes the row and column of the smallest entry extends this to all larger $n$. The cases $n=2$ and $n=3$ are handled directly. A further small perturbation gives general position and distinct distances. [PROOF.md](PROOF.md) describes the argument in detail.

## Question and result

| Question | Wording |
|---|---|
| **Problem 1** of Almendra-Hernández and Martínez-Sandoval [1], arXiv:2111.08895v2, Section 6, p. 14 | "For $n\geq 2$ an integer determine if the minimal dimension into which any linear order $B_{n,m}$ can be induced by the pairwise distances between two point collections in $\mathbb{R}^d$ is $\min(n,m)-1$ or $\min(n,m)$." |
| **Question and conjecture** of Maldonado, Raggi and Roldán-Pensado [2], arXiv:2304.05535v4, Section 1, p. 2, and last sentence of Section 5, p. 10 | "The question that remains is whether or not every order on $[n]\times [n]$ can be obtained by a pair of sets in $\mathbb{R}^{n-1}$." "Given this evidence, we conjecture that all permutations of $[d+1]\times[d+1]$ can be realized in $\mathbb{R}^d$." |
| **Problem 6.4** of Maldonado, Martínez-Sandoval, Raggi and Roldán-Pensado [3], arXiv:2608.15853v3, Section 6, p. 20 | "For $n\geq 4$, determine $R(K_{n,n})$." |

$B_{n,m}$ is the set of $n \times m$ pairs. In [2], $[n] = \{0,\dots,n-1\}$. Numbers of theorems, problems and pages refer to the arXiv versions cited.

| Statement proved | Lean theorem | How it was checked |
|---|---|---|
| For every $d \ge 1$, every strict total order on the $(d+1)\times(d+1)$ pairs is the order of the distances $\|p_i-q_j\|$ for points in $\mathbb{R}^d$, all $2d+2$ of which are together in general position: no $d+1$ of them lie on one hyperplane. | `RankedDistances.realizable_generalPosition` | Lean proof. The case checks for $d=2$ and $d=3$ ($n=3$ and $n=4$) run inside Lean's kernel. |
| The same, and in addition all pairwise distances among the $2d+2$ points are distinct, including those inside each group. | `RankedDistances.realizable_uniqueDistances` | Lean proof sharing the construction with the first and adding a perturbation step. |
| For every $n \ge 2$, $n-1$ is the least $m$ such that every strict total order on the $n\times n$ pairs is realized by $2n$ distinct points in $\mathbb{R}^m$. General position is not required. | `RankedDistances.isLeast_realizesAll` | Lean proof of both halves. The lower half reproves the published bound of [1]. |

All three theorems are checked together through `comparator.json`. `lake comparator` matches the proofs in `Solution.lean` against the statements in `Challenge.lean` and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `scripts/verify.sh --full` replays the proofs through Lean's kernel and every independent kernel bundled with Lean v4.37.1. `RankedDistances/Sanity.lean` relates the definitions to Mathlib's notions of affine independence and to the graph formulation of $R(G)$.

## Prior work

| Result | Source |
|---|---|
| $n-1 \le R(K_{n,m}) \le n$ for $2 \le n \le m$ | Almendra-Hernández and Martínez-Sandoval [1, Theorem 2], in the notation of [3, Section 1.1] |
| Lower bound: for $n \ge 3$ a cyclic order on the $n\times n$ pairs is not realizable in $\mathbb{R}^{n-2}$ | [1, Proposition 10], proved with Helly's theorem |
| Upper bound $n$ for every order, also with ties | [1, Proposition 13 and Corollary 14] |
| $R(K_{n,m}) = n$ for $2 \le n < m$ | Maldonado, Raggi and Roldán-Pensado [2, Section 1 and Theorem 2] |
| $R(K_{n,n}) \le n-1$ for $n \le 3$ | Exhaustive computer analysis reported in [2, Section 1]. For $n=3$, [2, Section 5] constructed a point set for each of the $9!$ orders |
| For $n=4$, each of $10{,}000$ random orders realized in $\mathbb{R}^3$ | Numerical search in [2, Section 5] |
| For $n=4$, at least $98.878\%$ of all orders realized in $\mathbb{R}^3$ | Wu and Peng [4], Theorem 1 |
| $R(G) \le 4a(G)$, where $a(G)$ is the arboricity of $G$ | [3, Remark 4.2], derived from Avdiukhin, Chatziafratis, Fischer and Yaroslavtsev [11] |

For the complete graph, every strict order on the distances among $n \ge 3$ points is realizable in $\mathbb{R}^{n-2}$, by a theorem of Guttman [7] for which Lingoes [8] gave a spectral proof and which [1, Proposition 9] proved again. Applied to $2n$ points this gives only dimension $2n-2$.

In December 2026 other authors worked on neighbouring problems of [3] about orders realizable on the real line: Tolmachev [12] on Problem 6.1 and a note in the repository blakestone-x/math [13] on Problems 6.1 and 6.2. Neither treats $K_{n,n}$.

## What is new and what was known

- **New, to our knowledge:** the upper bound $R(K_{n,n}) \le n-1$ for all orders and every $n \ge 4$, and with it the value $R(K_{n,n}) = n-1$ in that range. In the method, the induction from $n$ to $n+1$ and the case analysis covering every order for $n=4$.
- **Known:** the lower bound $R(K_{n,n}) \ge n-1$ is due to Almendra-Hernández and Martínez-Sandoval [1]. We use their cyclic order and replace their argument with Helly's theorem by an affine relation among the points and a sum of signs. The upper bound for $n \le 3$ was known from computer analysis [2].
- **Earlier presentation:** the proof and its Lean formalization were first made public in [5], an earlier presentation of the same work by the same project.

**Related methods.** The idea of perturbing a configuration with equal distances is not new. The upper bound $n$ in [1, Proposition 13] uses distances that differ only slightly from those of a regular simplex. On 1 December 2026 Wu and Peng [4] realized at least $98.878\%$ of the orders for $n=4$ in $\mathbb{R}^3$ with a similar method, and wrote that "the balanced case remains open". They too prescribe the first-order changes of the squared distances in a configuration with two poles and four points on a circle, and they too obtain points in general position with distinct distances among all eight points. Their criterion cuts the order into short and long edges and asks that four planar points, formed from differences of two disjoint pairs of rows of the resulting binary matrix, be in strictly convex position. This corresponds to the type II test with disjoint pairs in Section 6 of [PROOF.md](PROOF.md). What the present proof adds is the coverage of all orders and of every larger $n$, the induction from $n$ to $n+1$, and the case analysis that covers every order for $n=4$. The notes of the agents that found and formalized the present proof do not mention that preprint. A separate literature search in the same project found it after the first complete draft had been written.

The starting configuration, with points on a sphere and at two poles on an orthogonal axis, is of the kind known as a Lenz construction. Avdiukhin et al. [11], as described in [3, Remark 4.2], fix all squared norms and set the inner products along the edges according to their ranks. First-order expansions about equal-distance configurations also occur in de Leeuw's analysis of nonmetric unfolding [14, Section 3], which concerns separate rankings within each row. For dichotomous orders, which only divide the edges into short and long ones, Angelini et al. [15, Theorem 3], as reported in [4], realize every such division of the edges of $K_{4,4}$ in the plane.

## Novelty search

To our knowledge, no proof or disproof of the upper bound $R(K_{n,n}) \le n-1$ for all $n$ was public before this one. AI agents searched the literature on 29 December 2026 and again on 31 December 2026. Neither search found such a claim, and the second found no new partial result. The three source papers were still at the arXiv versions cited here, and [4] was still at its first version.

The search of 31 December covered arXiv, including 572 recent papers; Zenodo, including 838 records by Wu or Peng; Hexagon; the entries and public verification runs of the Palomar registry; alphaXiv, aiXiv, World Research State, Left to Solve, OpenCombGeo and more than a dozen other collections of AI-produced proofs; formal-conjectures and 226 public proof repositories; GitHub repositories, issues and pull requests, with two GitHub code searches; MathOverflow, OEIS and HAL; the citation indexes Crossref, OpenCitations, Semantic Scholar and zbMATH; the homepages of the authors of [1]–[3]; and the general web. The earlier search, comprising 126 queries and lookups after a first one of 66, also looked for the question under other names, such as multidimensional unfolding, ordinal embedding and Euclidean preferences.

The search cannot exclude unpublished or private work. Most scans read only titles and abstracts, and the coverage of older literature rests on the search of 29 December. On 31 December arXiv was indexed through the previous day and the newest entry in the Palomar registry was from 25 December. The site conjectures.io was unavailable, the lists of citing works in OpenAlex and a few other queries failed, and the GitHub repository of the authors of [4] was not public. The journal text of [2] could not be read, so that paper is cited from its arXiv version. The books of Coombs (*A Theory of Data*, 1964) and of Borg and Groenen (*Modern Multidimensional Scaling*, 2005) on multidimensional unfolding were not read directly.

## Scope

- The theorems concern **two groups of equal size**. Groups of unequal sizes were settled by others [1, 2] and are not formalized here.
- Only strict total orders are considered. For total preorders, which allow ties, the answer is $n$ [1, Theorem 2].
- Nothing is claimed about $R(K_n)$ or other graphs.

### Differences from the sources

- [2] asks that "$P$ and $Q$ are in general position" and explains the term for one set. The first two theorems require it for all $2d+2$ points jointly, which implies it for each group separately.
- That different pairs between the groups have different distances follows from the order being total.
- The abstract of [2] asks for distinct distances among all points of both groups. The second theorem covers this wider reading.
- Only the third theorem requires distinct points explicitly. In the others this follows from general position.
- The third theorem covers every $n \ge 2$, although Problem 6.4 asks only for $n \ge 4$.
- [1] allows repeated points within a group. The third theorem follows [3] and requires distinct points. The answer is the same, since the construction gives distinct points and the lower bound does not assume them.
- Namespaces and theorem names differ from those in [5]. The statements are otherwise unchanged.

## Layout

| Path | Content |
|---|---|
| `Challenge.lean` | The definitions and the three statements, importing only Mathlib |
| `Solution.lean` | The same theorems with their proofs |
| `comparator.json` | Configuration for `lake comparator` |
| `RankedDistances/Defs.lean` | The definitions used by the proof |
| `RankedDistances/Basic.lean` | Orders on the entries of a matrix |
| `RankedDistances/Construction.lean` | The first-order lemma and the construction |
| `RankedDistances/Step.lean` | The induction step |
| `RankedDistances/Four.lean` | The base case $n=4$ |
| `RankedDistances/Two.lean`, `Three.lean` | The cases $n=2$ and $n=3$ |
| `RankedDistances/Assembly.lean` | Every order is realizable |
| `RankedDistances/Perturbation.lean` | General position |
| `RankedDistances/AllDistances.lean` | General position and distinct distances |
| `RankedDistances/LowerBound.lean` | The lower bound |
| `RankedDistances/ExactDimension.lean` | Combining the two bounds |
| `RankedDistances/Sanity.lean` | Checks on the definitions; outside the compared theorems |
| `PROOF.md` | Account of the proof |
| `code/` | Python scripts that recompute the finite checks; the Lean proof does not depend on them |
| `formalization.yaml` | Metadata on provenance, automation and review |
| `scripts/verify.sh` | Build and verification script |
| `.github/workflows/` | Rebuild on push, and Palomar preflight on push to the branch `palomar-ranked-distances` |

## Building and verifying

The project uses Lean v4.37.1 and Mathlib at the tag `v4.37.1`. With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
```

To check the proofs against the statements (Linux, with `bubblewrap` and `python3`):

```sh
scripts/verify.sh          # Lean's kernel and the independent con-ron kernel
scripts/verify.sh --full   # every kernel bundled with Lean
```

The script confirms that all dependencies are at their pinned commits and ends with `VERIFIED`. The build needs about 5 GiB of memory and full verification about 6 GiB.

## AI disclosure and review

The proof and the formalization were produced autonomously by AI agents. On 29 December 2026, in a multi-agent proof search set up by Brandon Barker, one AI agent on Claude Opus 5.6 found the proof and wrote a first draft, which a second agent on the same model read twice. Later that day a team of five agents, a coordinating agent and four solvers, wrote the Lean formalization and the present written proof. The coordinator (Claude Opus 5.6) planned the Lean version and contributed the explicit construction, the induction step and the signed minors for $n=4$. Each solver wrote part of the Lean proof. Three solvers ran on Claude Opus 5.6 and one on Claude Fable 5.2, which wrote the first-order lemma, the construction and the geometric part of the lower bound.

A further AI agent, running on Grok, packaged this repository on 31 December 2026. It ported the three proofs from Lean v4.36.0 to v4.37.1, merged them, split the result into modules, renamed namespaces and theorems, assembled the sanity checks and wrote the documentation. No human mathematical contribution is claimed.

Separate AI reviewers running on Claude Opus 5.6 and Claude Fable 5.2 checked fidelity to the sources and novelty. Five independent AI auditors (two on Claude Opus 5.6 and one each on Claude Fable 5.2, Gemini 4 Neon and Grok) each examined one of fidelity, vacuity, soundness, generality and style, and all accepted all three proofs on 29 December 2026. They audited the proofs in their original form, before packaging. On 31 December 2026 one further AI agent on Grok checked this repository's citations, provenance and metadata against the sources. **No human expert has reviewed this work.**

## License

Copyright 2026 Brandon Barker. Apache License 2.0; see [LICENSE](LICENSE).

## References

1. V. H. Almendra-Hernández and L. Martínez-Sandoval. On prescribing total orders and preorders to pairwise distances of points in Euclidean space. *Comput. Geom.* 107 (2022), 101898. [doi:10.1016/j.comgeo.2022.101898](https://doi.org/10.1016/j.comgeo.2022.101898). Preprint, titled "On prescribing total preorders and linear orders to pairwise distances of points in Euclidean space": [arXiv:2111.08895v2](https://arxiv.org/abs/2111.08895v2).
2. G. L. Maldonado, M. Raggi and E. Roldán-Pensado. Total orders realizable as the distances between two sets of points. *Discrete Appl. Math.* 378 (2026), 755–761. [doi:10.1016/j.dam.2025.10.002](https://doi.org/10.1016/j.dam.2025.10.002), [arXiv:2304.05535v4](https://arxiv.org/abs/2304.05535v4).
3. G. L. Maldonado, L. Martínez-Sandoval, M. Raggi and E. Roldán-Pensado. Disconnected graphs and extremal bounds for realizable distance orders. 2026. [arXiv:2608.15853v3](https://arxiv.org/abs/2608.15853v3).
4. P. Wu and Q. Peng. A convexity criterion for distance orders of $K_{4,4}$ in three dimensions. Zenodo preprint, v1, 1 December 2026. [doi:10.5281/zenodo.24710694](https://doi.org/10.5281/zenodo.24710694).
5. Every ranking of distances, in one dimension less. ProjectBarks/proofs, 2026. [Earlier presentation of this work](https://github.com/ProjectBarks/proofs/tree/f84bfabdf99b46712a1ece534757f9043ac29ee8/proofs/geometry/ranked-distances).
6. R. N. Shepard. The analysis of proximities: multidimensional scaling with an unknown distance function. I. *Psychometrika* 27 (2) (1962), 125–140. [doi:10.1007/BF02289630](https://doi.org/10.1007/BF02289630).
7. L. Guttman. A general nonmetric technique for finding the smallest coordinate space for a configuration of points. *Psychometrika* 33 (4) (1968), 469–506. [doi:10.1007/BF02290164](https://doi.org/10.1007/BF02290164).
8. J. C. Lingoes. Some boundary conditions for a monotone analysis of symmetric matrices. *Psychometrika* 36 (2) (1971), 195–203. [doi:10.1007/BF02291398](https://doi.org/10.1007/BF02291398).
9. Y. Bilu and N. Linial. Monotone maps, sphericity and bounded second eigenvalue. *J. Combin. Theory Ser. B* 95 (2) (2005), 283–299. [doi:10.1016/j.jctb.2005.04.005](https://doi.org/10.1016/j.jctb.2005.04.005).
10. E. Arias-Castro. Some theory for ordinal embedding. *Bernoulli* 23 (3) (2017), 1663–1693. [doi:10.3150/15-BEJ792](https://doi.org/10.3150/15-BEJ792).
11. D. Avdiukhin, V. Chatziafratis, O. Fischer and G. Yaroslavtsev. Embedding dimension of contrastive learning and $k$-nearest neighbors. *Advances in Neural Information Processing Systems* 37 (2024). [doi:10.52202/079017-1309](https://doi.org/10.52202/079017-1309).
12. A. Tolmachev. A polynomial surplus for realizable distance orders on the line. OpenCombGeo, 2026. [Preprint](https://opencombgeo.github.io/preprints/realizable-distance-orders-line-surplus.pdf).
13. All distance orders on the line: adaptive rank balancing and near-square-root extremal gain. 2026. [blakestone-x/math](https://github.com/blakestone-x/math/tree/5a269bcdce2b78e66f9a46bdcee51fbb87b1f2bb/Geometry/Maldonado-Distance-Orders-Adaptive-Rank-Balancing-20261228).
14. J. de Leeuw. On degenerate nonmetric unfolding solutions. Technical report, Department of Data Theory, University of Leiden, 1983 (reissued 2007). [escholarship.org/uc/item/1p18b5dn](https://escholarship.org/uc/item/1p18b5dn).
15. P. Angelini, S. Cornelsen, C. Haase, M. Hoffmann, E. Katsanou, F. Montecchiani, R. Steiner and A. Symvonis. Geometric realizations of dichotomous ordinal graphs. *SoCG 2025*, LIPIcs 332 (2025), 9:1–9:16. [doi:10.4230/LIPIcs.SoCG.2025.9](https://doi.org/10.4230/LIPIcs.SoCG.2025.9). Cited through [4].

References [6]–[11] are cited as described in [3].
