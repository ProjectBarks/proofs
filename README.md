# Every bi-Perron number has a power that is a pseudo-Anosov stretch factor (Fried's conjecture)

A Lean 4 proof answering affirmatively David Fried's 1985 question whether every bi-Perron number has a power that is the stretch factor of a pseudo-Anosov homeomorphism.

## Abstract

Fried showed in 1985 [1] that the stretch factor of a pseudo-Anosov homeomorphism of a surface, which he called its expansion constant, is an algebraic unit $\beta>1$ whose Galois conjugates all lie in the closed annulus $\beta^{-1}\le|z|\le\beta$, with at most one on each boundary circle. He asked whether, conversely, every such $\beta$ has a power that is a stretch factor. Following Liechti and Pankau [2], such numbers are called *bi-Perron*: real algebraic units $\lambda>1$ such that every conjugate other than $\lambda$ itself and possibly one of $\pm\lambda^{-1}$ has modulus strictly between $\lambda^{-1}$ and $\lambda$. The two descriptions define the same numbers.

An affirmative answer became known as Fried's conjecture. Margalit restated the question in his problem list on mapping class groups [5], Lanneau and Liechti called it "a major challenge in the theory" [6], and it is described as open by Rafiqi [14] and, in December 2026, by Hillen, Loving and Wu [7].

We answer affirmatively. For every bi-Perron number $\lambda$ we construct an orientation-preserving pseudo-Anosov homeomorphism, with orientable invariant foliations, of a closed connected orientable surface of genus at least $2$, whose stretch factor is $\lambda$ itself, or $\lambda^2$ when $-\lambda^{-1}$ is conjugate to $\lambda$. The surface depends on $\lambda$. As a consequence, first obtained in earlier work from the same proof search [27], every real number field is the trace field $\mathbb{Q}(\alpha+\alpha^{-1})$ of some stretch factor $\alpha$. That work realized the numbers without a conjugate on the unit circle. The present proof covers all bi-Perron numbers by one construction, including those with both a conjugate on the unit circle and a conjugate outside $\mathbb{R}\cup S^1$.

The proof has a geometric half and an algebraic half joined by one eigenvalue equation. The surface is glued from parallelograms arranged in rows and columns, each closing up into a cylinder, in a cyclic pattern of $4m$ steps. The numbers of crossings between cylinders are recorded in a $2\times2$ matrix $M$ of Laurent polynomials with nonnegative integer coefficients. If a positive vector $p$ satisfies $M(x)p=M(x^{-1})^Tp=(x^m+x^{-m})p$, the sides of the parallelograms can be read off the left and right eigenvectors, and a homeomorphism that re-cuts a few cylinders, as Dehn twists would, and then shifts the pattern by one step is affine with derivative $\operatorname{diag}(x,x^{-1})$. For fixed $p$ the equation is linear in the crossing counts. Large exponents of both signs decouple each root from its inverse. An eigenvector whose entries cancel at all secondary roots admits strictly positive real coefficients, uniformly over the phases of the roots on the unit circle. The error from rounding to integers is removed down a ladder of scales and closed in a bounded piece of a lattice. The algebraic scheme comes from [27]; the eigenvalue equation, the use of both signs and the uniform control over phases are new here. [PROOF.md](PROOF.md) gives the argument in detail.

## Question and results

Fried's Problem 2 [1, pp. 543–544] reads:

> Suppose $\beta$ is an algebraic unit, $\beta>1$, all algebraic conjugates of $\beta$ lie in the annulus $A(\beta)=\{|z|\in[\beta^{-1},\beta]\}$ and at most one lies on either boundary. Is there a power $\beta^p$, $p=1,2,\dots$ that is the expansion constant of a pseudo-Anosov homeomorphism? An affirmative answer would solve the problem of which $\lambda$'s arise as growth rates of surface homeomorphisms.

Below, a number $x$ is *realized* (`Fried.Realizes x`) if it is the stretch factor of an orientation-preserving pseudo-Anosov homeomorphism, with orientable invariant foliations, of some closed connected orientable surface of genus at least $2$.

| Original question | Statement proved | Lean theorem |
|---|---|---|
| Fried [1], Problem 2, pp. 543–544, quoted above | **Corollary 3.** Every real $\beta$ satisfying Fried's hypothesis, stated in his wording, has a power $\beta^p$ with $p\ge1$ that is realized. | `Fried.fried_problem_two` |
| Liechti and Pankau [2], Section 1: "does every bi-Perron number have a power that arises as the stretch factor of a pseudo-Anosov homeomorphism?" | **Corollary 2.** Every bi-Perron number $\lambda$ has a power $\lambda^k$ with $k\ge1$ that is realized. | `Fried.exists_pow_realizes` |
| The same question. Liechti and Pankau [2, footnote 1] note a stronger form without powers | **Theorem 1.** For every bi-Perron number $\lambda$, the number $\mu$ is realized, where $\mu=\lambda^2$ if $-\lambda^{-1}$ is conjugate to $\lambda$ and $\mu=\lambda$ otherwise. | `Fried.realizes_mu` |
| Pankau [3], Theorem B, proves that every totally real number field has the form $\mathbb{Q}(\lambda+\lambda^{-1})$ for a stretch factor $\lambda$. [27, Corollary C] proves it for every real number field | **Corollary 4.** For every number field $K\subset\mathbb{R}$ there is a realized number $\alpha$ with $\mathbb{Q}(\alpha+\alpha^{-1})=K$. | `Fried.exists_realizes_traceField` |

The numbering is that of [PROOF.md](PROOF.md). All four theorems are checked together through `comparator-fried-conjecture.json`. `lake comparator` matches the proofs in `Solution.lean` against the statements in `Challenge.lean` and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. No theorem from the literature is assumed.

Fried's closing sentence rests on his reduction [1, Lemma 2] from growth rates of surface homeomorphisms to stretch factors. Neither that reduction nor his necessary condition [1, Theorem 1] is part of the formal proof.

## Prior work

| Result | Source |
|---|---|
| Every stretch factor satisfies the condition above | Fried [1, Theorem 1] |
| Every Salem number has a power that is a stretch factor | Pankau [3, Theorem A] |
| The same for every $\lambda$ for which $\lambda+\lambda^{-1}$ is totally real | Pankau's thesis [4, Theorem A] |
| The same whenever all conjugates lie in $\mathbb{R}\cup S^1$ | Liechti and Pankau [2, Theorem 1] |
| $\mu$ itself is realized whenever no conjugate lies on $S^1$, by a map having a power that arises from Penner's construction | [27, Theorem A] |
| Every totally real number field is a trace field | Pankau [3, Theorem B] |
| Every real number field is a trace field | [27, Corollary C] |
| Leading eigenvalues of certain matrices are stretch factors | Baik, Rafiqi and Wu [12, Theorem 4] |
| The largest roots of one family of reciprocal polynomials are stretch factors | Rafiqi [14, Proposition 1] |
| The minimal polynomial of every bi-Perron unit is placed inside the characteristic polynomial on homology of some pseudo-Anosov map, without control of the stretch factor | Do and Schmidt [13, Theorem 4, Remark 5] |
| Examples with a conjugate on $S^1$ and a conjugate outside $\mathbb{R}\cup S^1$ | Verberne [10, Section 1]; Dehornoy and Liechti [11, Theorem 6.6] |
| Realization by matrices, without a surface | Thurston [21, Theorems 11.4, 11.9]; Ackermann [22, Theorem 11] |
| Every weak Perron number is the stretch factor of an end-periodic map of an infinite-type surface | Hillen, Loving and Wu [7] |

The results of Pankau and of Liechti and Pankau use Thurston's construction [8], a product of two multitwists of the same sign, whose stretch factors have totally real trace field. Penner's construction, which composes twists of opposite signs, never produces a conjugate on $S^1$ [9, Proposition 2.3], and [27] shows that, up to powers, this is its only restriction on stretch factors. Numbers with both a conjugate on $S^1$ and a conjugate outside $\mathbb{R}\cup S^1$ are out of reach of both constructions. Kenyon claimed a proof in degree 3 in 2019 and withdrew it in 2020 [23].

## What is new and what was known

- **New, to our knowledge:** the general theorem for all bi-Perron numbers, which goes beyond the known cases to cover every number with both a conjugate on $S^1$ and a conjugate outside $\mathbb{R}\cup S^1$; the explicit exponent $1$, or $2$ when $-\lambda^{-1}$ is a conjugate, for those numbers and for the numbers with a conjugate on $S^1$ and all conjugates in $\mathbb{R}\cup S^1$, where [2] and [3] assert only that some power works; and a single construction for all cases, based on the eigenvalue equation $M(x)p=M(x^{-1})^Tp=(x^m+x^{-m})p$, in which each crossing contributes no diagonal term.
- **Known:** some power is realized when all conjugates lie in $\mathbb{R}\cup S^1$ [2, 3, 4]; $\mu$ itself is realized when no conjugate lies on $S^1$ [27, Theorem A]; and every real number field is a trace field, by [3] for totally real fields and by [27, Corollary C] in general. The present proof covers these cases by its own uniform construction and assumes none of their results. The algebraic argument behind Corollary 4 is that of [27]. A few auxiliary facts, such as [2, Lemma 4] on powers of Perron numbers, are reproved in `Fried/Core/Conjugates.lean`.

**Related methods.** Fried already obtained the stretch factors of other cross sections of a suspension flow from twisted homology on an abelian cover [1, Theorem 2, Propositions 2–4] and used this to produce examples [1, Sections 5–6]. McMullen introduced Teichmüller polynomials [15]. Sun [16], Hironaka [17] and Billet and Liechti [18] computed stretch factors across a fibred cone from multitwist data, Sun with Laurent polynomial intersection matrices, and Hironaka's families compose a map of bounded support with a shift on cyclic quotients of an infinite cyclic cover. This circle of ideas motivated the construction, which is carried out directly on one surface. The flat-surface form of Thurston's construction follows Leininger [19] and Pankau [3]. Prescribing an eigenvector goes back to Lind [20]. Boyle and Lind [24] express a vector shifted by a large power as a nonnegative integral combination of fixed generators, and Thurston [21, Lemma 11.6] rounds a real combination and absorbs the remainder in a reserve.

**Relation to [27].** That work was produced earlier in the same proof search. The algebraic half of the present proof follows its scheme: large exponents decouple a root from its inverse, a model eigenvector whose entries cancel at the secondary roots gives positive real coefficients, and the rounding error is removed down a ladder of scales and closed in a lattice. In [27], which uses Penner's construction, every shifted term of the equation also carries a diagonal term. The present construction, modelled on twists of the same sign, has no such term. Solving the resulting equation requires exponents of both signs and control of the coefficients uniformly over all phases of the roots on the unit circle. Both formalizations build the surface and the map directly, shaping the cells from two eigenvectors and re-cutting cylinders before a cyclic shift, and they share definitions and supporting Lean code. [27] also determines exactly which bi-Perron numbers arise, up to powers, from Penner's construction, a question not treated here.

## Novelty search

To our knowledge, no live proof or disproof of the general statement was public before this one. The partial result [27] comes from the same proof search. AI agents searched the literature on 30 and 31 December 2026 (UTC). The main search, with about 300 queries and lookups, covered arXiv, with about 65 full texts scanned; Zenodo, Hexagon, rStation, HAL, aiXiv, DataCite, Crossref and zbMATH; the Palomar registry; World Research State, Left to Solve and more than a dozen other indexes of AI-produced proofs; over 200 repositories of such proofs; GitHub issues, repositories and commits; MathOverflow; the works citing [1] and [2]; and the homepages of about fifteen authors working on the problem. It included other names for the question, such as the surface entropy conjecture, and for stretch factors, such as dilatation and expansion constant. A second search later on 31 December covered new arXiv versions of the sources, the math.GT and math.DS listings through 31 December, recent papers of the closest authors, and the same indexes and repositories. Hillen, Loving and Wu [7] wrote in December 2026, "This remains an open question despite some notable progress", and Rafiqi and Zeytin [25, Section 4.3] call it "still a deep problem". The question is also listed as partially solved in a public collection of open problems [26].

The search cannot exclude unpublished or private work. Rafiqi announced further work on arithmetic structures among surface homeomorphisms [14, Section 4.5], and Pankau's CV lists an unpublished project with Malestein and Tao on a new construction of pseudo-Anosov maps; no public text of either was found. Most bulk scans read only titles and abstracts. Some authors' homepages were unavailable or out of date, and in the second search the Left to Solve website was unreachable and some arXiv searches covered only papers submitted since 18 December.

## Scope

- **Squaring.** When $-\lambda^{-1}$ is conjugate to $\lambda$, only $\lambda^2$ is realized. Some authors state the question without powers; that form remains open in this case. For orientation-preserving maps a known obstruction makes squaring necessary there (see Section 2.4 of [PROOF.md](PROOF.md)); this obstruction is not formalized.
- **Size.** Each crossing is one cell of the surface and the crossing counts are of order roughly $\mu^{m/2}$, so the genus is enormous. No bound on it is given.
- **Fixed surfaces.** The surface depends on the number. Nothing is claimed about which stretch factors occur on a fixed surface or in fixed genus.
- **Orientation.** Only orientation-preserving maps are treated.
- **Route.** The surface and the map are built directly. The general theory of fibred cones is not formalized.

### Differences in form from Fried's wording

- Fried defines pseudo-Anosov maps through transverse measured foliations. Here they are affine automorphisms of flat surfaces with derivative $\pm\operatorname{diag}(x,x^{-1})$, whose horizontal and vertical lines are the two foliations. That such maps are pseudo-Anosov is classical [8, p. 430], [19, Theorem 3.1]. The passage between the two definitions is not formalized.
- Cone points with two prongs are allowed. They are regular points of both foliations.
- The conclusion is stronger than Fried asks: the surface is closed and of genus at least $2$, the map preserves orientation, and the foliations are orientable.
- Genus at least $2$ is certified by four independent classes in $H^1(S;\mathbb{Z})$.
- `FriedCondition` follows Fried's wording and `IsBiPerron` follows [2]. `Fried.isBiPerron_iff_fried` proves them equivalent.

Section 2 of [PROOF.md](PROOF.md) compares the statements clause by clause. `Fried/Sanity.lean` gives examples for both cases of $\mu$ and checks that the geometric definitions behave as intended.

## Layout

| Path | Content |
|---|---|
| `Challenge.lean` | The definitions and the four statements, importing only Mathlib |
| `Solution.lean` | The same theorems with their proofs |
| `comparator-fried-conjecture.json` | Configuration for `lake comparator` |
| `Fried/Defs/` | The definitions used by the proof |
| `Fried/Full/*.lean` | Shared vocabulary and the intermediate statements (`Base.lean`, `Geo.lean`, `GeoContracts.lean`) |
| `Fried/Full/Cover/` | The cyclic surface, its shift and its genus |
| `Fried/Full/Homology/` | Shapes of the cells from the eigenvectors |
| `Fried/Full/Twists/` | Re-cutting rows or columns |
| `Fried/Full/Roots/` | The roots of the reciprocal closure of the minimal polynomial |
| `Fried/Full/Span/`, `Fried/Full/Inverse/` | Spanning and uniformly bounded solutions at each scale |
| `Fried/Full/Choose/` | Choice of the eigenvector |
| `Fried/Full/Descent/`, `Fried/Full/Assemble/` | Rounding over scales and the integral solution |
| `Fried/Full/Final/` | Assembly of the main theorems |
| `Fried/Core/`, `Fried/Fields/` | Galois conjugates, bi-Perron numbers and the algebra behind Corollary 4 |
| `Fried/Surface/`, `Fried/Thurston/`, `Fried/Anosov/`, `Fried/Growth/`, `Fried/Final/` | Supporting library: surfaces glued from cells, flat structures, orientation, re-cutting |
| `Fried/Algebra.lean`, `Fried/Geometry.lean`, `Fried/GeoContracts.lean` | Further shared vocabulary and the model of a glued surface |
| `Fried/Sanity.lean`, `Fried/Full/Variants.lean` | Checks on the definitions and later variants; outside the compared targets |
| `PROOF.md` | Account of the proof |
| `formalization.yaml` | Metadata on provenance, automation and review |
| `scripts/verify.sh` | Build and verification script |
| `.github/workflows/` | Rebuild on push, and Palomar preflight on push to the branch `palomar-fried-conjecture` |

## Building and verifying

The project uses Lean v4.36.0 and Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
```

To check the proofs against the statements (Linux, with `bubblewrap` and `python3`):

```sh
scripts/verify.sh          # Lean's kernel and the independent con-ron kernel
scripts/verify.sh --full   # every kernel bundled with Lean
```

The script confirms that all dependencies are at their pinned commits and ends with `VERIFIED`. The build prints some warnings from the proof modules.

## AI disclosure and review

The proof was found and formalized autonomously by AI agents running on Grok on 30 and 31 December 2026 (UTC), in a multi-agent proof search set up by Brandon Barker. On 30 December one agent, in a group of four that explored different approaches to the problem, found an informal proof. It built on [27], earlier work in the same search on bi-Perron numbers without conjugates on the unit circle, from which come the cancelling model eigenvector, the descent over scales, the lattice closure and Corollary 4. On 31 December a team of ten agents wrote the Lean formalization: a coordinating agent fixed the shared definitions and assembled the final theorems, and the others each proved one part. They replaced the theory of fibred cones used in the informal proof by a direct construction. The supporting library outside `Fried/Full/` reuses code that another team of agents wrote in the same search while formalizing that earlier work.

Further agents then made orientation preservation explicit, restated Corollaries 2 and 4 with the same notion of realization as Theorem 1, added Corollary 3 and the checks on the definitions, and wrote the account of the proof. One more agent on Grok packaged this repository: it moved the definitions into `Challenge.lean`, renamed the main theorems, removed unused code and wrote this README and the metadata. No human mathematical contribution is claimed.

Separate AI reviewers checked fidelity and novelty. Five independent AI auditors examined fidelity, vacuity, soundness, generality and style, and all accepted the proof in its original form. A second group of five independent AI auditors checked Corollary 3 against Fried's wording, confirmed in Lean that the present statements imply the audited ones, and checked the account of the proof and its citations. One further AI agent checked this repository. **No human expert has reviewed this work.**

## License

Apache License 2.0; see [LICENSE](LICENSE).

## References

Numbers of theorems and sections refer to the arXiv versions where one is given. [PROOF.md](PROOF.md) has a fuller bibliography.

1. D. Fried. Growth rate of surface homeomorphisms and flow equivalence. *Ergodic Theory Dynam. Systems* 5 (1985), 539–563. [doi:10.1017/S0143385700003151](https://doi.org/10.1017/S0143385700003151).
2. L. Liechti and J. Pankau. The geometry of bi-Perron numbers with real or unimodular Galois conjugates. *Int. Math. Res. Not.* 2022, no. 23, 18526–18540. [arXiv:2009.03647v2](https://arxiv.org/abs/2009.03647v2).
3. J. Pankau. Salem number stretch factors and totally real fields arising from Thurston's construction. *Geom. Topol.* 24 (2020), 1695–1716. [arXiv:1711.06374v1](https://arxiv.org/abs/1711.06374v1).
4. J. Pankau. On stretch factors of pseudo-Anosov maps. Ph.D. thesis, University of California, Santa Barbara, 2018.
5. D. Margalit. Problems, questions, and conjectures about mapping class groups. *Proc. Sympos. Pure Math.* 102 (2019), 157–186. Question 10.3. [arXiv:1806.08773v1](https://arxiv.org/abs/1806.08773v1).
6. E. Lanneau and L. Liechti. Trace field degrees of Abelian differentials. *Comment. Math. Helv.* 99 (2024), 81–110. [arXiv:2202.05547v2](https://arxiv.org/abs/2202.05547v2).
7. P. Hillen, M. Loving and C. Wu. Every weak Perron number is an end-periodic stretch factor. 2026. [arXiv:2603.20491v2](https://arxiv.org/abs/2603.20491v2).
8. W. P. Thurston. On the geometry and dynamics of diffeomorphisms of surfaces. *Bull. Amer. Math. Soc.* 19 (1988), 417–431. [doi:10.1090/S0273-0979-1988-15685-6](https://doi.org/10.1090/S0273-0979-1988-15685-6).
9. H. Shin and B. Strenner. Pseudo-Anosov mapping classes not arising from Penner's construction. *Geom. Topol.* 19 (2015), 3645–3656. [arXiv:1410.6974v3](https://arxiv.org/abs/1410.6974v3).
10. Y. Verberne. A construction of pseudo-Anosov homeomorphisms using positive twists. *Algebr. Geom. Topol.* 23 (2023), 1601–1639. [arXiv:1907.05467v1](https://arxiv.org/abs/1907.05467v1).
11. P. Dehornoy and L. Liechti. Divide monodromies and antitwists on surfaces. 2019. [arXiv:1910.00851v1](https://arxiv.org/abs/1910.00851v1).
12. H. Baik, A. Rafiqi and C. Wu. Constructing pseudo-Anosov maps with given dilatations. *Geom. Dedicata* 180 (2016), 39–48. [arXiv:1411.1385v2](https://arxiv.org/abs/1411.1385v2).
13. H. T. Do and T. A. Schmidt. New infinite families of pseudo-Anosov maps with vanishing Sah–Arnoux–Fathi invariant. *J. Mod. Dyn.* 10 (2016), 541–561. [arXiv:1603.01665v1](https://arxiv.org/abs/1603.01665v1).
14. A. Rafiqi. A simple computation of Teichmüller polynomials from integer permutations. 2025. [arXiv:2505.06930v1](https://arxiv.org/abs/2505.06930v1).
15. C. T. McMullen. Polynomial invariants for fibered 3-manifolds and Teichmüller geodesics for foliations. *Ann. Sci. École Norm. Sup.* (4) 33 (2000), 519–560. [doi:10.1016/S0012-9593(00)00121-X](https://doi.org/10.1016/S0012-9593(00)00121-X).
16. H. Sun. A transcendental invariant of pseudo-Anosov maps. *J. Topol.* 8 (2015), 711–743. [arXiv:1209.2613v4](https://arxiv.org/abs/1209.2613v4).
17. E. Hironaka. Quotient families of mapping classes. 2012. [arXiv:1212.3197v4](https://arxiv.org/abs/1212.3197v4).
18. R. Billet and L. Liechti. Teichmüller polynomials of fibered alternating links. *Osaka J. Math.* 56 (2019), 787–806. [arXiv:1611.05685v2](https://arxiv.org/abs/1611.05685v2).
19. C. J. Leininger. On groups generated by two positive multi-twists: Teichmüller curves and Lehmer's number. *Geom. Topol.* 8 (2004), 1301–1359. [doi:10.2140/gt.2004.8.1301](https://doi.org/10.2140/gt.2004.8.1301).
20. D. A. Lind. The entropies of topological Markov shifts and a related class of algebraic integers. *Ergodic Theory Dynam. Systems* 4 (1984), 283–300.
21. W. P. Thurston. Entropy in dimension one. In *Frontiers in Complex Dynamics*, Princeton Math. Ser. 51 (2014), 339–384. [arXiv:1402.2008v1](https://arxiv.org/abs/1402.2008v1).
22. R. Ackermann. Achievable spectral radii of symplectic Perron–Frobenius matrices. *New York J. Math.* 17 (2011), 683–697. [arXiv:1104.2642v1](https://arxiv.org/abs/1104.2642v1).
23. R. Kenyon. Pseudo-Anosov mappings and toral automorphisms. 2019, withdrawn 2020. [arXiv:1912.09385](https://arxiv.org/abs/1912.09385).
24. M. Boyle and D. Lind. Small polynomial matrix presentations of non-negative matrices. *Linear Algebra Appl.* 355 (2002), 49–70.
25. A. Rafiqi and A. Zeytin. Thurston's legacy at the interface of surface dynamics, train tracks, and arithmetic. 2026. [arXiv:2610.13347v1](https://arxiv.org/abs/2610.13347v1).
26. Problem 823, Can every bi-Perron unit occur as a surface stretch factor after taking a power? [MColbrook/AIM](https://github.com/MColbrook/AIM/blob/29860350ae22fb3bd104cc0ba0c1051a9219b537/problems/823-can-every-bi-perron-unit-occur-as-a-surface-stretch-factor-after-taking-a-power.md).
27. Every bi-Perron number without unimodular conjugates is, up to a power, a stretch factor from Penner's construction. Lean formalization produced by AI agents in the same proof search, with an account of the proof in its PROOF.md. [Repository at a fixed commit](https://github.com/ProjectBarks/proofs/tree/c05634489e0ab9433d3d0b0082480a26e466ea83).
