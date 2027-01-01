# Widom factors are bounded on every plane continuum

A Lean 4 proof that one absolute constant bounds the Widom factors of every compact connected set in the complex plane at every degree. This answers a question Pommerenke posed in 1970.

## Abstract

For a compact set $K\subset\mathbb C$ let $t_n(K)$ be the infimum of $\sup_K|p|$ over monic complex polynomials $p$ of degree $n$, and let $\operatorname{cap}(K)$ be the logarithmic capacity of $K$. The ratio $W_n(K)=t_n(K)/\operatorname{cap}(K)^n$ is the $n$-th Widom factor of $K$. It is always at least $1$, and $W_n(K)^{1/n}\to1$ [Ra95, §5.5], [Ru24, §3.3].

At an Oberwolfach meeting in February 1970 Pommerenke asked for a plane continuum on which $W_n$ is unbounded, and remarked that a proof that none exists would be preferable [Po71, Problem 4.4]. Boundedness was known for several classes of sets with controlled boundaries, and Andrievskii proved $W_n(K)=O(\log n)$ for general continua [An17].

The theorem proved here gives an absolute constant $C$ such that $W_n(K)\le C$ for every compact connected $K\subset\mathbb C$ with more than one point and every integer $n\ge1$. No regularity of the boundary is assumed. The constant is unspecified and very large.

The proof starts from Andrievskii's reduction to the error of a localized polynomial kernel along a level line of the Green function near height $1/n$ [An17]. Through duality it bounds $\log t_n(K)$ by the *mean* over that level line of the logarithm of a weighted Cauchy transform, following a pattern of Widom [Wi69]. It then suffices to find a positive weight on the level line whose mean is bounded and such that the kernel error divided by the weight has a uniformly bounded integral. Such a weight is built from a smoothed equilibrium measure over dyadic scales. The two estimates for it rest on an area packing bound for the level line and on the power growth of the maximum of the Green function on concentric discs.

In Lean, $K$ is enclosed in a connected polynomial lemniscate with an explicit exterior map, and every ingredient, including Koebe's theorems and the equality of capacity and transfinite diameter, is proved. [PROOF.md](PROOF.md) describes the Lean development and reproduces the informal proof. The informal proof also shows that the Widom factors of every compact plane set of positive capacity with finitely many components are bounded; that extension is outside Lean.

## Question and result

| Original question | Statement proved | Lean name |
|---|---|---|
| Pommerenke [Po71, Problem 4.4, p. 4], reprinted in [Po72, Problem 4.4, p. 365]: for a plane continuum $E$ with $\operatorname{cap}E=1$, give an example for which the Chebyshev minima $M_n$ are unbounded, with the remark that "The proof of the non-existence of such an example would be preferable, of course." | There is an absolute constant $C$ such that every compact connected $K\subset\mathbb C$ with more than one point has $\operatorname{cap}(K)>0$ and $W_n(K)\le C$ for all $n\ge1$. | `WidomContinuum.widom_bounded` |
| Rubin [Ru24, Problem 5.1, p. 52]: "Let $E\subset\mathbb C$ be a compact connected set with positive logarithmic capacity. Is the sequence $\{W_n(E)\}_{n=1}^\infty$ bounded?" The same question appears in [An17, §1] and [CSZ20, §5]. | Yes, with one constant for all such sets. | `WidomContinuum.widom_bounded` |
| Rubin [Ru24, Problem 5.2, p. 53]: is there a constant $C\ge4$ with $W_n(E)\le C\exp(\mathrm{PW}(E))$ for every compact regular Parreau–Widom set $E\subset\mathbb C$? | Only the case of connected $E$, where $\mathrm{PW}(E)=0$ [CSZ22, §3]. The general case remains open. | `WidomContinuum.widom_bounded` |
| Christiansen, Simon and Zinchenko [CSZ22, Open Problem 3.1]: is there a compact set in $\mathbb C$ with finitely many components whose Widom factors are unbounded? | No (Theorem 2 of the informal proof). | On paper only |

## Prior work

**The question.** Pommerenke proposed Problem 4.4 at Oberwolfach in February 1970 and compiled it in the list printed in 1971 [Po71]. The 1972 reprint [Po72] reports that D. Wrase had shown that an example constructed by Clunie [Cl59] has the required property. This claim was apparently never published. Andrievskii [An17, §1] and Alpan [Al16] could not find a proof, and Rubin [Ru24, §3.4] writes that Andrievskii's result shows that the example does not provide the counterexample. Alpan conjectured unboundedness for the Julia set of $z^2+1/4$ [Al16, Conjecture 1]. Christiansen, Simon and Zinchenko revived the question, called it "one of the most important open questions in the theory of Chebyshev polynomials" and suggested candidate counterexamples with rough or inaccessible boundaries [CSZ20, §5]. They extended it to finitely many components [CSZ22, Open Problem 3.1]. Rubin's survey [Ru24] frames the question and opens its list of problems with it. Lahiry [La26] and Bayraktar [Ba26] still treat it as open in 2026.

**Known cases.** Boundedness is known for smooth curves and arcs by Widom [Wi69] and Totik [To14, Theorem 1.3]; for convex sets, with $W_n\le2$, by Kövari and Pommerenke [KP67] (see [Ru24, Theorem 3.7]); for piecewise Dini-smooth boundaries without external cusps by Totik and Varga [TV15, Theorem 2.1]; for quasismooth boundaries by Andrievskii [An16, Theorem 2]; for quasiconformal arcs and quasidisks [An17, Theorem 2] and for piecewise quasiconformal boundaries whose exteriors are John domains [An17, Theorem 4] by Andrievskii; and for quasidisks, even with all zeros on the set, by Andrievskii and Nazarov [AN19]. On the real line Christiansen, Simon and Zinchenko proved $W_n\le2\exp(\mathrm{PW})$ for regular Parreau–Widom sets [CSZ17, Theorem 1.4]. For an arbitrary finite union of continua Andrievskii proved $W_n=O(\log n)$ [An17, Theorem 1]. On symmetric stars Widom factors approach $4$ [CER23], [Ru24, (104)].

**Method.** The reduction to a localized kernel on a level line and the passage to several components by polynomial cutoffs are due to Andrievskii [An17, §§2–3]. Polynomial kernels of this type go back to Dzyadyk [Dz77] and local distortion estimates of the kind used to Belyi [Be77]; see Andrievskii and Blatt [AB02]. Duality for Chebyshev polynomials goes back to Rivlin and Shapiro [RS61]. Widom [Wi69, §§3, 5, 8] introduced modified and weighted Faber polynomials and the associated duality, removed a weight through its outer function, whose value at infinity is the geometric mean of the weight, and obtained a bound by a sum of Green values by cancelling the critical points in the dual function. The present argument follows this pattern. Andrievskii already inserted Green factors of Widom's type into the integral to which he applies his kernel [An17, (2.1)–(2.2)]. Weighted Faber polynomials are also used in [MRW25] and [BERW26].

## What is new and what was known

**Known.**

- Boundedness of the Widom factors for the classes listed above, and the bound $O(\log n)$ for general continua.
- The reduction to a localized kernel on a level line, polynomial cutoffs across components, Dzyadyk-type kernels and distortion estimates.
- Duality for the Chebyshev problem, and Widom's use of outer weights, geometric means and sums of Green values. Inserting an outer weight into a Faber integral is classical.

**New, to our knowledge.**

- The Widom factors of every plane continuum are bounded, by one absolute constant independent of the set and the degree.
- In method, only two things: combining the geometric mean over the level line (through duality or an outer weight) with the error of Andrievskii's localized kernel, and the multiscale weight together with its two estimates (Proposition 9 in [PROOF.md](PROOF.md)).
- On paper only, boundedness for every compact plane set of positive capacity with finitely many components.

## Novelty search

To our knowledge no earlier proof or credible disproof of this statement has been published. The only contrary claim found is Wrase's unpublished one, discussed above.

**Dates and coverage.** The searches were made on 31 December 2026 (US Eastern time): two broad searches with 242 and 281 queries, a GitHub code search, and a final refresh with 34 queries. They covered arXiv through 31 December 2026, Semantic Scholar citations, Crossref, zbMATH, DataCite, Zenodo, Hexagon, the Palomar registry, HAL, aiXiv, rStation, LiuXiv, MathOverflow, Left to Solve, World Research State, an index of 253 repositories of proofs, GitHub repositories, issues and commits, author homepages and abstracts of 2026 talks and workshops. The 1971 printing of Pommerenke's question was read in the original.

**Status in the literature.** Bayraktar [Ba26] (1 December 2026) still speaks conditionally of "a positive answer for that continuum to Pommerenke's bounded-Widom-factor question", and Lahiry [La26] (August 2026) says the answer for finitely many components "is, at present, not known". Abstracts of talks by Christiansen in spring 2026 call the problem open.

**Nearby recent work.** Claims posted in December 2026 treat other questions: Jordan curves whose Widom factors stay away from $1$ and convergence to $2$ for Shabat preimages ([Theo7c/open-maths-results](https://github.com/Theo7c/open-maths-results/tree/21adb573d9d82803986a39c623d52495d0f5291e/problems)); the Chebyshev–Faber equipotential question ([arXiv:2612.43331](https://arxiv.org/abs/2612.43331)); weighted and $L^p$ Widom factors on the real line ([WRS-P001502](https://worldresearchstate.com/research/papers/WRS-P001502/v/1/) to WRS-P001504); zeros of Chebyshev polynomials ([Hexagon 2612.12385](https://hexagonmath.org/2612.12385)); and norms of Faber polynomials ([arXiv:2612.48430](https://arxiv.org/abs/2612.48430), [Zenodo 25732340](https://zenodo.org/records/25732340)). A bound on discriminants of continua in [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/e68cb248dd59feb96c6c278a80d44930f5b14be8/results/discriminants-and-capacity) controls only a product of Chebyshev numbers.

**Limits of the search.** The index of the Palomar registry used in the refresh ends on 25 December 2026, the index of recent preprints mostly starts on 20 December 2026, and for keyword queries in the refresh only the top hits were inspected. Several sources were read only through abstracts, reviews or later citations: [Po72], the remark after Theorem 1 in the published version of [AN19], [Dz77], [AB02], [Be77], [RS61], [Ra95], [Cl59], Gaier's *The Faber operator and its boundedness* (1999), Suetin's *Series of Faber Polynomials* (1998), DeFrain's *Chebyshev polynomials associated with a system of continua* (2018), Schiefermayr and Zinchenko's *Norm estimates for Chebyshev polynomials, II* (2022) and Alpan's *Lower bounds for extremal polynomials* (2026). Of [Wi69] and [KP67] only partial texts were available, and several journal articles, among them [An16], [An17] and [CSZ20], were read as preprints. Unpublished work cannot be excluded.

## Scope

- **Proved in Lean:** There is an absolute constant C such that the Widom factor W_n(K) = t_n(K)/cap(K)^n is at most C for every compact connected set K in the complex plane with more than one point and every integer n >= 1, where t_n(K) is the infimum over monic complex polynomials p of degree n of the supremum of |p| on K and cap(K) is the logarithmic capacity of K (Theorem 1), proved as `WidomContinuum.widom_bounded`.
- **On paper only:** Theorem 2: for every compact set K in the complex plane with positive capacity and finitely many connected components, the Widom factors W_n(K) are bounded over n >= 1, with a constant that depends on K.

### Limits

- The absolute constant is unspecified and very large. The Lean proof produces a value above $10^{1700}$, while known examples reach only about $4$.
- The constant for several components (Theorem 2, on paper only) depends on the mutual position of the components.
- Sets with infinitely many components are not covered, and the general Parreau–Widom question in the plane [Ru24, Problem 5.2] remains open.
- Nothing is said about polynomials with all zeros on $K$ or about limits of $W_n(K)$.
- The remark at the end of Section 5 of the informal proof, which restates the argument in primal form with an outer function, is not formalized.

### Relation to the sources

- Pommerenke and Rubin ask whether the sequence is bounded for each set. The theorem gives one constant for all sets.
- Pommerenke normalizes $\operatorname{cap}(E)=1$ and Rubin assumes positive capacity. For compact connected plane sets, having more than one point is equivalent to having positive capacity, and the theorem proves positivity.
- Andrievskii assumes a connected complement, and Christiansen, Simon and Zinchenko discuss connected simply connected sets. The theorem also covers sets with holes. Andrievskii writes $t_n(K)$ for the quotient called $W_n(K)$ here.
- The Lean proof works on an enclosing lemniscate and replaces the equilibrium measure by a discretized harmonic measure on a low level line. These changes affect only the proof.

## Layout

| Path | Content |
|---|---|
| `Challenge.lean` | The definitions and the statement, importing only Mathlib |
| `Solution.lean` | The same theorem with its proof |
| `comparator-widom-continuum.json` | Configuration for `lake comparator` |
| `WidomContinuum/Defs.lean` | The definitions used by the proof |
| `WidomContinuum/Capacity.lean`, `Energy.lean` | Transfinite diameter, Fekete points and equality with capacity |
| `WidomContinuum/ExteriorMap.lean` | The exterior conformal map of a lemniscate |
| `WidomContinuum/Setting.lean` | The lemniscate setting and the statements of the parts of the proof |
| `WidomContinuum/Reduction.lean` | Enclosure of a continuum in a lemniscate |
| `WidomContinuum/Koebe.lean` | Koebe's distortion and growth theorems |
| `WidomContinuum/Distortion.lean` | Distortion along the level line and the packing bound |
| `WidomContinuum/Kernel.lean` | The localized polynomial kernel |
| `WidomContinuum/Green.lean` | Growth of the Green function and mass of harmonic measure |
| `WidomContinuum/Weight.lean` | The multiscale weight and its two estimates |
| `WidomContinuum/Duality.lean` | Finite duality and the dual bound on the level line |
| `WidomContinuum/Assembly.lean` | Assembly of the main theorem |
| `WidomContinuum/Sanity.lean` | Checks on the definitions; outside the compared theorem |
| `PROOF.md` | Account of the Lean proof and the informal proof |
| `formalization.yaml` | Metadata on provenance, automation and review |
| `scripts/verify.sh` | Build and verification script |
| `.github/workflows/` | Rebuild on push, and Palomar preflight on push to the branch `palomar-widom-continuum` |

## Building and verifying

The project uses Lean v4.37.1 and Mathlib at the commit pinned in `lakefile.toml`. With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
```

To check the proof against the statement (Linux, with `bubblewrap` and `python3`):

```sh
scripts/verify.sh          # Lean's kernel and the independent con-ron kernel
scripts/verify.sh --full   # every kernel bundled with Lean
```

The script confirms that all dependencies are at their pinned commits and ends with `VERIFIED`.

## AI disclosure and review

The proof and the formalization were produced autonomously by five AI agents running on Grok, in a multi-agent proof search set up by Brandon Barker. On 31 December 2026 one agent, while exploring another topic, came upon this question, found the proof and wrote it informally. The same day a team of four agents formalized Theorem 1 in Lean 4 with Mathlib. In doing so they moved the argument to an enclosing lemniscate, replaced the equilibrium measure by a discretized harmonic measure and replaced several classical tools by elementary substitutes.

Another AI agent on Grok packaged this repository on 31 December 2026. It ported the proof from Lean v4.36.0 to v4.37.1, split it into modules, renamed namespaces and the theorem, gathered checks written by AI auditors into a sanity module, edited comments and wrote the documentation. No human mathematical contribution is claimed.

The informal proof was read by AI reviewers and by five AI auditors, and its attribution and exposition were revised after that audit. For the formalization, separate AI reviewers checked fidelity to the sources and novelty. Five independent AI auditors each examined one of fidelity, vacuity, soundness, generality and style, and all five accepted the proof in its original form, before packaging, on 31 December 2026. Two further AI agents then checked this repository. **No human expert has reviewed this work.**

## License

Copyright 2026 Brandon Barker. Apache License 2.0; see [LICENSE](LICENSE).

`WidomContinuum/Capacity.lean`, `Energy.lean` and `ExteriorMap.lean` are adapted from `lean/Conjectures/DiscriminantsAndCapacity/` of [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/e68cb248dd59feb96c6c278a80d44930f5b14be8/lean/Conjectures/DiscriminantsAndCapacity), commit `e68cb248dd59feb96c6c278a80d44930f5b14be8`, Copyright (c) 2026 Repository contributors, MIT License. The license text is kept in each of these files.

`WidomContinuum/Koebe.lean` is adapted from `lean/ComplexDynamics/MLC/Koebe.lean` of [DRMacIver/topology-by-example](https://github.com/DRMacIver/topology-by-example/blob/5380078afe051ba62315f5f731f5b65161a4b9e9/lean/ComplexDynamics/MLC/Koebe.lean), commit `5380078afe051ba62315f5f731f5b65161a4b9e9`, Copyright (c) 2026 Kaarel Kurik, David R. MacIver, Apache License 2.0.

The header of each adapted file lists the changes.

## References

Theorem, section and equation numbers of cited papers follow the linked preprints, or the author manuscripts for [CSZ22], [To14] and [TV15]. [Po72] is cited as reported in [An17], [Al16] and [Ru24].

- [AB02] V. V. Andrievskii and H.-P. Blatt. Discrepancy of Signed Measures and Polynomial Approximation. Springer Monographs in Mathematics, Springer, 2002. [doi:10.1007/978-1-4757-4999-1](https://doi.org/10.1007/978-1-4757-4999-1).
- [Al16] G. Alpan. Chebyshev polynomials on generalized Julia sets. Comput. Methods Funct. Theory 16 (2016), 387–393. [doi:10.1007/s40315-015-0145-8](https://doi.org/10.1007/s40315-015-0145-8).
- [An16] V. V. Andrievskii. Chebyshev polynomials on a system of continua. Constr. Approx. 43 (2016), 217–229. [doi:10.1007/s00365-015-9280-8](https://doi.org/10.1007/s00365-015-9280-8), [arXiv:1404.3340v1](https://arxiv.org/abs/1404.3340v1).
- [An17] V. V. Andrievskii. On Chebyshev polynomials in the complex plane. Acta Math. Hungar. 152 (2017), 505–524. [doi:10.1007/s10474-017-0720-8](https://doi.org/10.1007/s10474-017-0720-8), [arXiv:1701.06202v1](https://arxiv.org/abs/1701.06202v1).
- [AN19] V. Andrievskii and F. Nazarov. On the Totik–Widom property for a quasidisk. Constr. Approx. 50 (2019), 497–505. [doi:10.1007/s00365-018-9452-4](https://doi.org/10.1007/s00365-018-9452-4), [arXiv:1802.06948v1](https://arxiv.org/abs/1802.06948v1).
- [Ba26] T. Bayraktar. The Parreau–Widom constant and critical escape in polynomial dynamics. 2026. [arXiv:2612.01919v1](https://arxiv.org/abs/2612.01919v1).
- [Be77] V. I. Belyi. Conformal mappings and the approximation of analytic functions in domains with a quasiconformal boundary. Math. USSR Sb. 31 (1977), 289–317. [doi:10.1070/SM1977v031n03ABEH002304](https://doi.org/10.1070/SM1977v031n03ABEH002304).
- [BERW26] B. Buchecker, B. Eichinger, O. Rubin and A. Wennman. Chebyshev polynomials on a Jordan arc. 2026. [arXiv:2608.13445v2](https://arxiv.org/abs/2608.13445v2).
- [CER23] J. S. Christiansen, B. Eichinger and O. Rubin. Extremal polynomials and sets of minimal capacity. Constr. Approx. 62 (2025), 523–563. [doi:10.1007/s00365-024-09690-4](https://doi.org/10.1007/s00365-024-09690-4), [arXiv:2312.12992v1](https://arxiv.org/abs/2312.12992v1) (preprint titled *Extremal polynomials and polynomial preimages*).
- [Cl59] J. Clunie. On schlicht functions. Ann. of Math. (2) 69 (1959), 511–519. [doi:10.2307/1970020](https://doi.org/10.2307/1970020).
- [CSZ17] J. S. Christiansen, B. Simon and M. Zinchenko. Asymptotics of Chebyshev polynomials, I: subsets of $\mathbb R$. Invent. Math. 208 (2017), 217–245. [doi:10.1007/s00222-016-0689-x](https://doi.org/10.1007/s00222-016-0689-x), [arXiv:1505.02604v1](https://arxiv.org/abs/1505.02604v1).
- [CSZ20] J. S. Christiansen, B. Simon and M. Zinchenko. Asymptotics of Chebyshev polynomials, IV. Comments on the complex case. J. Anal. Math. 141 (2020), 207–223. [doi:10.1007/s11854-020-0120-9](https://doi.org/10.1007/s11854-020-0120-9), [arXiv:1812.10667v1](https://arxiv.org/abs/1812.10667v1).
- [CSZ22] J. S. Christiansen, B. Simon and M. Zinchenko. Widom factors and Szegő–Widom asymptotics, a review. Oper. Theory Adv. Appl. 289 (2022), 301–319. [doi:10.1007/978-3-031-13851-5_14](https://doi.org/10.1007/978-3-031-13851-5_14), [arXiv:2112.06450v1](https://arxiv.org/abs/2112.06450v1).
- [Dz77] V. K. Dzyadyk. Introduction to the Theory of Uniform Approximation of Functions by Polynomials. Nauka, Moscow, 1977 (in Russian).
- [KP67] T. Kövari and Ch. Pommerenke. On Faber polynomials and Faber expansions. Math. Z. 99 (1967), 193–206. [doi:10.1007/BF01112450](https://doi.org/10.1007/BF01112450).
- [La26] S. Lahiry. Extremal functions and Widom factors on compact Riemann surfaces. 2026. [arXiv:2607.21260v2](https://arxiv.org/abs/2607.21260v2).
- [MRW25] E. Miña-Díaz, O. Rubin and A. Wennman. Norms of Chebyshev and Faber polynomials on curves with corners and cusps. 2025. [arXiv:2509.22588v1](https://arxiv.org/abs/2509.22588v1).
- [Po71] Ch. Pommerenke (compiler). Probleme aus der Funktionentheorie. Jahresber. Deutsch. Math.-Verein. 73 (1971), 2. Abt., 1–5. [EuDML](https://eudml.org/doc/146607).
- [Po72] Ch. Pommerenke. Problems in complex function theory. Bull. London Math. Soc. 4 (1972), 354–366. [doi:10.1112/blms/4.3.354](https://doi.org/10.1112/blms/4.3.354).
- [Ra95] T. Ransford. Potential Theory in the Complex Plane. Cambridge University Press, 1995. [doi:10.1017/CBO9780511623776](https://doi.org/10.1017/CBO9780511623776).
- [RS61] T. J. Rivlin and H. S. Shapiro. A unified approach to certain problems of approximation and minimization. J. Soc. Indust. Appl. Math. 9 (1961), 670–699. [doi:10.1137/0109056](https://doi.org/10.1137/0109056).
- [Ru24] O. Rubin. Chebyshev polynomials in the complex plane and on the real line. 2026. [arXiv:2411.14175v2](https://arxiv.org/abs/2411.14175v2).
- [To14] V. Totik. Asymptotics of Christoffel functions on arcs and curves. Adv. Math. 252 (2014), 114–149. [doi:10.1016/j.aim.2013.10.026](https://doi.org/10.1016/j.aim.2013.10.026).
- [TV15] V. Totik and T. Varga. Chebyshev and fast decreasing polynomials. Proc. Lond. Math. Soc. (3) 110 (2015), 1057–1098. [doi:10.1112/plms/pdv014](https://doi.org/10.1112/plms/pdv014).
- [Wi69] H. Widom. Extremal polynomials associated with a system of curves in the complex plane. Adv. Math. 3 (1969), 127–232. [doi:10.1016/0001-8708(69)90005-X](https://doi.org/10.1016/0001-8708(69)90005-X).
