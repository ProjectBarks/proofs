# Every bi-Perron number without unimodular conjugates is, up to a power, a stretch factor from Penner's construction

A Lean 4 proof that a bi-Perron number has a power that is the stretch factor of a pseudo-Anosov homeomorphism arising from Penner's construction exactly when none of its Galois conjugates lies on the unit circle.

## Abstract

A pseudo-Anosov homeomorphism of a surface stretches one of two transverse measured foliations by a factor $\lambda>1$, its *stretch factor*, and contracts the other by the same factor. Fried [1] proved in 1985 that every stretch factor is an algebraic unit whose Galois conjugates lie in the closed annulus between $1/\lambda$ and $\lambda$, with at most one conjugate on either boundary. Such numbers are now called *bi-Perron numbers*. Fried asked whether, conversely, every bi-Perron number has a power that is a stretch factor [1, Problem 2]. An affirmative answer became a folklore conjecture [17, Section 1]. Margalit [9] lists it among the open problems on mapping class groups, Lanneau and Liechti [14] call it "a major challenge in the theory", and in December 2026 Hillen, Loving and Wu [15] wrote that it "remains an open question despite some notable progress". A survey of the same year calls it "still a deep problem" [16, Section 4.3].

The cases settled by a condition on the conjugates alone were those in which every conjugate is real or lies on the unit circle $S^1$: Salem numbers, by Pankau [8], and then all such numbers, by Liechti and Pankau [4]. Both use Thurston's construction [7], which produces only stretch factors $\lambda$ for which the *trace field* $\mathbb Q(\lambda+1/\lambda)$ is totally real [8, Section 2]. Other results realize the leading eigenvalues of matrices of a special form [19] or the roots of one explicit family of reciprocal polynomials [18].

Penner's construction [2] has the complementary restriction. Given two multicurves $A$ and $B$ that intersect minimally and fill a surface, every product of positive Dehn twists about the curves of $A$ and negative Dehn twists about the curves of $B$ that uses every curve is pseudo-Anosov. Shin and Strenner [3] proved that the stretch factor of such a product has no conjugate on $S^1$, and wrote: "We do not know whether there are other obstructions." They also wrote: "It would be interesting to know precise constraints on the location of Galois conjugates of pseudo-Anosov stretch factors arising from Penner's construction." [3, Section 3]. Their follow-up question there, whether such conjugates are dense in $\mathbb C$, was answered affirmatively by Strenner [17].

We prove that for stretch factors, up to taking powers and with the surface free to vary, there are no other obstructions. For every bi-Perron number $\lambda$, some power $\lambda^k$ with $k\ge1$ is the stretch factor of a map arising from Penner's construction on a closed orientable surface if and only if no conjugate of $\lambda$ lies on $S^1$. More precisely, when this holds, $\lambda$ itself (or $\lambda^2$ if $-1/\lambda$ is a conjugate) is the stretch factor of a pseudo-Anosov map $f$ on a surface of genus at least $2$ such that some power of $f$ arises from Penner's construction. This includes all bi-Perron numbers of odd degree.

Three consequences follow. Combined with the theorem of Liechti and Pankau, the result answers Fried's question affirmatively for every bi-Perron number except those with both a conjugate on $S^1$ and a conjugate outside $\mathbb R\cup S^1$, and so for every bi-Perron number of odd degree or of degree at most $6$. Every number field contained in $\mathbb R$ is the trace field of some stretch factor; this was known for totally real fields [8]. Finally, there are stretch factors of algebraic degree $6$ with arbitrarily large Perron–Frobenius degree, which answers the first part of Question 4.2(1) of Yazdi [5].

The proof applies Penner's construction on a surface with a cyclic symmetry of order $m$. The curves come in $m$ copies of a pattern with two types of curves in $A$, and the twists run once around the cycle. Writing the crossings in terms of a Laurent polynomial matrix reduces the problem to a $2\times2$ eigenvector equation: for prescribed $x>1$ and a prescribed positive vector $p$, find nonnegative integer twist counts $n_c$ with $\sum_c n_c\,c(1/x)\,(c(x)\cdot p)=(x^m+x^{-m}-2)\,p$, where $c(x)$ records the curves of $A$ crossed by one curve of $B$. We solve this equation exactly in the algebra spanned by the conjugates of $x$ and their inverses. For large delays between crossings the terms have a limit, and for a fixed model eigenvector equal positive weights cancel at every conjugate other than $x$. The rounding error of the coefficients is removed by rounding again at successively smaller scales, down to a fixed finite table. Composing one block of twists with the symmetry gives a map with stretch factor $x$. [PROOF.md](PROOF.md) describes the argument in detail.

The construction gives no useful bound on the genus of the surface. Bi-Perron numbers with both a conjugate on $S^1$ and a conjugate outside $\mathbb R\cup S^1$ are not covered by these results.

## Question and result

| Question | Wording |
|---|---|
| **Problem 2** of Fried [1], pp. 543–544 | "Suppose $\beta$ is an algebraic unit, $\beta>1$, all algebraic conjugates of $\beta$ lie in the annulus $A(\beta)=\{\lvert z\rvert\in[\beta^{-1},\beta]\}$ and at most one lies on either boundary. Is there a power $\beta^p$, $p=1,2,\dots$ that is the expansion constant of a pseudo-Anosov homeomorphism?" |
| **Question 10.3** of Margalit [9], arXiv:1806.08773v1, Section 10 | "Is is true that every bi-Perron unit has a power that is a stretch factor of a pseudo-Anosov mapping class?" |
| **Remarks** of Shin and Strenner [3], Section 1, p. 3647, and Section 3 of arXiv:1410.6974v3 | "The Main Theorem provides a number-theoretical obstruction for pseudo-Anosov maps to arise from Penner's construction: if the stretch factor of $f$ has a Galois conjugate on the unit circle, then no power of $f$ can arise from Penner's construction. We do not know whether there are other obstructions." And: "It would be interesting to know precise constraints on the location of Galois conjugates of pseudo-Anosov stretch factors arising from Penner's construction." |
| **Remark** of Calta and Smillie [10], arXiv:math/0703567v2, Section 1 | "It is not known which fields can be obtained as trace fields of surfaces whose Veech groups contain pseudo-Anosov automorphisms." |
| **Question 4.2(1)** of Yazdi [5], arXiv:1711.06885v3, p. 15 | "Are there pseudo-Anosov stretch factors with constant algebraic degree, and with arbitrary large Perron-Frobenius degree? In particular, can the biPerron numbers constructed in Corollary 1.3 be realised as stretch factors?" |

Unless stated otherwise, numbers of theorems and sections in papers with an arXiv version refer to the version cited in the references. The labels Theorem A, Corollaries B, C and D and Remark 6.2 are internal to this development and appear in comments in the Lean code.

| Statement proved | Answers | Lean theorem | How it was checked |
|---|---|---|---|
| **Theorem A.** For every bi-Perron number $\lambda$, no conjugate of $\lambda$ lies on $S^1$ if and only if, for some $k\ge1$, $\lambda^k$ is the stretch factor of a pseudo-Anosov homeomorphism of a closed orientable surface that arises from Penner's construction. Moreover, if no conjugate lies on $S^1$, let $\mu=\lambda^2$ when $-1/\lambda$ is a conjugate and $\mu=\lambda$ otherwise. Then there are a closed orientable surface of genus at least $2$, an integer $m\ge1$ and a pseudo-Anosov homeomorphism $f$ with stretch factor $\mu$ such that $f^m$ arises from Penner's construction. | The remarks of [3], for stretch factors up to powers and with the surface free | `Fried.offCircle_iff_pennerPower` | Lean proof of both directions. The direction from realization to the absence of conjugates on $S^1$ reproves the obstruction of [3]. |
| **Corollary B.** If a bi-Perron number $\lambda$ has no conjugate on $S^1$, or every conjugate lies in $\mathbb R\cup S^1$, then some power $\lambda^k$ with $k\ge1$ is the stretch factor of a pseudo-Anosov homeomorphism of a closed orientable surface. The same holds whenever $\lambda$ has odd degree or degree at most $6$. | Problem 2 of [1] and Question 10.3 of [9], outside one class of numbers | `Fried.exists_stretchPower` | Lean proof combining Theorem A with a reproof of the existence direction of [4, Theorem 1]. |
| **Corollary C.** For every number field $K\subset\mathbb R$ there is a pseudo-Anosov homeomorphism of a closed orientable surface whose stretch factor $\lambda$ satisfies $\mathbb Q(\lambda+1/\lambda)=K$. | The remark of [10], with the surface free | `Fried.exists_traceField_eq` | Lean proof, using Theorem A. |
| **Corollary D.** For every natural number $N$ there is a stretch factor $\lambda$ on a closed orientable surface, of algebraic degree $6$, such that no nonnegative integral aperiodic matrix of size at most $N$ has spectral radius $\lambda$. | The first sentence of Question 4.2(1) of [5] | `Fried.exists_pfDegreeGt` | Lean proof, using Theorem A and numbers from the construction of [5]. |
| **Remark 6.2**, algebraic part. For every number field $K\subset\mathbb R$ of degree at least $3$ there is a pseudo-Anosov homeomorphism of a closed orientable surface with orientable invariant foliations and stretch factor $\lambda$ such that $\mathbb Q(\lambda)=\mathbb Q(\lambda+1/\lambda)=K$. | A refinement of Corollary C | `Fried.exists_adjoin_eq_traceField` | Lean proof, using Theorem A. |
| **Remark 6.2.** The same, and in addition both invariant foliations have vanishing Sah–Arnoux–Fathi invariant, computed from one decomposition of the flat surface into parallelograms. | A refinement of Corollary C | `Fried.exists_safZero` | Lean proof, including one direction of the criterion of [11]. |

All six theorems are checked together through `comparator-biperron-penner.json`. `lake comparator` matches the proofs in `Solution.lean` against the statements in `Challenge.lean` and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. No published theorem is assumed. `Fried/Sanity.lean` contains checks on the definitions, for instance that the golden ratio $\varphi$ is bi-Perron with $\mu=\varphi^2$.

### Definitions

- A **bi-Perron number** (`Fried.IsBiPerron`) is a real algebraic unit $\lambda>1$ such that every Galois conjugate $z\ne\lambda$ is $1/\lambda$ or $-1/\lambda$ or satisfies $1/\lambda<\lvert z\rvert<\lambda$.
- A **surface** (`Fried.Surface`) is a closed, connected, oriented topological surface.
- A homeomorphism is **pseudo-Anosov with stretch factor** $\lambda>1$ (`Fried.IsPseudoAnosov`) if it is affine with derivative $\pm\operatorname{diag}(\lambda,1/\lambda)$ in the charts of some half-translation structure. The horizontal and vertical lines of that structure are the two invariant foliations.
- A homeomorphism **arises from Penner's construction** (`Fried.ArisesFromPenner`) if it is homotopic to a product of positive Dehn twists about the curves of one multicurve and negative Dehn twists about the curves of another, where the two multicurves intersect minimally and fill the surface and every curve is used at least once.
- **Genus at least 2** (`Fried.GenusAtLeastTwo`) is certified by four maps to the circle and four loops with an invertible matrix of winding numbers.
- The **Sah–Arnoux–Fathi invariant** of a foliation (`Fried.Fields.shapeSAF`) is a coordinate projection of the $J$ invariant of a decomposition into parallelograms.

## Prior work

| Result | Source |
|---|---|
| Every stretch factor is bi-Perron | Fried [1, Theorem 1] |
| Products of twists of the kind above are pseudo-Anosov | Penner [2, Theorem 3.1] |
| Their stretch factor is the largest eigenvalue of a product of integer matrices | Fathi [6, Théorème 5.4]; see also [2, Section 3] |
| Stretch factors from Penner's construction have no conjugate on $S^1$, so no power of a map with such a conjugate arises from it | Shin and Strenner [3, Proposition 2.3 and Corollary 2.5] |
| Conjugates of stretch factors are dense in $\mathbb C$ on each fixed surface of complexity at least $3$ | Strenner [17, Theorem 1.1], using Penner's construction |
| Every Salem number has a power that is a stretch factor from Thurston's construction | Pankau [8, Theorem A] |
| A bi-Perron number has a power that is a stretch factor from Thurston's construction if and only if all its conjugates lie in $\mathbb R\cup S^1$ | Liechti and Pankau [4, Theorem 1] |
| The largest root of $x^{2m}-a_1x^{2m-1}-\dots-a_mx^m-\dots-a_1x+1$ is a stretch factor when $a_i\ge0$, $a_m\ge3+2(a_1+\dots+a_{m-1})$ and a primitivity condition holds | Rafiqi [18, Proposition 1], who states that this realizes a positive proportion of bi-Perron units in every degree |
| The leading eigenvalue of a nonsingular aperiodic $0/1$ matrix of a special form is a stretch factor on a surface of genus at most half the size of the matrix | Baik, Rafiqi and Wu [19, Theorem 4] |
| For fixed genus $n\ge10$, asymptotically almost no bi-Perron numbers of degree at most $2n$ are stretch factors on that surface | Baik, Rafiqi and Wu [20] |
| Every bi-Perron unit is an eigenvalue of the action on first homology of some pseudo-Anosov map | Do and Schmidt [21, Theorem 4], who note that this need not make it the stretch factor |
| Every totally real number field is $\mathbb Q(\lambda+1/\lambda)$ for a stretch factor $\lambda$ | Pankau [8, Theorem B] |
| The possible degrees of trace fields on a surface of given genus, and in each component of each stratum of abelian differentials | Strenner [13, Theorem 1.3]; Lanneau and Liechti [14, Theorem 2] |
| There are bi-Perron numbers of degree at most $6$ with arbitrarily large Perron–Frobenius degree | Yazdi [5, Corollary 1.3] |
| A pseudo-Anosov map has vanishing Sah–Arnoux–Fathi invariant if and only if $\mathbb Q(\lambda)=\mathbb Q(\lambda+1/\lambda)$ | Calta and Schmidt [11], as stated in [12, Lemma 2.1]; compare [21, Theorem 1] |

The Perron–Frobenius degree of a Perron number is the least size of a nonnegative integral aperiodic matrix having it as spectral radius [5, Section 1].

Related realization results concern other objects. Thurston [22, Theorems 11.4 and 11.9] characterized the pairs of expansion constants of bipositive integral matrices and their inverses, including products of elementary additions between two blocks, as in Penner's matrices. Ackermann [23, Theorem 11] realized a power of every Perron unit as the spectral radius of an integral symplectic Perron–Frobenius matrix. Neither builds a surface. Hillen, Loving and Wu [15] showed that every weak Perron number is the stretch factor of an end-periodic homeomorphism of an infinite-type surface.

## What is new and what was known

- **New, to our knowledge:**
  - the existence direction of Theorem A: every bi-Perron number without conjugates on $S^1$ has a power realized by Penner's construction, and $\mu$ itself is realized by a root of such a map;
  - the affirmative answer to Fried's question for bi-Perron numbers with a conjugate outside $\mathbb R\cup S^1$ and none on $S^1$, and with it the answer for all bi-Perron numbers of odd degree or of degree at most $6$;
  - Corollary C for fields that are not totally real, and Remark 6.2;
  - Corollary D.
- **New in the method, to our knowledge:** the exact solution of the multi-row reciprocal eigenvector equation for a prescribed $x$, through the model eigenvector whose contributions cancel at the other conjugates and the rounding over successively smaller scales.
- **Known and proved again in Lean:** the obstruction of Shin and Strenner [3], which is the other direction of Theorem A; Fathi's identification of the stretch factor with the spectral radius of the matrix [6]; the existence direction of the theorem of Liechti and Pankau [4], which supplies one branch of Corollary B, together with Thurston's construction [7]; a variant of Yazdi's lower bound [5, Theorem 1.1] for numbers from his construction [5, Corollary 1.3]; and one direction of the criterion of Calta and Schmidt [11].
- **Known cases covered again:** Corollary C for totally real fields is due to Pankau [8]. The present proof treats all fields uniformly through Theorem A. Examples of maps with vanishing Sah–Arnoux–Fathi invariant were constructed earlier [11, 21], and every lift of a pseudo-Anosov map of a nonorientable surface has this property [12, Theorem 1.1].

**Related methods.** Several ingredients of the construction are known separately. Penner [2, Section 3] composed twists with a rotation to obtain a map whose square arises from his construction. Liechti and Strenner described the Arnoux–Yoccoz maps in this way [24] and computed dilatations of such maps on cycles of curves [25]. Sun [26, Section 6] used intersection matrices with Laurent polynomial entries for Penner's construction on abelian covers, including a product of such a matrix with its transpose at $1/t$. Rafiqi's family [18] comes from the one-row case of the eigenvector equation above. Prescribing an eigenvector with entries in $\mathbb Z[\lambda]$ and seeking nonnegative integer coefficients is the strategy of Lind [27], as recalled in [5, Theorem 2.1 and Remark 2.3]. Boyle and Lind [28] rely on the dominance of the leading eigenvalue at large shifts. Thurston [22, Lemma 11.6] rounds a real nonnegative combination and absorbs the bounded remainder in a reserve. In these works the generators can be chosen freely or are translates of one vector. Here they are dictated by the geometry and couple each conjugate with its inverse.

## Novelty search

To our knowledge, no proof that every bi-Perron number without conjugates on the unit circle is, up to a power, a stretch factor was public before this one, and no live claim covered the new parts of Corollaries B, C and D. AI agents searched the literature on 30 December 2026 and again on 31 December 2026.

The first search covered arXiv, with about 75 full texts; works citing the main sources, through Semantic Scholar and OpenCitations; zbMATH, Crossref, DataCite, MathOverflow and HAL; Zenodo, Hexagon, aiXiv, the Palomar registry, World Research State, Left to Solve and other collections of AI-produced proofs; GitHub; and the homepages of authors working on the problem. It also looked for the question under other names, such as the surface entropy conjecture and McMullen's conjecture. The second search checked for new versions of the source papers and new papers by their authors, and covered an index of 228 repositories of proofs and 81,414 recent preprints outside arXiv. The source papers were still at the arXiv versions cited here. A collection of open problems [32] listed Fried's question as partially solved when it was checked on 30 October 2026.

Two earlier claims on parts of these questions were withdrawn by their authors. Kenyon [30] claimed a proof of Fried's conjecture in degree three and withdrew the preprint in 2020 because of a mistake in the proof. The first version of Yazdi's paper [31] claimed stretch factors of degree $6$ from Penner's construction with growing Perron–Frobenius degree. The author removed that claim in 2019, and the published version poses Question 4.2(1) instead. Claims from December 2026 on the conjectures of Boyle and Handelman realize spectra by nonnegative matrices and build no surface.

The search cannot exclude unpublished or private work. Rafiqi [18, Section 4.5] announced a follow-up paper that was not public, and a project of Malestein, Pankau and Tao on a new construction of pseudo-Anosov maps, listed on Pankau's curriculum vitae, had no public text. No current homepage was found for Strenner, and those of Pankau, Yazdi, Shin and Zeytin had not been updated recently. On 31 December citation indexes and homepages were not searched again. The Palomar registry, checked on 31 December, had no entry registered after 25 December. The journal texts of [4], [5] and [9] could not be read, so these papers are cited from their arXiv versions.

## Scope

- **Remaining case.** Bi-Perron numbers with both a conjugate on $S^1$ and a conjugate outside $\mathbb R\cup S^1$ are reached neither by Theorem A nor by [4]. Stretch factors of this kind exist [29, Section 1]. According to [3, Section 3], in a sample of random pseudo-Anosov braids $94\%$ of the stretch factors had a conjugate on $S^1$, so the remaining case may be substantial.
- **Size.** The surface depends on $\lambda$, and the proof gives no useful bound on its genus. In one example of degree $6$ computed from an informal version of the construction, twist counts reached about $10^{36}$.
- **Powers.** When $-1/\lambda$ is a conjugate of $\lambda$, only $\lambda^2$ is realized, as in [4, proof of Proposition 7].
- **Numbers only.** The results concern stretch factors. They do not decide whether a given mapping class has a power arising from Penner's construction [3, Question 1.1].
- **Closed surfaces.** All statements concern closed orientable surfaces and orientation-preserving maps.

### Differences from the sources

- **Bi-Perron numbers.** `IsBiPerron` follows the definition of [4, Section 1]. It expresses Fried's condition, since a nonreal conjugate on the inner boundary would come with its complex conjugate. The two signs $\pm1/\lambda$ cannot both occur (`Fried.Core.IsBiPerron.not_both`). Margalit [9] and Yazdi [5] except only $1/\lambda$. Their class is contained in this one, and on it $\mu=\lambda$.
- **Tori.** `IsPseudoAnosov` admits Anosov maps of the torus, as Fried [1, p. 542] does. Only the second part of Theorem A requires genus at least $2$ explicitly. The maps built for Corollaries C and D and Remark 6.2 come from the same construction and also satisfy it.
- **Pseudo-Anosov maps.** The sources use transverse measured foliations. The formal definition uses the corresponding half-translation structure; compare [6, p. 469] and [7, p. 430]. Cone points with two prongs, which are removable, are allowed.
- **Parallel curves.** `FillingPair` allows parallel curves in one multicurve, which Penner [2, Theorem 3.1] excludes. This only widens the known direction of Theorem A. The maps built in the proof avoid such curves (`Fried.Core.canonDatum_crosses_inj` and the fields `distinctA` and `distinctB` of `Fried.CyclicModel`).
- **Homotopy.** Maps and curves are compared up to homotopy. Fathi [6, p. 468] also speaks of homotopy classes, while other sources speak of isotopy. The intersection number is minimized over the class of one curve with the other held fixed. Authors differ on which twist direction is positive; exchanging $A$ and $B$ covers the other convention.
- **Genus.** `GenusAtLeastTwo` is a sufficient certificate for genus at least $2$.
- **Corollary B.** The hypothesis is stated positively. It excludes exactly the numbers with both a conjugate on $S^1$ and a conjugate outside $\mathbb R\cup S^1$ (`Fried.Sanity.corollaryB_hyp`). From [4, Theorem 1] only the existence of some pseudo-Anosov map is used.
- **Trace fields.** The trace field is defined as $\mathbb Q(\lambda+1/\lambda)$, following [13, Section 1] and [8, Theorem B].
- **Corollary D.** `PFDegreeGt` asserts only that no suitable matrix of size at most $N$ exists. That some larger matrix exists for every stretch factor is standard [1, p. 543], [5, Section 4] and is not formalized. The formal statement asserts existence only. The proof takes its numbers from a subfamily of Yazdi's construction, with parameters divisible by $5$ so that the degree is exactly $6$, but membership in that family is not part of the statement. The lower bound used is a variant of [5, Theorem 1.1].
- **Sah–Arnoux–Fathi invariant.** `Fields.FlatSAFZero` computes the invariant from one decomposition into parallelograms, following [11, Section 2.2] and [10, Section 2]. That the value does not depend on the decomposition [10, Section 2] is not formalized. Remark 6.2 is an existence statement.

## Layout

| Path | Content |
|---|---|
| `Challenge.lean` | The definitions and the six statements, importing only Mathlib |
| `Solution.lean` | The same theorems with their proofs |
| `comparator-biperron-penner.json` | Configuration for `lake comparator` |
| `Fried/Defs.lean` | The definitions of `Challenge.lean`, repeated for the proof |
| `Fried/Algebra.lean`, `Fried/Geometry.lean` | Further vocabulary used inside the proof |
| `Fried/Contracts.lean`, `GeoContracts.lean`, `HalfModel.lean`, `StretchBound.lean`, `SAFContracts.lean` | Intermediate statements connecting the parts of the proof |
| `Fried/Core/` | Algebra of Theorem A in both directions |
| `Fried/Surface/`, `Fried/Anosov/` | The cyclic surface and the pseudo-Anosov map on it |
| `Fried/NormalForm/`, `Growth/`, `Invariance/`, `Stretch/` | Geometry of the known direction of Theorem A |
| `Fried/Pankau/`, `Fried/Thurston/` | The theorem of Liechti and Pankau and Thurston's construction |
| `Fried/Fields/` | Trace fields and the Sah–Arnoux–Fathi invariant |
| `Fried/Yazdi/` | Numbers of degree $6$ with large Perron–Frobenius degree |
| `Fried/Final/` | Assembly of the main theorems and further geometry |
| `Fried/Sanity.lean` | Checks on the definitions; outside the compared theorems |
| `PROOF.md` | Account of the proof |
| `formalization.yaml` | Metadata on provenance, automation and review |
| `scripts/verify.sh` | Build and verification script |
| `.github/workflows/` | Rebuild on push, and Palomar preflight on push to the branch `palomar-biperron-penner` |

## Building and verifying

The project uses Lean v4.36.0, Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and [TauCeti](https://github.com/TauCetiProject/TauCeti) at commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`. TauCeti supplies universal covers, the Schoenflies theorem, invariance of domain and collars. With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
```

To check the proofs against the statements (Linux, with `bubblewrap` and `python3`):

```sh
scripts/verify.sh          # Lean's kernel and the independent con-ron kernel
scripts/verify.sh --full   # every kernel bundled with Lean
```

The script confirms that all dependencies are at their pinned commits and ends with `VERIFIED`. The folder `Fried/` holds 190 modules. On a machine with 8 cores and 47 GiB of memory, the short run took about 8 minutes once the project was built.

## AI disclosure and review

The proof and the formalization were produced autonomously by AI agents running on Grok, in a multi-agent proof search set up by Brandon Barker. On 30 December 2026 one agent found the proof and wrote an informal account, which another agent refereed. The same day a further agent formalized the matrix algebra of the existence direction of Theorem A in Lean. On 31 December 2026 (UTC) a team of twelve agents, a coordinating agent and eleven others, wrote the full formalization. The coordinator wrote the shared geometric definitions and the statements connecting the parts, assembled the final theorems and contributed geometry. Each of the others proved one part.

A further AI agent, running on Grok, packaged this repository on 31 December 2026. It adapted the modules to Lean's module system, gathered the definitions needed by the statements in `Challenge.lean` and `Fried/Defs.lean`, stated each main result as a theorem of its own under a new name, assembled the sanity checks and wrote the documentation. No human mathematical contribution is claimed.

Separate AI reviewers checked fidelity to the sources and novelty for the informal proof and the partial formalization, and two further AI reviewers checked the geometric definitions and the statements of the full formalization. Five independent AI auditors each examined one of fidelity, vacuity, soundness, generality and style, and all accepted the proof on 31 December 2026 (UTC). They audited the proof in its original form, before packaging. On 31 December 2026 one further AI agent on Grok checked this repository's citations, provenance and metadata against the sources. **No human expert has reviewed this work.**

## License

Copyright 2026 Brandon Barker. Apache License 2.0; see [LICENSE](LICENSE).

## References

1. D. Fried. Growth rate of surface homeomorphisms and flow equivalence. *Ergodic Theory Dynam. Systems* 5 (1985), 539–563. [doi:10.1017/S0143385700003151](https://doi.org/10.1017/S0143385700003151).
2. R. C. Penner. A construction of pseudo-Anosov homeomorphisms. *Trans. Amer. Math. Soc.* 310 (1988), 179–197. [doi:10.1090/S0002-9947-1988-0930079-9](https://doi.org/10.1090/S0002-9947-1988-0930079-9).
3. H. Shin and B. Strenner. Pseudo-Anosov mapping classes not arising from Penner's construction. *Geom. Topol.* 19 (2015), 3645–3656. [doi:10.2140/gt.2015.19.3645](https://doi.org/10.2140/gt.2015.19.3645), [arXiv:1410.6974v3](https://arxiv.org/abs/1410.6974v3).
4. L. Liechti and J. Pankau. The geometry of bi-Perron numbers with real or unimodular Galois conjugates. *Int. Math. Res. Not.* 2022, no. 23, 18526–18540. [doi:10.1093/imrn/rnab235](https://doi.org/10.1093/imrn/rnab235), [arXiv:2009.03647v2](https://arxiv.org/abs/2009.03647v2).
5. M. Yazdi. Lower bound for the Perron–Frobenius degrees of Perron numbers. *Ergodic Theory Dynam. Systems* 41 (2021), 1264–1280. [arXiv:1711.06885v3](https://arxiv.org/abs/1711.06885v3).
6. A. Fathi. Démonstration d'un théorème de Penner sur la composition des twists de Dehn. *Bull. Soc. Math. France* 120 (1992), 467–484. [Numdam](http://www.numdam.org/item/BSMF_1992__120_4_467_0/).
7. W. P. Thurston. On the geometry and dynamics of diffeomorphisms of surfaces. *Bull. Amer. Math. Soc.* 19 (1988), 417–431. [doi:10.1090/S0273-0979-1988-15685-6](https://doi.org/10.1090/S0273-0979-1988-15685-6).
8. J. Pankau. Salem number stretch factors and totally real fields arising from Thurston's construction. *Geom. Topol.* 24 (2020), 1695–1716. [doi:10.2140/gt.2020.24.1695](https://doi.org/10.2140/gt.2020.24.1695), [arXiv:1711.06374v1](https://arxiv.org/abs/1711.06374v1).
9. D. Margalit. Problems, questions, and conjectures about mapping class groups. *Proc. Sympos. Pure Math.* 102 (2019), 157–186. [arXiv:1806.08773v1](https://arxiv.org/abs/1806.08773v1).
10. K. Calta and J. Smillie. Algebraically periodic translation surfaces. *J. Mod. Dyn.* 2 (2008), 209–248. [arXiv:math/0703567v2](https://arxiv.org/abs/math/0703567v2).
11. K. Calta and T. A. Schmidt. Infinitely many lattice surfaces with special pseudo-Anosov maps. *J. Mod. Dyn.* 7 (2013), 239–254. [arXiv:1210.1293v1](https://arxiv.org/abs/1210.1293v1).
12. B. Strenner. Lifts of pseudo-Anosov homeomorphisms of nonorientable surfaces have vanishing SAF invariant. *Math. Res. Lett.* 25 (2018), 677–685. [arXiv:1604.05614v3](https://arxiv.org/abs/1604.05614v3).
13. B. Strenner. Algebraic degrees of pseudo-Anosov stretch factors. *Geom. Funct. Anal.* 27 (2017), 1497–1539. [doi:10.1007/s00039-017-0429-4](https://doi.org/10.1007/s00039-017-0429-4), [arXiv:1506.06412v6](https://arxiv.org/abs/1506.06412v6).
14. E. Lanneau and L. Liechti. Trace field degrees of Abelian differentials. *Comment. Math. Helv.* 99 (2024), 81–110. [doi:10.4171/CMH/565](https://doi.org/10.4171/CMH/565), [arXiv:2202.05547v2](https://arxiv.org/abs/2202.05547v2).
15. P. Hillen, M. Loving and C. Wu. Every weak Perron number is an end-periodic stretch factor. 2026. [arXiv:2603.20491v2](https://arxiv.org/abs/2603.20491v2).
16. A. Rafiqi and A. Zeytin. Thurston's legacy at the interface of surface dynamics, train tracks, and arithmetic. 2026. [arXiv:2610.13347v1](https://arxiv.org/abs/2610.13347v1).
17. B. Strenner. Galois conjugates of pseudo-Anosov stretch factors are dense in the complex plane. 2017. [arXiv:1702.05424v2](https://arxiv.org/abs/1702.05424v2).
18. A. Rafiqi. A simple computation of Teichmüller polynomials from integer permutations. 2025. [arXiv:2505.06930v1](https://arxiv.org/abs/2505.06930v1).
19. H. Baik, A. Rafiqi and C. Wu. Constructing pseudo-Anosov maps with given dilatations. *Geom. Dedicata* 180 (2016), 39–48. [doi:10.1007/s10711-015-0089-1](https://doi.org/10.1007/s10711-015-0089-1), [arXiv:1411.1385v2](https://arxiv.org/abs/1411.1385v2).
20. H. Baik, A. Rafiqi and C. Wu. Is a typical bi-Perron algebraic unit a pseudo-Anosov dilatation? *Ergodic Theory Dynam. Systems* 39 (2019), 1745–1750. [arXiv:1612.03084v3](https://arxiv.org/abs/1612.03084v3).
21. H. T. Do and T. A. Schmidt. New infinite families of pseudo-Anosov maps with vanishing Sah–Arnoux–Fathi invariant. 2016. [arXiv:1603.01665v1](https://arxiv.org/abs/1603.01665v1).
22. W. P. Thurston. Entropy in dimension one. In *Frontiers in Complex Dynamics*, Princeton Math. Ser. 51 (2014), 339–384. [arXiv:1402.2008v1](https://arxiv.org/abs/1402.2008v1).
23. R. Ackermann. Achievable spectral radii of symplectic Perron–Frobenius matrices. *New York J. Math.* 17 (2011), 683–697. [arXiv:1104.2642v1](https://arxiv.org/abs/1104.2642v1).
24. L. Liechti and B. Strenner. The Arnoux–Yoccoz mapping classes via Penner's construction. *Bull. Soc. Math. France* 148 (2020), 383–397. [arXiv:1805.01248v2](https://arxiv.org/abs/1805.01248v2).
25. L. Liechti and B. Strenner. Minimal Penner dilatations on nonorientable surfaces. *J. Topol. Anal.* 13 (2021), 187–218. [arXiv:1807.08940v2](https://arxiv.org/abs/1807.08940v2).
26. H. Sun. A transcendental invariant of pseudo-Anosov maps. *J. Topol.* 8 (2015), 711–743. [arXiv:1209.2613v4](https://arxiv.org/abs/1209.2613v4).
27. D. A. Lind. The entropies of topological Markov shifts and a related class of algebraic integers. *Ergodic Theory Dynam. Systems* 4 (1984), 283–300. [doi:10.1017/S0143385700002443](https://doi.org/10.1017/S0143385700002443).
28. M. Boyle and D. Lind. Small polynomial matrix presentations of non-negative matrices. *Linear Algebra Appl.* 355 (2002), 49–70.
29. Y. Verberne. A construction of pseudo-Anosov homeomorphisms using positive twists. *Algebr. Geom. Topol.* 23 (2023), 1601–1639. [arXiv:1907.05467v1](https://arxiv.org/abs/1907.05467v1).
30. R. Kenyon. Pseudo-Anosov mappings and toral automorphisms. 2019, withdrawn 2020. [arXiv:1912.09385](https://arxiv.org/abs/1912.09385).
31. M. Yazdi. Degrees of stretch factors and counterexamples to Farb's conjecture. 2017, superseded by [5]. [arXiv:1711.06885v1](https://arxiv.org/abs/1711.06885v1).
32. Can every bi-Perron unit occur as a surface stretch factor after taking a power? Problem 823 in the collection [MColbrook/AIM](https://github.com/MColbrook/AIM/blob/29860350ae22fb3bd104cc0ba0c1051a9219b537/problems/823-can-every-bi-perron-unit-occur-as-a-surface-stretch-factor-after-taking-a-power.md).
