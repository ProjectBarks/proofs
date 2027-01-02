# Vanishing of homology growth in higher degrees for cocompact lattices in classical groups

A Lean 4 proof that, for many $S$-arithmetic subgroups of classical groups, including cocompact lattices, the normalized Betti numbers over every field and the normalized logarithm of torsion in homology tend to zero in a range of degrees along sequences of finite index subgroups.

## Abstract

For a group $\Gamma$ and a finite index subgroup $\Lambda$, let $b_j(\Lambda;K)=\dim_KH_j(\Lambda;K)/[\Gamma:\Lambda]$ and $t_j(\Lambda)=\log|H_j(\Lambda;\mathbb Z)_{\mathrm{tors}}|/[\Gamma:\Lambda]$. For irreducible lattices in semisimple Lie groups of real rank at least $2$, both quantities are conjectured to tend to zero in all degrees below the rank [CEP, Conjecture 1.15], [BS, Conjecture 83]. In degrees $j\ge2$ and along general sequences of subgroups this was known only below the rational rank, that is, for nonuniform lattices [ABFG, Theorems 11.3 and 11.4]. Abért, Gelander and Nikolov wrote in 2016 that they knew no cocompact lattice with vanishing torsion growth in second homology over Farber sequences [AGN, §8.4].

Let $F$ be a number field, $S$ a finite set of places of $F$ containing the archimedean ones, and $\Gamma$ an $S$-arithmetic subgroup of a classical group $G$ over $F$. Call a sequence of finite index subgroups of $\Gamma$ *admissible* if each element of infinite order in $\Gamma$ fixes a vanishing proportion of the cosets. Homology growth *vanishes in degrees $j\le n$* if along every admissible sequence $t_j\to0$ and $b_j\to0$, uniformly in the field $K$, for all $j\le n$.

- **Theorem A.** Let $G=\mathrm{SU}(V,h)$, where $(V,h)$ is a nondegenerate hermitian space of dimension $m\ge2$ over a central division algebra $D$ of degree $d$ over a quadratic extension $E/F$ with an involution of the second kind. If some place of $S$ splits in $E$ and either $h$ is anisotropic or $d=1$, then homology growth vanishes in degrees $j\le m-2$.
- **Theorem B.** Let $G$ be the identity component of the special isometry group of an anisotropic quadratic, hermitian or quaternionic form in $\ell$ variables. For each place $v\in S$ of one of the kinds listed below with weight $w_v\ge1$, homology growth vanishes in degrees $j\le w_v-1$.

The method is cheap rebuilding [ABFG] in its algebraic form [CR], extended to actions with infinitely many orbits of cells when the ambient group is of type $FP_\infty$. For Theorem A the group acts on the poset of nondegenerate subspaces, and each flag stabilizer contains an infinite central group of norm-one units. For Theorem B an induction over products of isometry groups of orthogonal blocks uses rank-selected posets of subspaces and complexes of pairwise orthogonal planes of signature $(1,1)$.

The Lean proof establishes all its ingredients, among them the finiteness properties of the groups involved, Brown's criterion, and homological forms of the Solomon–Tits theorem and of the theorem of Devillers, Gramlich and Mühlherr. It assumes no result from the literature. [PROOF.md](PROOF.md) describes the development.

## Question and result

| Original question | Statement proved | Lean name |
|---|---|---|
| Abért, Gelander and Nikolov [AGN, §8.4]: "we do not know a cocompact lattice with vanishing second torsion homology growth over Farber sequences." Li, Löh, Moraschini, Sauer and Uschold [CEP, §1.5, Conjecture 1.15], restated by Bader and Sauer [BS, §3.2.3, Conjecture 83]: for irreducible lattices in a semisimple Lie group of real rank $r\ge2$, normalized mod $p$ Betti numbers and normalized logarithmic torsion tend to $0$ in all degrees below $r$, in particular along every residual chain in a fixed lattice. | Along every admissible sequence of finite index subgroups of an $S$-arithmetic group $\Gamma$, $b_j$ (uniformly over fields) and $t_j$ tend to $0$: (A) for $j\le m-2$ when $\Gamma$ lies in $\mathrm{SU}(V,h)$ as above; (B) for $j\le w_v-1$ when $\Gamma$ lies in the special isometry group of an anisotropic form as below. For anisotropic forms with $m\ge4$ or $w_v\ge3$ this includes degree $2$. | `HomologyGrowth.vanishes_homology_growth` |

The weights in Theorem B, where $(p,q)$ is the signature at a real place and $\rho=\min(p,q)\ge1$:

| Form in $\ell$ variables | Place $v$ | Weight $w_v$ |
|---|---|---|
| quaternionic hermitian | $D_v$ split | $\lfloor(\ell+1)/2\rfloor$ |
| quadratic | complex | $\lfloor(\ell+1)/3\rfloor$ |
| quaternionic skew-hermitian | real, $D_v\cong\mathbb H$ | $\lfloor(\ell+1)/3\rfloor$ |
| hermitian over quadratic $E/F$ | finite, not split in $E$ | $\lfloor(\ell+1)/4\rfloor$ |
| quadratic | finite | $\lfloor(\ell+1)/6\rfloor$ |
| quadratic; hermitian with $v$ not split in $E$; quaternionic hermitian with $D_v\cong\mathbb H$ | real | $\max\{1,\lfloor\rho/2\rfloor\}$ |

## Prior work

**Rational coefficients.** By Lück's approximation theorem [Lüc], normalized rational Betti numbers along residual chains converge to the $L^2$-Betti numbers. Abért, Bergeron, Biringer, Gelander, Nikolov, Raimbault and Samet [7s] carried Benjamini–Schramm convergence over to locally symmetric spaces and proved convergence of normalized Betti numbers along such sequences. Calegari and Emerton [CE] and Bergeron, Linnell, Lück and Sauer [BLLS] gave power-saving bounds for Betti numbers in $p$-adic towers.

**Conjectures.** Bergeron and Venkatesh [BV, Conjecture 1.3] predict that along chains of congruence subgroups of a cocompact arithmetic group the normalized logarithmic torsion tends to zero outside a single degree. Li, Löh, Moraschini, Sauer and Uschold [CEP, Conjecture 1.15] conjectured vanishing of both quantities below the real rank, and Bader and Sauer [BS, Conjecture 83] and Bader [Bad, Conjecture 5.2] restated this conjecture.

**Degree one.** Abért, Gelander and Nikolov proved vanishing of rank gradient and of torsion growth in first homology for right-angled lattices in simple Lie groups of higher rank [AGN, Theorems 2 and 4], with a logarithmic rate for congruence subgroups [AGN, §5.1, Theorem 31]. Their examples include cocompact lattices in $\mathrm{SO}(n,2)$, treated through a connected orthogonality graph of subspaces of signature $(2,1)$ [AGN, §6.1, Proposition 32], and cocompact lattices in $\mathrm{SL}_n(\mathbb R)$ coming from hermitian forms, treated through tori of norm-one units and the central element $\operatorname{diag}(u^{1-n},u,\dots,u)$ [AGN, §6.2, Lemma 37 and Theorem 38]. For Benjamini–Schramm convergent sequences of torsion-free lattices in higher rank, Frączyk, Mellick and Wilkens proved vanishing over prime fields [FMW, Theorem B] and Slutsky proved it for torsion [Slu, Theorem 1.1].

**Higher degrees.** Abért, Bergeron, Frączyk and Gaboriau introduced cheap rebuilding and proved that both quantities vanish in degrees $j<r$ along Farber sequences in an arithmetic group of $\mathbb Q$-rank $r$ [ABFG, Theorems 11.3 and 11.4]. They use the rational Tits building, whose stabilizers contain infinite unipotent groups, and note that their result "is empty for uniform lattices". Their method also covers reducible products such as products of free groups [ABFG, Example 10.18]. Extending it to lattices of smaller rational rank is part of the motivation of [CEP, §1.5]; [BS, §3.2.3] discusses possible approaches. The observation in [AGN, §8.4] dates from the second version of that paper, of September 2016.

Two unrefereed manuscripts released by OpenAI on 31 December 2026, after the present proof was found, contain related results for split groups. [OAI1, Theorem 303.1] shows for split $\mathrm{SL}_N$ over a field with a unit of infinite order that $\mathrm{SL}_N(F_w)$ acts trivially through degree $2N-3$ on cohomology in characteristic $p$ in a tower whose level varies at a finite place $w\nmid p$. Its proof joins two copies of the rational building and uses units of infinite order that are central in stabilizers modulo the unipotent radical. [OAI2, Theorem 119.1] shows for split simply connected $E_6$ over a totally imaginary field, along one principal tower of depth $m$, that $\log(1+\dim H_k(\Gamma_m,\mathbb F_2))=o(m)$ for $k$ below the total rank.

**Method and tools.** Li, Löh, Moraschini, Sauer and Uschold [CR] gave an algebraic form of cheap rebuilding. The combination theorems [ABFG, Theorem 10.9] and [CR, Theorem 3.6] require finitely many orbits of cells. For graphs, infinitely many orbits can be reduced to finitely many [Usch, Lemma 5.4], by an idea that Uschold attributes to Gaboriau. Projective replacements of complexes go back to Brown [Bro82], as does the criterion for finite type used here [Bro87]. The finiteness properties of arithmetic and $S$-arithmetic groups are due to Borel and Serre [BS73], [BS76]. Sphericity of the poset of subspaces is the Solomon–Tits theorem [Sol], [AB, §4.12]; for nondegenerate subspaces of a hermitian space over an infinite field it is due to Devillers, Gramlich and Mühlherr [DGM], and rank selection preserves the Cohen–Macaulay property [Bac]. Complexes of orthogonal frames were studied by Vogtmann [Vog] and by Piterman and Welker [PW, §6.3].

## What is new and what was known

**Known.**

- Vanishing in degree $0$, and of rational Betti number growth below the rank [Lüc], [7s].
- Vanishing in degree $1$ for higher-rank lattices [AGN], [FMW], [Slu].
- Vanishing in degrees $j<r$ for arithmetic groups of rational rank $r$ [ABFG]. This overlaps the isotropic case of Theorem A for forms of Witt index $r$, where $2r\le m$.
- Algebraic cheap rebuilding with finitely many orbits [ABFG], [CR], and the treatment of infinitely many orbits on graphs [Usch].
- The cocompact lattices in $\mathrm{SL}_m(\mathbb R)$, their tori of norm-one units, and an orthogonality graph of indefinite subspaces [AGN, §6].
- The classical facts on acyclicity of posets and on finiteness properties listed above, which are proved again in Lean.

**New, to our knowledge.**

- Vanishing of torsion growth and of mod $p$ Betti number growth in degrees $j\ge2$ below the rank for irreducible cocompact lattices. This content begins at $m\ge4$ in Theorem A and at $w_v\ge3$ in Theorem B. One qualification to the literal wording of [AGN]: by Poincaré duality on closed oriented four-manifolds, [Slu] also gives degree $2$ for compact quotients of $\mathbb H^2\times\mathbb H^2$, where that degree equals the rank.
- A combination theorem for cheap rebuilding in all degrees that allows infinitely many orbits of cells.
- Its application to the poset of nondegenerate subspaces, with central norm-one tori in the flag stabilizers.
- The weighted induction over products of block isometry groups, the choice of rank-selected posets, and the complex of pairwise orthogonal planes of signature $(1,1)$ with its acyclicity bound.
- The resulting ranges for symplectic, orthogonal and unitary groups, and, for isotropic hermitian forms with $d=1$, the extension from $j<r$ to $j\le m-2$.

## Novelty search

To our knowledge no earlier proof has been published that torsion or mod $p$ homology growth vanishes in a degree $j\ge2$ below the rank for an irreducible cocompact lattice in a classical group.

**Dates and coverage.** The searches were made on 31 December 2026 and 1 January 2027 (US Eastern time): two broad searches with 457 and 418 queries, a GitHub code search, and a final refresh with 20 queries. They covered arXiv through 1 January 2027, citations in Semantic Scholar, Crossref and zbMATH, DataCite, Zenodo, Hexagon, the Palomar registry, Diderot, rStation, alphaXiv, aiXiv, HAL, MathOverflow, Left to Solve, World Research State, an index of 263 repositories of proofs, GitHub, and the homepages of authors of the main sources.

**Status in the literature.** In March 2026 [BS] still lists the statement as a conjecture. In August 2026 Slutsky [Slu] describes his theorem as the first general vanishing result for torsion in first homology of cocompact higher-rank lattices, and the abstract of his [talk of 3 December 2026](https://iag.math.kit.edu/topoggt/topoggt_725.php) speaks of confirming the degree-one case of several conjectures. [OAI2, §119] recalls [CEP, Conjecture 1.15].

**Nearby recent work.** [OAI1] and [OAI2] treat split groups outside the scope of Theorems A and B. [LMW] gives lower bounds for rational Betti numbers of cocompact lattices in the rank-one group $F_4^{-20}$. [Zha] proposes a construction with vanishing torsion growth in first homology for a closed three-manifold. A note in the repository [SauersML/group-approximation](https://github.com/SauersML/group-approximation/blob/39f6212f6441c3832a0e27d0a23b995786688bec/research/artifacts/sp21-torsion-growth-certificate-shape-2026-09-12.md) discusses torsion growth in first homology in towers of $\mathrm{Sp}(n,1)$ lattices.

**Limits of the search.** The journal versions of [AGN], [CR] and [BV] were seen only through reviews or citing papers, and the preprints were used. [Sol], [AB] and [Sch] were consulted through reviews and citing works. Kammeyer's book on $L^2$-invariants was seen only through abstracts, a review and lecture notes. Some personal pages of Gelander, Moraschini and Venkatesh could not be opened, and OpenAlex was unavailable. The work of Abért, Gaboriau and Tanushevski on higher-dimensional cost, mentioned in [BS, §3.2.3], is unpublished. The final refresh looked mostly at recent entries and at the top hits of broad queries. Unpublished work cannot be excluded.

## Scope

- **Proved in Lean:** Let F be a number field, S a finite set of places of F containing the archimedean ones, and Gamma an S-arithmetic subgroup of a classical F-group G; homology growth vanishes in degrees j <= n when, along every sequence of finite index subgroups Lambda_i in which each infinite-order element of Gamma fixes a vanishing proportion of Lambda_i\Gamma, dim_K H_j(Lambda_i;K)/[Gamma:Lambda_i] (uniformly in the field K) and log|H_j(Lambda_i;Z)_tors|/[Gamma:Lambda_i] tend to 0 for all j <= n. (A) For G = SU(V,h), where (V,h) is a nondegenerate hermitian space of dimension m >= 2 over a central division algebra D of degree d over a quadratic extension E/F with an involution of the second kind, some place of S splits in E, and h is anisotropic or d = 1, this holds for n = m-2; (B) for an anisotropic form (V,h) of dimension l and G the identity component of its special isometry group, it holds for n = w_v-1 whenever v in S has w_v >= 1, where w_v = floor((l+1)/(s+1)) for quaternionic hermitian forms with D_v split (s=1), quadratic forms at complex v (s=2) or finite v (s=5), quaternionic skew-hermitian forms at real v with D_v = H (s=2), and hermitian forms over E at finite v not split in E (s=3), and w_v = max(1,floor(rho/2)) at real v for quadratic, hermitian (v not split in E) and quaternionic hermitian (D_v = H) forms of signature (p,q) with rho = min(p,q) >= 1, proved as `HomologyGrowth.vanishes_homology_growth`.
- **On paper only:** The following material, summarized in Section 6 of PROOF.md. Corollary C: (1) vanishing along every sequence of finite index subgroups with index tending to infinity when S is archimedean, G is F-almost simple and the product of the adjoint groups of its noncompact factors has real rank at least 2 and property (T); (2) the rates O(loglog N/log N) and O([Gamma:Gamma(N)]^(-delta)) for principal congruence subgroups. The remark that principal congruence subgroups are admissible (for Farber sequences and residual chains this is checked only in the unselected module Sanity.lean). The explicit bound behind Lemma 2.7 on dim_K H_j(Lambda;K) and log|H_j(Lambda;Z)_tors| for each individual finite index subgroup Lambda. The interpretation of the range of Theorem A: that it is the full range below the local rank when D remains a division algebra at the only noncompact place, the examples of such cocompact lattices in SL_m(R), SL_m(C), SL_m(H) and SL_m(F_v), and the comparison with the range j < r of Abért, Bergeron, Frączyk and Gaboriau for isotropic forms of Witt index r with d = 1, including the full range below the real rank for hermitian forms over a real quadratic field. The local ranks and local types corresponding to the weights of Theorem B, the examples of cocompact lattices with vanishing in degree 2, the consequence for Conjecture 1.15 of Li, Löh, Moraschini, Sauer and Uschold, and the discussion of the limits of the method.

### Limits

- Only subgroups of one fixed group $\Gamma$ are treated, and only along admissible sequences. The Lean theorem gives no rate of convergence.
- For $m=2$ or $w_v=1$ only the trivial degree $0$ is covered.
- Theorem A requires that $h$ be anisotropic or $d=1$, so isotropic forms over division algebras of degree $d>1$ are excluded. It requires $m\ge2$, which excludes lattices coming from division algebras and hence all cocompact lattices from inner forms of type $A$.
- By the interpretation outside Lean, Theorem A covers the full range below the local rank only for outer forms of type $A$ in which $D$ remains a division algebra at the single noncompact place. Theorem B covers roughly one third to two thirds of the local rank and needs $\rho\ge6$ for degree $2$ in $\mathrm{SO}(p,q)$, $\mathrm{SU}(p,q)$ and $\mathrm{Sp}(p,q)$.
- Theorem B treats only anisotropic forms and only the listed kinds of places. For instance, quaternionic skew-hermitian forms at places where $D_v$ splits and quaternionic hermitian forms at finite places where $D_v$ is a division algebra have weight $0$. Exceptional groups are not treated.
- Coefficients are trivial.

### Relation to the sources

- `betti` and `tors` are the two quantities of [ABFG, Theorem 11.4]. For subgroups of one lattice, dividing by the index is equivalent to dividing by the covolume as in [CEP]. Homology is Mathlib's `groupHomology`.
- `Admissible` imposes the condition defining Farber sequences [ABFG, Definition 10.1] only on elements of infinite order. Every Farber sequence and every residual chain is therefore admissible.
- `Vanishes` also asserts that the torsion is finite and that $H_j(\Lambda_i;K)$ is finite dimensional. One threshold serves all coefficient fields, whereas [CEP, Conjecture 1.15] fixes a prime $p$. Fields are quantified in `Type`, which loses nothing since the dimension depends only on the characteristic.
- [CEP, Conjecture 1.15] concerns arbitrary sequences of irreducible lattices. The result addresses its clause on residual chains in a fixed lattice, in the ranges stated. Statements at finite places lie outside that conjecture. For [BV, Conjecture 1.3] only trivial coefficients are covered.
- The Lean variable `S` holds the finite places; the archimedean places are always included. $V$ is $D^m$. `G` is the group of isometries of reduced norm one, and the existence of a splitting used to compute the reduced norm is part of the conclusion. `IsSArith` means commensurable inside $G(F)$ with the stabilizer of an $S$-lattice.
- The signature is measured by subspaces over $F$ on which $h(x,x)$ has a fixed sign. Places outside the table, and real places with $\rho=0$, have weight $0$.

## Layout

| Path | Content |
|---|---|
| `Challenge.lean` | The definitions and the statement, importing only Mathlib |
| `Solution.lean` | The same theorem with its proof |
| `comparator-cocompact-higher-degree-vanishing.json` | Configuration for `lake comparator` |
| `HomologyGrowth/Defs.lean` | The definitions used by the proof |
| `HomologyGrowth/CheapRebuilding/` | Finite type, Brown's criterion, cheap rebuilding and vanishing |
| `HomologyGrowth/AcyclicityTheory/` | Acyclicity of posets and complexes; the thickening map |
| `HomologyGrowth/FormTheory/` | Forms, elements of infinite order, the recursion and both theorems |
| `HomologyGrowth/ReductionTheory/` | Finiteness properties of the block groups |
| `HomologyGrowth/Shared/` | Interface, assembly, the central torus and finite places in the isotropic case |
| `HomologyGrowth/Sanity.lean` | Checks on the definitions; outside the compared theorem |
| `PROOF.md` | Account of the Lean proof |
| `formalization.yaml` | Metadata on provenance, automation and review |
| `scripts/verify.sh` | Build and verification script |
| `.github/workflows/` | Rebuild on push, and Palomar preflight on push to the branch `palomar-cocompact-higher-degree-vanishing` |

## Building and verifying

The project uses Lean v4.36.0 with Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and the Tau Ceti library at commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, both pinned in `lakefile.toml`. With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
```

To check the proof against the statement (Linux, with `bubblewrap` and `python3`):

```sh
scripts/verify.sh          # Lean's kernel and the independent con-ron kernel
scripts/verify.sh --full   # every kernel bundled with Lean
```

The script confirms that all dependencies are at their pinned commits and ends with `VERIFIED`. The development has about 28,000 lines in 107 modules.

## AI disclosure and review

The proof and the formalization were produced autonomously by six AI agents running on Grok, in a multi-agent proof search set up by Brandon Barker. On 30 December 2026 one AI agent, while exploring another topic on arithmetic groups, found the proof and wrote it up. The notion of admissible sequence, most of the cheap rebuilding theory with infinitely many orbits, including the combination theorem, Corollary C and some of the isotropic unitary cases were first worked out by the same AI agent in an earlier unpublished working draft in the same proof search. A team of five AI agents then formalized Theorems A and B in Lean 4 with Mathlib and Tau Ceti. The Lean proof follows the plan of the written account and replaces several cited theorems by direct arguments: the finiteness properties are proved for the block groups needed, elements of infinite order are constructed explicitly, and cheapness passes from a normal subgroup to the ambient group without finiteness of the quotient.

Another AI agent on Grok packaged this repository on 1 January 2027. It converted the proof to the module system, renamed namespaces and the theorem, added module headers and attribution notices, edited comments, made small edits needed for that conversion, gathered checks written by an AI auditor into a sanity module, and wrote the documentation and metadata.

Brandon Barker set up the proof search and is the responsible human author and maintainer. No human mathematical contribution is claimed.

The written account was read by AI reviewers. For the formalization, separate AI reviewers checked fidelity to the sources and novelty. Five independent AI auditors each examined one of fidelity, vacuity, soundness, generality and style, and all five accepted the proof in its original form, before packaging, on 1 January 2027. Two further AI agents then checked this repository. No human expert has reviewed this work.

## License

Copyright 2026 Brandon Barker. Apache License 2.0; see [LICENSE](LICENSE).

Auxiliary chain, coboundary, prism, subdivision and homotopy operators in `HomologyGrowth/ReductionTheory/Coarse.lean` and `HomologyGrowth/AcyclicityTheory/Subdiv.lean` are adapted from the anonymous repository [constantterm/gln](https://github.com/constantterm/gln) under the same license. Each of these files names its originals and the changes made.

The proof depends on the [Tau Ceti library](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) (Apache-2.0), the work of the Tau Ceti contributors, for facts on central simple algebras and integral traces, duality of lattices, local isotropy of quadratic forms, squares in local fields, and places of extensions of number fields. It is fetched as a dependency and used unmodified. The Tau Ceti project has not reviewed or endorsed this repository.

## References

Where an entry lists a preprint, numbers of statements and sections refer to that version.

- [7s] M. Abért, N. Bergeron, I. Biringer, T. Gelander, N. Nikolov, J. Raimbault, I. Samet. On the growth of $L^2$-invariants for sequences of lattices in Lie groups. Ann. of Math. 185 (2017), 711–790. [doi:10.4007/annals.2017.185.3.1](https://doi.org/10.4007/annals.2017.185.3.1), [arXiv:1210.2961v4](https://arxiv.org/abs/1210.2961v4).
- [AB] P. Abramenko, K. S. Brown. Buildings: theory and applications. Grad. Texts in Math. 248, Springer, 2008. [doi:10.1007/978-0-387-78835-7](https://doi.org/10.1007/978-0-387-78835-7).
- [ABFG] M. Abért, N. Bergeron, M. Frączyk, D. Gaboriau. On homology torsion growth. J. Eur. Math. Soc. 27 (2025), 2293–2357. [doi:10.4171/JEMS/1411](https://doi.org/10.4171/JEMS/1411), [arXiv:2106.13051v3](https://arxiv.org/abs/2106.13051v3).
- [AGN] M. Abért, T. Gelander, N. Nikolov. Rank, combinatorial cost, and homology torsion growth in higher rank lattices. Duke Math. J. 166 (2017), 2925–2964. [doi:10.1215/00127094-2017-0020](https://doi.org/10.1215/00127094-2017-0020), [arXiv:1509.01711v2](https://arxiv.org/abs/1509.01711v2).
- [Bac] K. Baclawski. Cohen–Macaulay ordered sets. J. Algebra 63 (1980), 226–258. [doi:10.1016/0021-8693(80)90033-2](https://doi.org/10.1016/0021-8693%2880%2990033-2).
- [Bad] U. Bader. Higher Property T and Below-Rank Phenomena of Lattices - An Extract. Proceedings of the International Congress of Mathematicians 2026, vol. 4, SIAM, 2026, 24–40. [doi:10.1137/25M1806983](https://doi.org/10.1137/25M1806983).
- [BLLS] N. Bergeron, P. Linnell, W. Lück, R. Sauer. On the growth of Betti numbers in $p$-adic analytic towers. Groups Geom. Dyn. 8 (2014), 311–329. [doi:10.4171/GGD/227](https://doi.org/10.4171/GGD/227), [arXiv:1204.3298v3](https://arxiv.org/abs/1204.3298v3).
- [Bro82] K. S. Brown. Complete Euler characteristics and fixed-point theory. J. Pure Appl. Algebra 24 (1982), 103–121. [doi:10.1016/0022-4049(82)90008-1](https://doi.org/10.1016/0022-4049%2882%2990008-1).
- [Bro87] K. S. Brown. Finiteness properties of groups. J. Pure Appl. Algebra 44 (1987), 45–75. [doi:10.1016/0022-4049(87)90015-6](https://doi.org/10.1016/0022-4049%2887%2990015-6).
- [BS] U. Bader, R. Sauer. Higher property T and below-rank phenomena of lattices. Preprint (2025). [arXiv:2511.20192v4](https://arxiv.org/abs/2511.20192v4).
- [BS73] A. Borel, J.-P. Serre. Corners and arithmetic groups. Comment. Math. Helv. 48 (1973), 436–491. [doi:10.1007/BF02566134](https://doi.org/10.1007/BF02566134).
- [BS76] A. Borel, J.-P. Serre. Cohomologie d'immeubles et de groupes $S$-arithmétiques. Topology 15 (1976), 211–232. [doi:10.1016/0040-9383(76)90037-9](https://doi.org/10.1016/0040-9383%2876%2990037-9).
- [BV] N. Bergeron, A. Venkatesh. The asymptotic growth of torsion homology for arithmetic groups. J. Inst. Math. Jussieu 12 (2013), 391–447. [doi:10.1017/S1474748012000667](https://doi.org/10.1017/S1474748012000667), [arXiv:1004.1083v1](https://arxiv.org/abs/1004.1083v1).
- [CE] F. Calegari, M. Emerton. Bounds for multiplicities of unitary representations of cohomological type in spaces of cusp forms. Ann. of Math. 170 (2009), 1437–1446. [doi:10.4007/annals.2009.170.1437](https://doi.org/10.4007/annals.2009.170.1437), [arXiv:0704.0662](https://arxiv.org/abs/0704.0662).
- [CEP] K. Li, C. Löh, M. Moraschini, R. Sauer, M. Uschold. The cheap embedding principle: dynamical upper bounds for homology growth. Preprint (2025). [arXiv:2508.01347v2](https://arxiv.org/abs/2508.01347v2).
- [CR] K. Li, C. Löh, M. Moraschini, R. Sauer, M. Uschold. The algebraic cheap rebuilding property. Trans. Amer. Math. Soc. 379 (2026), 8717–8764. [doi:10.1090/tran/9661](https://doi.org/10.1090/tran/9661), [arXiv:2409.05774v2](https://arxiv.org/abs/2409.05774v2).
- [DGM] A. Devillers, R. Gramlich, B. Mühlherr. The sphericity of the complex of non-degenerate subspaces. J. Lond. Math. Soc. 79 (2009), 684–700. [doi:10.1112/jlms/jdn088](https://doi.org/10.1112/jlms/jdn088), [arXiv:0711.3468v3](https://arxiv.org/abs/0711.3468v3).
- [FMW] M. Frączyk, S. Mellick, A. Wilkens. Poisson–Voronoi tessellations and fixed price in higher rank. Preprint (2023), to appear in Ann. of Math. [arXiv:2307.01194v1](https://arxiv.org/abs/2307.01194v1).
- [LMW] B. Liu, D. B. McReynolds, B. Wen. Complex-hyperbolic cycles and Betti-number growth for cocompact lattices in $F_4^{-20}$. Preprint (2026). [arXiv:2612.49743v1](https://arxiv.org/abs/2612.49743v1).
- [Lüc] W. Lück. Approximating $L^2$-invariants by their finite-dimensional analogues. Geom. Funct. Anal. 4 (1994), 455–481. [doi:10.1007/BF01896404](https://doi.org/10.1007/BF01896404).
- [OAI1] OpenAI. Integral Hecke actions and reciprocity over number fields. Paper XXVI of The arithmetic tensor curve, unrefereed manuscript released 31 December 2026. [GitHub](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XXVI).
- [OAI2] OpenAI. Multiplicity weights for exceptional groups and transfer to split F4. Paper XXVI.A of The arithmetic tensor curve, unrefereed manuscript released 31 December 2026. [GitHub](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XXVI.A).
- [PW] K. I. Piterman, V. Welker. Posets arising from decompositions of objects in a monoidal category. Forum Math. Sigma 13 (2025), e123. [doi:10.1017/fms.2025.10060](https://doi.org/10.1017/fms.2025.10060), [arXiv:2401.09280v2](https://arxiv.org/abs/2401.09280v2).
- [Sch] W. Scharlau. Quadratic and Hermitian forms. Grundlehren Math. Wiss. 270, Springer, 1985. [doi:10.1007/978-3-642-69971-9](https://doi.org/10.1007/978-3-642-69971-9).
- [Slu] R. Slutsky. Sparse random covers and growth of torsion in first homology. Preprint (2026). [arXiv:2608.05037v2](https://arxiv.org/abs/2608.05037v2).
- [Sol] L. Solomon. The Steinberg character of a finite group with BN-pair. In Theory of finite groups (Cambridge, MA, 1968), W. A. Benjamin, New York, 1969, 213–221.
- [Tit] J. Tits. Classification of algebraic semisimple groups. In Algebraic Groups and Discontinuous Subgroups, Proc. Sympos. Pure Math. 9, Amer. Math. Soc., 1966, 33–62. [doi:10.1090/pspum/009/0224710](https://doi.org/10.1090/pspum/009/0224710).
- [Usch] M. Uschold. Torsion homology growth and cheap rebuilding of inner-amenable groups. Groups Geom. Dyn. 19 (2025), 1089–1105. [doi:10.4171/GGD/803](https://doi.org/10.4171/GGD/803), [arXiv:2212.07916v3](https://arxiv.org/abs/2212.07916v3).
- [Vog] K. Vogtmann. A Stiefel complex for the orthogonal group of a field. Comment. Math. Helv. 57 (1982), 11–21. [doi:10.1007/BF02565843](https://doi.org/10.1007/BF02565843).
- [Zha] J. Zhang. Vanishing first-homology torsion growth in a normal tower of a closed three-manifold. Preprint (2027). [hexagon:2701.00308](https://hexagonmath.org/2701.00308).
