# Finite congruence kernel for division algebras of degree 6 over Q with real points SL_3(H)

A Lean 4 proof that the congruence kernel of $SL_1(D)$ is finite and central for every division algebra $D$ of degree 6 over $\mathbb Q$ with $\mathbb R\otimes D\cong M_3(\mathbb H)$ and every admissible finite set $S$ of places.

## Abstract

Let $D$ be a central division algebra of degree 6 over $\mathbb Q$ such that $\mathbb R\otimes D$ is the algebra $M_3(\mathbb H)$ of $3\times3$ matrices over Hamilton's quaternions, and let $G=SL_1(D)$ be the group of elements of reduced norm one. Let $S$ be a finite set of places of $\mathbb Q$ that contains the real place and no prime $p$ at which $\mathbb Q_p\otimes D$ is a division algebra. We prove that the congruence kernel $C^S(G)$ is finite, lies in the center of the S-arithmetic completion $\widehat G$ and is isomorphic to the Pontryagin dual of the metaplectic kernel $M(S,G)$. It has order at most 2, and order 1 if $S$ contains a prime.

Jean-Pierre Serre asked in 1970 [1, p. 489, footnote 1] whether the congruence kernel of a simply connected simple group is finite whenever the sum of its relative ranks at the places of $S$ is at least two. For the groups above this sum is at least two for every admissible $S$, since $G(\mathbb R)\cong SL_3(\mathbb H)$ has real rank two. Raghunathan settled the conjecture for isotropic groups [2, 3; 4, §5.1], and Kneser, Rapinchuk and Tomanov for many anisotropic groups of classical type [5; 4, §5.3]. For $SL_1(D)$ the known results that assume no further hypothesis on the group concern infinite sets $S$ [6, 7, 8, 9]. Prasad and Rapinchuk recorded that centrality "is not known for any anisotropic inner form" of type $A_n$ [4, §5.1]. Rapinchuk and Tralle wrote that the conjecture "remains completely open for anisotropic groups of types $A_n$" [8, §8.1], and in 2026 Avni and Meiri called $SL_1(D)$ "a main unresolved case" [10, §4.1]. Kammeyer and Kionke left lattices in $SL_m(\mathbb H)$ out of their theorems on profinite rigidity for lack of this property [11, Theorem 1.1; 12, Theorem 3.14].

The proof treats $S=\{\infty\}$ first. Following the computation of the metaplectic kernel by Prasad and Rapinchuk [13], every central quotient of the kernel $C$ has order at most 2. Following their centrality criteria [6] and Rapinchuk's argument for sets of positive density [9], the places that act trivially on a noncentral quotient have upper Dirichlet density zero. Fix $s\in D$ with $s^2=r<0$ and let $c$ be conjugation by $s$. For suitable $g$ in the arithmetic group $\Gamma$, the commutator $t=[g,c]$ lies in a quaternion algebra over a complex cubic field $L$, and the fundamental unit $\varepsilon$ of $L$ commutes with $t$ and $s$. We produce many such cubics through prime cofactors and test them at a growing number of primes that move the kernel. Over each cubic there are about as many double cosets as the class number of $L$, and a measure on $\Gamma$ that equidistributes in finite quotients gives the elements detected at some test prime a mass that decays only polylogarithmically. An abelian or nonabelian layer below the central quotient of $C$ would confine these elements to an exponentially small part of a finite quotient of $\Gamma$. This excludes both kinds of layer. [PROOF.md](PROOF.md) describes the argument.

Every step is proved in Lean, and the theorem has no hypothesis. The development includes strong approximation, control of finite quotients of $G(\mathbb Q)$, the bound on central quotients of $C$, almost strong approximation in tori, Eichler's theorem in the centralizer of $s$, the Hasse–Minkowski theorem for ternary forms, decay of matrix coefficients on $SL_3(\mathbb H)$ and a lower bound for class number times regulator of complex cubic fields. Class field theory comes from the TauCeti library. The general scheme and much of the Lean code build on four other results from the same proof search [14, 15, 16, 17].

## Question and result

| Question | Statement proved | Lean name |
|---|---|---|
| **Serre** [1], p. 489, footnote 1, translated from French: "Of course, an analogous problem arises for every simply connected simple algebraic group $G$. [...] More precisely, is it true that $C(G)$ is finite if $s\ge2$, and infinite if $s=1$?" Here $s$ is the sum of the relative ranks of $G$ at the places of $S$. | For $G=SL_1(D)$ as above, where this sum is at least 2, the kernel $C^S(G)$ is finite and central for every admissible finite $S$. | `DegreeSixKernel.finite_congruence_kernel`, conjunct `Conclusion` |
| **Prasad and Rapinchuk** [4], §5.1: "At the time of this writing, the centrality of $C^S(G)$ in the higher rank case of Serre's conjecture is not known for any anisotropic inner form, and for most of the anisotropic outer forms, of type $A_n$". | Centrality for the inner forms of type $A_5$ over $\mathbb Q$ with $G(\mathbb R)\cong SL_3(\mathbb H)$. | Same theorem, conjunct `Conclusion` |
| **Avni and Meiri** [10], §4.1: "a main unresolved case of the CSP arises when $G$ is an anisotropic inner form of type $A_n$, i.e., $G=SL_1(D)$, for a central division algebra $D/K$ with $\mathrm{rank}_S(G)\ge2$." | The same case. | Same theorem, conjunct `Conclusion` |
| Non-degeneracy of the definitions | Such an algebra $D$ exists, and each has a splitting and a maximal order. The completion induces the S-arithmetic topology on $G(\mathbb Q)$ and maps onto $G(\mathbb A_S)$. | Same theorem |

`Challenge.lean` states one theorem:

```lean
theorem finite_congruence_kernel :
    (∃ (D : Type) (_ : DivisionRing D) (_ : Algebra ℚ D),
      Algebra.IsCentral ℚ D ∧ Module.finrank ℚ D = 6 ^ 2 ∧ Quaternionic D) ∧
    ∀ (D : Type) [DivisionRing D] [Algebra ℚ D] [Algebra.IsCentral ℚ D]
      [FiniteDimensional ℚ D], Module.finrank ℚ D = 6 ^ 2 → Quaternionic D →
      Nonempty (Splitting D 6) ∧ (∃ O : Submodule ℤ D, IsMaxOrder O) ∧
      ∀ (φ : Splitting D 6) (O : Submodule ℤ D) (hO : IsMaxOrder O)
        (S : Finset Place), (∀ v ∈ S, ¬ Anisotropic D v) → Conclusion φ hO.1 S
```

`lake comparator` matches the proof in `Solution.lean` against this statement and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`.

### The formal statement

`Challenge.lean` contains every definition the statement needs and imports only Mathlib. The proof uses the same definitions from `DegreeSixKernel/Defs.lean`.

`Quaternionic D` says that $\mathbb R\otimes D$ is isomorphic to $M_3(\mathbb H)$ as an $\mathbb R$-algebra. A `Splitting D 6` is a $\mathbb Q$-algebra map $D\to M_6(\overline{\mathbb Q})$, and the reduced norm `nrd` is the determinant under it, extended to base changes by `nrdBase`. The group `G` consists of the elements of reduced norm one. `Anisotropic D v` says that every nonzero element of $\mathbb Q_v\otimes D$ is a unit.

In the Lean code, `S` holds only the finite places of $S$. The real place always belongs to the full set, because `Adeles S` is the restricted product of the fields $\mathbb Q_v$ for $v\notin S$. The group `GA` consists of the norm-one units of $\mathbb A_S\otimes D$, with the module topology.

An order is a finitely generated subring of $D$ spanning $D$ over $\mathbb Q$ (`IsOrder`, `IsMaxOrder`). The group `arith` is the S-arithmetic group $\Gamma_S$ of elements of $G(\mathbb Q)$ that lie, with their inverses, in $\mathcal O\otimes\mathbb Z_S$ (`InOS`).

`Ghat` is the closure of the diagonal image of $G(\mathbb Q)$ in the product of $G(\mathbb A_S)$ with the group of permutations of the cosets in $G(\mathbb Q)$ of all finite-index subgroups of $\Gamma_S$. The projection `theta` to $G(\mathbb A_S)$ has kernel `kernel`. `Metaplectic` is the kernel of restriction from $H^2(G(\mathbb A_S),\mathbb R/\mathbb Z)$, computed with continuous cochains, to $H^2$ of the discrete group $G(\mathbb Q)$.

`Conclusion` asserts that in the topology induced on $G(\mathbb Q)$ the finite-index subgroups of $\Gamma_S$ form a basis of neighborhoods of $1$ (`InducesArithmeticTopology`), that `theta` is surjective, that the kernel is finite, contained in the center of `Ghat` and topologically isomorphic to the Pontryagin dual of the discrete group `Metaplectic`, and that its order is at most 2, and 1 if `S` is nonempty.

## Prior work

| Result | Source |
|---|---|
| The conjecture holds for isotropic groups. | Raghunathan [2, 3], as summarized in [4, §5.1] |
| The congruence kernel is central for certain anisotropic groups, among them unitary groups $SU(V,h)$ of dimension at least four. | Tomanov [5]; see [4, §5.3] and [11, Theorem 2.4] |
| The Margulis–Platonov conjecture holds for $SL_1(D)$. A central congruence kernel is then finite and dual to the metaplectic kernel. | Platonov, Rapinchuk, Raghunathan and Tomanov [18, Chapter IX; 19; 20]; Prasad and Rapinchuk [4, §3.5 and Theorem 2] |
| The metaplectic kernel embeds in the dual of the group of roots of unity and vanishes when $S$ contains a finite place at which $G$ is isotropic. | Prasad and Rapinchuk [13; 4, Theorem 3]; earlier work of Rapinchuk [21] |
| The property holds over semilocal rings. Among inner forms of type $A$ only $A_1$ and $A_3$ are covered. | Sury [22, Theorem 0.2] |
| The kernel is trivial when $S$ is cofinite or contains all but finitely many places of a generalized arithmetic progression. | Prasad and Rapinchuk [6, Theorems 4.3 and B] |
| The kernel is trivial for inner forms of type $A_n$ when $S$ is "d-amenable". The authors know no examples other than cofinite sets and arithmetic progressions with a set of Dirichlet density zero removed. | Radhika and Raghunathan [7, Theorem 1.6] |
| The kernel is trivial when $S$ is a tractable set. The authors call this "the best result available at this point" in the cases where the conjecture remains open. | Rapinchuk and Tralle [8, Theorem 1.5] |
| The kernel is trivial when $S$ has positive Dirichlet density. | Rapinchuk [9, Theorem 1.1]; see also [23, Corollary 1.2], which "does not address Serre's finite-S conjecture" |
| Bounded generation implies finiteness of the kernel. Infinite S-arithmetic subgroups of absolutely almost simple anisotropic groups are never boundedly generated. | Rapinchuk [24, Theorem 5]; Corvaja, Rapinchuk, Ren and Zannier [25, Theorem 1.3] |
| Slow growth of subgroups or of Burnside factors implies the property. | Platonov and Rapinchuk [26, Theorem 1]; Lubotzky [27, Theorem C] |
| The property is equivalent to finite conjugacy width of the profinite completion. | Avni and Meiri [28, Theorem 1.1.3] |
| Property $(\tau)$ for higher-rank lattices, independently of the property. | Bader, Dogon, Glasner and Gorfine [29, Theorem 1.8] |

The case of $SL_1(D)$ has long been singled out. Platonov and Rapinchuk wrote in 1994: "Unfortunately we do not yet know anything about the congruence subgroup problem for anisotropic inner forms of type $A_n$" [18, p. 569]. Raghunathan wrote in 2004 that "Groups of type $A_n$ pose the greatest challenge" [30, p. 304]. Prasad and Rapinchuk counted $SL_1(D)$ among the cases of centrality "which look inaccessible at this time" [4]. In 2026 Rapinchuk wrote that the conjecture "remains completely open for some anisotropic groups that require noncommutative division algebras in their description" [9, §1].

For lattices in $SL_m(\mathbb H)$ in particular, Kammeyer and Kionke excluded these groups from their construction of profinitely isomorphic, noncommensurable cocompact lattices and wrote: "If the congruence subgroup property was known to hold true for higher rank groups of type $A_n$ and $E_6$, all these groups would likewise fall under the conclusion of Theorem 1.1" [11, §1]. They later repeated that the exceptions "are only due to the incomplete status of Serre's conjecture on CSP" [12, after Theorem 3.14].

In December 2026 Calegari announced that an AI system had proved the congruence subgroup property for indefinite quaternion algebras over $\mathbb Q$ with one inverted prime, and that the argument had been put on hold [31, lines 283–289]. That argument was not public on 1 January 2027, and its stated scope does not include the groups treated here.

## What is new and what was known

**New.** To our knowledge, no proof that $C^S(SL_1(D))$ is finite or central for a division algebra $D$ of degree 6 and a finite set $S$, without further hypotheses on the group, was public before this one. The following parts of the method also appear to be new:

- the use of the fundamental unit of a varying complex cubic field, the center of the quaternion algebra containing $[g,c]$, as a witness, for elements $g$ with singular values near $(X,1,1/X)$;
- the production of admissible cubic polynomials through prime cofactors in fixed progressions, together with a number of test primes growing like $\log\log X$, which is available because the primes acting trivially have upper density zero;
- windows in a layer of the kernel built from one fixed vector or point, which serve every large prime and every split regular $t$;
- the lower bound for the relative mass over a single cubic polynomial, for a reductive centralizer, with ray classes corrected at auxiliary primes;
- recovering the missing dimension in the count of undetected cubics through scalar translates, with joint equidistribution of the real eigenvalue and the residue of the operator;
- in the Lean proof, a difference cover that handles Steinberg symbols of order 2 when the absorbing place has local index 3.

**Relation to other work from the same proof search.** Four other results, found and formalized by AI agents in the same proof search, supply the general scheme and parts of the argument. Each step taken from them is proved again here, and the theorem does not depend on their conclusions.

- From the work on cubic division algebras [14]: the finite-level criterion that excludes a layer of the kernel once a slowly decaying mass of elements has a witness that is visibly nontrivial at one of several test primes, the use of units of varying cubic fields as witnesses, the count of double cosets through the class group, windows moved by $t$, and parts of the arguments on strong approximation, finite quotients of $G(\mathbb Q)$, Eichler's theorem and the exclusion of layers.
- From the work on ternary special unitary groups [15]: the use of a two-sided measure, the idea of bounding relative mass from below over one invariant, and parts of the argument excluding nonabelian layers.
- From the work on division algebras of odd degree [16]: parts of the arguments for centrality criteria, the bound on central quotients, decay of matrix coefficients and the exclusion of abelian layers. Pairing two elements of norm one, as works in odd degree, fails for Steinberg symbols of order 2 when the absorbing place has local index 3.
- From the work on quaternion algebras [17]: the shared scheme of excluding layers by counting elements in finite quotients, and parts of the arguments on the completion, Kummer reciprocity, central extensions, approximation in tori, the sieve and the lower bound for class number times regulator. The proof does not use the congruence kernel of any S-arithmetic quaternion group.

The form of the density argument and part of the Lean code on division algebras and their local groups, central extensions, equivariant cochains and the metaplectic kernel, decay of matrix coefficients on cocompact lattices, density bounds for ray classes and approximation in tori come from an unpublished Lean development on the abelianized congruence kernel, written by AI agents in the same proof search.

**Known.** The definitions of the completion, the congruence kernel and the metaplectic kernel follow [4]. The following ingredients are known and are proved again in Lean, in the form needed for these groups:

- The passage from centrality to finiteness and duality with the metaplectic kernel [4, Theorem 2], and the bound on central quotients of $C$, which corresponds to the computation of the metaplectic kernel [13; 4, Theorem 3]. The two-place exactness for Kummer extensions used there is [13, Lemma B]. Raghunathan's surjection of congruence kernels [2, Lemma 6.2] lies behind the passage from $S=\{\infty\}$ to larger $S$.
- Centrality criteria through places that act trivially on a quotient of the kernel [6, Propositions 2.2 and 2.5, Lemmas 2.3 and 2.6, Theorem 3.1].
- That these places have upper Dirichlet density zero. The proof follows Rapinchuk's argument [9, §§3–6], with linearly disjoint tori and a uniform exponent for approximation in tori. Almost strong approximation in tori is due to Rapinchuk and Tralle [8] and Cao and Wang [32].
- Control of finite quotients of $G(\mathbb Q)$, the content of the Margulis–Platonov theorem for $SL_1(D)$ [18, Chapter IX; 19; 20]. The descent through a cyclic extension goes back to Wang [33] and Platonov [34]. Recovering valuations from commuting graphs of finite quotients of $D^\times$ goes back to Rapinchuk, Segev and Seitz [35] and Efrat, Rapinchuk and Segev [36]; the argument used here follows Pstrągowski [37, §2].
- The reduction to abelian and nonabelian layers of the kernel, due to Rapinchuk and developed by Platonov, Rapinchuk, Lubotzky and Segal [38; 26; 27, (2.4)–(2.6); 39, Chapter 7].
- The involution $c$ and the quaternion algebra over a field of half the degree attached to $[g,c]$, from the literature on the Margulis–Platonov conjecture [20, §3]. The same invariant $h=(2+t+t^{-1})/4$ appears in [23, §7.5].
- The theorem of Nakayama and Matsushima on local division algebras [40], strong approximation after Platonov [41], Wang's theorem for cubic division algebras [33], and the classical facts on norms, cocompactness and local groups collected in [18].
- The two-sided measure of the written proof, which corresponds to the geometric side of Jacquet's relative trace formula [42; 43, §4].
- Encoding square classes by self-adjoint operators for a fixed quadratic form, after Bhargava [44] and Bhargava and Gross [45]. Orbits of this kind are counted for statistics of class groups in [46] and [47].
- Schmidt's upper bound for the number of cubic fields [48], Selberg's sieve, the Hasse–Minkowski theorem, Ribet's lemma and the Mautner phenomenon.

Class field theory, local fields, the Brauer group and Bochner's theorem come from the TauCeti library.

The written proof from which this was formalized used the count of cubic fields of Davenport and Heilbronn [49], Oh's bounds on matrix coefficients [50, Theorem 1.1], Stark's lower bound for residues of zeta functions [51] and the Brun–Titchmarsh inequality. The Lean proof replaces them by Schmidt's bound, a decay estimate from Bochner measures, the determinant method and Selberg's sieve. The determinant method rests on the derivative determinant of Green [52] and the auxiliary prime of van Dijk [53], and follows the form of the nonvanishing argument in the note [54]. These attributions are taken from Murphy's repository [55].

**Related methods.** Prasad and Rapinchuk derive centrality from centralizers of torus elements [6, Theorem 3.1] and note that for finite $S$ the relevant quotients of tori have infinite exponent [6, §4]. They also observe that the methods used for the Margulis–Platonov conjecture do not appear adaptable to the congruence kernel for division algebras of degree above 2 [6, Remark 4.4]. The idea of building $\widehat G$ inside $G(\mathbb A_S)$ times a permutation group follows Calegari's repository [31] and reached this work through [17]; no code was taken from [31].

## Novelty search

To our knowledge, no proof or disproof of this statement was public before this one. An AI agent searched the literature on 31 December 2026 (UTC) with about 390 queries and lookups. The search covered arXiv, including full-text search; citing works in Semantic Scholar; keyword searches of Crossref and zbMATH; Zenodo, Hexagon, the Palomar registry, World Research State, rStation, aiXiv, HAL and Left to Solve; MathOverflow; more than 220 repositories of AI-produced proofs; GitHub repositories, issues, pull requests and code; the homepages of authors of the closest work; and the general web. It included other names for the group, such as $SU^*(6)$ and cocompact lattices in $SL_3(\mathbb H)$.

A second search on 1 January 2027 (UTC), with about 330 queries and lookups over the same sources, covered arXiv through that day's listing and more than 260 repositories of AI-produced proofs. A third, shorter search later the same day checked arXiv, GitHub, recent preprints and those repositories, and found no new versions of the closest papers and no new claim.

The search cannot exclude unpublished or private work. Calegari's withheld proof [31] is known only from one paragraph about quaternion algebras over $\mathbb Q$. Tomanov's 1990 note in the Comptes Rendus and Raghunathan's 1991 survey were seen only secondhand. Bhargava's personal homepage refused access, so his department page, arXiv and Hexagon were used. In the third search only the top results of broad queries were read.

## Scope

- **Proved in Lean:** For every central division algebra $D$ of degree 6 over $\mathbb Q$ with $\mathbb R\otimes D\cong M_3(\mathbb H)$ and every finite set $S$ of places of $\mathbb Q$ containing the real place and no prime at which $\mathbb Q_p\otimes D$ is a division algebra, the congruence kernel $C^S(G)$ of $G=SL_1(D)$ is finite, lies in the center of the S-arithmetic completion $\widehat G$ and is isomorphic to the Pontryagin dual of the metaplectic kernel $M(S,G)$, and it has order at most 2, and order 1 if $S$ contains a prime, proved as `DegreeSixKernel.finite_congruence_kernel`.
- **On paper only:** The remarks of Section 13 of the written proof: that the exponents chosen there are generous, why an upper bound for bad polynomials suffices and why the equidistribution step in that count can afford polynomial losses, and that over number fields this is the only inner case with a single isotropic place of type $SL_3(\Delta)$, the remaining inner cases lying over global function fields. They are listed at the end of [PROOF.md](PROOF.md).

### Limits

- **One case.** Only division algebras of degree 6 over $\mathbb Q$ that ramify at the real place are covered. Other degrees, other base fields and algebras of degree 6 that split over $\mathbb R$ are outside the result.
- **Order of the kernel.** When $S=\{\infty\}$ the theorem gives only the upper bound 2. Since $SL_3(\mathbb H)$ is simply connected, the computation of Prasad and Rapinchuk [13, pp. 92–93] gives order exactly 2 in this case. The lower bound is not formalized.
- **No bounds.** The scale at which the contradiction occurs is ineffective, so the proof gives no bound on the level of a congruence subgroup inside a subgroup of given index.
- **Other orders.** The statement concerns maximal orders. S-arithmetic groups defined by other orders are commensurable with these, but that passage lies outside the statement checked here.
- **Consequences.** Applications to profinite rigidity, such as those suggested in [11], are not treated.

### Differences in form from the sources

- In Lean `S` holds only the finite places. Together with the real place it recovers every finite set of places containing the real place (`Sanity.full_S`, `Sanity.hyp_iff`).
- The reduced norm is the determinant under a splitting $D\to M_6(\overline{\mathbb Q})$. The statement quantifies over all splittings.
- Anisotropy at $p$ is stated for the adic completion of $\mathbb Q$ and agrees with the condition that $\mathbb Q_p\otimes D$ is a division algebra (`Sanity.aniso_padic`). Primes at which $D$ becomes a matrix algebra of size at least 2 are admissible (`Sanity.admissible_of_matrix`).
- Membership in $\mathcal O\otimes\mathbb Z_S$ is expressed by clearing denominators supported on $S$ (`Sanity.inOS_iff`, `Sanity.mem_arith_iff`).
- The completion is realized concretely inside $G(\mathbb A_S)$ times a permutation group. That it induces the S-arithmetic topology and maps onto $G(\mathbb A_S)$ is part of the conclusion.
- The metaplectic kernel is computed with continuous cochains, where [4, §3.2] uses measurable ones. By Wigner's results [56], as cited there, the two agree when $S$ contains the archimedean places. The cocycles agree with Mathlib's (`Sanity.cocycle_iff`, `Sanity.mem_M_iff`).
- Algebras range over `Type`, which loses nothing (`Sanity.small_algebra`).
- The argument of the unrefereed preprint [9] is carried out in full inside the completion for $S=\{\infty\}$, without an auxiliary kernel for an infinite set of places.
- Each stage of the written proof has a counterpart in Lean, some by other routes. The involution is adapted to the given order. Finite quotients of $G(\mathbb Q)$ are controlled by a multinorm principle, descent through a cyclic splitting field and a commuting-graph argument. Central quotients are bounded through Steinberg symbols and a difference cover. The analytic inputs are replaced as described above, a discrete count along a line replaces the two-sided average, and single factors replace blocks in the nonabelian case.

These checks are in `DegreeSixKernel/Sanity.lean`.

## Layout

| Path | Content |
|---|---|
| `Challenge.lean` | The definitions and the statement, importing only Mathlib. |
| `Solution.lean` | The same theorem, proved from `DegreeSixKernel/KernelCore/`. |
| `comparator-full-kernel-sl3h.json` | Configuration for `lake comparator`. |
| `DegreeSixKernel/Defs.lean`, `Imports.lean` | The definitions used in the statement, and the library imports. |
| `DegreeSixKernel/KernelCore/` | Intermediate statements and assembly (`Defs.lean`, `Asm.lean`, `Orbits.lean`); orders and local groups (`Ord/`, `Loc/`); strong approximation and the completion (`Ap/`, `Gr/`); embeddings (`EM/`, `OR/`); finite quotients of $G(\mathbb Q)$ (`AM/`, `MN/`, `DT/`, `TR/`, `MP/`); the global model over one cubic (`Ob/`); duality and general $S$ (`Br/`); an example (`Ex/`). |
| `DegreeSixKernel/LatticeDecay/` | Centrality criteria and the density argument (`Mv/`, `Dn/`); Eichler's theorem in the centralizer (`Ei/`); cocompactness, the measure and decay of matrix coefficients (`Rl/`, `Hq/`, `Sh/`). |
| `DegreeSixKernel/CubicSupply/` | Cubic fields and Schmidt's bound (`Ar/`); the family and the sieve (`Sv/`, `Pr/`); class number times regulator (`Zeta/`); double cosets over one cubic (`Ob/`); the mass criterion (`Sup/`). |
| `DegreeSixKernel/CountCover/` | The bound on central quotients (`Mt/`); ternary forms and Hasse–Minkowski (`Cl/`, `HM/`); encoding by self-adjoint operators (`En/`); the count of undetected cubics (`Sg/`, `Cnt/`). |
| `DegreeSixKernel/LayerExclusion/` | Arithmetic of the global model (`Ar/`, `Iso/`); windows at test primes (`Mod/`); shared facts on layers (`L/`); exclusion of abelian (`AB/`) and nonabelian (`NL/`) layers. |
| `DegreeSixKernel/Sanity.lean` | Checks on the meaning of the definitions; outside the compared target. |
| `TauCeti/` | Modules of the TauCeti library used by the proof. |
| `PROOF.md` | Account of the proof. |
| `formalization.yaml` | Metadata on provenance, automation and review. |
| `scripts/verify.sh` | Build and verification script. |
| `.github/workflows/` | Automatic rebuild, and a Palomar preflight. |

### Reading notes

- The definitions of the statement live in the namespace `DegreeSixKernel`. Each of the five parts has its own namespace, named after its folder.
- A "contract" is an intermediate statement. Each part proves some contracts, taking others as hypotheses. `KernelCore.solved_of` joins them, and the main theorem has no hypothesis.
- Numbered lemmas, propositions and sections in comments refer to the unpublished written proof from which this was formalized. [PROOF.md](PROOF.md) uses the same numbers. In `CountCover/HM/` and `CubicSupply/Zeta/Det/` such numbers refer to the sources cited in those files, and "the companion" in `CubicSupply/Zeta/Det/` is the note [54].
- Comments that cite Prasad–Rapinchuk refer to [6], except that "Prasad–Rapinchuk 1996" is [13].
- The proof was written outside the module system, so modules import the private data of the libraries through `DegreeSixKernel/Imports.lean`.

## Building and verifying

The project uses Lean v4.36.0 and Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The TauCeti modules it needs are included in `TauCeti/`. With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
```

To check the proof against the statement (Linux, with `bubblewrap` and `python3`):

```sh
scripts/verify.sh          # Lean's kernel and the independent con-ron kernel
scripts/verify.sh --full   # every kernel bundled with Lean
```

The script confirms that all dependencies are at their pinned commits and ends with `VERIFIED`. The proof has about 110,000 lines in about 450 modules, besides about 1,570 modules of TauCeti, so building and verifying take about an hour.

## AI disclosure and review

The proof and the formalization were produced autonomously by six AI agents running on Grok, in a multi-agent proof search set up by Brandon Barker. On 30 December 2026 one AI agent found the proof and wrote it up, and a team of five AI agents then formalized it in Lean 4 with Mathlib and TauCeti. The work builds on four other results from the same search, cited in this repository, and the Lean proof takes other routes than the written proof in several places. Several steps were worked out earlier in unpublished working drafts on paper by AI agents in the same proof search: pairing the commutator [g, c] with a commuting element, the treatment of an involution and of quadruples of points, layers below the central quotient, the canonical lift of t over a double coset, the holonomy count, the count over a Siegel set, the choice of a reference root and of the lattice, the controlled determinant and the commuting-graph argument. Such drafts also delimited this case and suggested using the torus of the cubic field.

A further AI agent, running on Grok, packaged this repository on 1 January 2027. It split the proof into modules, renamed namespaces, added module headers and attribution notices, removed internal comments, made small edits needed for that conversion, assembled the sanity checks and wrote the documentation and metadata. No human mathematical contribution is claimed.

Separate AI reviewers checked fidelity to the sources and novelty. Five independent AI auditors each examined one of fidelity, vacuity, soundness, generality and style, and all accepted the proof on 1 January 2027. They audited the proof in its original form, before packaging. On 1 January 2027 two further AI agents checked this repository's citations, provenance and metadata against the sources. **No human expert has reviewed this work.**

## License

Copyright 2026 Brandon Barker. Apache License 2.0; see [LICENSE](LICENSE).

Some Lean code is adapted from other projects under the same license. Each adapted file names its original and the changes made.

- The 13 files in `DegreeSixKernel/CountCover/HM/`, on Hilbert symbols and the Hasse–Minkowski theorem, are adapted from [ATLAS](https://github.com/facebookresearch/atlas-lean), copyright Meta Platforms, Inc. and affiliates.
- Parts of `KernelCore/Ex/Cubic.lean`, `KernelCore/Ord/Norm.lean`, `LatticeDecay/Ei/Wang.lean` and `LatticeDecay/Ei/Nrd.lean` in `DegreeSixKernel/`, on cyclic algebras, the reduced norm and Wang's theorem, are adapted from the anonymous repository [constantterm/gln](https://github.com/constantterm/gln).
- Most of the code in `DegreeSixKernel/CubicSupply/Zeta/Det/` is adapted from Peter W. Murphy, *The Boundaries of Class* [55], and three files in `DegreeSixKernel/CubicSupply/Zeta/` that build on it are marked too.
- Much of the remaining code is adapted from the formalizations [14], [15], [16] and [17].

The modules in `TauCeti/` keep their own copyright notices; see the next section.

## Tau Ceti library

The folder `TauCeti/` holds the modules of the [Tau Ceti library](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) that this proof imports, taken from commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` with their module names unchanged. They are the work of the Tau Ceti contributors and of the other copyright holders named in each file's header, which is kept as published. They are distributed under the Apache License 2.0; its text is in `LICENSE`. One file, `TauCeti/NumberTheory/ClassFieldTheory/Brauer/MaximalUnramified.lean`, is modified: the proof of one step in the private theorem `exists_relBrInfl_eq_layerInv_eq` was replaced on 2027-01-01, following a suggestion in Tau Ceti issue 75050, so that Lean's kernel can check the proof again from an export. That file carries a modification notice. No statement or definition was changed, and every other file is unmodified. The Tau Ceti project has not reviewed or endorsed this repository.

## References

1. J.-P. Serre. Le problème des groupes de congruence pour SL₂. Annals of Mathematics 92 (1970), 489–527. [doi:10.2307/1970630](https://doi.org/10.2307/1970630)
2. M. S. Raghunathan. On the congruence subgroup problem. Publications Mathématiques de l'IHÉS 46 (1976), 107–161. [doi:10.1007/BF02684320](https://doi.org/10.1007/BF02684320)
3. M. S. Raghunathan. On the congruence subgroup problem. II. Inventiones Mathematicae 85 (1986), 73–117. [doi:10.1007/BF01388793](https://doi.org/10.1007/BF01388793)
4. G. Prasad and A. S. Rapinchuk. Developments on the congruence subgroup problem after the work of Bass, Milnor and Serre. Collected works of John Milnor V (2010), 307–325. [arXiv:0809.1622v2](https://arxiv.org/abs/0809.1622v2)
5. G. Tomanov. On the congruence-subgroup problem for some anisotropic algebraic groups over number fields. Journal für die reine und angewandte Mathematik 402 (1989), 138–152. [doi:10.1515/crll.1989.402.138](https://doi.org/10.1515/crll.1989.402.138)
6. G. Prasad and A. S. Rapinchuk. On the congruence kernel for simple algebraic groups. Proceedings of the Steklov Institute of Mathematics 292 (2016), 216–246. doi:10.1134/S0081543816010144. [arXiv:1503.03713v1](https://arxiv.org/abs/1503.03713v1)
7. M. M. Radhika and M. S. Raghunathan. On the congruence subgroup problem for anisotropic groups of inner type A_n. Mathematische Zeitschrift 295 (2020), 583–594. [doi:10.1007/s00209-019-02373-y](https://doi.org/10.1007/s00209-019-02373-y)
8. A. S. Rapinchuk and W. Tralle. On almost strong approximation in reductive algebraic groups. 2025, revised 2026. [arXiv:2503.00696v7](https://arxiv.org/abs/2503.00696v7)
9. A. S. Rapinchuk. The congruence subgroup property for S-arithmetic subgroups of simple algebraic groups when S has positive Dirichlet density. 2026. [arXiv:2603.27472v1](https://arxiv.org/abs/2603.27472v1)
10. N. Avni and C. Meiri. Conjugacy width in higher-rank arithmetic groups. Proceedings of the International Congress of Mathematicians 2026, vol. 3, 172–186. [doi:10.1137/25M1804352](https://epubs.siam.org/doi/full/10.1137/25M1804352)
11. H. Kammeyer and S. Kionke. On the profinite rigidity of lattices in higher rank Lie groups. Mathematical Proceedings of the Cambridge Philosophical Society 174 (2023), 369–384. doi:10.1017/S0305004122000305. [arXiv:2009.13442v3](https://arxiv.org/abs/2009.13442v3)
12. H. Kammeyer and S. Kionke. Infinite Groups from the Profinite Point of View. Geometry at Infinity: Final Volume of the DFG Priority Programme 2026, Springer, 2026, 99–125. doi:10.1007/978-3-032-29776-1_4. [arXiv:2506.08755v1](https://arxiv.org/abs/2506.08755v1)
13. G. Prasad and A. S. Rapinchuk. Computation of the metaplectic kernel. Publications Mathématiques de l'IHÉS 84 (1996), 91–187. doi:10.1007/BF02698836. [Numdam](https://www.numdam.org/item/PMIHES_1996__84__91_0/)
14. B. Barker. The congruence subgroup property for cubic division algebras over Q. Lean 4 project. [GitHub](https://github.com/ProjectBarks/proofs/tree/4d9945f8f962a8a386df69f293a4f37af060e495).
15. B. Barker. The congruence subgroup property for definite ternary special unitary groups over Q with one split prime inverted. Lean 4 project. [GitHub](https://github.com/ProjectBarks/proofs/tree/ba9a33574250ed294beb2c15b7a88229e38c5c9b).
16. B. Barker. The congruence subgroup property for division algebras of odd degree at least five over Q. Lean 4 project. [GitHub](https://github.com/ProjectBarks/proofs/tree/6eee5269297e6029bbd5e90b4b387ad07c8b4198).
17. B. Barker. The congruence subgroup property for quaternion division algebras over number fields in S-rank at least two. Lean 4 project. [GitHub](https://github.com/ProjectBarks/proofs/tree/54d78f8210d5464d6b79b65cfadf8bf9d4a711d4).
18. V. P. Platonov and A. S. Rapinchuk. Algebraic groups and number theory. Pure and Applied Mathematics 139, Academic Press, 1994.
19. M. S. Raghunathan. On the group of norm 1 elements in a division algebra. Mathematische Annalen 279 (1988), 457–484. [doi:10.1007/BF01456282](https://doi.org/10.1007/BF01456282)
20. G. M. Tomanov. On the reduced norm 1 group of a division algebra over a global field. Mathematics of the USSR-Izvestiya 39 (1992), 895–904. doi:10.1070/IM1992v039n01ABEH002231. [Math-Net.Ru](https://www.mathnet.ru/eng/im994)
21. A. S. Rapinchuk. Multiplicative arithmetic of division algebras over number fields, and the metaplectic problem. Mathematics of the USSR-Izvestiya 31 (1988), 349–379. [doi:10.1070/IM1988v031n02ABEH001078](https://doi.org/10.1070/IM1988v031n02ABEH001078)
22. B. Sury. Congruence subgroup problem for anisotropic groups over semilocal rings. Proceedings of the Indian Academy of Sciences, Mathematical Sciences 101 (1991), 87–110. [doi:10.1007/BF02868019](https://doi.org/10.1007/BF02868019)
23. OpenAI. The Margulis–Platonov conjecture over number fields. Unrefereed preprint, 23 September 2026. [github.com/openai/math](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Margulis-Platonov-conjecture-over-number-fields-September-23-2026)
24. A. S. Rapinchuk. The congruence subgroup problem. Algebra, K-theory, Groups, and Education, Contemporary Mathematics 243, American Mathematical Society, 1999, 175–188. doi:10.1090/conm/243/03693. [author's copy](https://uva.theopenscholar.com/files/andrei-rapinchuk/files/bass_conf_01.pdf)
25. P. Corvaja, A. S. Rapinchuk, J. Ren and U. Zannier. Non-virtually abelian anisotropic linear groups are not boundedly generated. Inventiones Mathematicae 227 (2022), 1–26. doi:10.1007/s00222-021-01064-y. [arXiv:2101.09386v3](https://arxiv.org/abs/2101.09386v3)
26. V. P. Platonov and A. S. Rapinchuk. Abstract properties of S-arithmetic groups and the congruence problem. Russian Academy of Sciences Izvestiya Mathematics 40 (1993), 455–476. doi:10.1070/IM1993v040n03ABEH002173. [author's copy](https://uva.theopenscholar.com/files/andrei-rapinchuk/files/izvbg.pdf)
27. A. Lubotzky. Subgroup growth and congruence subgroups. Inventiones Mathematicae 119 (1995), 267–295. doi:10.1007/BF01245183. [GDZ](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0119/LOG_0023.pdf)
28. N. Avni and C. Meiri. Conjugacy width in uniform higher rank arithmetic groups of orthogonal type. 2023, revised 2025. [arXiv:2304.13173v3](https://arxiv.org/abs/2304.13173v3)
29. U. Bader, A. Dogon, M. Glasner and Y. Gorfine. On the strong spectral gap conjecture. 2026. [arXiv:2612.46985v1](https://arxiv.org/abs/2612.46985v1)
30. M. S. Raghunathan. The congruence subgroup problem. Proceedings of the Indian Academy of Sciences, Mathematical Sciences 114 (2004), 299–308. [doi:10.1007/BF02829437](https://doi.org/10.1007/BF02829437)
31. F. Calegari. The abelian congruence subgroup property, Part I. Preprint, 2026. [github.com/fcale75/1.5](https://github.com/fcale75/1.5/blob/c5250e9787df30b60b9a9fd0762dd1c6cf778c88/acsp.tex)
32. Y. Cao and Y. Wang. On almost strong approximation for linear algebraic groups. 2025. [arXiv:2511.00824v2](https://arxiv.org/abs/2511.00824v2)
33. S. Wang. On the Commutator Group of a Simple Algebra. American Journal of Mathematics 72 (1950), 323–334. [doi:10.2307/2372036](https://doi.org/10.2307/2372036)
34. V. P. Platonov. The Tannaka–Artin problem and reduced K-theory. Mathematics of the USSR-Izvestiya 10 (1976), 211–243. [doi:10.1070/IM1976v010n02ABEH001686](https://doi.org/10.1070/IM1976v010n02ABEH001686)
35. A. Rapinchuk, Y. Segev and G. Seitz. Finite quotients of the multiplicative group of a finite dimensional division algebra are solvable. Journal of the American Mathematical Society 15 (2002), 929–978. [doi:10.1090/S0894-0347-02-00393-4](https://doi.org/10.1090/S0894-0347-02-00393-4)
36. I. Efrat, A. S. Rapinchuk and Y. Segev. On graphs and valuations. Manuscripta Mathematica 146 (2015), 395–432. doi:10.1007/s00229-014-0699-1. [arXiv:1401.8213v2](https://arxiv.org/abs/1401.8213v2)
37. P. Pstrągowski. The Elementary Type Conjecture is true. 2026. [arXiv:2612.34634](https://arxiv.org/abs/2612.34634)
38. A. S. Rapinchuk. Combinatorial theory of arithmetic groups. Preprint 20(420), Institute of Mathematics, Minsk, 1990. [author's copy](https://uva.theopenscholar.com/files/andrei-rapinchuk/files/comb_th_arith_gr1990.pdf)
39. A. Lubotzky and D. Segal. Subgroup growth. Progress in Mathematics 212, Birkhäuser, 2003.
40. T. Nakayama and Y. Matsushima. Über die multiplikative Gruppe einer p-adischen Divisionsalgebra. Proceedings of the Imperial Academy, Tokyo 19 (1943), 622–628. [doi:10.3792/pia/1195573246](https://doi.org/10.3792/pia/1195573246)
41. V. P. Platonov. The problem of strong approximation and the Kneser–Tits conjecture for algebraic groups. Mathematics of the USSR-Izvestiya 3 (1969), 1139–1147. doi:10.1070/IM1969v003n06ABEH000838. [Math-Net.Ru](https://www.mathnet.ru/eng/im2220)
42. H. Jacquet. Sur un résultat de Waldspurger. Annales scientifiques de l'École normale supérieure (4) 19 (1986), 185–229. [doi:10.24033/asens.1506](https://doi.org/10.24033/asens.1506)
43. J. R. Getz and H. Hahn. A general simple relative trace formula. Pacific Journal of Mathematics 277 (2015), 99–118. doi:10.2140/pjm.2015.277.99. [arXiv:1406.5912](https://arxiv.org/abs/1406.5912)
44. M. Bhargava. Higher composition laws II: On cubic analogues of Gauss composition. Annals of Mathematics 159 (2004), 865–886. [doi:10.4007/annals.2004.159.865](https://doi.org/10.4007/annals.2004.159.865)
45. M. Bhargava and B. H. Gross. The average size of the 2-Selmer group of Jacobians of hyperelliptic curves having a rational Weierstrass point. Automorphic representations and L-functions, Tata Institute of Fundamental Research Studies in Mathematics 22 (2013), 23–91. [arXiv:1208.1007v2](https://arxiv.org/abs/1208.1007v2)
46. M. Bhargava, J. Hanke and A. Shankar. The mean number of 2-torsion elements in the class groups of n-monogenized cubic fields. 2020. [arXiv:2010.15744v1](https://arxiv.org/abs/2010.15744v1)
47. A. Shankar, A. Siad and A. A. Swaminathan. Counting integral points on symmetric varieties with applications to arithmetic statistics. Proceedings of the London Mathematical Society 130 (2025), e70039. doi:10.1112/plms.70039. [arXiv:2304.01050v2](https://arxiv.org/abs/2304.01050v2)
48. W. M. Schmidt. Number fields of given degree and bounded discriminant. Columbia University Number Theory Seminar (New York, 1992), Astérisque 228 (1995), 189–195. [Numdam](https://www.numdam.org/item/AST_1995__228__189_0/)
49. H. Davenport and H. A. Heilbronn. On the density of discriminants of cubic fields. II. Proceedings of the Royal Society of London, Series A 322 (1971), 405–420. [doi:10.1098/rspa.1971.0075](https://doi.org/10.1098/rspa.1971.0075)
50. H. Oh. Uniform pointwise bounds for matrix coefficients of unitary representations and applications to Kazhdan constants. Duke Mathematical Journal 113 (2002), 133–192. [doi:10.1215/S0012-7094-02-11314-3](https://doi.org/10.1215/S0012-7094-02-11314-3)
51. H. M. Stark. Some effective cases of the Brauer–Siegel theorem. Inventiones Mathematicae 23 (1974), 135–152. doi:10.1007/BF01405166. [GDZ](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0023/LOG_0016.pdf)
52. B. Green. On Landau–Siegel zeros. 2026. [hexagon:2610.00311v2](https://hexagonmath.org/2610.00311v2)
53. R. van Dijk. A Frobenius determinant proof of the non-existence of Landau–Siegel zeros. 2026. [hexagon:2610.00409v1](https://hexagonmath.org/2610.00409v1)
54. An elementary determinant bound for the tenth discriminant. Note, 2026. [github.com/twinheterodox/tenth-discriminant](https://github.com/twinheterodox/tenth-discriminant)
55. P. W. Murphy. The Boundaries of Class. 2026. [github.com/DrMurphyIsIn/boundaries-of-class](https://github.com/DrMurphyIsIn/boundaries-of-class/tree/d7d82c3656586778391f224a82ab222b1530b106)
56. D. Wigner. Algebraic cohomology of topological groups. Transactions of the American Mathematical Society 178 (1973), 83–93. [doi:10.1090/S0002-9947-1973-0338132-7](https://doi.org/10.1090/S0002-9947-1973-0338132-7)

Numbering refers to the arXiv versions where these are linked. References [3] and [56] are cited as described in [4], [35] as described in [36], and [52], [53] and [54] as described in [55].
