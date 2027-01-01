# The congruence subgroup property for division algebras of odd degree at least five over Q

A Lean 4 proof that the congruence kernel of $SL_1(D)$ is trivial for every central division algebra $D$ of odd degree $n\ge5$ over $\mathbb Q$ and every finite set $S$ of places that contains the archimedean place and no finite place at which $D$ remains a division algebra.

## Abstract

Let $n\ge5$ be odd, $D$ a central division algebra of degree $n$ over $\mathbb Q$ and $G=SL_1(D)$ the group of its elements of reduced norm one. Let $S$ be a finite set of places of $\mathbb Q$ that contains the archimedean place and no finite place $v$ at which $D\otimes\mathbb Q_v$ is a division algebra. We prove that the congruence kernel $C^S(G)$, the kernel of the natural surjection from the $S$-arithmetic completion of $G(\mathbb Q)$ onto $G(\mathbb A_S)$, is trivial. In particular, for every maximal order $\mathcal O$ of $D$ and $\Gamma=\{g\in\mathcal O : \operatorname{nrd}(g)=1\}$, every subgroup of finite index in $\Gamma$ contains $\{g\in\Gamma : g-1\in N\mathcal O\}$ for some integer $N\ge1$.

Jean-Pierre Serre asked in 1970 [1, p. 489, footnote 1] whether the congruence kernel of a simply connected simple group is finite whenever the sum of its relative ranks at the places of $S$ is at least two. Here $G(\mathbb R)\cong SL_n(\mathbb R)$ has rank $n-1\ge4$. Raghunathan settled the conjecture for isotropic groups [2; 3; 4, §5.1] and Kneser [5] for spin groups. For anisotropic inner forms of type $A_n$, that is for $G=SL_1(D)$, the published results that assume no further hypothesis on the group concern infinite sets $S$ [6; 7; 8; 9]. Prasad and Rapinchuk wrote that centrality of the kernel "is not known for any anisotropic inner form" of type $A_n$ [4, §5.1]. In 2026 Avni and Meiri called this "a main unresolved case" [10, §4.1], and Rapinchuk and Tralle wrote that the conjecture "remains completely open for anisotropic groups of types $A_n$ (both inner and outer forms)" [8, §8.1].

The proof reduces to the case where $S$ consists of the archimedean place. After the computation of the metaplectic kernel by Prasad and Rapinchuk [11], no nontrivial quotient of the kernel $C$ is central in the completion. After their centrality criterion and their argument for cofinite sets of places [6], every noncentral quotient is moved by the local groups at infinitely many places. The proof then produces many elements $t=1+Nu$ of $\Gamma$ in totally real fields, each commuting with a unit $s$ that is nonscalar modulo one of $m$ fixed primes. Members of the family without such a unit are counted through pairs of integral quadratic forms of determinant one, along the route of Shankar, Siad and Swaminathan in dimension three [12]. Under a measure on $\Gamma$ that equidistributes in finite quotients, the elements $t$ carry a mass that decays only polylogarithmically, while a nontrivial abelian or nonabelian layer of $C$ would confine them to an exponentially small part of a finite quotient. This scheme comes from an earlier result of the same proof search for cubic algebras [13], which used the published orbit count in dimension three. The passage to every odd degree rests on a new count of integral symmetric matrices of fixed determinant in the cusp of $SO_n$ and on a uniformity estimate for the sieve. [PROOF.md](PROOF.md) describes the argument.

Every step is proved in Lean, and the theorem has no hypothesis. The development includes strong approximation, the Margulis–Platonov property for finite quotients of $G(\mathbb Q)$, the exclusion of central quotients of the kernel, a bound on the number of fields of bounded discriminant, a lower bound for class number times regulator and a decay estimate for matrix coefficients. Class field theory, the Brauer group, Bochner's theorem and Minkowski's second theorem come from the TauCeti library.

## Question and result

| Question | Statement proved | Lean name |
|---|---|---|
| **Serre** [1], p. 489, footnote 1, translated from French: "Of course, an analogous problem arises for every simply connected simple algebraic group $G$. [...] More precisely, is it true that $C(G)$ is finite if $s\ge2$, and infinite if $s=1$?" | $C^S(G)$ is trivial for $G=SL_1(D)$, $D$ of odd degree $n\ge5$ over $\mathbb Q$, and every $S$ as above. The $S$-rank is at least four. | `OddDegreeKernel.congruence_subgroup_property`, the conjunct `kernel φ hO.1 S = ⊥` |
| **Avni and Meiri** [10], §1.4, Conjecture 1.11: "Assume that $\operatorname{rank}_S(G)\ge2$ and that $G$ is $K_v$-isotropic (i.e., $\operatorname{rank}_{K_v}(G)\ge1$) for every non-Archimedean $v\in S$. Then $G(O_S)$ has the CSP." | The same theorem, for the groups $SL_1(D)$ in this range. A finite place lies in $S$ only if $G$ is isotropic there. | Same theorem |
| **Prasad and Rapinchuk** [4], §5.1: "At the time of this writing, the centrality of $C^S(G)$ in the higher rank case of Serre's conjecture is not known for any anisotropic inner form, and for most of the anisotropic outer forms, of type $A_n$". | Centrality, and in fact triviality, for inner forms of odd degree at least five over $\mathbb Q$. | Same theorem |
| The finite-index form of the property | For every maximal order $\mathcal O$, every finite-index subgroup of $\Gamma$ contains a principal congruence subgroup. | Same theorem, conjunct `CongruenceSubgroupProperty` |
| Non-degeneracy of the definitions | Some such algebra exists; every such algebra has a splitting and a maximal order; the completion induces the $S$-arithmetic topology on $G(\mathbb Q)$. | Same theorem, the remaining conjuncts |

`Challenge.lean` states one theorem:

```lean
theorem congruence_subgroup_property :
    (∃ (n : ℕ) (D : Type) (_ : DivisionRing D) (_ : Algebra ℚ D),
      Odd n ∧ 5 ≤ n ∧ Algebra.IsCentral ℚ D ∧ Module.finrank ℚ D = n ^ 2) ∧
    ∀ n : ℕ, Odd n → 5 ≤ n →
    ∀ (D : Type) [DivisionRing D] [Algebra ℚ D] [Algebra.IsCentral ℚ D]
      [FiniteDimensional ℚ D], Module.finrank ℚ D = n ^ 2 →
      Nonempty (Splitting D n) ∧ (∃ O : Submodule ℤ D, IsMaxOrder O) ∧
      ∀ (φ : Splitting D n) (O : Submodule ℤ D) (hO : IsMaxOrder O),
        (∀ S : Finset Place, (∀ v ∈ S, ¬ Anisotropic D v) →
          InducesArithmeticTopology φ hO.1 S ∧
            Function.Surjective (theta φ hO.1 S) ∧ kernel φ hO.1 S = ⊥) ∧
        CongruenceSubgroupProperty φ hO.1
```

`lake comparator` matches the proof in `Solution.lean` against this statement and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`.

### The formal statement

`Challenge.lean` contains every definition the statement needs and imports only Mathlib. The proof uses the same definitions from `OddDegreeKernel/Defs.lean`.

$D$ is any central division algebra of dimension $n^2$ over $\mathbb Q$. The reduced norm `nrd` is the determinant under an embedding `Splitting` of $D$ into $n\times n$ matrices over an algebraic closure of $\mathbb Q$, and the theorem holds for every such embedding. `G` is the kernel of `nrd` on $D^\times$.

In the Lean code `S` holds only the finite places of $S$. The full set is that finite set together with the archimedean place, since `Adeles S` is the restricted product of the fields $\mathbb Q_v$ for finite $v\notin S$. `Anisotropic D v` says that $\mathbb Q_v\otimes D$ is a division ring. In composite degree a place where $\mathbb Q_v\otimes D\cong M_k(\Delta)$ with $k\ge3$ may therefore lie in $S$.

`arith` is the group $\Gamma_S$ of elements of $G(\mathbb Q)$ that lie, with their inverse, in $\mathcal O\otimes\mathbb Z_S$. `GA` is the group of norm-one units of $\mathbb A_S\otimes D$, with the module topology. The completion `Ghat` is the closure of the diagonal image of $G(\mathbb Q)$ in the product of `GA` with the group of permutations of the cosets of all finite-index subgroups of $\Gamma_S$. `InducesArithmeticTopology` says that these subgroups form a basis of neighborhoods of $1$ in the topology induced on $G(\mathbb Q)$. `theta` is the projection to `GA` and `kernel` its kernel. The witness for existence is the cyclic quintic algebra attached to the real subfield of $\mathbb Q(\zeta_{11})$ and the parameter $2$.

## Prior work

| Result | Source |
|---|---|
| The conjecture holds for isotropic groups. | Raghunathan [2; 3], as summarized in [4, §5.1] |
| The congruence kernel of spin groups is central. | Kneser [5], as summarized in [4, §5.1] |
| The metaplectic kernel vanishes when $S$ contains a real place at which the group is not topologically simply connected, so a central congruence kernel is trivial. | Prasad and Rapinchuk [11, Theorem 4.1; 4, Theorems 2–3] |
| The kernel is trivial when $S$ is cofinite, or contains all but finitely many places of a generalized arithmetic progression. | Prasad and Rapinchuk [6, Theorems 4.3 and B; 4, §5.7] |
| The kernel is trivial for inner forms of type $A_n$ when $S$ is "d-amenable". The authors know no examples other than cofinite sets and arithmetic progressions with a set of Dirichlet density zero removed. | Radhika and Raghunathan [7, Theorem 1.6] |
| The kernel is trivial when $S$ is a tractable set. The authors call this "the best result available at this point" in the cases where the conjecture remains open. | Rapinchuk and Tralle [8, Theorem 1.5] |
| The kernel is trivial when $S$ has positive Dirichlet density. | Rapinchuk [9, Theorem 1.1]; a preprint of OpenAI [14] deduces the same and states that this "does not address Serre's finite-$S$ conjecture" |
| Bounded generation implies finiteness of the kernel. Infinite $S$-arithmetic subgroups of absolutely almost simple anisotropic groups are never boundedly generated. | Rapinchuk [15, Theorem 5]; Corvaja, Rapinchuk, Ren and Zannier [16, Theorem 1.3] |
| Slow growth of subgroups or of Burnside factors implies the property. | Platonov and Rapinchuk [17, Theorem 1]; Lubotzky [18, Theorem C and (2.7)]; Lubotzky and Segal [19, Proposition 7.1.2] |
| The property is equivalent to finite conjugacy width of the profinite completion. | Avni and Meiri [20, Theorem 1.1.3] |
| Property $(\tau)$ for higher-rank lattices, independently of the congruence subgroup property, which "is not always known". | Bader, Dogon, Glasner and Gorfine [21, Theorem 1.8] |
| The kernel is trivial for quaternion algebras over number fields in $S$-rank at least two, with one exception, and for cubic algebras over $\mathbb Q$. | Earlier results of the same proof search [22; 13] |

This case has long been singled out. Raghunathan wrote in 2004 that "Groups of type $A_n$ pose the greatest challenge" [23, p. 304]. Prasad and Rapinchuk counted $SL_1(D)$ among the cases of centrality "which look inaccessible at this time" [4, §3.6], and later noted that the methods behind the Margulis–Platonov property do not appear to adapt to the congruence kernel in degree above two [6, Remark 4.4]. Gelander wrote that the property, "in particular when $\Gamma$ is a uniform lattice in $SL_{n\ge3}(\mathbb R)$, is unknown" [24, p. 3]. Kammeyer wrote that "The most notorious open case occurs when $G$ is an anisotropic inner form of type $A_n$" [25, p. 9].

In December 2026 Calegari announced that an AI system had proved the congruence subgroup property for the norm-one units of $\mathcal O_D[1/p]$, where $D$ is an indefinite quaternion algebra over $\mathbb Q$, and that the argument had been put on hold [26, lines 283–289]. That case lies outside the present result.

On the counting side, Shankar, Siad and Swaminathan count orbits of pairs of ternary quadratic forms of fixed determinant [12, Theorem 4.4]. They average over $SO_A$, use the effective equidistribution of Benoist and Oh [27] in the main body and count in the cusp according to patterns of vanishing leading minors. They write: "It is only our handling of the cusp that is specific to our situation." [12, §1, p. 9]. Tang bounds the number of integral symmetric matrices of fixed determinant in slant boxes in every dimension, for several classes of such patterns [28, Theorems 1.1–1.4], and prices the step after a block of corank one by position [28, Lemma 6.3]. Tang adds that "further ideas may be needed when applying the results in this article" and announces joint work with Bhargava, Shankar, Siad, Swaminathan and Wang on 2-torsion in unit-monogenised fields [28, §1]. Bhargava and Gross [29, §10] and Siad [30, §5 and Lemma 5.10] compare exponents in the cusp with the Haar weight in every odd degree, Siad for every Witt index, when the determinant of the second form is free. Bhargava, Shankar and Wang give uniformity estimates for monic polynomials of every degree with free constant term [31, Theorem 1.5].

## What is new and what was known

**New.** To our knowledge, no proof that $C^S(SL_1(D))$ is finite or trivial for a division algebra of odd degree at least five and a finite set $S$, without further hypotheses on the group, was public before this one. The following parts of the method also appear to be new. Here $r=(n-1)/2$ and $\alpha_0$ measures the depth in the cusp.

- A step-by-step count of integral symmetric matrices of fixed determinant in skewed boxes, for leading blocks of arbitrary corank. The cost of each step is given by the position of the radical in the coordinate flag, and the pattern is recorded by an involution.
- A uniform proof, through an explicit majorant and a comparison layer by layer with the modulus character, that the weighted count decays like $\alpha_0^{-1/(3r+1)}$ in every odd dimension $n\ge5$ and for every Witt index.
- A uniformity estimate for nonmaximal orders in a family of monic polynomials with fixed constant term, proved with the Mason–Stothers theorem.
- The control of the square classes of units lost in orders whose index has at most $r-1$ prime factors.

**Taken from earlier results of the same proof search.** Two earlier results, found and formalized by AI agents in the same proof search, precede this one. From the result for cubic algebras [13] come the overall scheme of excluding each layer of the kernel through commuting pairs, the family $t=1+Nu$ in totally real fields, the encoding of square classes of units by pairs of integral forms of determinant one, the equidistributing measure on $\Gamma$, the counting criterion and the windows in the abelian and nonabelian layers. They are adapted here to every odd degree $n\ge5$. The cubic result took parts of this scheme from earlier drafts on quaternion groups in the same search, and the general idea of excluding each layer by counting commuting pairs, one of which moves the layer, is that of the result for quaternion algebras [22]. The construction of the completion and the lower bound for class number times regulator by the determinant method also derive from [22]. Lean code is adapted from both. No theorem of either work is used.

**Known.** The definitions of the completion and the kernel follow [4, §§2.2, 3.1–3.4]. The following ingredients are known and are proved again in Lean, in the form needed here:

- The absence of nontrivial central quotients of $C$, which corresponds to the vanishing of the metaplectic kernel [11, Theorem 4.1; 4, §§3.4–3.6 and Theorems 2–3]. The proof is after [11, §4 and Appendix B], including the two-place exactness for Kummer extensions [11, Lemma B], and uses the Bruhat decomposition in the Steinberg group [32, §9].
- Infinitely many places move every noncentral quotient of $C$. This is the content, for these groups, of the theorems of Prasad and Rapinchuk for infinite sets of places [6, Theorems B and 4.3]. The proof follows [6], including the lifting statement [6, Proposition 2.2], the centrality criterion [6, Proposition 2.5], two lemmas [6, Lemmas 2.3 and 2.6] and the limit step of [6, Theorem 3.1(ii)].
- Raghunathan's surjection between congruence kernels [2, Lemma 6.2] lies behind the reduction to the case where $S$ consists of the archimedean place, which is proved directly.
- The Margulis–Platonov property for finite quotients of $G(\mathbb Q)$. It was proved by Potapchik and Rapinchuk [33], Segev [34] and Segev and Seitz [35], building on results of Platonov, Rapinchuk and Raghunathan [36, §9.2, Theorems 9.3–9.4]; see also [37; 4, §3.5]. The proof here avoids the classification of finite simple groups. Its commuting-graph argument follows Pstrągowski [38, §2], transferred to division algebras, in the line of the work on commuting graphs and valuations [39; 40], and uses Turnwald's theorem [41, Proposition 1.3].
- Wang [42] proved that $SK_1$ is trivial over global fields. The control of finite abelian quotients of $G(\mathbb Q)$ follows the strategy of descent through a cyclic extension behind Platonov's proof of this fact [43, Theorem 5.4], as described in [44, §13.1].
- The theorem of Nakayama and Matsushima on commutators in local division algebras [45], strong approximation after Platonov [46], and the embedding of fields in $D$ [36, §1.5.1].
- The reduction to layers of the kernel, due to Rapinchuk and developed by Lubotzky, Segal, Avni and Meiri [47; 18, (2.4)–(2.5); 19, Chapter 7; 20, Lemma 8.1.1]. Ribet's lemma serves in place of [19, Proposition 7.1.3]. The module spanned by translates of one character under one local group and the counting of simple factors go back to [17, §§4–5]. Calegari's manuscript also extends characters of $C$ and decomposes such modules under unipotent characters [26, §§3.3 and 4.3]. The idea of building the completion inside $G(\mathbb A_S)$ times a permutation group follows the same repository, by way of [22].
- The parametrization of square classes by pairs of quadratic forms, due to Bhargava [48, Theorem 4] and, in every degree, Wood [49, Theorem 1.3], and the characterization of the distinguished class by a common isotropic subspace, due to Bhargava and Gross [29, Propositions 4.1 and 4.5]. The facts used here have counterparts in Ho, Shankar and Varma [50, Corollary 2.16 and Theorem 2.6] and in Siad [30]. The second distinguished class corresponds to the $\Delta$-distinguished class of [12, Definition 2.3, Lemma 2.4].
- The route through averaging over $SO_A$ and counting in the cusp by patterns [12, §§3–4], and the strategy of fibering by fields in the sieve [12, §5]. The Mason–Stothers theorem [51; 52] is used in the form proved in Mathlib.
- Hilbert symbols, the Hasse–Minkowski theorem and Meyer's theorem over $\mathbb Q$, in code adapted from the ATLAS library [53], which follows [54, Chapter III; 55; 56; 57; 58].

The lower bound for class number times regulator rests on the derivative determinant of Green [59, Lemma 5.1], applied to each Frobenius class of a Galois extension of $\mathbb Q$ as Kominers did [60], an attribution taken from Banks [61, §1]. The adapted code follows the note [62] and cites van Dijk [63]; these attributions are taken from Murphy's repository [64].

Class field theory, the Brauer group, Bochner's theorem, Minkowski's second theorem and other library results come from the TauCeti library.

**Replaced inputs.** The written proof from which this was formalized cited several published theorems that the Lean proof replaces by direct arguments: the effective equidistribution of Benoist and Oh [27, Theorem 11.5], Schmidt's bound on the number of fields [65, (1.1)], Stark's bound on residues of zeta functions [66, Theorem 1'], the uniform decay of matrix coefficients of Cowling [67, Theorem 2.4.2] and Oh [68, Theorem 1.1], Borel's reduction theory [69, Theorem 13.1], Eichler's theorem [70, Theorem 34.9] and the integration formula for the Cartan decomposition [71, Chapter I, Theorem 5.8]. Section 11 of [PROOF.md](PROOF.md) lists the main differences.

## Novelty search

To our knowledge, no proof or disproof of this statement was public before this one. An AI agent searched the literature on 31 December 2026 (UTC) with about 490 queries and lookups. A second search on 1 January 2027 (UTC), with about 310 queries and lookups, covered arXiv through that day's listing. Together the searches covered arXiv, including full-text search; citing works; Crossref and zbMATH; Zenodo, Hexagon, the Palomar registry, rStation, World Research State, aiXiv, HAL, DataCite and Left to Solve; MathOverflow; more than 260 repositories of AI-produced proofs; GitHub, including a code search for citations of [4]; the homepages and blogs of Rapinchuk, Prasad, Tralle, Shankar, Siad, Swaminathan, Wang, Bhargava, Oh, Avni, Meiri, Dogon, Lubotzky, Kammeyer and Calegari; and the general web. They included other names for the problem and searches for the counting method. A third, shorter search later on 1 January 2027 checked arXiv, GitHub, recent preprints and the repositories of AI-produced proofs, and found no new versions of the closest papers and no new claim.

The search cannot exclude unpublished or private work. The forthcoming work on 2-torsion announced in [28] had no public text; it could overlap the cusp count, and nothing suggests a connection with congruence kernels. Calegari's withheld proof [26] is described only for quaternion groups, though a broader scope cannot be excluded. Raghunathan's 1991 survey, Rapinchuk's 1990 habilitation and a 1992 preprint of his were seen only secondhand. Benoist's homepage did not load, and Tang has no known homepage. In the third search only the top results of broad queries were read.

## Scope

- **Proved in Lean:** The congruence kernel $C^S(G)$ of $G=SL_1(D)$, the kernel of the natural surjection from the $S$-arithmetic completion of $G(\mathbb Q)$ onto $G(\mathbb A_S)$, is trivial for every central division algebra $D$ of odd degree $n\ge5$ over $\mathbb Q$ and every finite set $S$ of places of $\mathbb Q$ that contains the archimedean place and no finite place $v$ at which $D\otimes\mathbb Q_v$ is a division algebra, and for every maximal order $\mathcal O$ of $D$ every finite-index subgroup of $\Gamma=\{g\in\mathcal O : \operatorname{nrd}(g)=1\}$ contains $\{g\in\Gamma : g-1\in N\mathcal O\}$ for some integer $N\ge1$, proved as `OddDegreeKernel.congruence_subgroup_property`.
- **On paper only:** The remarks of Section 13 of the written proof, including that a loss of a power of $X$ in the main term would be fatal and that the bound on coranks enters the cusp estimate only for split forms. They are listed in Section 12 of [PROOF.md](PROOF.md).

### Limits

- **Range.** Only division algebras of odd degree at least five over $\mathbb Q$ are covered. Even degrees, other global fields and outer forms of type $A_n$ are outside the result. Degree three is treated in [13].
- **No bounds.** The number $m$ of test primes is not computed, and the proof gives no bound on the level $N$.
- **The cusp count.** The comparison of exponents uses the symmetry of the cusp of $SO_n$. The count is applied to one family of totally real fields and bounds the number of members without a witness unit.

### Differences in form from the sources

- Serre asks for a finite kernel. Here the kernel is shown to be trivial, which for these groups is equivalent by [4, Theorems 2–3].
- The reduced norm is the determinant under a splitting (`Sanity.mem_G`).
- Membership in $\mathcal O\otimes\mathbb Z_S$ is expressed by clearing denominators supported on $S$ (`Sanity.inOS_empty`). $\Gamma_S$ consists of the elements that lie there with their inverse (`Sanity.mem_arith_empty`); for an element of norm one in an order, the inverse lies there automatically.
- The adelic group is defined through $\mathbb A_S\otimes D$ with the module topology (`Sanity.adeles_top`, `Sanity.da_top`), and the completion is constructed inside a product (`Sanity.ghat_coe`, `Sanity.act_fix`).
- The intermediate results of the written proof have counterparts in Lean, several in modified form, as Section 11 of [PROOF.md](PROOF.md) describes.

These checks are in `OddDegreeKernel/Sanity.lean`.

## Layout

| Path | Content |
|---|---|
| `Challenge.lean` | The definitions and the statement, importing only Mathlib. |
| `Solution.lean` | The same theorem, proved from `OddDegreeKernel/Main.lean`. |
| `comparator-full-kernel-all-odd.json` | Configuration for `lake comparator`. |
| `OddDegreeKernel/Defs.lean`, `OddDegreeKernel/Prelude.lean` | The definitions used in the statement, and an instance that keeps their meaning beside TauCeti. |
| `OddDegreeKernel/Inputs.lean` | Vocabulary and intermediate statements used inside the proof. |
| `OddDegreeKernel/Main.lean` | The main statement, assembled from the parts. |
| `OddDegreeKernel/Example/` | An algebra of degree five. |
| `OddDegreeKernel/Local/`, `OddDegreeKernel/Brauer/`, `OddDegreeKernel/Orders/` | Local groups, the Brauer group, maximal orders and embeddings of fields. |
| `OddDegreeKernel/Approx/` | Strong approximation. |
| `OddDegreeKernel/Completion/` | The completion and the reduction to the archimedean place. |
| `OddDegreeKernel/AbelianQuotients/`, `OddDegreeKernel/Multinorm/`, `OddDegreeKernel/Determinant/`, `OddDegreeKernel/Transfer/` | Abelian quotients of $G(\mathbb Q)$. |
| `OddDegreeKernel/MargulisPlatonov/` | Finite quotients of $G(\mathbb Q)$. |
| `OddDegreeKernel/Covers/`, `OddDegreeKernel/Metaplectic/`, `OddDegreeKernel/Kummer/`, `OddDegreeKernel/RayClass/` | Absence of central quotients of $C$. |
| `OddDegreeKernel/Moving/` | Infinitely many places move every noncentral quotient. |
| `OddDegreeKernel/Supply/`, `OddDegreeKernel/Sieve/`, `OddDegreeKernel/FieldCount/` | The counting criterion, the sieve and the number of fields. |
| `OddDegreeKernel/Forms/`, `OddDegreeKernel/HasseMinkowski/` | Encoding by pairs of forms and the classification of unimodular forms. |
| `OddDegreeKernel/Cusp/` | The count in the cusp. |
| `OddDegreeKernel/DirectCount/`, `OddDegreeKernel/Reduction/`, `OddDegreeKernel/Density/`, `OddDegreeKernel/Lattice/` | The count in the main body and the bound on bad members. |
| `OddDegreeKernel/Zeta/`, `OddDegreeKernel/Orbits/`, `OddDegreeKernel/Shell/` | Class number times regulator, embeddings and the measure on $\Gamma$. |
| `OddDegreeKernel/AbelianLayers/`, `OddDegreeKernel/NonabelianLayers/` | Exclusion of abelian and nonabelian layers of $C$. |
| `OddDegreeKernel/Sanity.lean` | Checks on the meaning of the definitions; outside the compared target. |
| `TauCeti/` | Modules of the TauCeti library used by the proof. |
| `PROOF.md` | Account of the proof. |
| `formalization.yaml` | Metadata on provenance, automation and review. |
| `scripts/verify.sh` | Build and verification script. |
| `.github/workflows/` | Automatic rebuild, and a Palomar preflight. |

### Reading notes

- The statement and the checks live in the namespace `OddDegreeKernel`. The proof uses five top-level namespaces: `Inputs` (`Inputs.lean`, `Main.lean`, `AbelianQuotients/`, `Determinant/`, `HasseMinkowski/`, `Multinorm/`, `Reduction/`, `Transfer/`), `LayerPart`, `CountPart` (`Completion/`, `Cusp/`, `Moving/`, `Orbits/`, `Sieve/`, `Zeta/`), `DirectPart` (`Density/`, `DirectCount/`, `Lattice/`) and `CoverPart` (`Covers/`, `Metaplectic/`, `Kummer/`, `RayClass/`). `LayerPart` covers the remaining folders.
- The propositions in `Inputs.Contract` are intermediate statements. Each part proves one, taking others as hypotheses, and `Inputs.csp` in `OddDegreeKernel/Main.lean` joins them. The main theorem has no hypothesis.
- Comments that cite Prasad–Rapinchuk with numbers such as 2.5 or 4.3 refer to [6], and "Prasad–Rapinchuk 1996" to [11]. In `OddDegreeKernel/Zeta/Det/`, "the companion" is the note [62].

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

The script confirms that all dependencies are at their pinned commits and ends with `VERIFIED`. The proof has about 88,600 lines in 366 modules, besides about 1,340 modules of TauCeti, so building and verifying take about half an hour.

## AI disclosure and review

The proof and the formalization were produced autonomously by AI agents running on Grok, in a multi-agent proof search set up by Brandon Barker. On 30 December 2026 one AI agent found the proof and wrote it up, and a team of five AI agents wrote the Lean proof. Several steps were worked out in earlier, unpublished drafts by AI agents in the same proof search: the averaging over isometry groups and the adelic normalization of the written proof, the count of lattice points in cosets, the induction over determinants, the use of optimal embeddings, the step-by-step count at arbitrary corank, the uniformity estimate, the control of lost square classes, the extension of characters to matrices and the commuting-graph argument; another such draft gave an independent proof of the decay in the cusp. Part of the Lean code on division algebras and their local groups, central extensions, decay of matrix coefficients on cocompact lattices and density bounds for ray classes comes from an unpublished Lean development on the abelianized congruence kernel, written by AI agents in the same proof search, which treated the abelianized kernel in odd degree. The method adapts that of [13], and Lean code is adapted from [13] and [22], both produced by AI agents in the same proof search. The Lean proof takes other routes than the written proof in several places. The Lean proof takes other routes than the written proof in several places.

Further AI agents, running on Grok, packaged this repository on 1 January 2027. They moved the modules to a new folder and renamed namespaces, added module headers, removed an unused hypothesis and the lemmas that depended on it, made small edits needed for that conversion, assembled the sanity checks and wrote the documentation. No human mathematical contribution is claimed.

Separate AI reviewers checked fidelity to the sources and novelty. Five independent AI auditors each examined one of fidelity, vacuity, soundness, generality and style, and all accepted the proof on 1 January 2027. They audited the proof in its original form, before packaging. On 1 January 2027 two further AI agents checked this repository's citations, provenance and metadata against the sources. **No human expert has reviewed this work.**

## License

Copyright 2026 Brandon Barker. Apache License 2.0; see [LICENSE](LICENSE).

The 21 modules in `OddDegreeKernel/HasseMinkowski/` are adapted from ATLAS [53], copyright Meta Platforms, Inc. and affiliates, under the same license. They keep the upstream copyright header and the notice that opens the upstream license file. The code in `OddDegreeKernel/Zeta/Det/` and parts of `OddDegreeKernel/Zeta/Rows.lean` and `OddDegreeKernel/Zeta/Minor.lean` are adapted from Peter W. Murphy, *The Boundaries of Class* [64], under the same license, and `OddDegreeKernel/Zeta/Mertens.lean`, which builds on it, is marked too. A few lemmas in six files (`Shell/SL.lean`, `Example/Cyclic.lean`, `Approx/Span.lean`, `MargulisPlatonov/Coord.lean`, `Orders/Norm.lean` and `Orders/Char.lean` under `OddDegreeKernel/`) are adapted from the anonymous repository [constantterm/gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451), under the same license. Each adapted file names its original and the changes made. One decomposition in `OddDegreeKernel/NonabelianLayers/SLn.lean` follows a file of TauCeti. The modules in `TauCeti/` keep their own copyright notices; see the next section.

## Tau Ceti library

The folder `TauCeti/` holds the modules of the [Tau Ceti library](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) that this proof imports, taken from commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` with their module names unchanged. They are the work of the Tau Ceti contributors and of the other copyright holders named in each file's header, which is kept as published. They are distributed under the Apache License 2.0; its text is in `LICENSE`. One file, `TauCeti/NumberTheory/ClassFieldTheory/Brauer/MaximalUnramified.lean`, is modified: the proof of one step in the private theorem `exists_relBrInfl_eq_layerInv_eq` was replaced on 2027-01-01, following a suggestion in Tau Ceti issue 75050, so that Lean's kernel can check the proof again from an export. That file carries a modification notice. No statement or definition was changed, and every other file is unmodified. The Tau Ceti project has not reviewed or endorsed this repository.

## References

1. J.-P. Serre. Le problème des groupes de congruence pour SL₂. Annals of Mathematics 92 (1970), 489–527. [doi:10.2307/1970630](https://doi.org/10.2307/1970630)
2. M. S. Raghunathan. On the congruence subgroup problem. Publications Mathématiques de l'IHÉS 46 (1976), 107–161. [doi:10.1007/BF02684320](https://doi.org/10.1007/BF02684320)
3. M. S. Raghunathan. On the congruence subgroup problem. II. Inventiones Mathematicae 85 (1986), 73–117. [doi:10.1007/BF01388793](https://doi.org/10.1007/BF01388793)
4. G. Prasad and A. S. Rapinchuk. Developments on the congruence subgroup problem after the work of Bass, Milnor and Serre. Collected works of John Milnor V (2010), 307–325. [arXiv:0809.1622v2](https://arxiv.org/abs/0809.1622v2)
5. M. Kneser. Normalteiler ganzzahliger Spingruppen. Journal für die reine und angewandte Mathematik 311/312 (1979), 191–214. [doi:10.1515/crll.1979.311-312.191](https://doi.org/10.1515/crll.1979.311-312.191)
6. G. Prasad and A. S. Rapinchuk. On the congruence kernel for simple algebraic groups. Proceedings of the Steklov Institute of Mathematics 292 (2016), 216–246. doi:10.1134/S0081543816010144. [arXiv:1503.03713v1](https://arxiv.org/abs/1503.03713v1)
7. M. M. Radhika and M. S. Raghunathan. On the congruence subgroup problem for anisotropic groups of inner type A_n. Mathematische Zeitschrift 295 (2020), 583–594. [doi:10.1007/s00209-019-02373-y](https://doi.org/10.1007/s00209-019-02373-y)
8. A. S. Rapinchuk and W. Tralle. On almost strong approximation in reductive algebraic groups. 2025, revised 2026. [arXiv:2503.00696v7](https://arxiv.org/abs/2503.00696v7)
9. A. S. Rapinchuk. The congruence subgroup property for S-arithmetic subgroups of simple algebraic groups when S has positive Dirichlet density. 2026. [arXiv:2603.27472v1](https://arxiv.org/abs/2603.27472v1)
10. N. Avni and C. Meiri. Conjugacy width in higher-rank arithmetic groups. Proceedings of the International Congress of Mathematicians 2026, vol. 3, 172–186. [doi:10.1137/25M1804352](https://epubs.siam.org/doi/full/10.1137/25M1804352)
11. G. Prasad and A. S. Rapinchuk. Computation of the metaplectic kernel. Publications Mathématiques de l'IHÉS 84 (1996), 91–187. doi:10.1007/BF02698836. [Numdam](https://www.numdam.org/item/PMIHES_1996__84__91_0/)
12. A. Shankar, A. Siad and A. Swaminathan. Counting integral points on symmetric varieties with applications to arithmetic statistics. Proceedings of the London Mathematical Society 130 (2025), e70039. doi:10.1112/plms.70039. [arXiv:2304.01050v2](https://arxiv.org/abs/2304.01050v2)
13. B. Barker. The congruence subgroup property for cubic division algebras over Q. Lean 4 project, 2027, produced by AI agents in the same proof search. [GitHub](https://github.com/ProjectBarks/proofs/tree/4d9945f8f962a8a386df69f293a4f37af060e495)
14. OpenAI. The Margulis–Platonov conjecture over number fields. Preprint, 23 September 2026. [github.com/openai/math](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Margulis-Platonov-conjecture-over-number-fields-September-23-2026/build/sections/introduction.tex)
15. A. S. Rapinchuk. The congruence subgroup problem. Algebra, K-theory, Groups, and Education, Contemporary Mathematics 243, American Mathematical Society, 1999, 175–188. doi:10.1090/conm/243/03693. [author's copy](https://uva.theopenscholar.com/files/andrei-rapinchuk/files/bass_conf_01.pdf)
16. P. Corvaja, A. S. Rapinchuk, J. Ren and U. Zannier. Non-virtually abelian anisotropic linear groups are not boundedly generated. Inventiones Mathematicae 227 (2022), 1–26. doi:10.1007/s00222-021-01064-y. [arXiv:2101.09386v3](https://arxiv.org/abs/2101.09386v3)
17. V. P. Platonov and A. S. Rapinchuk. Abstract properties of S-arithmetic groups and the congruence problem. Russian Academy of Sciences Izvestiya Mathematics 40 (1993), 455–476. doi:10.1070/IM1993v040n03ABEH002173. [author's copy](https://uva.theopenscholar.com/files/andrei-rapinchuk/files/izvbg.pdf)
18. A. Lubotzky. Subgroup growth and congruence subgroups. Inventiones Mathematicae 119 (1995), 267–295. doi:10.1007/BF01245183. [GDZ](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0119/LOG_0023.pdf)
19. A. Lubotzky and D. Segal. Subgroup growth. Progress in Mathematics 212, Birkhäuser, 2003.
20. N. Avni and C. Meiri. Conjugacy width in uniform higher rank arithmetic groups of orthogonal type. 2023, revised 2025. [arXiv:2304.13173v3](https://arxiv.org/abs/2304.13173v3)
21. U. Bader, A. Dogon, M. Glasner and Y. Gorfine. On the strong spectral gap conjecture. 2026. [arXiv:2612.46985v1](https://arxiv.org/abs/2612.46985v1)
22. B. Barker. The congruence subgroup property for quaternion division algebras over number fields in S-rank at least two. Lean 4 project, 2027, produced by AI agents in the same proof search. [GitHub](https://github.com/ProjectBarks/proofs/tree/54d78f8210d5464d6b79b65cfadf8bf9d4a711d4)
23. M. S. Raghunathan. The congruence subgroup problem. Proceedings of the Indian Academy of Sciences, Mathematical Sciences 114 (2004), 299–308. [doi:10.1007/BF02829437](https://doi.org/10.1007/BF02829437)
24. T. Gelander. Volume vs. rank of lattices. 2011. [arXiv:1102.3574v1](https://arxiv.org/abs/1102.3574v1)
25. H. Kammeyer. Profinite commensurability of S-arithmetic groups. 2018. [arXiv:1802.08559v2](https://arxiv.org/abs/1802.08559v2)
26. F. Calegari. The abelian congruence subgroup property, Part I. Preprint, 2026. [github.com/fcale75/1.5](https://github.com/fcale75/1.5/blob/c5250e9787df30b60b9a9fd0762dd1c6cf778c88/acsp.tex)
27. Y. Benoist and H. Oh. Effective equidistribution of S-integral points on symmetric varieties. Annales de l'Institut Fourier 62 (2012), 1889–1942. doi:10.5802/aif.2738. [arXiv:0706.1621v1](https://arxiv.org/abs/0706.1621v1)
28. Y.-C. Tang. On counting integer symmetric matrices of fixed determinant in families of slant boxes. 2026. [arXiv:2611.23465v1](https://arxiv.org/abs/2611.23465v1)
29. M. Bhargava and B. H. Gross. The average size of the 2-Selmer group of Jacobians of hyperelliptic curves having a rational Weierstrass point. Automorphic representations and L-functions, Tata Institute of Fundamental Research Studies in Mathematics 22 (2013), 23–91. [arXiv:1208.1007v2](https://arxiv.org/abs/1208.1007v2)
30. A. Siad. Monogenicity and 2-torsion in the class group of number fields of odd degree. Advances in Mathematics 501 (2026), 111108. doi:10.1016/j.aim.2026.111108. [arXiv:2011.08834v3](https://arxiv.org/abs/2011.08834v3)
31. M. Bhargava, A. Shankar and X. Wang. Squarefree values of polynomial discriminants I. Inventiones Mathematicae 228 (2022), 1037–1073. doi:10.1007/s00222-022-01098-w. [arXiv:1611.09806v3](https://arxiv.org/abs/1611.09806v3)
32. J. Milnor. Introduction to algebraic K-theory. Annals of Mathematics Studies 72, Princeton University Press, 1971.
33. A. Rapinchuk and A. Potapchik. Normal subgroups of SL_{1,D} and the classification of finite simple groups. Proceedings of the Indian Academy of Sciences, Mathematical Sciences 106 (1996), 329–368. [doi:10.1007/BF02837693](https://doi.org/10.1007/BF02837693)
34. Y. Segev. On finite homomorphic images of the multiplicative group of a division algebra. Annals of Mathematics 149 (1999), 219–251. [doi:10.2307/121024](https://doi.org/10.2307/121024)
35. Y. Segev and G. M. Seitz. Anisotropic groups of type A_n and the commuting graph of finite simple groups. Pacific Journal of Mathematics 202 (2002), 125–225. [doi:10.2140/pjm.2002.202.125](https://doi.org/10.2140/pjm.2002.202.125)
36. V. P. Platonov and A. S. Rapinchuk. Algebraic groups and number theory. Pure and Applied Mathematics 139, Academic Press, 1994.
37. A. S. Rapinchuk. The Margulis–Platonov conjecture for SL_{1,D} and 2-generation of finite simple groups. Mathematische Zeitschrift 252 (2006), 295–313. [doi:10.1007/s00209-005-0854-1](https://doi.org/10.1007/s00209-005-0854-1)
38. P. Pstrągowski. The Elementary Type Conjecture is true. 2026. [arXiv:2612.34634v1](https://arxiv.org/abs/2612.34634v1)
39. A. S. Rapinchuk, Y. Segev and G. M. Seitz. Finite quotients of the multiplicative group of a finite dimensional division algebra are solvable. Journal of the American Mathematical Society 15 (2002), 929–978. [doi:10.1090/S0894-0347-02-00393-4](https://doi.org/10.1090/S0894-0347-02-00393-4)
40. I. Efrat, A. S. Rapinchuk and Y. Segev. On graphs and valuations. 2014. [arXiv:1401.8213v2](https://arxiv.org/abs/1401.8213v2)
41. G. Turnwald. Multiplicative subgroups of finite index in a division ring. Proceedings of the American Mathematical Society 120 (1994), 377–381. [doi:10.1090/S0002-9939-1994-1215206-9](https://doi.org/10.1090/S0002-9939-1994-1215206-9)
42. S. Wang. On the commutator group of a simple algebra. American Journal of Mathematics 72 (1950), 323–334. [doi:10.2307/2372036](https://doi.org/10.2307/2372036)
43. V. P. Platonov. The Tannaka–Artin problem and reduced K-theory. Mathematics of the USSR-Izvestiya 10 (1976), 211–243. [doi:10.1070/IM1976v010n02ABEH001686](https://doi.org/10.1070/IM1976v010n02ABEH001686)
44. N. Bhaskhar. Reduced Whitehead groups of prime exponent algebras over p-adic curves. 2018. [arXiv:1808.09021v1](https://arxiv.org/abs/1808.09021v1)
45. T. Nakayama and Y. Matsushima. Über die multiplikative Gruppe einer p-adischen Divisionsalgebra. Proceedings of the Imperial Academy 19 (1943), 622–628. [doi:10.3792/pia/1195573246](https://doi.org/10.3792/pia/1195573246)
46. V. P. Platonov. The problem of strong approximation and the Kneser–Tits conjecture for algebraic groups. Mathematics of the USSR-Izvestiya 3 (1969), 1139–1147. doi:10.1070/IM1969v003n06ABEH000838. [Math-Net.Ru](https://www.mathnet.ru/eng/im2220)
47. A. S. Rapinchuk. Combinatorial theory of arithmetic groups. Preprint 20(420), Institute of Mathematics, Minsk, 1990. [author's copy](https://uva.theopenscholar.com/files/andrei-rapinchuk/files/comb_th_arith_gr1990.pdf)
48. M. Bhargava. Higher composition laws II: On cubic analogues of Gauss composition. Annals of Mathematics 159 (2004), 865–886. [doi:10.4007/annals.2004.159.865](https://doi.org/10.4007/annals.2004.159.865)
49. M. M. Wood. Parametrization of ideal classes in rings associated to binary forms. Journal für die reine und angewandte Mathematik 689 (2014), 169–199. doi:10.1515/crelle-2012-0058. [arXiv:1008.4781v1](https://arxiv.org/abs/1008.4781v1)
50. W. Ho, A. Shankar and I. Varma. Odd degree number fields with odd class number. Duke Mathematical Journal 167 (2018), 995–1047. doi:10.1215/00127094-2017-0050. [arXiv:1603.06269v3](https://arxiv.org/abs/1603.06269v3)
51. W. W. Stothers. Polynomial identities and Hauptmoduln. Quarterly Journal of Mathematics 32 (1981), 349–370. [doi:10.1093/qmath/32.3.349](https://doi.org/10.1093/qmath/32.3.349)
52. R. C. Mason. Diophantine equations over function fields. London Mathematical Society Lecture Note Series 96, Cambridge University Press, 1984. [doi:10.1017/CBO9780511752490](https://doi.org/10.1017/CBO9780511752490)
53. ATLAS. Lean 4 library of Meta Platforms, Inc. and affiliates, 2026. [github.com/facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean/tree/97ec02d03393309886ba140f7e76d8f2a7438b6f)
54. J.-P. Serre. A Course in Arithmetic. Graduate Texts in Mathematics 7, Springer, 1973.
55. A. V. Sutherland. 18.782 Introduction to Arithmetic Geometry. Lecture notes, MIT, Fall 2013. [Lecture 11](https://math.mit.edu/classes/18.782/2013fa/LectureNotes11.pdf)
56. J. S. Milne. Class Field Theory. Course notes, version 4.03, 2020. [jmilne.org](https://www.jmilne.org/math/CourseNotes/CFT.pdf)
57. J. S. Milne. Algebraic Number Theory. Course notes, version 3.08, 2020. [jmilne.org](https://www.jmilne.org/math/CourseNotes/ANT.pdf)
58. R. Schulze-Pillot. Lecture Notes on Quadratic Forms and their Arithmetic. 2021. [arXiv:2008.12847v2](https://arxiv.org/abs/2008.12847v2)
59. B. Green. On Landau–Siegel zeros. 2026. [hexagon:2610.00311v2](https://hexagonmath.org/2610.00311v2)
60. S. Kominers. Small algebraic integers and Frobenius prime sums. 2026. [hexagon:2610.00451](https://hexagonmath.org/2610.00451)
61. W. D. Banks. Landau–Siegel zeros over a base field and effective Brauer–Siegel. 2026. [arXiv:2610.31402v2](https://arxiv.org/abs/2610.31402v2)
62. An elementary determinant bound for the tenth discriminant. Note, 2026. [github.com/twinheterodox/tenth-discriminant](https://github.com/twinheterodox/tenth-discriminant)
63. R. van Dijk. A Frobenius determinant proof of the non-existence of Landau–Siegel zeros. 2026. [hexagon:2610.00409v1](https://hexagonmath.org/2610.00409v1)
64. P. W. Murphy. The Boundaries of Class. 2026. [github.com/DrMurphyIsIn/boundaries-of-class](https://github.com/DrMurphyIsIn/boundaries-of-class/tree/d7d82c3656586778391f224a82ab222b1530b106)
65. W. M. Schmidt. Number fields of given degree and bounded discriminant. Astérisque 228 (1995), 189–195. [Numdam](https://www.numdam.org/item/AST_1995__228__189_0/)
66. H. M. Stark. Some effective cases of the Brauer–Siegel theorem. Inventiones Mathematicae 23 (1974), 135–152. doi:10.1007/BF01405166. [GDZ](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0023/LOG_0016.pdf)
67. M. Cowling. Sur les coefficients des représentations unitaires des groupes de Lie simples. Analyse harmonique sur les groupes de Lie II, Lecture Notes in Mathematics 739, Springer, 1979, 132–178. [doi:10.1007/BFb0062491](https://doi.org/10.1007/BFb0062491)
68. H. Oh. Uniform pointwise bounds for matrix coefficients of unitary representations and applications to Kazhdan constants. Duke Mathematical Journal 113 (2002), 133–192. [doi:10.1215/S0012-7094-02-11314-3](https://doi.org/10.1215/S0012-7094-02-11314-3)
69. A. Borel. Introduction aux groupes arithmétiques. Actualités scientifiques et industrielles 1341, Hermann, 1969.
70. I. Reiner. Maximal orders. Academic Press, 1975.
71. S. Helgason. Groups and geometric analysis. Pure and Applied Mathematics 113, Academic Press, 1984.
