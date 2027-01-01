# The congruence subgroup property for quaternion division algebras over F_q(T) in S-rank at least two

A Lean 4 proof that the congruence kernel of $SL_1(D)$ is trivial for a quaternion division algebra $D$ over $\mathbb F_q(T)$, with $q\equiv1\pmod4$, and every finite set $S$ of at least two places at which $D$ splits and which contains the place at infinity.

## Abstract

Let $\mathbb F_q$ be a finite field with $q\equiv1\pmod4$, let $k=\mathbb F_q(T)$, let $D$ be a quaternion division algebra over $k$ that splits at the place $\infty$, and let $G=SL_1(D)$ be the group of elements of reduced norm one. Let $S$ be a finite set of places of $k$ that contains $\infty$ and at least one other place, such that $D$ splits at every place of $S$. We prove that the congruence kernel $C^S(G)$ is trivial. Equivalently, for every maximal $\mathbb F_q[T]$-order $\mathcal O$ of $D$, every subgroup of finite index in the norm-one group $\Gamma$ of the S-order $\mathcal O_S$ contains a principal congruence subgroup $\{g\in\Gamma\mid g-1\in c\,\mathcal O_S\}$ for some nonzero $c\in\mathbb F_q[T]$ prime to $S$. The formal statement allows a lower threshold $Q_0$ for $q$ depending on the characteristic. The proof takes $Q_0=0$.

Jean-Pierre Serre asked in 1970 [1, p. 489, footnote 1] whether the congruence kernel of a simply connected simple group is finite whenever the sum of its relative ranks at the places of $S$ is at least two. The question concerns groups over any global field [2, §§2.1 and 3.1]. Raghunathan settled it for isotropic groups [3, 4; 2, §5.1]. For $SL_1(D)$ over global function fields the known results that assume no further hypothesis on the group concern infinite sets $S$ [5, 6, 7]. Prasad and Rapinchuk called the quaternionic case "one of the important, but surprisingly difficult, open cases" [2, §5.1]. In 2026 Rapinchuk and Tralle wrote that the conjecture "remains completely open for anisotropic groups of types $A_n$" [7, §8.1], and Avni and Meiri described anisotropic inner forms of type $A_n$ as "a main unresolved case of the CSP" [8, §4.1].

The proof first reduces to $S=\{\infty,P\}$. Following the computation of the metaplectic kernel by Prasad and Rapinchuk [9], no nontrivial quotient of the kernel $C$ is central in the S-arithmetic completion $\widehat G$. Following their centrality criterion and their argument for infinite sets of places [6], any nontrivial quotient is moved by the local groups at many places. The proof then carries over to $\mathbb F_q(T)$ the method of an earlier formalization over number fields [10], produced by AI agents in the same proof search. It builds many elements of $\Gamma$, each commuting with an element that moves such a quotient strongly, and shows that a random walk on the product of the Bruhat–Tits trees at $\infty$ and $P$ gives them a mass that decays only polynomially. A nontrivial abelian or nonabelian quotient of $C$ would confine these elements to rare events in small finite quotients, whose mass is exponentially small. This excludes both kinds of quotient, including abelian quotients of exponent $p$. No uniform spectral gap is used. [PROOF.md](PROOF.md) describes the argument.

Every step is proved in Lean, and the theorem has no hypothesis. The development includes strong approximation, the part of class field theory over function fields that the proof needs, a lower bound for class number times regulator of quadratic extensions of $k$, the semilocal congruence subgroup property, the exclusion of central quotients through local tame symbols and reciprocity, and almost strong approximation in norm-one tori. The theory of places and divisors of function fields comes from the TauCeti library.

## Question and result

| Question | Statement proved | Lean name |
|---|---|---|
| **Serre** [1], p. 489, footnote 1, translated from French: "Of course, an analogous problem arises for every simply connected simple algebraic group $G$. [...] More precisely, is it true that $C(G)$ is finite if $s\ge2$, and infinite if $s=1$?" For $SL_1(D)$, $s$ is the number of places of $S$ at which $D$ splits. | $C^S(G)$ is trivial for $G=SL_1(D)$ over $\mathbb F_q(T)$ with $q\equiv1\pmod4$ and every $S$ as above, and every subgroup of finite index in $\Gamma$ contains a principal congruence subgroup. The case $s=1$ is not treated. | `FunctionFieldKernel.congruence_subgroup_property`, part `Holds` of the conjunct `Conclusion` |
| **Prasad and Rapinchuk** [2], §3.1, for an absolutely simple simply connected group over a global field: "$C^S(G)$ is finite if $\mathrm{rk}_S G\ge2$ and $\mathrm{rk}_{k_v}G>0$ for all $v\in S\setminus V_\infty$". In §5.1 they single out $G=SL_{1,D}$ for a quaternion central division algebra $D$. | The same statement. Every place of $S$ is nonarchimedean and has local rank one. | Same theorem, part `Holds` |
| Non-degeneracy of the definitions | Over each such field: every four-dimensional central division algebra over $k$ has the form $(a,b)_k$ and has a maximal order; every monic irreducible polynomial generates a place; a completion exists for every admissible $S$ and is unique up to isomorphism; $\Gamma$ has a proper subgroup of finite index; every principal congruence subgroup is infinite; instances with one and with two finite places in $S$ exist. For every odd prime there are arbitrarily large fields with $q\equiv1\pmod4$. | Same theorem, part `WitnessAt` of `Conclusion` and conjunct `FieldsExist` |

`Challenge.lean` states one theorem:

```lean
theorem congruence_subgroup_property : Conclusion ∧ FieldsExist
```

`lake comparator` matches the proof in `Solution.lean` against this statement and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`.

### The formal statement

`Challenge.lean` contains every definition the statement needs and imports only Mathlib. The proof uses the same definitions from `FunctionFieldKernel/Defs.lean`.

`Conclusion` says that for every odd prime $p$ there is $Q_0$ such that `Holds F` and `WitnessAt F` hold for every finite field `F` of characteristic $p$ with $q>Q_0$ elements and $q\equiv1\pmod4$. The proof chooses $Q_0=0$, so the result holds for every $q\equiv1\pmod4$. The statement checked by `lake comparator` asserts only that some $Q_0$ exists; `Sanity.Meaning.threshold_zero` shows that the internal statements give the conclusion without a threshold.

The field $k$ is `RatFunc F`. The place $\infty$ is the one with $\mathrm{ord}_\infty=-\deg$, and the finite places are the nonzero prime ideals of $\mathbb F_q[T]$. In the Lean code, the field `S` holds only the finite places of $S$. The full set is that field together with $\infty$. A `Setup` is an algebra $(a,b)_k$ with a maximal order and such a set. The set is admissible (`Alg.InScope`) when $D$ splits at $\infty$, the finite part is nonempty and $D$ splits at each of its places. For $S=\{\infty,P\}$ the S-order $\mathcal O_S$ is $\mathcal O[1/P]$.

For a finite place $v\notin S$, $G_v$ is the group of norm-one elements of $D\otimes k_v$ and $K_v$ its subgroup of elements in $\mathcal O\otimes\mathcal O_v$. The structure `Completion` describes the restricted product $G(\mathbb A_S)$ of the $G_v$ with respect to the $K_v$, the completion $\widehat G$ of $G(k)$ for the topology in which the finite-index subgroups of $\Gamma$ form a basis of neighborhoods of $1$, and the open surjection $\theta:\widehat G\to G(\mathbb A_S)$ with kernel $C$.

## Prior work

| Result | Source |
|---|---|
| The conjecture holds for isotropic groups over global fields. | Raghunathan [3; 4, Main theorem, p. 74; 2, §5.1] |
| The metaplectic kernel of a group of type $A_1$ vanishes when $S$ contains a noncomplex split place, so a central congruence kernel is trivial. | Prasad and Rapinchuk [9, Theorem 3.1; 2, Theorems 2–3] |
| Every noncentral normal subgroup of $G(k)$ is cut out by an open subgroup of the product of the local groups at the ramified places. | Margulis [11; 12, Theorem 9.2]; for division algebras of any degree, see Rapinchuk [13] |
| The property holds when $S$ is cofinite (groups over semilocal rings), over global fields of characteristic different from 2. | Sury [5, Theorem 2]; Prasad and Rapinchuk [6, Theorem 4.3 and Remark 4.4] |
| The kernel is trivial when $S$ contains all but finitely many places of a generalized arithmetic progression. | Prasad and Rapinchuk [6, Theorem B] |
| The kernel is trivial when $S$ is a tractable set. The authors call this "the best result available at this point" in the cases where the conjecture remains open. | Rapinchuk and Tralle [7, Theorem 1.5] |
| Over number fields, the kernel is trivial when $S$ is d-amenable, and when $S$ has positive Dirichlet density. | Radhika and Raghunathan [14]; Rapinchuk [15, Theorem 1.1] |
| In S-rank one over nonarchimedean local fields the kernel is infinite. For a cocompact lattice it is free profinite of countable rank. | Zalesskii [16, Theorem 4.3]; Mason, Premet, Sury and Zalesskii [17, Theorem A] |
| In characteristic zero, slow growth of subgroups or of representations implies the property. In positive characteristic the converse direction for representations is known, and the argument for abelian layers of exponent $p$ "works only if char $k=0$". | Lubotzky [18, Theorem C]; Lubotzky and Segal [19, Proposition 7.1.2]; Lubotzky and Martin [20, Theorems 1.2 and 1.3 and §6 of the preprint] |
| The property is equivalent to finite conjugacy width of the profinite completion. | Avni and Meiri [21, Theorem 1.1.3] |
| Conjecture that the property is equivalent to property $(\tau)$. Property $(\tau)$ for higher-rank lattices, independently of the property. An unrefereed preprint also claims property $(T;\mathrm{FD})$. | Lubotzky and Żuk [22, Conjecture 4.9]; Bader, Dogon, Glasner and Gorfine [23, Theorem 1.8]; Peng [24, Theorem 6.1] |
| For one family of quaternionic lattices over $\mathbb F_p(T)$ with odd $p\le31$ and at least two places, the pro-$p$ completion is the group of principal units at a ramified place. | Kharlampovich and Vdovina [25, Theorem 5.2] |

The quaternionic case has long been singled out. Platonov and Rapinchuk wrote in 1994 that "no progress has been made even for the minimal case of groups of type $A_1$" [12, p. 569]. Raghunathan wrote in 2004 that "groups of type $A_n$ pose the greatest challenge" and that "the aim would be to handle finite $S$" [26, p. 304]. Prasad and Rapinchuk said that the centrality problem for $SL_{1,D}$, even for a quaternion division algebra, was among the cases that "look inaccessible at this time" [2, §3.6]. Rapinchuk wrote in 2026 that the conjecture "remains completely open" for some anisotropic groups, "including even anisotropic groups of type $A_1$" [15, §1]. An unrefereed preprint of October 2026 on the Margulis–Platonov conjecture over function fields remarks that the congruence subgroup problem "needs additional information about their congruence completions" [27].

In December 2026 Calegari announced that an AI system had proved the congruence subgroup property for the norm-one units of $\mathcal O_D[1/p]$, where $D$ is an indefinite quaternion algebra over $\mathbb Q$, and that the argument had been put on hold [28, lines 283–289]. That argument was not public on 1 January 2027, and its announced scope does not include function fields.

An earlier formalization [10], produced by AI agents in the same proof search, proves that the kernel is trivial for quaternion division algebras over number fields in S-rank at least two, with one excluded case.

## What is new and what was known

**New.** To our knowledge, no proof that $C^S(SL_1(D))$ is finite or trivial for a quaternion division algebra over a global function field and a finite set $S$ of S-rank at least two, without further hypotheses on the group, was public before this one. Besides the theorem, the following parts of the argument appear to be new:

- an abelian window that works for characters of every prime order $l$, including $l=p$. A bounded number of commutators of one shallow element generate a fixed congruence subgroup, so that this element displaces a fixed proportion of the window, and characters are extended directly over a whole level subgroup. Neither an exponential map nor characters of unipotent groups are needed;
- the adaptation of the method of [10] to the product of two Bruhat–Tits trees and to polynomials over $\mathbb F_q$, including the construction of witnesses by descent on pole orders in place of Dirichlet's unit theorem, and a direct proof, in this setting, of a lower bound for class number times regulator from Weil's bound and a lattice count.

**Taken from [10].** That work, produced by AI agents in the same proof search, introduced the method used here: excluding each layer of the kernel by a count, under a random walk, of elements that commute with an element moving that layer; detecting square classes of S-units at fixed places; counting sifted pairs that are clean for a detector built from those places; estimating the orbital mass of such elements; replacing equidistribution in one large quotient by tests on small quotients of a subgroup of finite index; the design of the windows in both layers; and the plan of the direct proofs of the absence of central quotients and of centrality from a Frobenius class. Much of the Lean code is adapted from it.

**Known.** The definitions of the completion and the kernel follow [2]. The following ingredients are known and are proved again in Lean, in the form needed for $SL_1(D)$ over $\mathbb F_q(T)$:

- The absence of nontrivial central quotients of $C$, which corresponds to the vanishing of the metaplectic kernel [9, Theorem 3.1; 2, §§3.4–3.6 and Theorems 2–3]. The proof follows [9, §§1, 3 and Appendix B].
- Centrality of a quotient of $C$ on which almost all places of a Frobenius class act trivially. This is the content, for these groups, of the theorem of Prasad and Rapinchuk for infinite sets of places [6, Theorem B], and the proof follows [6, §§2, 3 and 5], including the lifting statement [6, Proposition 2.2], the use of centralizers of torus elements [6, Theorem 3.1] and almost strong approximation in tori [6, §5].
- The congruence subgroup property over semilocal rings, after Margulis and Sury [11; 5, Chapter I], and Margulis' theorem on normal subgroups of $G(k)$ [11; 12, Theorem 9.2 and §9.2].
- The centrality criterion [6, Proposition 2.5] and a case of the lifting lemma [6, Lemma 2.3]. Raghunathan's surjection of congruence kernels [3, Lemma 6.2] lies behind the reduction to two places.
- Strong approximation over function fields, due to Margulis and Prasad [29; 30, Main Theorem 28.5.3 and Remark 28.7.12]; compare Platonov [31]. The proof here is direct.
- The embedding of quadratic extensions in $D$ [30, Proposition 14.6.7] and Hasse's norm theorem [30, Theorem 26.8.23], together with Dirichlet densities and the norm index for cyclic extensions of function fields; compare [32].
- The reduction to layers of the kernel, due to Rapinchuk and developed by Lubotzky and Segal [33; 18, (2.6); 19, Chapter 7]; see also [6, Proposition 2.9; 21, Lemma 8.1.1].
- The module spanned by translates of one character under one local group, and the counting of simple factors fixed by congruence subgroups [34, §§4–5]. Calegari's manuscript also extends characters of $C$ and uses that a vector fixed by a suitable torus element is fixed by the whole local group [28, lines 1267–1268 and 2177–2179]. The idea of building $\widehat G$ inside $G(\mathbb A_S)$ times a permutation group, inherited from [10], follows the same repository; the Lean code was written independently.
- Isolating factors of a product of simple groups by commutators, after Babai and Seress and Dona [35, 36; 37, Theorem 5.5].
- Weil's bound for quadratic character sums [38] by Stepanov's method, as presented by Bombieri [39].
- Brun's sieve, Mertens-type estimates, the commutator structure of congruence subgroups of $SL_2(\mathcal O_v)$, comparison with Schreier generators, and measuring packets of torus orbits by class numbers and regulators (compare [40]).

Places, divisors and the Riemann–Roch theorem for function fields (compare [41]) are taken from the TauCeti library. The bound [37, Theorem 5.8], polylogarithmic in the order of the group, is stronger than the polynomial bound proved here.

**Related methods.** Prasad and Rapinchuk derive centrality from centralizers of torus elements [6, Theorem 3.1] and note that this route cannot be applied directly for finite $S$, where the relevant quotients of tori have infinite exponent [6, §4]. Lubotzky suggested that property $(\tau)$ may help to establish new cases of the congruence subgroup property, a view reported in [23] after Theorem 1.8. The group sieve of Lubotzky and Meiri [42] tests a random walk in many small quotients, assuming a uniform spectral gap.

**The conditional route.** The first written proof of this theorem, which is unpublished, assumed the strong spectral gap theorem of Bader, Dogon, Glasner and Gorfine [23, Theorem 4.4]. It produced witnesses from pairs of simultaneously irreducible linear forms over $\mathbb F_q[T]$ by the method of Sawin and Shusterman [43], with Sawin's bound for primes in progressions [44], and so needed $q$ large. Unrefereed preprints of December 2026 extend such counts to pairs of linear forms of unequal degree, for coefficients of sublinear degree [45, Theorem 1.2] and for fixed coefficients [46]. That route also used the Jacquet–Langlands correspondence [47, 48] and the Ramanujan conjecture proved by Drinfeld and Lafforgue [49, 50, 51]. The Lean proof uses none of these inputs. Section 11 of [PROOF.md](PROOF.md) sketches the route.

## Novelty search

To our knowledge, no proof or disproof of this statement was public before this one. An AI agent searched the literature on 31 December 2026 (UTC) with about 400 queries and lookups. The search covered arXiv, including full-text search and the full texts of about 110 arXiv papers; citing works in Semantic Scholar; keyword searches of Crossref and zbMATH; Zenodo, Hexagon, the Palomar registry, World Research State, rStation, aiXiv, liuxiv, HAL, DataCite and Left to Solve; MathOverflow; more than 220 repositories of AI-produced proofs; GitHub repositories, issues and pull requests; the homepages of authors of the closest work; and the general web. It included other names for the problem, such as Ihara's problem, quaternionic lattices in products of trees and S-unit groups of orders.

A second search on 1 January 2027 (UTC), with about 340 queries and lookups over the same sources, GitHub code and about 260 proof repositories, covered arXiv through that day's listing and looked for earlier uses of the method, pairing the congruence kernel with sieves, square classes, class numbers and random walks. A third, shorter search later the same day checked arXiv, GitHub, recent preprints and the repositories of AI-produced proofs, and found no new versions of the closest papers and no new claim.

The search cannot exclude unpublished or private work. Calegari's withheld proof [28] is known only from one paragraph about algebras over $\mathbb Q$, so a broader scope cannot be excluded. Raghunathan's 1991 survey and [14] were seen only secondhand. OpenAlex was rate limited, and no work citing [23] was found. In the third search only the top results of broad queries were read.

## Scope

- **Proved in Lean:** For every odd prime $p$ there is $Q_0(p)$ such that for every power $q>Q_0(p)$ of $p$ with $q\equiv1\pmod4$, every quaternion division algebra $D$ over $\mathbb F_q(T)$ split at infinity and every monic irreducible $P$ at which $D$ splits, the congruence kernel $C^S(SL_1(D))$ is trivial for $S=\{\infty,P\}$ and for every finite set of places containing it at all of which $D$ splits, and every finite-index subgroup of the norm-one units of $\mathcal O[1/P]$ contains a principal congruence subgroup, proved as `FunctionFieldKernel.congruence_subgroup_property`. The Lean proof assumes nothing, does not use the spectral gap hypothesis of the written proof, and takes $Q_0(p)=0$.
- **On paper only:** The following auxiliary results and remarks of the written proof, which the unconditional Lean proof does not use in this form: the count of pairs of simultaneously irreducible linear forms over $\mathbb F_q[T]$ and the size of about $(220p)^2$ of $Q_0(p)$ attached to it; the square-class witnesses in quadratic fields ramified at exactly two places; the bounds $\lvert\Gamma\backslash\mathrm{Emb}(L)\rvert\ge h_L$ and $h_L\gg q^g/(1+\log g)^2$; the temperedness of the local components of $L^2_0(\Gamma\backslash G_S)$ from the Jacquet–Langlands correspondence and the Ramanujan conjecture; the equidistribution bound after a time logarithmic in the size of the finite quotient, conditional on the strong spectral gap; the explicit supply bound built on prime pairs and the criterion derived from it; and the extension, by a change of coordinate, to any two places of $S$ one of which has degree one. They are described in Section 11 of [PROOF.md](PROOF.md).

### Limits

- **Excluded cases.** Only $\mathbb F_q(T)$ with $q\equiv1\pmod4$ and sets $S$ containing $\infty$ are covered. Characteristic 2, $q\equiv3\pmod4$, function fields of positive genus, number fields, division algebras of higher degree and S-rank one lie outside the result. The condition on $q$ ensures that $-1$ is a square.
- **Other orders.** The statement concerns maximal orders and subgroups of finite index.
- **No bounds.** The abelian window gives no rate of growth, and the proof gives no bound on the detecting places it uses or on the level of the congruence subgroup.
- **The written proof.** Its dependence on the unrefereed preprint [23] of 29 December 2026 and its requirement that $q$ exceed roughly $6\cdot10^5$ do not apply to the Lean proof.

### Differences in form from the sources

- Serre asks for a finite kernel. Here the kernel is shown to be trivial, which for these groups is equivalent by [2, Theorems 2–3].
- The algebra is given by a presentation $(a,b)_k$, and splitting is defined by isotropy of the reduced norm. At a finite place this means $D_v\cong M_2(k_v)$ (`Sanity.Meaning.not_ram_iff`).
- Admissible sets are exactly the finite sets containing $\{\infty,P\}$ at all of whose places $D$ splits (`Sanity.Meaning.inScope_iff`).
- Membership in $\mathcal O_S$ is expressed by clearing denominators supported on $S$. For $S=\{\infty,P\}$ this is membership in $\mathcal O[1/P]$ (`Sanity.Meaning.inOS_iff_away`), and the finite-index form agrees with its literal reading (`Sanity.Meaning.cspPrincipal_iff_literal`).
- The completion is characterized by its properties. Lean proves that one exists and that any two are isomorphic. The topology it induces on $G(k)$ is the S-arithmetic topology (`Sanity.Meaning.induces_arithmetic`), and triviality of the kernel is equivalent to the finite-index form (`Sanity.Meaning.kernel_iff_csp`).
- The statement quantifies over fields in `Type`. Every finite field has an isomorphic copy there (`Sanity.Meaning.small_field`).
- For the algebra $(c,T(T-1))$ of Stix and Vdovina [52, §3.1], the definitions give ramification exactly at $T$ and $T-1$ (`Sanity.Example.ram_iff`).

These checks are in `FunctionFieldKernel/Sanity.lean`.

## Layout

Folders in the table are relative to `FunctionFieldKernel/`. Where a folder has its own namespace, it is given in parentheses.

| Path | Content |
|---|---|
| `Challenge.lean` | The definitions and the statement, importing only Mathlib. |
| `Solution.lean` | The same theorem, proved from `FunctionFieldKernel/Main.lean`. |
| `comparator-full-kernel-two-places-function-field.json` | Configuration for `lake comparator`. |
| `Defs.lean` | The definitions used in the statement. |
| `Defs/` | The internal setting over a bundled function field, and its translation into the definitions of the statement. |
| `Main.lean` | The main statement, assembled from the parts. |
| `Inputs/` (`Inputs`), `Iface/`, `Contracts.lean` | Vocabulary, intermediate statements and the assembly of the proof from them. |
| `Algebra/` | Presentation of division algebras, maximal orders and their local structure. |
| `Approx/`, `StrongApprox/` (`StrongApproximation`) | Weak and strong approximation for $SL_1(D)$. |
| `Group/` | Construction and uniqueness of the completion, the passage from $C=1$ to the finite-index form, and the reduction to two places. |
| `ClassField/` (`ClassField`) | Dirichlet densities, the norm index and Hasse's norm theorem for cyclic extensions, ray class groups and the one-place norm theorem. |
| `Quadratic/` (`Inputs.Quadratic`), `Embed/` | Quadratic norms, embedding of quadratic extensions in $D$, patterns of square classes, detecting places and the Kummer input for reciprocity. |
| `Semilocal/` (`Semilocal`) | The semilocal congruence subgroup property, in abelian and in full form. |
| `TameCover/` (`TameCover`) | Local central extensions of $SL_2(k_v)$ and their tame symbols. |
| `Reciprocity/` (`Reciprocity`) | Uniqueness of the product formula on a quadratic torus. |
| `Metaplectic/` (`Metaplectic`, `Margulis`) | Absence of central quotients of $C$, and Margulis' group-theoretic endgame. |
| `Tori/` (`Tori`) | Almost strong approximation in norm-one tori. |
| `Centrality/` (`Centrality`) | Centrality of quotients of $C$ on which a Frobenius class acts trivially. |
| `Detect/` | The centrality criterion. |
| `Local/` (`LocalGroup`) | Structure of $SL_2(k_v)$ and of its congruence subgroups. |
| `Squares/` (`SquareClasses`), `Descent/` (`UnitDescent`) | Commuting pairs from quadratic extensions, and witnesses by descent on pole orders. |
| `Poly/` (`Polys`), `Sieve/` (`BrunSieve`), `Clean/` (`CleanPairs`) | Counting polynomials, Mertens-type estimates, Brun's sieve, sums over rough polynomials and the count of clean pairs. |
| `Trees/`, `TreeSystem/` (`TreeSystem`), `Lattice/` (`LatticeAction`) | Bruhat–Tits trees, the walk on their product and the action of $\Gamma$ on it. |
| `Crit/` (`Crit`) | The abstract counting criterion: walks, a crude spectral gap, tests on finite quotients, and short words in products of simple groups. |
| `Orbits/` (`OrbitCount`), `Orbital/` (`Orbital`) | Many inequivalent embeddings and the mass of their elements. |
| `Stepanov/` (`Polynomial.Bivariate`, `PowerSeries`) | Stepanov's bound for points on plane curves. |
| `ClassNumber/` (`ClassNumber`) | Weil's bound and a lower bound for class number times regulator. |
| `Mass/` (`MassSupply`) | The polynomial supply of good elements. |
| `Abelian/` (`AbelianLayer`), `CharTests/` (`CharTests`) | Exclusion of abelian quotients of $C$, and the counting criterion. |
| `Layer/` (`NonabelianLayer`), `Layer2/` (`LayerWindow`) | Exclusion of nonabelian quotients of $C$. |
| `Endgame/` (`Layers`), `Concrete/` (`Concrete`) | The combined exclusion of both kinds of quotient, and its application to the completion. |
| `Witnesses/` (`WitnessProofs`) | Witnesses and instances. |
| `Sanity.lean` (`Sanity`) | Checks on the meaning of the definitions; outside the compared target. |
| `PROOF.md` | Account of the proof. |
| `formalization.yaml` | Metadata on provenance, automation and review. |
| `scripts/verify.sh` | Build and verification script. |
| `.github/workflows/` | Automatic rebuild, and a Palomar preflight. |

### Reading notes

- The statement lives in the namespace `FunctionFieldKernel`. Folders without a namespace in the table use `KernelCore`, which also holds the basic algebra of quaternions used by the statement.
- A "contract" is an intermediate statement. Each part proves one, taking other contracts as hypotheses. `Inputs.Assembly.parts` in `Main.lean` collects them, and the main theorem has no hypothesis.
- `ClassField/Exposed.lean` gives access to bodies of definitions of the TauCeti library that are not exposed.
- Numbered lemmas, propositions and sections in comments refer to the numbering of [PROOF.md](PROOF.md), which also lists the exceptions in `Abelian/`, `Local/` and `Endgame/`. Comments that cite Prasad–Rapinchuk 1996 and 2015 refer to [9] and [6]; "Proposition 3.2" in `Centrality/` is from [6].
- Some folders, such as `Crit/`, contain results that the main theorem does not need.

## Building and verifying

The project uses Lean v4.36.0, Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and the TauCeti library at commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, which Lake fetches as a dependency. With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
```

To check the proof against the statement (Linux, with `bubblewrap` and `python3`):

```sh
scripts/verify.sh          # Lean's kernel and the independent con-ron kernel
scripts/verify.sh --full   # every kernel bundled with Lean
```

The script confirms that all dependencies are at their pinned commits and ends with `VERIFIED`. The proof has about 80,000 lines in 335 modules. With the dependencies already built, verification takes about ten minutes.

## AI disclosure and review

The proof and the formalization were produced autonomously by AI agents running on Grok, in a multi-agent proof search set up by Brandon Barker. On 30 December 2026 one AI agent found the proof and wrote it up, in a form conditional on a spectral gap theorem. Several steps were worked out in other unpublished internal drafts by AI agents in the same proof search: the square-class witnesses, the walk, the count of embeddings, the exclusion of nonabelian layers, the abelian window and its test quotient, the transport of characters and the growth of their orbits, the count at finite level, and the unconditional form of the argument. On 1 January 2027 a team of five AI agents wrote the present Lean proof, which assumes nothing and adapts the method and much of the Lean code of [10], produced by AI agents in the same proof search. The Lean code for classical class field theory over function fields, including Dirichlet densities, Hasse's norm theorem for cyclic extensions and the one-place norm theorem for Kummer extensions, comes from a companion Lean development for division algebras of odd degree over function fields, written by AI agents in the same proof search. The Lean proof takes an unconditional route, described in [PROOF.md](PROOF.md).

Further AI agents, running on Grok, packaged this repository on 1 January 2027. They split the proof into modules, renamed namespaces, added module headers, dropped unused modules and forwarding aliases, made small edits needed for that conversion, assembled the sanity checks and wrote the documentation and metadata. No human mathematical contribution is claimed.

Separate AI reviewers checked fidelity to the sources and novelty. Five independent AI auditors each examined one of fidelity, vacuity, soundness, generality and style, and all accepted the proof on 1 January 2027. They audited the proof in its original form, before packaging. Two further AI agents checked this repository's citations, provenance and metadata against the sources. **No human expert has reviewed this work.**

## License

Copyright 2026 Brandon Barker. Apache License 2.0; see [LICENSE](LICENSE).

Much of the Lean code is adapted from [10], under the same license. The nine modules in `Stepanov/` are copied, with small changes, from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/tree/f56a316ddf7a930906d88b78d6f9a2668cffd0cf), and the modules `Euler`, `NB`, `Herb` and `HerbPerm` in `ClassField/` are adapted from [constantterm/gln](https://github.com/constantterm/gln), both under the Apache License 2.0. Each of these files names its original and the changes made.

The proof builds on the [Tau Ceti library](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) (Apache License 2.0), used unmodified as a dependency, for places and divisors of function fields, the Riemann–Roch theorem and norms in field extensions. The Tau Ceti project has not reviewed or endorsed this repository.

## References

1. J.-P. Serre. Le problème des groupes de congruence pour SL₂. Annals of Mathematics 92 (1970), 489–527. [doi:10.2307/1970630](https://doi.org/10.2307/1970630)
2. G. Prasad and A. S. Rapinchuk. Developments on the congruence subgroup problem after the work of Bass, Milnor and Serre. Collected works of John Milnor V (2010), 307–325. [arXiv:0809.1622v2](https://arxiv.org/abs/0809.1622v2)
3. M. S. Raghunathan. On the congruence subgroup problem. Publications Mathématiques de l'IHÉS 46 (1976), 107–161. [doi:10.1007/BF02684320](https://doi.org/10.1007/BF02684320)
4. M. S. Raghunathan. On the congruence subgroup problem. II. Inventiones Mathematicae 85 (1986), 73–117. [doi:10.1007/BF01388793](https://doi.org/10.1007/BF01388793)
5. B. Sury. Congruence subgroup problem for anisotropic groups over semilocal rings. Proceedings of the Indian Academy of Sciences, Mathematical Sciences 101 (1991), 87–110. [doi:10.1007/BF02868019](https://doi.org/10.1007/BF02868019)
6. G. Prasad and A. S. Rapinchuk. On the congruence kernel for simple algebraic groups. Proceedings of the Steklov Institute of Mathematics 292 (2016), 216–246. doi:10.1134/S0081543816010144. [arXiv:1503.03713v1](https://arxiv.org/abs/1503.03713v1)
7. A. S. Rapinchuk and W. Tralle. On almost strong approximation in reductive algebraic groups. 2025, revised 2026. [arXiv:2503.00696v7](https://arxiv.org/abs/2503.00696v7)
8. N. Avni and C. Meiri. Conjugacy width in higher-rank arithmetic groups. Proceedings of the International Congress of Mathematicians 2026, vol. 3, 172–186. [doi:10.1137/25M1804352](https://epubs.siam.org/doi/full/10.1137/25M1804352)
9. G. Prasad and A. S. Rapinchuk. Computation of the metaplectic kernel. Publications Mathématiques de l'IHÉS 84 (1996), 91–187. doi:10.1007/BF02698836. [Numdam](https://www.numdam.org/item/PMIHES_1996__84__91_0/)
10. B. Barker. The congruence subgroup property for quaternion division algebras over number fields in S-rank at least two. Lean 4 project. [GitHub](https://github.com/ProjectBarks/proofs/tree/54d78f8210d5464d6b79b65cfadf8bf9d4a711d4)
11. G. A. Margulis. On the multiplicative group of a quaternion algebra over a global field. Soviet Mathematics Doklady 21 (1980), 780–784. [Math-Net.Ru](https://www.mathnet.ru/eng/dan43603)
12. V. P. Platonov and A. S. Rapinchuk. Algebraic groups and number theory. Pure and Applied Mathematics 139, Academic Press, 1994.
13. A. S. Rapinchuk. The Margulis–Platonov conjecture for SL_{1,D} and 2-generation of finite simple groups. Mathematische Zeitschrift 252 (2006), 295–313. [doi:10.1007/s00209-005-0854-1](https://doi.org/10.1007/s00209-005-0854-1)
14. M. M. Radhika and M. S. Raghunathan. On the congruence subgroup problem for anisotropic groups of inner type A_n. Mathematische Zeitschrift 295 (2020), 583–594. [doi:10.1007/s00209-019-02373-y](https://doi.org/10.1007/s00209-019-02373-y)
15. A. S. Rapinchuk. The congruence subgroup property for S-arithmetic subgroups of simple algebraic groups when S has positive Dirichlet density. 2026. [arXiv:2603.27472v1](https://arxiv.org/abs/2603.27472v1)
16. P. A. Zalesskii. Normal subgroups of free constructions of profinite groups and the congruence kernel in the case of positive characteristic. Izvestiya: Mathematics 59 (1995), no. 3, 499–516. [doi:10.1070/IM1995v059n03ABEH000022](https://doi.org/10.1070/IM1995v059n03ABEH000022)
17. A. W. Mason, A. Premet, B. Sury and P. A. Zalesskii. The congruence kernel of an arithmetic lattice in a rank one algebraic group over a local field. Journal für die reine und angewandte Mathematik 623 (2008), 43–72. doi:10.1515/CRELLE.2008.072. [arXiv:0710.4009v1](https://arxiv.org/abs/0710.4009v1)
18. A. Lubotzky. Subgroup growth and congruence subgroups. Inventiones Mathematicae 119 (1995), 267–295. doi:10.1007/BF01245183. [GDZ](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0119/LOG_0023.pdf)
19. A. Lubotzky and D. Segal. Subgroup growth. Progress in Mathematics 212, Birkhäuser, 2003.
20. A. Lubotzky and B. Martin. Polynomial representation growth and the congruence subgroup problem. Israel Journal of Mathematics 144 (2004), 293–316. doi:10.1007/BF02916715. [author's preprint](https://math.huji.ac.il/~alexlub/PAPERS/Polinomyal%20representation%20growth%20and%20the%20congruence%20subgroup%20problem/Polinomyal%20representation%20growth%20and%20the%20congruence%20subgroup%20problem.pdf)
21. N. Avni and C. Meiri. Conjugacy width in uniform higher rank arithmetic groups of orthogonal type. 2023, revised 2025. [arXiv:2304.13173v3](https://arxiv.org/abs/2304.13173v3)
22. A. Lubotzky and A. Żuk. On property (tau). Preliminary version, 2003. [archived copy](https://web.archive.org/web/2022id_/http://www.ma.huji.ac.il/~alexlub/BOOKS/On%20property/On%20property.pdf)
23. U. Bader, A. Dogon, M. Glasner and Y. Gorfine. On the strong spectral gap conjecture. 2026. [arXiv:2612.46985v1](https://arxiv.org/abs/2612.46985v1)
24. X. Peng. Spectral transfer and rigidity of higher-rank lattices. 2026. [hexagon:2612.03169v1](https://hexagonmath.org/2612.03169v1)
25. O. Kharlampovich and A. Vdovina. Grothendieck pairs, profinite rigidity and splitting epimorphisms. 2026. [arXiv:2612.37872v1](https://arxiv.org/abs/2612.37872v1)
26. M. S. Raghunathan. The congruence subgroup problem. Proceedings of the Indian Academy of Sciences, Mathematical Sciences 114 (2004), 299–308. [doi:10.1007/BF02829437](https://doi.org/10.1007/BF02829437)
27. OpenAI. The Margulis–Platonov conjecture over global function fields. Preprint, 5 October 2026. [github.com/openai/math](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Margulis-Platonov-conjecture-over-global-function-fields-October-5-2026/margulis-platonov-global-function-fields.pdf)
28. F. Calegari. The abelian congruence subgroup property, Part I. Preprint, 2026. [github.com/fcale75/1.5](https://github.com/fcale75/1.5/blob/c5250e9787df30b60b9a9fd0762dd1c6cf778c88/acsp.tex)
29. G. Prasad. Strong approximation for semi-simple groups over function fields. Annals of Mathematics 105 (1977), 553–572. [doi:10.2307/1970924](https://doi.org/10.2307/1970924)
30. J. Voight. Quaternion algebras. Graduate Texts in Mathematics 288, Springer, 2021. doi:10.1007/978-3-030-56694-4. [author's version](https://jvoight.github.io/quat-book.pdf)
31. V. P. Platonov. The problem of strong approximation and the Kneser–Tits conjecture for algebraic groups. Mathematics of the USSR-Izvestiya 3 (1969), 1139–1147. doi:10.1070/IM1969v003n06ABEH000838. [Math-Net.Ru](https://www.mathnet.ru/eng/im2220)
32. M. Rosen. Number theory in function fields. Graduate Texts in Mathematics 210, Springer, 2002. [doi:10.1007/978-1-4757-6046-0](https://doi.org/10.1007/978-1-4757-6046-0)
33. A. S. Rapinchuk. Combinatorial theory of arithmetic groups. Preprint 20(420), Institute of Mathematics, Minsk, 1990. [author's copy](https://uva.theopenscholar.com/files/andrei-rapinchuk/files/comb_th_arith_gr1990.pdf)
34. V. P. Platonov and A. S. Rapinchuk. Abstract properties of S-arithmetic groups and the congruence problem. Russian Academy of Sciences Izvestiya Mathematics 40 (1993), 455–476. doi:10.1070/IM1993v040n03ABEH002173. [author's copy](https://uva.theopenscholar.com/files/andrei-rapinchuk/files/izvbg.pdf)
35. L. Babai and Á. Seress. On the diameter of permutation groups. European Journal of Combinatorics 13 (1992), 231–243. [doi:10.1016/S0195-6698(05)80029-0](https://doi.org/10.1016/S0195-6698%2805%2980029-0)
36. D. Dona. The diameter of products of finite simple groups. Ars Mathematica Contemporanea 22 (2022), #P4.06. [doi:10.26493/1855-3974.2614.44c](https://doi.org/10.26493/1855-3974.2614.44c)
37. S. Eberhard, E. Maini, L. Sabatini and G. Tracey. Diameter bounds for arbitrary finite groups and applications. 2026. [arXiv:2604.15303v3](https://arxiv.org/abs/2604.15303v3)
38. A. Weil. On some exponential sums. Proceedings of the National Academy of Sciences 34 (1948), 204–207. [doi:10.1073/pnas.34.5.204](https://doi.org/10.1073/pnas.34.5.204)
39. E. Bombieri. Counting points on curves over finite fields (d'après S. A. Stepanov). Séminaire Bourbaki 1972/73, Exposé 430, Lecture Notes in Mathematics 383, Springer, 1974, 234–241. [doi:10.1007/BFb0057311](https://doi.org/10.1007/BFb0057311)
40. M. Einsiedler, E. Lindenstrauss, P. Michel and A. Venkatesh. Distribution of periodic torus orbits and Duke's theorem for cubic fields. Annals of Mathematics 173 (2011), 815–885. doi:10.4007/annals.2011.173.2.5. [arXiv:0708.1113v2](https://arxiv.org/abs/0708.1113v2)
41. H. Stichtenoth. Algebraic function fields and codes. 2nd ed., Graduate Texts in Mathematics 254, Springer, 2009. [doi:10.1007/978-3-540-76878-4](https://doi.org/10.1007/978-3-540-76878-4)
42. A. Lubotzky and C. Meiri. Sieve methods in group theory I: Powers in linear groups. Journal of the American Mathematical Society 25 (2012), 1119–1148. doi:10.1090/S0894-0347-2012-00736-X. [arXiv:1107.3666](https://arxiv.org/abs/1107.3666)
43. W. Sawin and M. Shusterman. On the Chowla and twin primes conjectures over F_q[T]. Annals of Mathematics 196 (2022), 457–506. doi:10.4007/annals.2022.196.2.1. [arXiv:1808.04001v2](https://arxiv.org/abs/1808.04001v2)
44. W. Sawin. Square-root cancellation for sums of factorization functions over squarefree progressions in F_q[t]. Acta Mathematica 233 (2024), 285–418. doi:10.4310/ACTA.2024.v233.n2.a3. [arXiv:2102.09730](https://arxiv.org/abs/2102.09730)
45. Tinuviel. Asymmetric divisor switching, twin primes, binary Goldbach, and prime clusters across all characteristics over F_q[T]. 2026. [Zenodo 24860219](https://zenodo.org/records/24860219)
46. H. Li and J. Li. A uniform Bateman–Horn formula and Möbius correlations over F_q[T]. 2026. [hexagon:2612.02487](https://hexagonmath.org/2612.02487)
47. H. Jacquet and R. P. Langlands. Automorphic forms on GL(2). Lecture Notes in Mathematics 114, Springer, 1970. [doi:10.1007/BFb0058988](https://doi.org/10.1007/BFb0058988)
48. A. I. Badulescu and P. Roche. Global Jacquet–Langlands correspondence for division algebras in characteristic p. International Mathematics Research Notices 2017, no. 7, 2172–2206. doi:10.1093/imrn/rnw094. [arXiv:1302.5289v2](https://arxiv.org/abs/1302.5289v2)
49. V. G. Drinfel'd. The proof of Peterson's conjecture for GL(2) over a global field of characteristic p. Functional Analysis and Its Applications 22 (1988), 28–43. [doi:10.1007/BF01077720](https://doi.org/10.1007/BF01077720)
50. L. Lafforgue. Chtoucas de Drinfeld et correspondance de Langlands. Inventiones Mathematicae 147 (2002), 1–241. [doi:10.1007/s002220100174](https://doi.org/10.1007/s002220100174)
51. A. Lubotzky, B. Samuels and U. Vishne. Ramanujan complexes of type Ã_d. Israel Journal of Mathematics 149 (2005), 267–299. doi:10.1007/BF02772543. [arXiv:math/0406208v2](https://arxiv.org/abs/math/0406208v2)
52. J. Stix and A. Vdovina. Simply transitive quaternionic lattices of rank 2 over F_q(t) and a non-classical fake quadric. Mathematical Proceedings of the Cambridge Philosophical Society 163 (2017), 453–498. doi:10.1017/S0305004117000056. [arXiv:1304.5549](https://arxiv.org/abs/1304.5549)
