# The congruence subgroup property for cubic division algebras over $\mathbb Q$

A Lean 4 proof that the congruence kernel of $SL_1(D)$ is trivial for every central division algebra $D$ of degree 3 over $\mathbb Q$ and every finite set $S$ of places that contains the archimedean place and no finite place at which $D$ ramifies.

## Abstract

Let $D$ be a central division algebra of degree 3 over $\mathbb Q$ and $G=SL_1(D)$ the group of its elements of reduced norm one. Let $S$ be a finite set of places of $\mathbb Q$ that contains the archimedean place and no finite place at which $D$ ramifies. We prove that the congruence kernel $C^S(G)$ is trivial. In particular, for every maximal order $\mathcal O$ of $D$ and $\Gamma=\{g\in\mathcal O : \operatorname{nrd}(g)=1\}$, every subgroup of finite index in $\Gamma$ contains $\{g\in\Gamma : g-1\in n\mathcal O\}$ for some integer $n\ge1$.

Jean-Pierre Serre asked in 1970 [1, p. 489, footnote 1] whether the congruence kernel of a simply connected simple group is finite whenever the sum of its relative ranks at the places of $S$ is at least two. Here $G(\mathbb R)\cong SL_3(\mathbb R)$ has rank two. Raghunathan settled the conjecture for isotropic groups [2; 3; 4, §5.1] and Kneser [5] for spin groups. For $SL_1(D)$ the known results that assume no further hypothesis on the group concern infinite sets $S$ [6; 7; 8; 9; 10]. Rapinchuk and Tralle wrote that the conjecture "remains completely open for anisotropic groups of types $A_n$ (both inner and outer forms)" [9, §8.1], and Avni and Meiri called $SL_1(D)$ "a main unresolved case of the CSP" [11, §4.1]. For cubic algebras over $\mathbb Q$ in particular, the property was recorded as unknown by Gelander and Meiri [12] and, in 2026, by Kammeyer [13, §1].

The proof reduces to $S=\{\infty\}$. Following Prasad and Rapinchuk [6; 7], no nontrivial quotient of the kernel $C$ is central in the arithmetic completion, and every nontrivial quotient is moved by the local groups at infinitely many places. The proof then produces many elements $t\in\Gamma$, each commuting with some $s\in\Gamma$ that is visibly noncentral modulo one of finitely many fixed primes. These pairs come from a family of totally real cubic fields whose units are, for most members, nonsquares at one of those primes. The members without such a unit are bounded by counting pairs of integral ternary quadratic forms, after Shankar, Siad and Swaminathan [14]. A measure on $\Gamma$ that equidistributes in finite quotients gives the elements $t$ a mass that decays only polylogarithmically. A nontrivial abelian or nonabelian quotient of $C$ would confine them to an exponentially rare event in a finite quotient of controlled size. This excludes both kinds of quotient. [PROOF.md](PROOF.md) describes the argument.

Every step is proved in Lean. The overall scheme, the counting criterion and part of the Lean code come from a formalization for quaternion division algebras [15], produced by AI agents in the same proof search. The Lean proof includes strong approximation, the description of finite quotients of $G(\mathbb Q)$, the exclusion of central quotients through local symbols and reciprocity, the centrality criterion, the upper bound for pairs of forms, uniform decay of matrix coefficients of $SL_3(\mathbb R)$, and a lower bound for class number times regulator of non-Galois cubic fields. Class field theory, the Brauer group and Bochner's theorem come from the TauCeti library.

## Question and result

| Question | Statement proved | Lean name |
|---|---|---|
| **Serre** [1], p. 489, footnote 1, translated from French: "Of course, an analogous problem arises for every simply connected simple algebraic group $G$. [...] More precisely, is it true that $C(G)$ is finite if $s\ge2$, and infinite if $s=1$?" | $C^S(G)$ is trivial for $G=SL_1(D)$, $D$ any central division algebra of degree 3 over $\mathbb Q$, and every finite $S$ containing the archimedean place and no ramified finite place. Here $s\ge2$ always holds. | `CubicKernel.congruence_subgroup_property`, conjunct `kernel φ hO.1 S = ⊥` |
| **Avni and Meiri** [11], Conjecture 1.11, stated as Serre's conjecture: "Assume that $\operatorname{rank}_S(G)\ge2$ and that $G$ is $K_v$-isotropic (i.e., $\operatorname{rank}_{K_v}(G)\ge1$) for every non-Archimedean $v\in S$. Then $G(O_S)$ has the CSP." | For these groups the kernel is trivial for every such $S$, and $\Gamma=\mathcal O^1$ has the property for every maximal order. | Same theorem, conjuncts `kernel φ hO.1 S = ⊥` and `CongruenceSubgroupProperty` |
| **Gelander and Meiri** [12], before Theorem 0.1, on $\Gamma_D=SL_1(\mathcal O_D)$ for a cubic division algebra over $\mathbb Q$: "By Serre's conjecture, $\Gamma_D$ is expected to possess the CSP, but this is currently unknown." **Kammeyer** [13], §1, on the same groups: "According to Serre's conjecture, though again open in this particular case, $G$ should have CSP." | For every maximal order, every finite-index subgroup of $\Gamma$ contains a principal congruence subgroup. | Same theorem, conjunct `CongruenceSubgroupProperty` |
| Non-degeneracy of the definitions | A nine-dimensional central division algebra over $\mathbb Q$ exists, and each such algebra has a splitting and a maximal order. | Same theorem, first conjunct and the conjuncts `Nonempty (Splitting D)` and `∃ O, IsMaxOrder O` |

`Challenge.lean` states one theorem:

```lean
theorem congruence_subgroup_property :
    (∃ (D : Type) (_ : DivisionRing D) (_ : Algebra ℚ D),
      Algebra.IsCentral ℚ D ∧ Module.finrank ℚ D = 9) ∧
    ∀ (D : Type) [DivisionRing D] [Algebra ℚ D] [Algebra.IsCentral ℚ D]
      [FiniteDimensional ℚ D], Module.finrank ℚ D = 9 →
      Nonempty (Splitting D) ∧ (∃ O : Submodule ℤ D, IsMaxOrder O) ∧
      ∀ (φ : Splitting D) (O : Submodule ℤ D) (hO : IsMaxOrder O),
        (∀ S : Finset Place, (∀ v ∈ S, ¬ Ramifies D v) →
          InducesArithmeticTopology φ hO.1 S ∧
            Function.Surjective (theta φ hO.1 S) ∧ kernel φ hO.1 S = ⊥) ∧
        CongruenceSubgroupProperty φ hO.1
```

`lake comparator` matches the proof in `Solution.lean` against this statement and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`.

### The formal statement

`Challenge.lean` contains every definition the statement needs and imports only Mathlib. The proof uses the same definitions from `CubicKernel/Defs.lean`.

- In the Lean code, `S` holds only the finite places of $S$. The archimedean place always belongs to the full set, because the adeles `Adeles S` are the restricted product of the completions $\mathbb Q_v$ over the finite places outside `S`.
- The reduced norm `nrd` is the determinant under a splitting `φ : D →ₐ[ℚ] M₃(ℚ̄)`, and `G φ` is its kernel in $D^\times$. `Ramifies D v` says that $\mathbb Q_v\otimes D$ is not isomorphic to $M_3(\mathbb Q_v)$.
- `GA φ S` is the group of norm-one units of $\mathbb A_S\otimes D$, with the module topology.
- Membership in $\mathcal O\otimes\mathbb Z_S$ is expressed by clearing denominators supported on `S` (`InOS`). `arith φ hO S` is the group $\Gamma_S$ of elements of $G(\mathbb Q)$ lying there.
- The completion `Ghat` is the closure of the diagonal image of $G(\mathbb Q)$ in the product of `GA φ S` with the permutations of the cosets of all finite-index subgroups of $\Gamma_S$. The theorem asserts that in the topology it induces on $G(\mathbb Q)$ those subgroups form a basis of neighborhoods of $1$ (`InducesArithmeticTopology`), that the projection `theta` is surjective, and that its kernel is trivial.
- `CongruenceSubgroupProperty` is the finite-index form for $\Gamma=\mathcal O^1$.

## Prior work

| Result | Source |
|---|---|
| The conjecture holds for isotropic groups. | Raghunathan [2; 3], as summarized in [4, §5.1] |
| The congruence kernel of spin groups of quadratic forms of dimension at least five is central. | Kneser [5], as summarized in [11, §1.4] |
| The metaplectic kernel of $SL_1(D)$ vanishes when $S$ contains a real place, so a central congruence kernel is trivial. | Rapinchuk [16, Corollary, p. 350]; Prasad and Rapinchuk [6, Theorem 4.1; 4, Theorems 2–3] |
| The Margulis–Platonov conjecture holds for $SL_1(D)$: every noncentral normal subgroup of $G(k)$ is cut out by an open subgroup of the product of the local groups at the ramified finite places. | Rapinchuk and Potapchik [17] in degree 3, as described in [18, p. 180]; Rapinchuk, Segev and Seitz [19; 20] |
| The kernel is central, hence trivial, when $S$ is cofinite. | Prasad and Rapinchuk [6, §9; 7, Theorem 4.3] |
| The kernel is trivial when $S$ contains all but finitely many places of a generalized arithmetic progression. | Prasad and Rapinchuk [7, Theorem B] |
| The kernel is trivial for inner forms of type $A_n$ when $S$ is "d-amenable". The authors know no examples other than cofinite sets and arithmetic progressions with a set of Dirichlet density zero removed. | Radhika and Raghunathan [8, Theorem 1.6] |
| The kernel is trivial when $S$ is a tractable set, for groups of all types. The authors call this "the best result available at this point" in the cases where the conjecture remains open. | Rapinchuk and Tralle [9, Theorem 1.5] |
| The kernel is trivial when $S$ has positive Dirichlet density. | Rapinchuk [10, Theorem 1.1]; OpenAI [21, Corollary 1.2], which "does not address Serre's finite-S conjecture" |
| Bounded generation implies finiteness of the kernel. Infinite S-arithmetic subgroups of absolutely almost simple anisotropic groups are never boundedly generated. | Rapinchuk [18, Theorem 5]; Corvaja, Rapinchuk, Ren and Zannier [22, Theorem 1.3] |
| Slow growth of subgroups or of Burnside factors implies the property. | Platonov and Rapinchuk [23, Theorem 1]; Lubotzky [24, Theorem C]; Lubotzky and Segal [25, Proposition 7.1.2] |
| The property is equivalent to finite conjugacy width of the profinite completion. | Avni and Meiri [26, Theorem 1.1.3] |
| Conjecture that the property is equivalent to property $(\tau)$. Property $(\tau)$ for higher-rank lattices, independently of the property. | Lubotzky and Żuk [27, Conjecture 4.9]; Bader, Dogon, Glasner and Gorfine [28, Theorem 1.8] |

Inner forms of type $A_n$ have long been singled out. Rapinchuk wrote in 1992 that for groups $SL_1(D)$ the known methods "fail to work" [29, p. 79]. Platonov and Rapinchuk wrote in 1994: "Unfortunately we do not yet know anything about the congruence subgroup problem for anisotropic inner forms of type $A_n$" [30, p. 569]. Raghunathan wrote in 2004: "Groups of type $A_n$ pose the greatest challenge" [31, p. 304]. Prasad and Rapinchuk recorded that centrality of the kernel in the higher-rank case "is not known for any anisotropic inner form" of type $A_n$ [4, §5.1].

In December 2026 Calegari announced that an AI system had proved the congruence subgroup property for the norm-one units of $\mathcal O_D[1/p]$, where $D$ is an indefinite quaternion algebra over $\mathbb Q$, and that the argument had been put on hold [32, lines 283–289]. That argument was not public on 1 January 2027, and its stated scope does not include cubic algebras. The results in that manuscript concern the finiteness of the abelianization of the congruence kernel for lattices in the real rank-one groups $Sp(n,1)$, $n\ge2$, and $F_{4(-20)}$.

## What is new and what was known

**New.** To our knowledge, no proof that $C^S(SL_1(D))$ is finite, central or trivial for a cubic division algebra and a finite set $S$, without further hypotheses on the group, was public before this one. The following parts of the method also appear to be new:

- supplying commuting pairs in an arithmetic group from the statistics of square classes of units in a family of totally real cubic fields, with the upper bound for pairs of ternary quadratic forms that this needs;
- a measure on $\Gamma$, built from one diagonal element of $SL_3(\mathbb R)$ and matched to that family, under which these pairs have mass decaying only polylogarithmically;
- tests on finite quotients that work when the counted element $t$ itself moves the window on the kernel, through the lifts of $t$ that commute with a lift of $s$.

**Relation to the formalization for quaternion algebras.** The overall scheme comes from [15], a result from the same proof search, found and formalized by AI agents, which proves that the congruence kernel of $SL_1(D)$ is trivial for quaternion division algebras over number fields in S-rank at least two. Taken from it are the reduction to a smallest set $S$, the use of the absence of central quotients and of many moving places, the counting criterion on finite quotients of controlled size, witnesses that are square classes detected at a fixed set of places, the count of embeddings through the class group and of conjugates through the regulator, the lower bound for class number times regulator, and the design of the windows on abelian and nonabelian layers. Part of the Lean code for these steps is adapted from it. New here are the theorem for cubic algebras and the three parts listed above. In [15] the witnesses come from genus theory in quadratic extensions and the measure from a random walk.

**Known.** The definitions of the completion and the kernel follow [4]. The following ingredients are known and are proved again in Lean, in the form needed for cubic algebras over $\mathbb Q$:

- Strong approximation, after Platonov [33], and Wang's theorem that elements of reduced norm one are products of commutators [34].
- Raghunathan's surjection of congruence kernels [2, Lemma 6.2], which lies behind the reduction to $S=\{\infty\}$.
- The Margulis–Platonov theorem for finite quotients of $G(\mathbb Q)$. The abelian case follows Platonov and Rapinchuk [30, Theorem 9.3 and §9.2]. The general case was proved in degree 3 by Rapinchuk and Potapchik [17]. The Lean proof takes another route, which avoids the classification of finite simple groups: it builds a V-topology on $D$ from a finite quotient of $D^\times$, in the line of [35; 19; 36], following the obstruction-group argument of Pstrągowski [37, §2] and using a theorem of Turnwald [38].
- The absence of nontrivial central quotients of $C$, which corresponds to the vanishing of the metaplectic kernel [16; 6, Theorem 4.1; 4, Theorems 2–3]. The proof follows [6, Theorem 4.1 and Appendix B] and uses Shanks' cyclic cubics [39].
- Centrality of a quotient of $C$ on which almost all places act trivially, which is the content of the theorem for cofinite $S$ [7, Theorem 4.3; 6, §9]. The proof follows [7, Propositions 2.2 and 2.5, Lemma 2.6, Theorem 3.1] and uses a case of [7, Lemma 2.3].
- The parametrization of square classes in cubic rings by pairs of ternary quadratic forms, due to Bhargava [40, Theorems 4 and 9] and Bhargava and Gross [41], and developed for monogenized cubic fields by Bhargava, Hanke and Shankar [42].
- The count of orbits of such pairs with fixed determinants by Shankar, Siad and Swaminathan [14]. The written proof from which this was formalized applied their asymptotic formula [14, Theorem 4.4]. The Lean proof gives its own upper bound for a different family and follows their scheme: exclusion of distinguished and $\Delta$-distinguished orbits [14, Definition 2.3], counting in the bulk by mixing [14, §§3–4], and a separate bound in the cusp [14, §4.2].
- Dedekind's criterion for maximality of orders, Schmidt's bound for the number of number fields of bounded discriminant [43], the classification of integral unimodular ternary forms, the Hasse–Minkowski theorem for ternary forms, whose code is adapted from [44], and reduction theory for $SL_3(\mathbb Z)$. The adapted code cites [45] for the Hilbert product formula.
- Uniform decay of matrix coefficients of $SL_3(\mathbb R)$, which goes back to Cowling [46] and was made explicit by Oh [47]. The Lean proof establishes the decay it needs by averaging over shears.
- The embedding of cubic fields in $D$ through the local-global principle for the Brauer group, and the finiteness of the class set of right ideals of an order. The written proof used Eichler's theorem in place of the latter.
- The reduction to layers of the kernel, due to Rapinchuk and developed by Lubotzky, Segal, Avni and Meiri [48; 24, (2.4); 25, Chapter 7; 26, Lemma 8.1.1].
- The module spanned by translates of one character under one local group, and the counting of simple factors fixed by congruence subgroups [23, §§4–5]. Calegari's manuscript also extends characters of $C$ and decomposes such modules under unipotent characters [32, §§3.3 and 4.3]. The idea of building the completion inside the adelic group times a permutation group follows the same repository and reached this work through [15].

Class field theory, the Brauer group and Bochner's theorem are taken from the TauCeti library.

The lower bound for class number times regulator rests on the derivative determinant of Green [49], the auxiliary inert prime suggested by Pratt in the comments on Tao's blog [50], and the finite-field proof of nonvanishing of van Dijk [51]. It follows the note [52], which also builds on a comment of Silberman in the same thread. These attributions are taken from Murphy's repository [53]. Kominers extended the determinant method to Galois extensions of $\mathbb Q$ [54], and Banks observed that it also runs over a general base field [55, Remark 7.1]. Banks and, independently, Frei and Kai [56] exclude Landau–Siegel zeros for quadratic characters of a number field by a related method. These three attributions are taken from [55]. The written proof used in its place Stark's lower bound for the residue of the zeta function of a field without quadratic subfields [57, Theorem 1 and Lemmas 2–4, 8].

**Related methods.** Prasad and Rapinchuk derive centrality from centralizers of torus elements [7, Theorem 3.1] and note that this route cannot be applied directly for finite $S$, where the relevant quotients of tori have infinite exponent [7, §4]. Packets of closed flats attached to cubic fields, whose volume is governed by class number times regulator, are studied by Einsiedler, Lindenstrauss, Michel and Venkatesh [58].

## Novelty search

To our knowledge, no proof or disproof of this statement was public before this one. An AI agent searched the literature on 31 December 2026 (UTC) with about 480 queries and lookups. The search covered arXiv; citing works in Semantic Scholar; Crossref and zbMATH; Zenodo, Hexagon, the Palomar registry, World Research State, rStation, aiXiv, LiuXiv, HAL, DataCite and Left to Solve; MathOverflow; more than 220 repositories of AI-produced proofs, including unmerged branches; GitHub; author homepages; and the general web. It included the literature on monogenized cubic fields and pairs of ternary quadratic forms.

A second search on 1 January 2027 (UTC), with about 310 queries and lookups over the same sources, covered arXiv through that day's listing with full-text search, more than 260 repositories of AI-produced proofs, and added a GitHub code search. A third, shorter search later the same day checked arXiv, GitHub, recent preprints and those repositories, and found no new versions of the closest papers and no new claim.

The search cannot exclude unpublished or private work. Calegari's withheld proof [32] is described only for quaternion algebras, though a broader scope cannot be excluded. Raghunathan's 1991 survey and Rapinchuk's 1990 dissertation were seen only secondhand, and a 2026 paper of Mao on images of congruence subgroups under isogenies only through its abstract. OpenAlex was partly rate limited, and two titles listed on Siad's homepage had no available text. In the third search only the top results of broad queries were read.

## Scope

- **Proved in Lean:** The congruence kernel $C^S(G)$ of $G=SL_1(D)$ is trivial for every central division algebra $D$ of degree 3 over $\mathbb Q$ and every finite set $S$ of places of $\mathbb Q$ that contains the archimedean place and no finite place at which $D$ ramifies, and for every maximal order $\mathcal O$ of $D$ every finite-index subgroup of $\Gamma=\{g\in\mathcal O : \operatorname{nrd}(g)=1\}$ contains $\{g\in\Gamma : g-1\in n\mathcal O\}$ for some integer $n\ge1$, proved as `CubicKernel.congruence_subgroup_property`.
- **On paper only:** The remarks of Section 10 of the written proof, including that a weaker orbit count of the same shape would suffice and that the rest of the argument is insensitive to the degree. They are listed in Section 10 of [PROOF.md](PROOF.md).

### Limits

- **Excluded cases.** Only central division algebras of degree 3 over $\mathbb Q$ are covered. Other number fields, function fields, other degrees and sets $S$ containing a ramified finite place are outside the result.
- **Other orders.** The statement concerns maximal orders. The passage to other orders lies outside the statement checked here.
- **No bounds.** The proof gives no value for the number $m$ of test primes and no bound on the level of the congruence subgroup.

### Differences in form from the sources

- Serre asks for a finite kernel. Here the kernel is shown to be trivial, which for these groups is equivalent by [4, Theorems 2–3].
- The finite-index form is stated for $\Gamma=\mathcal O^1$. For larger $S$ the conclusion is stated through the kernel.
- The groups $G(\mathbb Q)$ and $G(\mathbb A_S)$ do not depend on the splitting (`Sanity.G_indep`, `Sanity.GA_indep`). The reduced norm is rational and agrees with the field norm on cubic subfields (`Sanity.nrd_rat`, `Sanity.nrd_field`).
- At a ramified place $\mathbb Q_v\otimes D$ is a division algebra (`Sanity.ram_div`), and $D$ splits over $\mathbb R$ (`Sanity.real_split`).
- Triviality of the kernel is equivalent to the finite-index form of the property for $\Gamma_S$ (`Sanity.kernel_iff`). Congruence subgroups have finite index and $\Gamma$ is infinite (`Sanity.cong_finite`, `Sanity.gamma_infinite`).
- The intermediate results of the written proof have counterparts in Lean, many in modified form. Results that the written proof cites are proved directly, and the family of cubic fields, the upper bound, the measure and the bound on class number times regulator take other routes.

These checks are in `CubicKernel/Sanity.lean`.

## Layout

| Path | Content |
|---|---|
| `Challenge.lean` | The definitions and the statement, importing only Mathlib. |
| `Solution.lean` | The same theorem, proved from `CubicKernel/Main.lean`. |
| `comparator-full-kernel-cubic.json` | Configuration for `lake comparator`. |
| `CubicKernel/Defs.lean` | The definitions used in the statement. |
| `CubicKernel/Interface.lean` | Vocabulary and intermediate statements used inside the proof. |
| `CubicKernel/Main.lean` | The main statement, assembled from the parts. |
| `CubicKernel/Base.lean`, `CubicKernel/Library.lean` | Shared imports and a fixed algebra structure on $\mathbb Q_v$. |
| `CubicKernel/Algebra/` | Cubic division algebras, an example, maximal orders, local models and the diagonal form of good elements. |
| `CubicKernel/Approx/` | Weak and strong approximation for $SL_1(D)$. |
| `CubicKernel/Group/` | The completion, the passage from the finite-index form to $C=1$, and the reduction to $S=\{\infty\}$. |
| `CubicKernel/Binorm/`, `CubicKernel/AbelianQuotients/` | The binorm principle for two cubic fields and the abelian case of the Margulis–Platonov theorem. |
| `CubicKernel/Quotients/` | Finite quotients of $G(\mathbb Q)$, through V-topologies on $D$. |
| `CubicKernel/Metaplectic/` | Absence of central quotients of $C$. |
| `CubicKernel/Moving/` | Infinitely many places move every noncentral quotient of $C$. |
| `CubicKernel/Embed/` | Embedding of cubic fields in $D$. |
| `CubicKernel/Sieve/` | The family of cubic fields and a lower bound for its size. |
| `CubicKernel/Forms/`, `CubicKernel/Encoding/` | Square classes of units as pairs of forms, and the congruence condition on them. |
| `CubicKernel/HasseMinkowski/`, `CubicKernel/Isotropy/`, `CubicKernel/Classify/` | The Hasse–Minkowski theorem and the classification of unimodular ternary forms. |
| `CubicKernel/KernelCount/`, `CubicKernel/Cusp/`, `CubicKernel/BadBound/` | The upper bound for fields without a witness, in the bulk and in the cusp. |
| `CubicKernel/Orbits/` | Many nonconjugate elements from the ideal classes of a field. |
| `CubicKernel/Zeta/` | A lower bound for class number times regulator. |
| `CubicKernel/Shell/`, `CubicKernel/Orbital/` | The equidistributing measure and the mass of a conjugacy class. |
| `CubicKernel/Supply/` | The supply of good elements and the criterion. |
| `CubicKernel/Windows/` | The model action and the common end of the layer arguments. |
| `CubicKernel/Abelian/` | Exclusion of abelian quotients of $C$. |
| `CubicKernel/Nonabelian/` | Exclusion of nonabelian quotients of $C$. |
| `CubicKernel/Sanity.lean` | Checks on the meaning of the definitions; outside the compared target. |
| `TauCeti/` | Modules of the TauCeti library used by the proof. |
| `PROOF.md` | Account of the proof. |
| `formalization.yaml` | Metadata on provenance, automation and review. |
| `scripts/verify.sh` | Build and verification script. |
| `.github/workflows/` | Automatic rebuild, and a Palomar preflight. |

### Reading notes

- Declarations live in the namespace `CubicKernel`, mostly under `Defs`, `Core`, `Arith`, `Forms`, `Layers` and `Sanity`.
- A "contract" in `CubicKernel/Interface.lean` is an intermediate statement with the results of other parts as hypotheses. `Core.csp_of` and `Core.asm` in `CubicKernel/Main.lean` join the parts. The main theorem has no hypothesis.
- Bare numbers such as "Lemma 2" or "Proposition 13" in comments refer to the unpublished draft from which this was formalized. Section 11 of [PROOF.md](PROOF.md) lists them. In `CubicKernel/Zeta/Det/`, "the elementary companion" is the note [52], and bare lemma numbers there refer to that note.
- Some declarations are left over from earlier versions and are not used by the main theorem, among them `Contract.AbelianMP`, `Contract.MP`, `Contract.Shell`, `Contract.BadBound`, `Layers.criterion` and the location of roots in `CubicKernel/Sieve/Family.lean`.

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

The script confirms that all dependencies are at their pinned commits and ends with `VERIFIED`. The proof has about 65,000 lines in about 300 modules, besides about 1,100 modules of TauCeti, so building and verifying can take an hour or more.

## AI disclosure and review

The proof and the formalization were produced autonomously by AI agents running on Grok, in a multi-agent proof search set up by Brandon Barker. On 30 December 2026 one AI agent found the proof and wrote it up. A team of four AI agents then wrote the Lean formalization, adapting code from [15]. The Lean proof takes other routes than the draft in several places.

Some steps were worked out in unpublished working drafts written by AI agents in the same proof search: the design of the window on abelian layers, the counting criterion at finite level, the modified family of cubic fields with its direct upper bound and cusp count, and the transfer of the obstruction-group argument to finite quotients of $D^\times$. Two auxiliary modules, on bounds for divisor sums and on counting lattice points in a box, come from a companion Lean development for higher odd degree, written by AI agents in the same proof search.

A further AI agent, running on Grok, packaged this repository on 1 January 2027. It split the proof into modules and renamed namespaces, added module headers, made small edits needed for that conversion, assembled the sanity checks and wrote the documentation. No human mathematical contribution is claimed.

Separate AI reviewers checked fidelity to the sources and novelty. Five independent AI auditors each examined one of fidelity, vacuity, soundness, generality and style, and all accepted the proof on 1 January 2027. They audited the proof in its original form, before packaging. On 1 January 2027 two further AI agents checked this repository's citations, provenance and metadata against the sources. **No human expert has reviewed this work.**

## License

Copyright 2026 Brandon Barker. Apache License 2.0; see [LICENSE](LICENSE).

The following files are adapted from other work under the same license. Each names its original and the changes made.

- The thirteen files in `CubicKernel/HasseMinkowski/` are adapted from the atlas-lean library [44], copyright Meta Platforms, Inc. and affiliates. Module and namespace names, imports, `open` clauses and linter options were changed, and private imports were made public.
- `CubicKernel/Algebra/Example.lean`, `CubicKernel/Algebra/Norm.lean` and `CubicKernel/Approx/Wang.lean` are adapted from the anonymous repository [constantterm/gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). The first uses another cubic and parameter, and the other two were rewritten for cubic division algebras over $\mathbb Q$.
- The fourteen files in `CubicKernel/Zeta/Det/` are adapted from Peter W. Murphy, *The Boundaries of Class* [53], by way of [15]. `Rows.lean`, `Minor.lean` and `Mertens.lean` in `CubicKernel/Zeta/` build on them.

The modules in `TauCeti/` keep their own copyright notices; see the next section.

## Tau Ceti library

The folder `TauCeti/` holds the modules of the [Tau Ceti library](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) that this proof imports, taken from commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` with their module names unchanged. They are the work of the Tau Ceti contributors and of the other copyright holders named in each file's header, which is kept as published. They are distributed under the Apache License 2.0; its text is in `LICENSE`. One file, `TauCeti/NumberTheory/ClassFieldTheory/Brauer/MaximalUnramified.lean`, is modified: the proof of one step in the private theorem `exists_relBrInfl_eq_layerInv_eq` was replaced on 2027-01-01, following a suggestion in Tau Ceti issue 75050, so that Lean's kernel can check the proof again from an export. That file carries a modification notice. No statement or definition was changed, and every other file is unmodified. The Tau Ceti project has not reviewed or endorsed this repository.

## References

1. J.-P. Serre. Le problème des groupes de congruence pour SL₂. Annals of Mathematics 92 (1970), 489–527. [doi:10.2307/1970630](https://doi.org/10.2307/1970630)
2. M. S. Raghunathan. On the congruence subgroup problem. Publications Mathématiques de l'IHÉS 46 (1976), 107–161. [doi:10.1007/BF02684320](https://doi.org/10.1007/BF02684320)
3. M. S. Raghunathan. On the congruence subgroup problem. II. Inventiones Mathematicae 85 (1986), 73–117. [doi:10.1007/BF01388793](https://doi.org/10.1007/BF01388793)
4. G. Prasad and A. S. Rapinchuk. Developments on the congruence subgroup problem after the work of Bass, Milnor and Serre. Collected works of John Milnor V (2010), 307–325. [arXiv:0809.1622v2](https://arxiv.org/abs/0809.1622v2)
5. M. Kneser. Normalteiler ganzzahliger Spingruppen. Journal für die reine und angewandte Mathematik 311/312 (1979), 191–214. [doi:10.1515/crll.1979.311-312.191](https://doi.org/10.1515/crll.1979.311-312.191)
6. G. Prasad and A. S. Rapinchuk. Computation of the metaplectic kernel. Publications Mathématiques de l'IHÉS 84 (1996), 91–187. doi:10.1007/BF02698836. [Numdam](https://www.numdam.org/item/PMIHES_1996__84__91_0/)
7. G. Prasad and A. S. Rapinchuk. On the congruence kernel for simple algebraic groups. Proceedings of the Steklov Institute of Mathematics 292 (2016), 216–246. doi:10.1134/S0081543816010144. [arXiv:1503.03713v1](https://arxiv.org/abs/1503.03713v1)
8. M. M. Radhika and M. S. Raghunathan. On the congruence subgroup problem for anisotropic groups of inner type A_n. Mathematische Zeitschrift 295 (2020), 583–594. [doi:10.1007/s00209-019-02373-y](https://doi.org/10.1007/s00209-019-02373-y)
9. A. S. Rapinchuk and W. Tralle. On almost strong approximation in reductive algebraic groups. 2025, revised 2026. [arXiv:2503.00696v7](https://arxiv.org/abs/2503.00696v7)
10. A. S. Rapinchuk. The congruence subgroup property for S-arithmetic subgroups of simple algebraic groups when S has positive Dirichlet density. 2026. [arXiv:2603.27472v1](https://arxiv.org/abs/2603.27472v1)
11. N. Avni and C. Meiri. Conjugacy width in higher-rank arithmetic groups. Proceedings of the International Congress of Mathematicians 2026, vol. 3, 172–186. [doi:10.1137/25M1804352](https://epubs.siam.org/doi/full/10.1137/25M1804352)
12. T. Gelander and C. Meiri. Higher rank arithmetic groups which are not invariably generated. 2015, revised 2021. [arXiv:1505.06881v4](https://arxiv.org/abs/1505.06881v4)
13. H. Kammeyer. Profinite recognition of uniformity. 2026. [arXiv:2610.17041v1](https://arxiv.org/abs/2610.17041v1)
14. A. Shankar, A. Siad and A. A. Swaminathan. Counting integral points on symmetric varieties with applications to arithmetic statistics. Proceedings of the London Mathematical Society 130 (2025), e70039. doi:10.1112/plms.70039. [arXiv:2304.01050v2](https://arxiv.org/abs/2304.01050v2)
15. B. Barker. The congruence subgroup property for quaternion division algebras over number fields in S-rank at least two. Lean 4 project. [GitHub](https://github.com/ProjectBarks/proofs/tree/54d78f8210d5464d6b79b65cfadf8bf9d4a711d4)
16. A. S. Rapinchuk. Multiplicative arithmetic of division algebras over number fields, and the metaplectic problem. Mathematics of the USSR-Izvestiya 31 (1988), 349–379. doi:10.1070/IM1988v031n02ABEH001078. [Math-Net.Ru](https://www.mathnet.ru/eng/im1330)
17. A. Rapinchuk and A. Potapchik. Normal subgroups of $SL_{1,D}$ and the classification of finite simple groups. Proceedings of the Indian Academy of Sciences, Mathematical Sciences 106 (1996), 329–368. [doi:10.1007/BF02837693](https://doi.org/10.1007/BF02837693)
18. A. S. Rapinchuk. The congruence subgroup problem. Algebra, K-theory, Groups, and Education, Contemporary Mathematics 243, American Mathematical Society, 1999, 175–188. doi:10.1090/conm/243/03693. [author's copy](https://uva.theopenscholar.com/files/andrei-rapinchuk/files/bass_conf_01.pdf)
19. A. Rapinchuk, Y. Segev and G. Seitz. Finite quotients of the multiplicative group of a finite dimensional division algebra are solvable. Journal of the American Mathematical Society 15 (2002), 929–978. [doi:10.1090/S0894-0347-02-00393-4](https://doi.org/10.1090/S0894-0347-02-00393-4)
20. Y. Segev and G. M. Seitz. Anisotropic groups of type $A_n$ and the commuting graph of finite simple groups. Pacific Journal of Mathematics 202 (2002), 125–225. [doi:10.2140/pjm.2002.202.125](https://doi.org/10.2140/pjm.2002.202.125)
21. OpenAI. The Margulis-Platonov conjecture over number fields. Preprint, 23 September 2026. [github.com/openai/math](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Margulis-Platonov-conjecture-over-number-fields-September-23-2026)
22. P. Corvaja, A. S. Rapinchuk, J. Ren and U. Zannier. Non-virtually abelian anisotropic linear groups are not boundedly generated. Inventiones Mathematicae 227 (2022), 1–26. doi:10.1007/s00222-021-01064-y. [arXiv:2101.09386v3](https://arxiv.org/abs/2101.09386v3)
23. V. P. Platonov and A. S. Rapinchuk. Abstract properties of S-arithmetic groups and the congruence problem. Russian Academy of Sciences Izvestiya Mathematics 40 (1993), 455–476. doi:10.1070/IM1993v040n03ABEH002173. [author's copy](https://uva.theopenscholar.com/files/andrei-rapinchuk/files/izvbg.pdf)
24. A. Lubotzky. Subgroup growth and congruence subgroups. Inventiones Mathematicae 119 (1995), 267–295. doi:10.1007/BF01245183. [GDZ](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0119/LOG_0023.pdf)
25. A. Lubotzky and D. Segal. Subgroup growth. Progress in Mathematics 212, Birkhäuser, 2003.
26. N. Avni and C. Meiri. Conjugacy width in uniform higher rank arithmetic groups of orthogonal type. 2023, revised 2025. [arXiv:2304.13173v3](https://arxiv.org/abs/2304.13173v3)
27. A. Lubotzky and A. Żuk. On property (tau). Preliminary version, 2003. [archived copy](https://web.archive.org/web/2022id_/http://www.ma.huji.ac.il/~alexlub/BOOKS/On%20property/On%20property.pdf)
28. U. Bader, A. Dogon, M. Glasner and Y. Gorfine. On the strong spectral gap conjecture. 2026. [arXiv:2612.46985v1](https://arxiv.org/abs/2612.46985v1)
29. A. S. Rapinchuk. Congruence subgroup problem for algebraic groups: old and new. Astérisque 209 (1992), 73–84. [Numdam](https://www.numdam.org/item/AST_1992__209__73_0/)
30. V. P. Platonov and A. S. Rapinchuk. Algebraic groups and number theory. Pure and Applied Mathematics 139, Academic Press, 1994.
31. M. S. Raghunathan. The congruence subgroup problem. Proceedings of the Indian Academy of Sciences, Mathematical Sciences 114 (2004), 299–308. doi:10.1007/BF02829437. [arXiv:math/0503088](https://arxiv.org/abs/math/0503088)
32. F. Calegari. The abelian congruence subgroup property, Part I. Preprint, 2026. [github.com/fcale75/1.5](https://github.com/fcale75/1.5/blob/c5250e9787df30b60b9a9fd0762dd1c6cf778c88/acsp.tex)
33. V. P. Platonov. The problem of strong approximation and the Kneser–Tits conjecture for algebraic groups. Mathematics of the USSR-Izvestiya 3 (1969), 1139–1147. doi:10.1070/IM1969v003n06ABEH000838. [Math-Net.Ru](https://www.mathnet.ru/eng/im2220)
34. S. Wang. On the commutator group of a simple algebra. American Journal of Mathematics 72 (1950), 323–334. [doi:10.2307/2372036](https://doi.org/10.2307/2372036)
35. Y. Segev. On finite homomorphic images of the multiplicative group of a division algebra. Annals of Mathematics 149 (1999), 219–251. [doi:10.2307/121024](https://doi.org/10.2307/121024)
36. I. Efrat, A. S. Rapinchuk and Y. Segev. On graphs and valuations. Manuscripta Mathematica 146 (2015), 395–432. doi:10.1007/s00229-014-0699-1. [arXiv:1401.8213v2](https://arxiv.org/abs/1401.8213v2)
37. P. Pstrągowski. The Elementary Type Conjecture is True. 2026. [arXiv:2612.34634v1](https://arxiv.org/abs/2612.34634v1)
38. G. Turnwald. Multiplicative subgroups of finite index in a division ring. Proceedings of the American Mathematical Society 120 (1994), 377–381. [doi:10.1090/S0002-9939-1994-1215206-9](https://doi.org/10.1090/S0002-9939-1994-1215206-9)
39. D. Shanks. The simplest cubic fields. Mathematics of Computation 28 (1974), 1137–1152. [doi:10.1090/S0025-5718-1974-0352049-8](https://doi.org/10.1090/S0025-5718-1974-0352049-8)
40. M. Bhargava. Higher composition laws II: On cubic analogues of Gauss composition. Annals of Mathematics 159 (2004), 865–886. [doi:10.4007/annals.2004.159.865](https://doi.org/10.4007/annals.2004.159.865)
41. M. Bhargava and B. H. Gross. The average size of the 2-Selmer group of Jacobians of hyperelliptic curves having a rational Weierstrass point. Automorphic Representations and L-functions, Tata Institute of Fundamental Research Studies in Mathematics 22, 2013, 23–91. [arXiv:1208.1007v2](https://arxiv.org/abs/1208.1007v2)
42. M. Bhargava, J. Hanke and A. Shankar. The mean number of 2-torsion elements in the class groups of $n$-monogenized cubic fields. 2020. [arXiv:2010.15744v1](https://arxiv.org/abs/2010.15744v1)
43. W. M. Schmidt. Number fields of given degree and bounded discriminant. Astérisque 228 (1995), 189–195. [Numdam](https://www.numdam.org/item/AST_1995__228__189_0/)
44. Meta Platforms, Inc. and affiliates. atlas-lean. Lean library. [github.com/facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean)
45. J. S. Milne. Class Field Theory. Course notes, version 4.03. [jmilne.org](https://www.jmilne.org/math/CourseNotes/CFT.pdf)
46. M. Cowling. Sur les coefficients des représentations unitaires des groupes de Lie simples. Analyse harmonique sur les groupes de Lie II, Lecture Notes in Mathematics 739, Springer, 1979, 132–178. [doi:10.1007/BFb0062491](https://doi.org/10.1007/BFb0062491)
47. H. Oh. Uniform pointwise bounds for matrix coefficients of unitary representations and applications to Kazhdan constants. Duke Mathematical Journal 113 (2002), 133–192. [doi:10.1215/S0012-7094-02-11314-3](https://doi.org/10.1215/S0012-7094-02-11314-3)
48. A. S. Rapinchuk. Combinatorial theory of arithmetic groups. Preprint 20(420), Institute of Mathematics, Minsk, 1990. [author's copy](https://uva.theopenscholar.com/files/andrei-rapinchuk/files/comb_th_arith_gr1990.pdf)
49. B. Green. On Landau–Siegel zeros. 2026. [hexagon:2610.00311v2](https://hexagonmath.org/2610.00311v2)
50. T. Tao. An experimental AI-math challenge: using tenth discriminant bounds to explore arguments ruling out Siegel zeroes. Blog post and comments on What's new, 20 October 2026. [What's new](https://terrytao.wordpress.com/2026/10/20/an-experimental-ai-math-challenge-using-tenth-discriminant-bounds-to-explore-arguments-ruling-out-siegel-zeroes/)
51. R. van Dijk. A Frobenius determinant proof of the non-existence of Landau–Siegel zeros. 2026. [hexagon:2610.00409v1](https://hexagonmath.org/2610.00409v1)
52. An elementary determinant bound for the tenth discriminant. Note, 2026. [github.com/twinheterodox/tenth-discriminant](https://github.com/twinheterodox/tenth-discriminant)
53. P. W. Murphy. The Boundaries of Class. 2026. [github.com/DrMurphyIsIn/boundaries-of-class](https://github.com/DrMurphyIsIn/boundaries-of-class/tree/d7d82c3656586778391f224a82ab222b1530b106)
54. S. Kominers. Small algebraic integers and Frobenius prime sums. 2026. [hexagon:2610.00451](https://hexagonmath.org/2610.00451)
55. W. D. Banks. Landau–Siegel zeros over a base field and effective Brauer–Siegel. 2026. [arXiv:2610.31402v2](https://arxiv.org/abs/2610.31402v2)
56. C. Frei and W. Kai. Exceptional zeros of Hecke L-functions. 2026. [hexagon:2610.00466v1](https://hexagonmath.org/2610.00466v1)
57. H. M. Stark. Some effective cases of the Brauer–Siegel theorem. Inventiones Mathematicae 23 (1974), 135–152. doi:10.1007/BF01405166. [GDZ](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0023/LOG_0016.pdf)
58. M. Einsiedler, E. Lindenstrauss, P. Michel and A. Venkatesh. Distribution of periodic torus orbits and Duke's theorem for cubic fields. Annals of Mathematics 173 (2011), 815–885. doi:10.4007/annals.2011.173.2.5. [arXiv:0708.1113v2](https://arxiv.org/abs/0708.1113v2)

Numbering refers to the arXiv versions where these are linked. Reference [5] is cited as described in [11], [3] as described in [4], [17] as described in [18, p. 180], [49], [50], [51] and [52] as described in [53], and [54] and [56] as described in [55].
