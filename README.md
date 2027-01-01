# The congruence subgroup property for definite ternary special unitary groups over Q with one split prime inverted

A Lean 4 proof that the congruence kernel of $SU(W,h)$ is trivial for every definite ternary hermitian space over an imaginary quadratic field $K$ and every finite set $S$ of places of $\mathbb Q$ containing a prime that splits in $K$.

## Abstract

Let $K$ be an imaginary quadratic field, $(W,h)$ a definite hermitian space of dimension three over $K$ and $G=SU(W,h)$ its special unitary group, an algebraic group over $\mathbb Q$. Let $S$ be a finite set of places of $\mathbb Q$ containing the archimedean place and at least one prime $p$ that splits in $K$. We prove that the congruence kernel $C^S(G)$ is trivial. In particular, for every $\mathcal O_K$-lattice $L$ in $W$ and $\Gamma=\{g\in G(\mathbb Q):gL[1/p]=L[1/p]\}$, every subgroup of finite index in $\Gamma$ contains $\{g\in\Gamma:(g-1)L[1/p]\subset nL[1/p]\}$ for some integer $n\ge1$ prime to $p$.

Jean-Pierre Serre asked in 1970 [1, p. 489, footnote 1] whether the congruence kernel of a simply connected simple group is finite whenever the sum of its relative ranks at the places of $S$ is at least two. Here $G(\mathbb Q_p)\cong SL_3(\mathbb Q_p)$ has rank two. For anisotropic special unitary groups of hermitian forms in $m$ variables, Rapinchuk [2, Theorem 1] and Tomanov [3, p. 139] proved the conjecture in 1989 when $m\ge4$, extending a method of Kneser [4]. Prasad and Rapinchuk recorded that centrality of the kernel was not known "for most of the anisotropic outer forms" of type $A_n$ [5, §5.1], and Rapinchuk and Tralle wrote that the conjecture "remains completely open for anisotropic groups of types $A_n$ (both inner and outer forms)" [6, §8.1]. First and Kaufman treated exactly the present case, with $S=\{\infty,p\}$, as conditional on the conjecture [7, Remark 13.18]. The known unconditional results that include these groups concern infinite sets $S$ [8; 6; 9].

The proof reduces to $S=\{\infty,p\}$. Following Prasad and Rapinchuk [10; 8], no nontrivial quotient of the kernel $C$ is central in the S-arithmetic completion $\widehat G$, and every nontrivial quotient is moved by the local groups at infinitely many primes splitting $K$. The general scheme, in which each layer of $C$ is excluded by counting elements that commute with an element moving that layer, comes from earlier work of the same proof search on quaternion algebras [11] and cubic division algebras [12]. Here the counted elements are $g\in\Gamma$, and the commutator $t=[g,c]$ with a fixed half-turn $c$ lies in the special unitary group of the plane $\langle e_0,ge_0\rangle$. The commuting element $s$ is taken from the one-dimensional torus centralizing that group. This torus has S-rank one, and up to isomorphism it does not depend on $g$. Whether a suitable $s$ is integral is governed by the prime factors of the glue modulus $1-N(\zeta)$, where $\zeta=h(ge_0,e_0)$. A sieve shows that for most $\zeta$ in a chosen family no prime factor lies in two thin residue classes. Over each such $\zeta$ the proof builds many elements $g$ in distinct double cosets of the stabilizer of $e_0$ in $\Gamma$, and a measure on $\Gamma$ that equidistributes in every finite quotient gives them positive mass. A nontrivial abelian or nonabelian quotient of $C$ would confine these elements to an exponentially small subset of a finite quotient of moderate size. [PROOF.md](PROOF.md) describes the argument.

Every step is proved in Lean, and the theorem has no hypothesis. The development includes strong approximation, the absence of proper normal subgroups of finite index in $G(\mathbb Q)$, the exclusion of central quotients of $C$, almost strong approximation in tori, an elementary decay estimate for matrix coefficients of $SL_3(\mathbb Q_p)$ and Brun's sieve. Class field theory, Kummer theory and Mertens' theorems come from the TauCeti library. The Hasse–Minkowski theorem and Meyer's theorem are adapted from the atlas-lean library [13].

## Question and result

| Question | Statement proved | Lean name |
|---|---|---|
| **Serre** [1], p. 489, footnote 1, translated from French: "Of course, an analogous problem arises for every simply connected simple algebraic group $G$. [...] More precisely, is it true that $C(G)$ is finite if $s\ge2$, and infinite if $s=1$?" | $C^S(G)$ is trivial for $G=SU(W,h)$, where $(W,h)$ is a definite ternary hermitian space over an imaginary quadratic field, and for every finite $S$ containing the archimedean place and a prime splitting in that field. The case $s=1$ is not treated. | `TernaryKernel.congruence_subgroup_property`, conjunct `kernel σ J L S = ⊥` |
| **First and Kaufman** [7], Remark 13.18, on a construction with $G=SU_{d+1}(\mathbb Q(i)/\mathbb Q)$, $G(\mathbb R)$ compact and $S=\{p,\infty\}$ for $p\equiv1\pmod4$: "If Conjecture 13.11 holds, then the proof of Theorem 13.1 also applies with $d=2$." Conjecture 13.11 is Serre's conjecture. | The conjecture holds for this group and this set $S$. Every finite-index subgroup of the stabilizer of $L[1/p]$ contains a principal congruence subgroup of level prime to $p$. | Same theorem, conjunct `CongruenceSubgroupProperty σ J L p` |
| Non-degeneracy of the definitions | Data of this kind exist. Every imaginary quadratic field has a nontrivial automorphism and a lattice in $K^3$. | Same theorem, first conjunct and the existential clauses |

`Challenge.lean` states one theorem:

```lean
theorem congruence_subgroup_property :
    (∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K ≃ₐ[ℚ] K) (J : Mat K)
      (L : Submodule (𝓞 K) (Fin 3 → K)) (p : Place),
      IsImagQuad K ∧ IsConj σ ∧ IsDefinite σ J ∧ IsLattice L ∧ Splits K p) ∧
    ∀ (K : Type) [Field K] [NumberField K], IsImagQuad K →
      (∃ σ : K ≃ₐ[ℚ] K, IsConj σ) ∧ (∃ L : Submodule (𝓞 K) (Fin 3 → K), IsLattice L) ∧
      ∀ σ : K ≃ₐ[ℚ] K, IsConj σ → ∀ J : Mat K, IsDefinite σ J →
      ∀ L : Submodule (𝓞 K) (Fin 3 → K), IsLattice L →
        (∀ S : Finset Place, (∃ p ∈ S, Splits K p) →
          InducesArithmeticTopology σ J L S ∧
            Function.Surjective (theta σ J L S) ∧ kernel σ J L S = ⊥) ∧
        ∀ p : Place, Splits K p → CongruenceSubgroupProperty σ J L p
```

`lake comparator` matches the proof in `Solution.lean` against this statement and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`.

### The formal statement

`Challenge.lean` contains every definition the statement needs and imports only Mathlib. The proof uses the same definitions from `TernaryKernel/Defs.lean`.

In the Lean code, `S` holds only the finite places of $S$. The full set is `S` together with the archimedean place. The space $W$ is $K^3$ and $h(x,y)=x^{\mathsf T}J\sigma(y)$ for a Gram matrix $J$ and the nontrivial automorphism $\sigma$ of $K$. The form is definite when the values $h(x,x)$ for $x\ne0$ are all positive or all negative. A prime $v$ splits in $K$ when $K$ embeds in $\mathbb Q_v$.

$G(\mathbb A_S)$ is the group of matrices of determinant one over $\mathbb A_S\otimes K$ preserving $h$, where $\mathbb A_S$ is the ring of adeles outside $S$. The completion $\widehat G$ is realized as the closure of the diagonal image of $G(\mathbb Q)$ in the product of $G(\mathbb A_S)$ with the group of permutations of the cosets of all finite-index subgroups of the S-arithmetic group. The clause `InducesArithmeticTopology` asserts that these subgroups form a basis of neighborhoods of $1$ in the topology induced on $G(\mathbb Q)$. The map $\theta$ is the projection to $G(\mathbb A_S)$ and $C^S(G)$ is its kernel.

## Prior work

| Result | Source |
|---|---|
| The congruence kernel of a special unitary group of rational rank at least two is controlled by that of $Sp_4$. | Vaserstein [14, p. 351] |
| The congruence kernel of spin groups of quadratic forms in at least five variables is central. | Kneser [4; 5, §5.1] |
| The conjecture holds for anisotropic $SU_m$ of a hermitian form over a quadratic extension when $m\ge4$. | Rapinchuk [2, Theorem 1]; Tomanov [3, p. 139]; Platonov and Rapinchuk [15, Theorem 9.23]; [16, Theorem 1; 17, Theorem 3; 7, Theorem 13.12] |
| The metaplectic kernel vanishes when $S$ contains a nonarchimedean place at which $G$ is isotropic, so a central congruence kernel is trivial. | Prasad and Rapinchuk [10, Main Theorem; 5, Theorems 2–3] |
| For many anisotropic groups, including outer forms of type $A_n$ with $n\ge3$ that split over a quadratic extension, the property holds over semilocal rings, that is, for cofinite $S$. | Sury [18, Theorem 0.2] |
| The kernel is trivial when $S$ contains all but finitely many places of a suitable generalized arithmetic progression. | Prasad and Rapinchuk [8, Theorem B] |
| The kernel is trivial for outer forms of type $A_n$ when $S$ is a tractable set. The authors call their theorem "the best result available at this point" in the cases where the conjecture remains open. | Rapinchuk and Tralle [6, Theorem 1.5 and Corollary 1.6] |
| The kernel is trivial when $S$ has positive Dirichlet density. | Rapinchuk [9, Theorem 1.1]; [19, Corollary 1.2] |
| Bounded generation implies finiteness of the kernel. Infinite S-arithmetic subgroups of absolutely almost simple anisotropic groups are never boundedly generated. | Rapinchuk [17, Theorem 5]; Corvaja, Rapinchuk, Ren and Zannier [20, Theorem 1.3] |
| Slow growth of subgroups or of Burnside factors implies the property. | Platonov and Rapinchuk [21, Theorem 1]; Lubotzky [22, Theorem C]; Lubotzky and Segal [23, Proposition 7.1.2] |
| The property is equivalent to finite conjugacy width of the profinite completion. | Avni and Meiri [24, Theorem 1.1.3] |
| Property $(\tau)$ for higher-rank lattices, independently of the congruence subgroup property, which "is not always known". | Bader, Dogon, Glasner and Gorfine [25, Theorem 1.8] |

Kneser's method deduces centrality from a subgroup whose congruence kernel maps onto that of $G$ [5, §§5.2–5.3]. Its extensions apply to groups defined in terms of "sesqui-linear forms of a sufficiently large dimension" [5, §5.3]. A 1990 preprint of Rapinchuk says more loosely that the conjecture remains unproved, among groups of type $A_n$, only for those "associated to non-commutative skew fields" [26, p. 4]. The theorems it cites, and the later surveys [16; 17; 15], require $m\ge4$.

Kammeyer and Kionke [27, Theorem 2.4] and, following them, Du, Hao and Zhu [28, Theorem 2.8(3)] list $SU_m$ with $m\ge3$ among groups with finite congruence kernel. Both statements require that the sum of the ranks at the archimedean places be at least two, which excludes definite forms over $\mathbb Q$.

In December 2026 Calegari announced that an AI system had proved the congruence subgroup property for the norm-one units of $\mathcal O_D[1/p]$, where $D$ is an indefinite quaternion algebra over $\mathbb Q$, and that the argument had been put on hold [29, lines 283–289]. That argument was not public on 1 January 2027, and as announced it concerns only those quaternion groups.

## What is new and what was known

**New.** To our knowledge, no proof that $C^S(SU(W,h))$ is finite or trivial for a definite ternary hermitian space over $\mathbb Q$ and a finite set $S$, without further hypotheses on the group, was public before this one. The following parts of the method also appear to be new:

- supplying witnesses of S-rank one in the torus centralizing the special unitary group of $\langle e_0,ge_0\rangle$, by discarding the values of $\zeta$ whose glue modulus has a prime factor $q\equiv\pm1\pmod{v^j}$;
- a uniform lower bound, over a chosen family of values of $\zeta$, for the number of double cosets of an arithmetic subgroup of $SU_2$ in $SU_3$ above each value and for their mass, which are relative orbital integrals for this pair, and the use of this bound to supply witnesses;
- the frame at the detecting prime $v$ in which the half-turn, the commutator and the witness act in standard form, and the bounds for commutators with the half-turn in windows moved by $t$.

**Taken from earlier work of the same proof search.** The scheme of excluding each layer of the kernel by a count of elements commuting with an element that moves the layer, the counting criterion on finite quotients, the use of Brun's sieve and the tests on characters and on equal orders come from the proof for quaternion algebras [11]. The equidistribution estimate for a measure on a cocompact lattice in $SL_3(\mathbb Q_p)$, the construction of the finite quotient in the abelian case and the adaptation of the windows to the case where $t$ moves them come from the proof for cubic division algebras [12]. Much of the Lean code is adapted from these two works and from [30], as described under "AI disclosure and review". All three were produced by AI agents in the same proof search.

**Known.** The definitions of the completion and the kernel follow [5, §§2.2 and 3.4]. The following ingredients are known and are proved again in Lean, in the form needed here:

- The absence of nontrivial central quotients of $C$, which corresponds to the vanishing of the metaplectic kernel [10, Main Theorem; 5, §3.6 and Theorems 2–3]. The argument on the quaternionic subgroup follows [10, §§1, 3 and Appendix B].
- Centrality of a quotient of $C$ on which almost all primes splitting $K$ act trivially. This is the content, for these groups, of the theorem of Prasad and Rapinchuk for infinite sets of places [8, Theorem B]. The proof follows their lifting statement [8, Proposition 2.2], their use of centralizers of torus elements [8, Theorem 3.1], their centrality criterion [8, Proposition 2.5] and a case of their lifting lemma [8, Lemma 2.3].
- Raghunathan's comparison of congruence kernels for nested sets of places [31, Lemma 6.2], which lies behind the reduction to $S=\{\infty,p\}$.
- Kneser's induction step [4; 15, Theorem 9.13] and the absence of proper normal subgroups of finite index in $G(\mathbb Q)$, a weak form of [15, Theorem 9.5].
- Strong approximation, due to Kneser and Platonov [32, Theorem 2.3; 33], and the simplicity of the local groups modulo their centers [33, Theorem B]. The written proof also cites Tits' theorem that a proper open subgroup of a local group is bounded [34, Theorem (T)]; the Lean proof shows directly how a proper subgroup containing $SL_3(\mathbb Z_v)$ meets a unipotent subgroup.
- The cocompactness of $\Gamma$ in $G(\mathbb Q_p)$ [15, Theorem 5.5].
- The reduction to layers of the kernel, due to Rapinchuk and developed by Lubotzky and Segal [26; 21, §§4–5; 22, (2.4); 23, Proposition 7.1.3].
- For the quaternionic subgroups: strong approximation [35, Main Theorem 28.5.3], embedding of quadratic extensions [35, Proposition 14.6.7] through the fundamental inequalities of class field theory as presented by Milne [36, Chapter VII, §§4 and 6], and the semilocal congruence subgroup property after Sury [18] and Margulis [37], the latter as presented in [15, §9.2].

The written proof from which this was formalized averages a Hecke operator twice over the stabilizer $H$ of $e_0$. This construction is the geometric side of Jacquet's relative trace formula [38] for $H\subset G$, and the mass over one value of $\zeta$ is a relative orbital integral [39, §4]. Feigon and Whitehouse work it out for a torus in a definite quaternion algebra with a Hecke function at one prime [40, §4], and Nelson uses weighted integrals of this kind for a unitary pair [41, §1.5.3]. Michel, Ramakrishnan and Yang use the same invariant for $U(2)\subset U(3)$ and give upper bounds for the local integrals [42, Proposition 6.4 and §9]. Jacquet's paper was not consulted directly. The Lean proof builds the counted elements explicitly from pairs of quaternions, using the standard triangular representatives [35, Lemma 26.4.1], and replaces the two-sided average by a single kernel.

The written proof also cites Oh's uniform decay of matrix coefficients [43, Theorem 1.1], Weil's bound for Kloosterman sums [44, p. 207] and the Brun–Titchmarsh inequality [45, Theorem 2]. The Lean proof replaces them by elementary bounds.

Class field theory, Kummer theory and Mertens' theorems come from the TauCeti library. The Hasse–Minkowski theorem and Meyer's theorem over $\mathbb Q$ are adapted from atlas-lean [13].

**Related methods.** Commutators with a fixed involution, which lie in the isometry group of the span of two lines, are used by Calegari for characters of the kernel [29, §4.1]. Controlling exponents through prime factors goes back to Serre, as reported by Venkataramana [46], who bounds the greatest common divisor of such exponents; Venkataramana also bounds an exponent in the isotropic case [47, Theorem 2]. Brüdern and Soundararajan use a sieve and the switching principle to find polynomial values with no prime factor congruent to $1$ modulo $h$ [48, Theorem 4]. Prasad and Rapinchuk derive centrality from centralizers of torus elements [8, Theorem 3.1] and note that for finite $S$ the relevant quotient of a torus has infinite exponent [8, §4].

## Novelty search

To our knowledge, no proof or disproof of this statement was public before this one. An AI agent searched the literature on 31 December 2026 (UTC) with about 340 queries and lookups, followed by a GitHub code search. The search covered arXiv, including full-text search; citing works in Semantic Scholar; keyword searches of Crossref and zbMATH; Zenodo, Hexagon, the Palomar registry, World Research State, rStation, aiXiv, HAL, DataCite and Left to Solve; MathOverflow; more than 220 repositories of AI-produced proofs; GitHub; the homepages and blogs of Rapinchuk, Prasad, Tralle, Kammeyer, Kionke, Avni, Meiri, Dogon, Calegari and others; and the general web. It included other names for the groups, such as outer forms of type $A_n$ and cocompact lattices in $SL_3(\mathbb Q_p)$.

A second search on 1 January 2027 (UTC), with about 320 queries and lookups over the same sources and about 260 repositories of AI-produced proofs, covered arXiv through that day's listing. It added the homepages of First, Kaufman, Lubotzky, Bader and Soundararajan and searches pairing the congruence kernel with sieves, totients and the relative trace formula. A third, shorter search later the same day checked arXiv, GitHub, recent preprints and those repositories, and found no new versions of the closest papers and no new claim.

The search cannot exclude unpublished or private work. The full scope of Calegari's withheld proof [29] is unknown. Tomanov's 1990 note in the Comptes Rendus, Rapinchuk's 1990 dissertation and Raghunathan's 1991 survey were seen only secondhand. Later surveys that cite the first two keep the condition $m\ge4$ or report no result in dimension three [16, p. 78; 17, p. 182; 5, §§5.1 and 5.3]. Some citation lists from OpenAlex were unavailable. In the third search only the top results of broad queries were read.

## Scope

- **Proved in Lean:** Let $K$ be an imaginary quadratic field, $(W,h)$ a definite hermitian space of dimension 3 over $K$ with respect to the nontrivial automorphism of $K/\mathbb Q$, $G=SU(W,h)$, and $S$ a finite set of places of $\mathbb Q$ that contains the archimedean place and at least one prime $p$ that splits in $K$. Then the congruence kernel $C^S(G)$, the kernel of the natural surjection from the S-arithmetic completion of $G(\mathbb Q)$ onto $G(\mathbb A_S)$, is trivial, and in particular, for every $\mathcal O_K$-lattice $L$ in $W$ and $\Gamma=\{g\in G(\mathbb Q):gL[1/p]=L[1/p]\}$, every finite-index subgroup of $\Gamma$ contains $\{g\in\Gamma:(g-1)L[1/p]\subset nL[1/p]\}$ for some integer $n\ge1$ prime to $p$, proved as `TernaryKernel.congruence_subgroup_property`.
- **On paper only:** The remark that every indefinite ternary hermitian form over $K/\mathbb Q$ is isotropic [49], so that the theorem covers all anisotropic $SU_3$ of hermitian forms over quadratic fields whenever $S$ contains a split prime, and the remarks on the choice of exponents, on a possible extension to totally real base fields and on why the method misses $SU(D,*)$ for cubic division algebras. They are listed in Section 10 of [PROOF.md](PROOF.md).

### Limits

- **Base field.** Only the base field $\mathbb Q$ is covered.
- **Sets of places.** $S$ must contain a prime that splits in $K$. Sets whose finite places are all nonsplit in $K$, where each contributes rank one, are not covered.
- **Division algebras.** The method needs a half-turn and a torus of positive S-rank that is independent of $g$ up to isomorphism. It does not apply to $SU(D,*)$ for a cubic division algebra $D$.
- **No bounds.** The proof gives no bound on the detecting prime or on the level of the congruence subgroup.

### Differences in form from the sources

- Serre asks for a finite kernel. Here the kernel is shown to be trivial, which for these groups and sets $S$ is equivalent by [5, Theorems 2–3].
- The space is $K^3$ with the form given by a Gram matrix. Definiteness is expressed through rational values and agrees with the usual notion under a complex embedding (`Sanity.isDefinite_iff`).
- Membership in $L\otimes\mathbb Z_S$ is expressed by clearing denominators supported on $S$ (`Sanity.inLS_single` for a single prime).
- The completion is built inside $G(\mathbb A_S)$ times a permutation group. The main theorem asserts that it induces the S-arithmetic topology.

These checks are in `TernaryKernel/Sanity.lean`.

## Layout

| Path | Content |
|---|---|
| `Challenge.lean` | The definitions and the statement, importing only Mathlib. |
| `Solution.lean` | The same theorem, proved from `TernaryKernel/Main.lean`. |
| `comparator-full-kernel-su3-one-place.json` | Configuration for `lake comparator`. |
| `TernaryKernel/Defs.lean` | The definitions used in the statement. |
| `TernaryKernel/Main.lean` | The main statement, assembled from the parts. |
| `TernaryKernel/Core/` | The model used inside the proof and the intermediate statements. |
| `TernaryKernel/Bridge/` | Passage from the model to the main statement. |
| `TernaryKernel/Completion/` | Abstract construction of the completion and passage to larger sets of places. |
| `TernaryKernel/Planes/` | Quaternionic subgroups attached to planes, strong approximation, and finite and abelian quotients of $G(\mathbb Q)$. |
| `TernaryKernel/Local/` | Subgroups of $SU_3$ at nonsplit places. |
| `TernaryKernel/Kneser/`, `TernaryKernel/Tori/` | Kneser's induction step. `Tori/` assembles it and the argument on moving places. |
| `TernaryKernel/Central/`, `TernaryKernel/Cover/`, `TernaryKernel/Unitary/` | Absence of central quotients of $C$: central extensions of $SL_3$, covers of the quaternionic subgroup and splittings at inert places. |
| `TernaryKernel/Moving/`, `TernaryKernel/Ray/` | Moving places, the centrality criterion and almost strong approximation in tori. |
| `TernaryKernel/Witness/`, `TernaryKernel/Orbits/` | Invariants, frames, witnesses and many elements over one value of $\zeta$. |
| `TernaryKernel/Measure/`, `TernaryKernel/Decay/`, `TernaryKernel/Shell/` | Cocompactness, the measure on $\Gamma$, decay of matrix coefficients and the counting criterion. |
| `TernaryKernel/Count/`, `TernaryKernel/Sieve/` | Counting lattice points on conics and Brun's sieve. |
| `TernaryKernel/Layers/` | The model action, the windows and the assembly of the exclusion of layers. |
| `TernaryKernel/Abelian/` | Exclusion of abelian quotients of $C$. |
| `TernaryKernel/Nonabelian/` | Exclusion of nonabelian quotients of $C$. |
| `TernaryKernel/Quaternion/` | Facts about norm-one groups of quaternion algebras. |
| `TernaryKernel/HasseMinkowski/` | The Hasse–Minkowski theorem and Meyer's theorem over $\mathbb Q$. |
| `TernaryKernel/Sanity.lean` | Checks on the meaning of the definitions; outside the compared target. |
| `TauCeti/` | Modules of the TauCeti library used by the proof. |
| `PROOF.md` | Account of the proof. |
| `formalization.yaml` | Metadata on provenance, automation and review. |
| `scripts/verify.sh` | Build and verification script. |
| `.github/workflows/` | Automatic rebuild, and a Palomar preflight. |

### Reading notes

- The statement lives in the namespace `TernaryKernel`. The proof uses the namespaces `CoreLib` (`Core/`, `Central/`), `LayerLib` (`Bridge/`, `Completion/`, `Layers/`, `Abelian/`, `Nonabelian/`), `LSm` (`Local/`), `HQm` (`Cover/`), `TorusLib` (`Tori/`, `Kneser/`, `Moving/`, `Ray/`), `OrbitLib` (`Witness/`, `Orbits/`, `HasseMinkowski/`), `ShellLib` (`Shell/`, `Measure/`, `Decay/`, `Unitary/`) and `PlaneLib` (`Planes/`, `Count/`, `Sieve/`). `Quaternion/` uses mainly `Full`, `QLib` and other namespaces beginning with `Q`.
- The statements in `CoreLib.Contract` are intermediate. Each part proves one, taking others as hypotheses. `CoreLib.main` in `TernaryKernel/Main.lean` joins them, and the main theorem has no hypothesis.
- Numbered lemmas, propositions and sections in comments refer to [PROOF.md](PROOF.md).
- `TernaryKernel/Quaternion/` contains some results that the main theorem does not need.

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

The script confirms that all dependencies are at their pinned commits and ends with `VERIFIED`. The proof has about 88,000 lines in about 380 modules, besides about 1,100 modules of TauCeti, so building and verifying take about half an hour.

## AI disclosure and review

The proof and the formalization were produced autonomously by AI agents running on Grok, in a multi-agent proof search set up by Brandon Barker. On 30 December 2026 one AI agent found the proof and wrote it up, and a team of six AI agents wrote the Lean proof. Several steps were worked out in earlier, unpublished drafts by AI agents in the same proof search: the use of a half-turn together with an element commuting with the commutator, the witness torus and its integrality condition, the counting criterion, the sieve and the windows, and the windows for commutators. The Lean proof takes other routes than the written proof in several places, listed in [PROOF.md](PROOF.md).

The Lean code builds on three earlier formalizations produced by AI agents in the same proof search. Most of `Completion/`, `Layers/`, `Abelian/`, `Nonabelian/` and `Central/`, the centrality criteria in `Moving/` and a few modules elsewhere are adapted from [12]. `Quaternion/`, `Sieve/` and `Cover/` and parts of `Central/` are adapted from [11]. Much of `Measure/`, together with `Ray/Supp.lean` and `Shell/Sup/Crit.lean`, is adapted from [30]. Part of the Lean code on decay of matrix coefficients on cocompact lattices, density bounds for ray classes and almost strong approximation in tori comes from an unpublished Lean development on the abelianized congruence kernel, written by AI agents in the same proof search.

Further AI agents, running on Grok, packaged this repository on 1 January 2027. They moved the modules to a new folder and renamed namespaces, added module headers, removed unused modules and declarations of the quaternion library, assembled the sanity checks and wrote the documentation. No human mathematical contribution is claimed.

Separate AI reviewers checked fidelity to the sources and novelty. Five independent AI auditors each examined one of fidelity, vacuity, soundness, generality and style, and all accepted the proof on 1 January 2027. They audited the proof in its original form, before packaging. On 1 January 2027 two further AI agents checked this repository's citations, provenance and metadata against the sources. **No human expert has reviewed this work.**

## License

Copyright 2026 Brandon Barker. Apache License 2.0; see [LICENSE](LICENSE).

The files in `TernaryKernel/HasseMinkowski/` are adapted from atlas-lean [13], copyright Meta Platforms, Inc. and affiliates, under the same license. Each file names its original and the changes made: the declarations are placed in the namespace `OrbitLib.HM`, imports point to the adapted modules, non-private declarations are public and exposed, and option settings are adjusted. The modules in `TauCeti/` keep their own copyright notices; see the next section.

## Tau Ceti library

The folder `TauCeti/` holds the modules of the [Tau Ceti library](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) that this proof imports, taken from commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` with their module names unchanged. They are the work of the Tau Ceti contributors and of the other copyright holders named in each file's header, which is kept as published. They are distributed under the Apache License 2.0; its text is in `LICENSE`. One file, `TauCeti/NumberTheory/ClassFieldTheory/Brauer/MaximalUnramified.lean`, is modified: the proof of one step in the private theorem `exists_relBrInfl_eq_layerInv_eq` was replaced on 2027-01-01, following a suggestion in Tau Ceti issue 75050, so that Lean's kernel can check the proof again from an export. That file carries a modification notice. No statement or definition was changed, and every other file is unmodified. The Tau Ceti project has not reviewed or endorsed this repository.

## References

Where an arXiv version is linked, section and theorem numbers refer to it.

1. J.-P. Serre. Le problème des groupes de congruence pour SL₂. Annals of Mathematics 92 (1970), 489–527. [doi:10.2307/1970630](https://doi.org/10.2307/1970630)
2. A. S. Rapinchuk. On the congruence problem for algebraic groups. Doklady Akademii Nauk SSSR 306 (1989), no. 6, 1304–1307; English translation in Soviet Mathematics Doklady 39 (1989), 618–621. [Math-Net.Ru](https://www.mathnet.ru/eng/dan7075)
3. G. Tomanov. On the congruence-subgroup problem for some anisotropic algebraic groups over number fields. Journal für die reine und angewandte Mathematik 402 (1989), 138–152. [doi:10.1515/crll.1989.402.138](https://doi.org/10.1515/crll.1989.402.138)
4. M. Kneser. Normalteiler ganzzahliger Spingruppen. Journal für die reine und angewandte Mathematik 311/312 (1979), 191–214. [doi:10.1515/crll.1979.311-312.191](https://doi.org/10.1515/crll.1979.311-312.191)
5. G. Prasad and A. S. Rapinchuk. Developments on the congruence subgroup problem after the work of Bass, Milnor and Serre. Collected works of John Milnor V (2010), 307–325. [arXiv:0809.1622v2](https://arxiv.org/abs/0809.1622v2)
6. A. S. Rapinchuk and W. Tralle. On almost strong approximation in reductive algebraic groups. 2025, revised 2026. [arXiv:2503.00696v7](https://arxiv.org/abs/2503.00696v7)
7. U. A. First and T. Kaufman. On good 2-query locally testable codes from sheaves on high dimensional expanders. 2022, revised 2024. [arXiv:2208.01778v3](https://arxiv.org/abs/2208.01778v3)
8. G. Prasad and A. S. Rapinchuk. On the congruence kernel for simple algebraic groups. Proceedings of the Steklov Institute of Mathematics 292 (2016), 216–246. doi:10.1134/S0081543816010144. [arXiv:1503.03713v1](https://arxiv.org/abs/1503.03713v1)
9. A. S. Rapinchuk. The congruence subgroup property for S-arithmetic subgroups of simple algebraic groups when S has positive Dirichlet density. 2026. [arXiv:2603.27472v1](https://arxiv.org/abs/2603.27472v1)
10. G. Prasad and A. S. Rapinchuk. Computation of the metaplectic kernel. Publications Mathématiques de l'IHÉS 84 (1996), 91–187. [doi:10.1007/BF02698836](https://doi.org/10.1007/BF02698836)
11. B. Barker. The congruence subgroup property for quaternion division algebras over number fields in S-rank at least two. Lean formalization produced by AI agents in the same proof search. https://github.com/ProjectBarks/proofs/tree/54d78f8210d5464d6b79b65cfadf8bf9d4a711d4
12. B. Barker. The congruence subgroup property for cubic division algebras over Q. Lean formalization produced by AI agents in the same proof search. https://github.com/ProjectBarks/proofs/tree/4d9945f8f962a8a386df69f293a4f37af060e495
13. Meta Platforms, Inc. and affiliates. atlas-lean. Lean library. [github.com/facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean)
14. L. N. Vaserstein. The congruence problem for a unitary group of rank ≥ 2. Mathematics of the USSR-Sbornik 5 (1968), 351–355. [doi:10.1070/SM1968v005n03ABEH002289](https://doi.org/10.1070/SM1968v005n03ABEH002289)
15. V. P. Platonov and A. S. Rapinchuk. Algebraic groups and number theory. Pure and Applied Mathematics 139, Academic Press, 1994. [author's copy](https://uva.theopenscholar.com/files/andrei-rapinchuk/files/agnt_english.pdf)
16. A. S. Rapinchuk. Congruence subgroup problem for algebraic groups: old and new. Astérisque 209 (1992), 73–84. [Numdam](https://www.numdam.org/item/AST_1992__209__73_0/)
17. A. S. Rapinchuk. The congruence subgroup problem. Algebra, K-theory, Groups, and Education, Contemporary Mathematics 243, American Mathematical Society, 1999, 175–188. [doi:10.1090/conm/243/03693](https://doi.org/10.1090/conm/243/03693)
18. B. Sury. Congruence subgroup problem for anisotropic groups over semilocal rings. Proceedings of the Indian Academy of Sciences, Mathematical Sciences 101 (1991), 87–110. [doi:10.1007/BF02868019](https://doi.org/10.1007/BF02868019)
19. OpenAI. The Margulis–Platonov conjecture over number fields. Preprint, 2026. [github.com/openai/math](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Margulis-Platonov-conjecture-over-number-fields-September-23-2026)
20. P. Corvaja, A. S. Rapinchuk, J. Ren and U. Zannier. Non-virtually abelian anisotropic linear groups are not boundedly generated. Inventiones Mathematicae 227 (2022), 1–26. doi:10.1007/s00222-021-01064-y. [arXiv:2101.09386v3](https://arxiv.org/abs/2101.09386v3)
21. V. P. Platonov and A. S. Rapinchuk. Abstract properties of S-arithmetic groups and the congruence problem. Russian Academy of Sciences Izvestiya Mathematics 40 (1993), 455–476. [doi:10.1070/IM1993v040n03ABEH002173](https://doi.org/10.1070/IM1993v040n03ABEH002173)
22. A. Lubotzky. Subgroup growth and congruence subgroups. Inventiones Mathematicae 119 (1995), 267–295. [doi:10.1007/BF01245183](https://doi.org/10.1007/BF01245183)
23. A. Lubotzky and D. Segal. Subgroup growth. Progress in Mathematics 212, Birkhäuser, 2003. [doi:10.1007/978-3-0348-8965-0](https://doi.org/10.1007/978-3-0348-8965-0)
24. N. Avni and C. Meiri. Conjugacy width in uniform higher rank arithmetic groups of orthogonal type. 2023, revised 2025. [arXiv:2304.13173v3](https://arxiv.org/abs/2304.13173v3)
25. U. Bader, A. Dogon, M. Glasner and Y. Gorfine. On the strong spectral gap conjecture. 2026. [arXiv:2612.46985v1](https://arxiv.org/abs/2612.46985v1)
26. A. S. Rapinchuk. Combinatorial theory of arithmetic groups. Preprint 20(420), Institute of Mathematics, Minsk, 1990. [author's copy](https://uva.theopenscholar.com/files/andrei-rapinchuk/files/comb_th_arith_gr1990.pdf)
27. H. Kammeyer and S. Kionke. On the profinite rigidity of lattices in higher rank Lie groups. Mathematical Proceedings of the Cambridge Philosophical Society 174 (2023), 369–384. doi:10.1017/S0305004122000305. [arXiv:2009.13442v3](https://arxiv.org/abs/2009.13442v3)
28. Y. Du, F. Hao and K. Zhu. Profinite non-rigidity of arithmetic lattices and the Kähler property. 2026. [arXiv:2609.31523v4](https://arxiv.org/abs/2609.31523v4)
29. F. Calegari. The abelian congruence subgroup property, Part I. Preprint, 2026. [github.com/fcale75/1.5](https://github.com/fcale75/1.5/blob/c5250e9787df30b60b9a9fd0762dd1c6cf778c88/acsp.tex)
30. B. Barker. The congruence subgroup property for division algebras of odd degree at least five over Q. Lean formalization produced by AI agents in the same proof search. https://github.com/ProjectBarks/proofs/tree/6eee5269297e6029bbd5e90b4b387ad07c8b4198
31. M. S. Raghunathan. On the congruence subgroup problem. Publications Mathématiques de l'IHÉS 46 (1976), 107–161. [doi:10.1007/BF02684320](https://doi.org/10.1007/BF02684320)
32. A. S. Rapinchuk. Strong approximation for algebraic groups. Thin Groups and Superstrong Approximation, MSRI Publications 61, Cambridge University Press, 2014, 269–298. doi:10.1017/9781009701228.014. [arXiv:1207.4425v1](https://arxiv.org/abs/1207.4425v1)
33. V. P. Platonov. The problem of strong approximation and the Kneser–Tits conjecture for algebraic groups. Mathematics of the USSR-Izvestiya 3 (1969), 1139–1147. [doi:10.1070/IM1969v003n06ABEH000838](https://doi.org/10.1070/IM1969v003n06ABEH000838)
34. G. Prasad. Elementary proof of a theorem of Bruhat–Tits–Rousseau and of a theorem of Tits. Bulletin de la Société Mathématique de France 110 (1982), 197–202. [doi:10.24033/bsmf.1959](https://doi.org/10.24033/bsmf.1959)
35. J. Voight. Quaternion algebras. Graduate Texts in Mathematics 288, Springer, 2021. [doi:10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4)
36. J. S. Milne. Class Field Theory. Course notes, version 4.03. [jmilne.org](https://www.jmilne.org/math/CourseNotes/CFT.pdf)
37. G. A. Margulis. On the multiplicative group of a quaternion algebra over a global field. Soviet Mathematics Doklady 21 (1980), 780–784. [Math-Net.Ru](https://www.mathnet.ru/eng/dan43603)
38. H. Jacquet. Sur un résultat de Waldspurger. Annales scientifiques de l'École normale supérieure (4) 19 (1986), 185–229. [doi:10.24033/asens.1506](https://doi.org/10.24033/asens.1506)
39. J. R. Getz and H. Hahn. A general simple relative trace formula. Pacific Journal of Mathematics 277 (2015), 99–118. doi:10.2140/pjm.2015.277.99. [arXiv:1406.5912v2](https://arxiv.org/abs/1406.5912v2)
40. B. Feigon and D. Whitehouse. Averages of central L-values of Hilbert modular forms with an application to subconvexity. Duke Mathematical Journal 149 (2009), 347–410. doi:10.1215/00127094-2009-041. [arXiv:0810.4726v2](https://arxiv.org/abs/0810.4726v2)
41. P. D. Nelson. Spectral aspect subconvex bounds for $U_{n+1}\times U_n$. Inventiones Mathematicae 232 (2023), 1273–1438. doi:10.1007/s00222-023-01180-x. [arXiv:2012.02187v4](https://arxiv.org/abs/2012.02187v4)
42. P. Michel, D. Ramakrishnan and L. Yang. Bessel periods on U(2,1) × U(1,1), relative trace formula and non-vanishing of central L-values. 2023, revised 2026. [arXiv:2309.08490v6](https://arxiv.org/abs/2309.08490v6)
43. H. Oh. Uniform pointwise bounds for matrix coefficients of unitary representations and applications to Kazhdan constants. Duke Mathematical Journal 113 (2002), 133–192. [doi:10.1215/S0012-7094-02-11314-3](https://doi.org/10.1215/S0012-7094-02-11314-3)
44. A. Weil. On some exponential sums. Proceedings of the National Academy of Sciences 34 (1948), 204–207. [doi:10.1073/pnas.34.5.204](https://doi.org/10.1073/pnas.34.5.204)
45. H. L. Montgomery and R. C. Vaughan. The large sieve. Mathematika 20 (1973), 119–134. [doi:10.1112/S0025579300004708](https://doi.org/10.1112/S0025579300004708)
46. T. N. Venkataramana. On the GCD of an infinite number of integers. Number Theory, Ramanujan Mathematical Society Lecture Notes Series 1 (2005), 155–161. [arXiv:math/0409377v1](https://arxiv.org/abs/math/0409377v1)
47. T. N. Venkataramana. Centrality. Michigan Mathematical Journal 72 (2022), 599–619. doi:10.1307/mmj/20217212. [arXiv:2108.09006v1](https://arxiv.org/abs/2108.09006v1)
48. J. Brüdern and K. Soundararajan. Common divisors of totients of polynomial sequences. Mathematische Zeitschrift 299 (2021), 527–542. doi:10.1007/s00209-020-02674-7. [arXiv:1909.10808v1](https://arxiv.org/abs/1909.10808v1)
49. W. Landherr. Äquivalenz Hermitescher Formen über einem beliebigen algebraischen Zahlkörper. Abhandlungen aus dem Mathematischen Seminar der Universität Hamburg 11 (1936), 245–248. [doi:10.1007/BF02940728](https://doi.org/10.1007/BF02940728)
