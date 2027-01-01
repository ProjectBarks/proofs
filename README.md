# The congruence subgroup property for quaternion division algebras over number fields in S-rank at least two

A Lean 4 proof that the congruence kernel of $SL_1(D)$ is trivial for a quaternion division algebra $D$ over a number field and a finite set $S$ of places of S-rank at least two, except when $S$ has only infinite places and $D$ splits only at complex ones.

## Abstract

Let $k$ be a number field, $D$ a quaternion division algebra over $k$ and $G=SL_1(D)$ the group of elements of reduced norm one. Let $S$ be a finite set of places of $k$ containing all infinite places, such that $D$ splits at every finite place of $S$ and at two or more places of $S$, one of them finite or real. We prove that the congruence kernel $C^S(G)$ is trivial. Equivalently, for every maximal order $\mathcal O$ of $D$, every subgroup of finite index in the norm-one group $\Gamma$ of $\mathcal O\otimes\mathcal O_{k,S}$ contains a principal congruence subgroup of some nonzero level prime to $S$.

Jean-Pierre Serre asked in 1970 [1, p. 489, footnote 1] whether the congruence kernel of a simply connected simple group is finite whenever the sum of its relative ranks at the places of $S$ is at least two. The case of an indefinite quaternion algebra over $\mathbb Q$ with one inverted prime is Yasutaka Ihara's problem, recorded since 1976 in the Kourovka Notebook [2, Problem 5.33]. Raghunathan settled the conjecture for isotropic groups [10, 47; 4, §5.1] and Kneser [11] for spin groups. For $SL_1(D)$ the known results that assume no further hypothesis on the group concern infinite sets $S$ [14, 6, 15, 12]. In 2026 Rapinchuk wrote that the conjecture "remains completely open" for some anisotropic groups, "including even anisotropic groups of type $A_1$" [12], and Avni and Meiri gave the Hamilton quaternions with two inverted primes as an open example [3, §1.4].

The proof first reduces to a minimal set $S$. Following the computation of the metaplectic kernel by Prasad and Rapinchuk [5], no nontrivial quotient of the kernel $C$ is central in the S-arithmetic completion $\widehat G$. Following their centrality criterion and their argument for infinite sets of places [6], any nontrivial quotient is moved by the local groups at many places. The proof builds many elements of $\Gamma$, each commuting with an element that moves such a quotient strongly, and shows that a random walk on a product of hyperbolic spaces and Bruhat–Tits trees gives them a mass that decays only polynomially. A nontrivial abelian or nonabelian quotient of $C$ would confine these elements to rare events in small finite quotients, whose mass is exponentially small. This excludes both kinds of quotient. No uniform spectral gap is used. [PROOF.md](PROOF.md) describes the argument.

Every step is proved in Lean, and the theorem has no hypothesis. The development includes strong approximation, the Hasse norm theorem for quadratic extensions, the infinitude of each Frobenius class of a multiquadratic extension, a lower bound for class number times regulator of every quadratic extension of $k$, the semilocal congruence subgroup property, the exclusion of central quotients through local tame symbols and reciprocity, and almost strong approximation in norm-one tori. The class field theory behind the last two steps comes from the TauCeti library.

## Question and result

| Question | Statement proved | Lean name |
|---|---|---|
| **Serre** [1], p. 489, footnote 1, translated from French: "Of course, an analogous problem arises for every simply connected simple algebraic group $G$. [...] More precisely, is it true that $C(G)$ is finite if $s\ge2$, and infinite if $s=1$?" For $SL_1(D)$, $s$ is the number of places of $S$ at which $D$ splits. | $C^S(G)$ is trivial for $G=SL_1(D)$ over a number field and every $S$ as above. The case where $S$ has only infinite places and $D$ splits only at complex ones is excluded, and $s=1$ is not treated. | `QuaternionKernel.congruence_subgroup_property`, conjunct `Conclusion` |
| **Ihara** [2], Problem 5.33, p. 17, on the norm-one elements with coordinates in $\mathbb Z[1/p]$ of an indefinite quaternion division algebra over $\mathbb Q$: "Conjecture: $G$ has the congruence subgroup property, i. e. every non-central normal subgroup $N$ of $G$ contains a full congruence subgroup $N(A)=\{X\in G\mid X\equiv E\pmod A\}$ for some $A$." | Every subgroup of finite index contains a principal congruence subgroup, for a maximal order and when $D$ splits at $p$. | Same theorem, part `Setup.CSP` |
| **Avni and Meiri** [3], §1.4, Conjecture 1.11 and item 3: "For example, Conjecture 1.11 remains open for the following multiplicative group of quaternions: $\{x+y\mathbf i+z\mathbf j+w\mathbf k\mid x,y,z,w\in\mathbb Z[1/pq]^4,\ x^2+y^2+z^2+w^2=1\}$, where $p$ and $q$ are distinct primes." | The property holds for the norm-one group of a maximal order of the Hamilton quaternions with two odd primes inverted. | Same theorem, part `Setup.CSP` |
| Non-degeneracy of the definitions | Every four-dimensional central division algebra over a number field has the form $(a,b)_k$ and has a maximal order; a completion exists for every admissible $S$ and is unique up to isomorphism; $\Gamma$ has a proper subgroup of finite index; every principal congruence subgroup is infinite; each of seven configurations has an instance, and so does every number field. | Same theorem, conjunct `Witness` |

`Challenge.lean` states one theorem:

```lean
theorem congruence_subgroup_property : Conclusion ∧ Witness
```

`lake comparator` matches the proof in `Solution.lean` against this statement and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`.

### The formal statement

`Challenge.lean` contains every definition the statement needs and imports only Mathlib. The proof uses the same definitions from `QuaternionKernel/Defs.lean`.

In the Lean code, the field `S` holds only the finite places of $S$. The full set is that field together with all infinite places. A `Setup` is an algebra $(a,b)_k$ with a maximal order and such a set. Write $\mathrm{Inf}$ for the infinite places at which $D$ splits and $S_f$ for the finite places of $S$. The set is admissible (`Alg.InScope`) when $D$ splits at every place of $S_f$, $\lvert\mathrm{Inf}\rvert+\lvert S_f\rvert\ge2$, and $S_f$ is nonempty or $\mathrm{Inf}$ contains a real place. The proof works with minimal sets (`Alg.Reduced`): (i) $\lvert\mathrm{Inf}\rvert+\lvert S_f\rvert=2$ when $\lvert\mathrm{Inf}\rvert\le1$; (ii) $S_f$ is empty when $\lvert\mathrm{Inf}\rvert\ge2$ and $\mathrm{Inf}$ contains a real place; (iii) $\lvert S_f\rvert=1$ when $\lvert\mathrm{Inf}\rvert\ge2$ and all places of $\mathrm{Inf}$ are complex.

For a finite place $v\notin S$, $G_v$ is the group of norm-one elements of $D\otimes k_v$ and $K_v$ its subgroup of elements in $\mathcal O\otimes\mathcal O_v$. The structure `Completion` describes the restricted product $G(\mathbb A_S)$ of the $G_v$ with respect to the $K_v$, the completion $\widehat G$ of $G(k)$ for the topology in which the finite-index subgroups of $\Gamma$ form a basis of neighborhoods of $1$, and the open surjection $\theta:\widehat G\to G(\mathbb A_S)$ with kernel $C$.

The seven configurations are: no split infinite place; one real split place; one complex split place; several split infinite places including a real one; several split infinite places, all complex; a place above $2$ in $S$; and $-1$ a square in $k$.

## Prior work

| Result | Source |
|---|---|
| The conjecture holds for isotropic groups. | Raghunathan [10, 47], as summarized in [4, §5.1] |
| The congruence kernel of spin groups of quadratic forms of dimension at least five is central. | Kneser [11], as summarized in [3, §1.4] |
| The metaplectic kernel of a group of type $A_1$ vanishes when $S$ contains a noncomplex split place, so a central congruence kernel is trivial. | Prasad and Rapinchuk [5, Theorem 3.1; 4, Theorems 2–3] |
| Every noncentral normal subgroup of $G(k)$ is cut out by an open subgroup of the product of the local groups at the ramified finite places. | Margulis [7; 9, Theorem 9.2] |
| The property holds when $S$ is cofinite (groups over semilocal rings). | Sury [14] |
| The kernel is trivial when $S$ contains all but finitely many places of a generalized arithmetic progression. | Prasad and Rapinchuk [6, Theorem B] |
| The kernel is trivial for inner forms of type $A_n$ when $S$ is "d-amenable". The authors know no examples other than cofinite sets and arithmetic progressions with a set of Dirichlet density zero removed. | Radhika and Raghunathan [15, Theorem 1.6] |
| The kernel is trivial when $S$ is a tractable set, for groups of all types. The authors call this "the best result available at this point" in the cases where the conjecture remains open. | Rapinchuk and Tralle [13, Theorem 1.5] |
| The kernel is trivial when $S$ has positive Dirichlet density. | Rapinchuk [12, Theorem 1.1] |
| Bounded generation implies finiteness of the kernel. Infinite S-arithmetic subgroups of absolutely almost simple anisotropic groups are never boundedly generated. | Rapinchuk [18, Theorem 5]; Corvaja, Rapinchuk, Ren and Zannier [19, Theorem 1.3] |
| Slow growth of subgroups or of Burnside factors implies the property. | Platonov and Rapinchuk [20, Theorem 1]; Lubotzky [21, Theorem C]; Lubotzky and Segal [22, Proposition 7.1.2] |
| The property is equivalent to finite conjugacy width of the profinite completion. | Avni and Meiri [23, Theorem 1.1.3] |
| Conjecture that the property is equivalent to property $(\tau)$. Property $(\tau)$ for higher-rank lattices, independently of the property. | Lubotzky and Żuk [24, Conjecture 4.9]; Bader, Dogon, Glasner and Gorfine [25, Theorem 1.8] |
| Computations with presentations of quaternionic S-unit groups. | Chinburg et al. [27, §3] |

The quaternionic case has long been singled out. Platonov and Rapinchuk wrote in 1994 that "no progress has been made even for the minimal case of groups of type $A_1$" [9, p. 569]. Prasad and Rapinchuk called it "one of the important, but surprisingly difficult, open cases" [4, §5.1]. Kelmer and Sarnak described cocompact lattices in $PSL(2,\mathbb R)^d$ as "the simplest and most basic case where the congruence subgroup property is not known" [26]. Chinburg et al. listed the known cases for quaternionic S-unit groups and added "we know of no further results" [27, §3]. Calegari wrote that such a group "is notoriously not known to satisfy the congruence subgroup property" [28].

Rapinchuk reported in 1992 that Grunewald had found by computer examples of boundedly generated groups of this kind for $S=\{\infty,p\}$ over $\mathbb Q$ [17, p. 80]. In 1999 he wrote: "These expectations, however, have not been confirmed" [18].

In December 2026 Calegari announced that an AI system had proved the congruence subgroup property for the norm-one units of $\mathcal O_D[1/p]$, where $D$ is an indefinite quaternion algebra over $\mathbb Q$, and that the argument had been put on hold [29, lines 283–289]. That argument was not public on 1 January 2027. The results in that manuscript concern the finiteness of the abelianization of the congruence kernel for lattices in the real rank-one groups $Sp(n,1)$, $n\ge2$, and $F_{4(-20)}$.

## What is new and what was known

**New.** To our knowledge, no proof that $C^S(SL_1(D))$ is finite or trivial for a finite set $S$ of S-rank at least two, without further hypotheses on the group, was public before this one, which is the first public presentation of the result and of its method. The following parts of the method also appear to be new:

- excluding each layer of the kernel by a count, under a random walk, of elements that commute with an element moving that layer and that a nontrivial layer would confine to rare events;
- replacing equidistribution in an exponentially large quotient by polynomially many tests on small quotients of a subgroup of polynomial index;
- the two families of tests, vanishing of linear forms and equal orders on pairs of simple factors, and the resulting counting criterion;
- the polynomial lower bound on the mass, under a random walk, of elements commuting with an element that moves the kernel strongly.

**Known.** The definitions of the completion and the kernel follow [4]. The following ingredients are known and are proved again in Lean, in the form needed for $SL_1(D)$:

- The absence of nontrivial central quotients of $C$, which corresponds to the vanishing of the metaplectic kernel [5, Theorem 3.1; 4, §§3.4–3.6 and Theorems 2–3]. The proof follows [5, §§1, 3 and Appendix B].
- Centrality of a quotient of $C$ on which almost all places of a Frobenius class act trivially. This is the content, for these groups, of the theorem of Prasad and Rapinchuk for infinite sets of places [6, Theorem B], and the proof follows [6, §§2, 3 and 5], including the lifting statement [6, Proposition 2.2], the use of centralizers of torus elements [6, Theorem 3.1] and almost strong approximation in tori [6, §5].
- The congruence subgroup property over semilocal rings, after Sury [14, Chapter I], and Margulis' theorem on normal subgroups of $G(k)$ [7; 9, Theorem 9.2 and §9.2].
- The centrality criterion [6, Proposition 2.5] and a case of the lifting lemma [6, Lemma 2.3]. Raghunathan's surjection of congruence kernels [10, Lemma 6.2] lies behind the reduction to minimal sets.
- Strong approximation for quaternion algebras, which goes back to Eichler [31, Main Theorem 28.5.3]. The proof here follows Platonov [32].
- The embedding of quadratic extensions in $D$ [31, Proposition 14.6.7] through Hasse's norm theorem. The proof adapts the algebraic proof of the fundamental inequalities of class field theory, which goes back to Chevalley, as presented by Milne [33, Chapter VII, §§4 and 6].
- The reduction to layers of the kernel, due to Rapinchuk and developed by Lubotzky, Segal, Avni and Meiri [16; 21, (2.6); 22, Chapter 7; 23, Lemma 8.1.1].
- The module spanned by translates of one character under one local group, and the counting of simple factors fixed by congruence subgroups [20, §§4–5]. Calegari's manuscript also extends characters of $C$ and decomposes such modules under unipotent characters [29, §§3.3 and 4.3]. The idea of building $\widehat G$ inside $G(\mathbb A_S)$ times a permutation group follows the same repository; the Lean code here was written independently.
- Isolating factors of a product of simple groups by commutators, after Babai and Seress and Dona [35, 36; 37, Theorem 5.5], and a diameter bound for groups with trivial soluble radical that is polylogarithmic in the order of the group [37, Theorem 5.8].
- The length of packets of closed geodesics, studied by Sarnak [34], Brun's sieve, Mertens' estimates and comparison with Schreier generators.

Global reciprocity, ideles, ray class fields and Mertens' estimates over $\mathbb Z$ are taken from the TauCeti library.

The lower bound for class number times regulator rests on the derivative determinant of Green [39], the auxiliary inert prime suggested by Pratt in the comments on Tao's blog [40], and the finite-field proof of nonvanishing of van Dijk [41]. It follows the note [42], which also builds on a comment of Silberman in the same thread. These attributions are taken from Murphy's repository [46]. Kominers extended the determinant method to Galois extensions of $\mathbb Q$ [43], and Banks observed that it also runs over a general base field [44, Remark 7.1]. Banks and, independently, Frei and Kai [45] exclude Landau–Siegel zeros for quadratic characters of a number field by a related method. These three attributions are taken from [44]. The written proof from which this was formalized used in its place Stark's bounds on exceptional zeros [38, Lemmas 3 and 4].

**Related methods.** Prasad and Rapinchuk derive centrality from centralizers of torus elements [6, Theorem 3.1] and note that this route cannot be applied directly for finite $S$, where the relevant quotients of tori have infinite exponent [6, §4]. The group sieve of Lubotzky and Meiri [30] tests a random walk in many small quotients, assuming a uniform spectral gap.

## Novelty search

To our knowledge, no proof or disproof of this statement was public before this one. An AI agent searched the literature on 31 December 2026 (UTC) with about 410 queries and lookups. The search covered arXiv, including full-text search; citing works in Semantic Scholar and Zenodo; keyword searches of Crossref and zbMATH; Zenodo, Hexagon, the Palomar registry, World Research State, rStation, aiXiv, HAL, DataCite and Left to Solve; MathOverflow; more than 220 repositories of AI-produced proofs; GitHub repositories, issues and pull requests; the homepages and blogs of Rapinchuk, Prasad, Tralle, Dogon, Bader, Avni, Meiri, Lubotzky and Calegari; and the general web. It included other names for the problem, such as Ihara's problem, S-unit groups of quaternion orders and cocompact lattices in products of $PSL(2,\mathbb R)$.

A second search on 1 January 2027 (UTC), with about 320 queries and lookups over the same sources, covered arXiv through that day's listing and added a GitHub code search for citations of [4] and the homepages of the authors of [37]. It also read [15] in full. A third, shorter search later the same day checked arXiv, GitHub, recent preprints and the repositories of AI-produced proofs, and found no new versions of the closest papers and no new claim.

The search cannot exclude unpublished or private work. Calegari's withheld proof [29] overlaps this result in Ihara's case. Definite algebras over $\mathbb Q$ and all other number fields lie outside its stated scope, though a broader scope cannot be excluded. A few older works, among them Raghunathan's 1991 survey, Rapinchuk's 1990 thesis and a 1992 preprint of his, and [35], were seen only secondhand. OpenAlex was rate limited in the second search, and no work citing [25] was found. In the third search only the top results of broad queries were read.

## Scope

- **Proved in Lean:** Let $k$ be a number field, $D$ a quaternion division algebra over $k$, $G=SL_1(D)$, and $S$ a finite set of places of $k$ that contains all archimedean places and no finite place at which $D$ ramifies, such that $D$ splits at two or more places of $S$ and at least one of these is finite or real. Then the congruence kernel $C^S(G)$, the kernel of the map from the S-arithmetic completion of $G(k)$ onto $G(\mathbb A_S)$, is trivial, and for every maximal order $\mathcal O$ of $D$ every finite-index subgroup of the norm-one group of $\mathcal O\otimes\mathcal O_{k,S}$ contains a principal congruence subgroup of some nonzero level prime to $S$, proved as `QuaternionKernel.congruence_subgroup_property`.
- **On paper only:** The extension of the conclusion from finite-index subgroups to all noncentral normal subgroups by Margulis' normal subgroup theorem [8, Theorem 2.4.6(I)], and the remarks of Section 11 of the written proof, including that the argument applies whenever the metaplectic kernel vanishes. They are listed in Section 11 of [PROOF.md](PROOF.md).

### Limits

- **Excluded cases.** The case where $S$ consists of the infinite places and $D$ splits only at complex places is excluded. Only number fields are covered. Function fields, division algebras of higher degree and S-rank one are outside the result.
- **Ihara's problem.** Only subgroups of finite index are covered in Lean, and only when $D$ splits at the inverted prime $p$. The literal condition $p\nmid\rho\tau$ can also admit $p=2$ when $D$ ramifies there.
- **Other orders.** The statement concerns maximal orders. Ihara's problem and the example of Avni and Meiri use elements with integral coordinates. The passage to such orders lies outside the statement checked here.
- **No bounds.** The proof gives no bound on the detecting places it uses or on the level of the congruence subgroup.

### Differences in form from the sources

- Serre asks for a finite kernel. Here the kernel is shown to be trivial, which for these groups is equivalent by [4, Theorems 2–3].
- The algebra is given by a presentation $(a,b)_k$, and ramification at a real place is defined by the signs of $a$ and $b$ (`Sanity.om_iff_real`).
- Membership in $\mathcal O\otimes\mathcal O_{k,S}$ is expressed by clearing denominators supported on $S$ (`Sanity.inOS_iff`).
- Levels are nonzero ideals of $\mathcal O_k$ prime to $S$ (`Sanity.csp_iff_ideals`).
- The completion is characterized by its properties. Lean proves that one exists and that any two are isomorphic. The topologies it induces on $G(k)$ are the S-arithmetic and S-congruence topologies (`Sanity.arithmetic_topology`, `Sanity.congruence_topology`).
- The intermediate results of Sections 2–10 of the written proof have counterparts in Lean, some in modified form. In particular Lemmas 3 and 6 are proved directly for these groups, where the written proof cites [4, 5, 6, 9], and the walk, the embeddings, the bound on class number times regulator and parts of Sections 9 and 10 take other routes.

These checks are in `QuaternionKernel/Sanity.lean`.

## Layout

| Path | Content |
|---|---|
| `Challenge.lean` | The definitions and the statement, importing only Mathlib. |
| `Solution.lean` | The same theorem, proved from `QuaternionKernel/Main.lean`. |
| `comparator-full-kernel-quaternions-unconditional.json` | Configuration for `lake comparator`. |
| `QuaternionKernel/Defs.lean` | The definitions used in the statement. |
| `QuaternionKernel/Defs/Completion.lean` | Larger sets of places and Frobenius classes, used inside the proof. |
| `QuaternionKernel/Main.lean` | The main statement, assembled from the parts. |
| `QuaternionKernel/Inputs/` | Intermediate statements for Lemmas 3 and 6 and the assembly of the proof from them. |
| `QuaternionKernel/Semilocal/` | The abelian form of the semilocal congruence subgroup property. |
| `QuaternionKernel/Endgame/` | The arithmetic inputs of Margulis' argument for normal subgroups of $G(k)$. |
| `QuaternionKernel/Kummer/` | A reciprocity statement for Kummer extensions, from class field theory. |
| `QuaternionKernel/TameCover/` | Local central extensions of $SL_2(k_v)$, their tame symbols, and uniqueness of the product formula on a quadratic torus. |
| `QuaternionKernel/Metaplectic/` | Absence of central quotients of $C$, Margulis' group-theoretic endgame and the full semilocal property. |
| `QuaternionKernel/Tori/` | Almost strong approximation in norm-one tori. |
| `QuaternionKernel/Centrality/` | Centrality of quotients of $C$ on which a Frobenius class acts trivially. |
| `QuaternionKernel/Iface/`, `QuaternionKernel/Contracts.lean` | Vocabulary and intermediate statements used inside the proof. |
| `QuaternionKernel/Algebra/` | Presentation of division algebras, maximal orders and ramification. |
| `QuaternionKernel/Approx/` | Strong approximation for $SL_1(D)$. |
| `QuaternionKernel/Group/` | Construction and uniqueness of the completion, the passage from $C=1$ to `CSP`, and the reduction to minimal sets. |
| `QuaternionKernel/Local/` | Structure of $SL_2(k_v)$ at odd split places outside $S$. |
| `QuaternionKernel/Detect/` | The centrality criterion, infinitude of Frobenius classes and choice of detecting places. |
| `QuaternionKernel/Squares/` | Commuting pairs from quadratic extensions. |
| `QuaternionKernel/Boxes/`, `QuaternionKernel/Sieve/`, `QuaternionKernel/Ideals/` | Lattice points, Mertens' estimates, Brun's sieve and sums over rough ideals. |
| `QuaternionKernel/Clean/` | A lower bound for the number of suitable quadratic extensions. |
| `QuaternionKernel/Hyperbolic/`, `QuaternionKernel/Trees/` | Hyperbolic spaces and Bruhat–Tits trees. |
| `QuaternionKernel/Lattice/` | The action of $\Gamma$ on their product. |
| `QuaternionKernel/Kernel/` | Drift of the random walk. |
| `QuaternionKernel/Criterion/` | The assembled walk, its decay and the counting criterion. |
| `QuaternionKernel/Embed/` | Embedding of quadratic extensions in $D$, through the Hasse norm theorem. |
| `QuaternionKernel/Orbits/`, `QuaternionKernel/Orbital/` | Many inequivalent embeddings and the mass of their elements. |
| `QuaternionKernel/Zeta/` | A lower bound for class number times regulator. |
| `QuaternionKernel/Mass/` | The polynomial supply of good elements. |
| `QuaternionKernel/Abelian/`, `QuaternionKernel/Abelian2/` | Exclusion of abelian quotients of $C$. |
| `QuaternionKernel/Layer/`, `QuaternionKernel/Layer2/` | Exclusion of nonabelian quotients of $C$. |
| `QuaternionKernel/Final/` | The collected contracts, witnesses and instances. |
| `QuaternionKernel/Crit/` | The abstract counting criterion: walks on trees, a crude spectral gap, tests on finite quotients, and short words in products of simple groups. |
| `QuaternionKernel/Ham/` | Modules for the Hamilton quaternions: the determinant method, an abstract argument on abelian quotients and Mertens' estimates. |
| `QuaternionKernel/Sanity.lean` | Checks on the meaning of the definitions; outside the compared target. |
| `TauCeti/` | Modules of the TauCeti library used by the proof. |
| `PROOF.md` | Account of the proof. |
| `formalization.yaml` | Metadata on provenance, automation and review. |
| `scripts/verify.sh` | Build and verification script. |
| `.github/workflows/` | Automatic rebuild, and a Palomar preflight. |

### Reading notes

- Declarations live in the namespace `QuaternionKernel`, except those in the namespaces `Inputs` (used in `Inputs/`, `Kummer/`, `Tori/` and `Main.lean`), `Semilocal`, `Endgame`, `TameCover`, `Metaplectic`, `Centrality`, `Crit` and `Ham`.
- A "contract" is an intermediate statement. Each folder proves one, taking other contracts as hypotheses. `Final.parts` collects most of the contracts, and `Inputs.conclusion` in `QuaternionKernel/Main.lean` joins them with the rest, including Lemmas 3 and 6. The main theorem has no hypothesis.
- `QuaternionKernel/Iface/Assume.lean` states strong approximation and the embedding theorem, which are proved here, and Stark's lemmas, which the proof does not use. `Contract.Classes` is unused for the same reason.
- Numbered lemmas, propositions and sections in comments, and phrases such as "the source" or "the written proof", refer to the unpublished draft from which this was formalized, or in `QuaternionKernel/Crit/` to an earlier draft of it. [PROOF.md](PROOF.md) uses the same numbers. In `QuaternionKernel/Ham/Classes/Det/`, "the companion" is the note [42]. Comments that cite Prasad–Rapinchuk 2015 refer to [6].
- `QuaternionKernel/Crit/` contains sanity checks and other results that the main theorem does not need.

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

The script confirms that all dependencies are at their pinned commits and ends with `VERIFIED`. The proof has about 89,000 lines in about 420 modules, besides about 1,100 modules of TauCeti, so building and verifying take about an hour.

## AI disclosure and review

The proof and the formalization were produced autonomously by AI agents running on Grok, in a multi-agent proof search set up by Brandon Barker. On 30 December 2026 one AI agent found the proof and wrote it up. The statement and most of the argument were worked out in earlier, unpublished drafts by AI agents in the same proof search: the exclusion of each layer of the kernel by counting, the detection of square classes at fixed places, the count of clean pairs, the construction of the random walk, the estimate of the orbital mass and the windows in the abelian and nonabelian layers. Drafts of that search on other groups had already used a walk length polynomial in the scale of the window, with a mass that decays polynomially, and Stark's lemmas to bound class number times regulator. The statement, the argument and most of the Lean code are taken from an earlier, unpublished formalization of the same result by AI agents in the same proof search, which assumed two published theorems of Prasad and Rapinchuk; the present work proves the facts they supplied and is the first public presentation of the result and its method. A team of 26 AI agents wrote that formalization, and on 1 January 2027 a team of five AI agents completed the present Lean proof. The Lean proof takes shorter routes than the written proof in several places.

Further AI agents, running on Grok, packaged this repository on 1 January 2027. They moved the modules to a new folder and renamed namespaces, added module headers, removed unused hypotheses and the lemmas that depended on them, made small edits needed for that conversion, assembled the sanity checks and wrote the documentation. No human mathematical contribution is claimed.

Separate AI reviewers checked fidelity to the sources and novelty. Five independent AI auditors each examined one of fidelity, vacuity, soundness, generality and style, and all accepted the proof on 1 January 2027. They audited the proof in its original form, before packaging. On 1 January 2027 two further AI agents checked this repository's citations, provenance and metadata against the sources. **No human expert has reviewed this work.**

## License

Copyright 2026 Brandon Barker. Apache License 2.0; see [LICENSE](LICENSE).

Most of the Lean code in `QuaternionKernel/Ham/Classes/Det/` is adapted from Peter W. Murphy, *The Boundaries of Class* [46], under the same license. Each adapted file names its original and the changes made, and three files in `QuaternionKernel/Zeta/` that build on it are marked too. The modules in `TauCeti/` keep their own copyright notices; see the next section.

## Tau Ceti library

The folder `TauCeti/` holds the modules of the [Tau Ceti library](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) that this proof imports, taken from commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` with their module names unchanged. They are the work of the Tau Ceti contributors and of the other copyright holders named in each file's header, which is kept as published. They are distributed under the Apache License 2.0; its text is in `LICENSE`. One file, `TauCeti/NumberTheory/ClassFieldTheory/Brauer/MaximalUnramified.lean`, is modified: the proof of one step in the private theorem `exists_relBrInfl_eq_layerInv_eq` was replaced on 2027-01-01, following a suggestion in Tau Ceti issue 75050, so that Lean's kernel can check the proof again from an export. That file carries a modification notice. No statement or definition was changed, and every other file is unmodified. The Tau Ceti project has not reviewed or endorsed this repository.

## References

1. J.-P. Serre. Le problème des groupes de congruence pour SL₂. Annals of Mathematics 92 (1970), 489–527. [doi:10.2307/1970630](https://doi.org/10.2307/1970630)
2. E. I. Khukhro and V. D. Mazurov (eds.). Unsolved problems in group theory. The Kourovka Notebook. No. 21, Sobolev Institute of Mathematics, Novosibirsk, 2026. [arXiv:1401.0300v52](https://arxiv.org/abs/1401.0300v52)
3. N. Avni and C. Meiri. Conjugacy width in higher-rank arithmetic groups. Proceedings of the International Congress of Mathematicians 2026, vol. 3, 172–186. [doi:10.1137/25M1804352](https://epubs.siam.org/doi/full/10.1137/25M1804352)
4. G. Prasad and A. S. Rapinchuk. Developments on the congruence subgroup problem after the work of Bass, Milnor and Serre. Collected works of John Milnor V (2010), 307–325. [arXiv:0809.1622v2](https://arxiv.org/abs/0809.1622v2)
5. G. Prasad and A. S. Rapinchuk. Computation of the metaplectic kernel. Publications Mathématiques de l'IHÉS 84 (1996), 91–187. doi:10.1007/BF02698836. [Numdam](https://www.numdam.org/item/PMIHES_1996__84__91_0/)
6. G. Prasad and A. S. Rapinchuk. On the congruence kernel for simple algebraic groups. Proceedings of the Steklov Institute of Mathematics 292 (2016), 216–246. doi:10.1134/S0081543816010144. [arXiv:1503.03713v1](https://arxiv.org/abs/1503.03713v1)
7. G. A. Margulis. On the multiplicative group of a quaternion algebra over a global field. Soviet Mathematics Doklady 21 (1980), 780–784. [Math-Net.Ru](https://www.mathnet.ru/eng/dan43603)
8. G. A. Margulis. Finiteness of quotient groups of discrete subgroups. Funktsional. Anal. i Prilozhen. 13 (1979), no. 3, 28–39; English translation in Functional Analysis and Its Applications 13 (1979), 178–187. doi:10.1007/BF01077485. [Math-Net.Ru](https://www.mathnet.ru/eng/faa1915)
9. V. P. Platonov and A. S. Rapinchuk. Algebraic groups and number theory. Pure and Applied Mathematics 139, Academic Press, 1994.
10. M. S. Raghunathan. On the congruence subgroup problem. Publications Mathématiques de l'IHÉS 46 (1976), 107–161. [doi:10.1007/BF02684320](https://doi.org/10.1007/BF02684320)
11. M. Kneser. Normalteiler ganzzahliger Spingruppen. Journal für die reine und angewandte Mathematik 311/312 (1979), 191–214. [doi:10.1515/crll.1979.311-312.191](https://doi.org/10.1515/crll.1979.311-312.191)
12. A. S. Rapinchuk. The congruence subgroup property for S-arithmetic subgroups of simple algebraic groups when S has positive Dirichlet density. 2026. [arXiv:2603.27472v1](https://arxiv.org/abs/2603.27472v1)
13. A. S. Rapinchuk and W. Tralle. On almost strong approximation in reductive algebraic groups. 2025, revised 2026. [arXiv:2503.00696v7](https://arxiv.org/abs/2503.00696v7)
14. B. Sury. Congruence subgroup problem for anisotropic groups over semilocal rings. Proceedings of the Indian Academy of Sciences, Mathematical Sciences 101 (1991), 87–110. [doi:10.1007/BF02868019](https://doi.org/10.1007/BF02868019)
15. M. M. Radhika and M. S. Raghunathan. On the congruence subgroup problem for anisotropic groups of inner type A_n. Mathematische Zeitschrift 295 (2020), 583–594. [doi:10.1007/s00209-019-02373-y](https://doi.org/10.1007/s00209-019-02373-y)
16. A. S. Rapinchuk. Combinatorial theory of arithmetic groups. Preprint 20(420), Institute of Mathematics, Minsk, 1990. [author's copy](https://uva.theopenscholar.com/files/andrei-rapinchuk/files/comb_th_arith_gr1990.pdf)
17. A. S. Rapinchuk. Congruence subgroup problem for algebraic groups: old and new. Astérisque 209 (1992), 73–84. [Numdam](https://www.numdam.org/item/AST_1992__209__73_0/)
18. A. S. Rapinchuk. The congruence subgroup problem. Algebra, K-theory, Groups, and Education, Contemporary Mathematics 243, American Mathematical Society, 1999, 175–188. doi:10.1090/conm/243/03693. [author's copy](https://uva.theopenscholar.com/files/andrei-rapinchuk/files/bass_conf_01.pdf)
19. P. Corvaja, A. S. Rapinchuk, J. Ren and U. Zannier. Non-virtually abelian anisotropic linear groups are not boundedly generated. Inventiones Mathematicae 227 (2022), 1–26. doi:10.1007/s00222-021-01064-y. [arXiv:2101.09386v3](https://arxiv.org/abs/2101.09386v3)
20. V. P. Platonov and A. S. Rapinchuk. Abstract properties of S-arithmetic groups and the congruence problem. Russian Academy of Sciences Izvestiya Mathematics 40 (1993), 455–476. doi:10.1070/IM1993v040n03ABEH002173. [author's copy](https://uva.theopenscholar.com/files/andrei-rapinchuk/files/izvbg.pdf)
21. A. Lubotzky. Subgroup growth and congruence subgroups. Inventiones Mathematicae 119 (1995), 267–295. doi:10.1007/BF01245183. [GDZ](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0119/LOG_0023.pdf)
22. A. Lubotzky and D. Segal. Subgroup growth. Progress in Mathematics 212, Birkhäuser, 2003.
23. N. Avni and C. Meiri. Conjugacy width in uniform higher rank arithmetic groups of orthogonal type. 2023, revised 2025. [arXiv:2304.13173v3](https://arxiv.org/abs/2304.13173v3)
24. A. Lubotzky and A. Żuk. On property (tau). Preliminary version, 2003. [archived copy](https://web.archive.org/web/2022id_/http://www.ma.huji.ac.il/~alexlub/BOOKS/On%20property/On%20property.pdf)
25. U. Bader, A. Dogon, M. Glasner and Y. Gorfine. On the strong spectral gap conjecture. 2026. [arXiv:2612.46985v1](https://arxiv.org/abs/2612.46985v1)
26. D. Kelmer and P. Sarnak. Strong spectral gaps for compact quotients of products of PSL(2,ℝ). Journal of the European Mathematical Society 11 (2009), 283–313. doi:10.4171/JEMS/151. [arXiv:0808.2368v2](https://arxiv.org/abs/0808.2368v2)
27. T. Chinburg, H. Friedlander, S. Howe, M. Kosters, B. Singh, M. Stover, Y. Zhang and P. Ziegler. Presentations for quaternionic S-unit groups. Experimental Mathematics 24 (2015), 175–182. doi:10.1080/10586458.2014.968269. [arXiv:1404.6091v1](https://arxiv.org/abs/1404.6091v1)
28. F. Calegari. Serre 1: Calegari 0. Blog post on Persiflage, 18 October 2016. [Persiflage](https://galoisrepresentations.org/2016/10/18/serre-1-calegari-0/)
29. F. Calegari. The abelian congruence subgroup property, Part I. Preprint, 2026. [github.com/fcale75/1.5](https://github.com/fcale75/1.5/blob/c5250e9787df30b60b9a9fd0762dd1c6cf778c88/acsp.tex)
30. A. Lubotzky and C. Meiri. Sieve methods in group theory I: Powers in linear groups. Journal of the American Mathematical Society 25 (2012), 1119–1148. doi:10.1090/S0894-0347-2012-00736-X. [arXiv:1107.3666](https://arxiv.org/abs/1107.3666)
31. J. Voight. Quaternion algebras. Graduate Texts in Mathematics 288, Springer, 2021. doi:10.1007/978-3-030-56694-4. [author's version](https://jvoight.github.io/quat-book.pdf)
32. V. P. Platonov. The problem of strong approximation and the Kneser–Tits conjecture for algebraic groups. Mathematics of the USSR-Izvestiya 3 (1969), 1139–1147. doi:10.1070/IM1969v003n06ABEH000838. [Math-Net.Ru](https://www.mathnet.ru/eng/im2220)
33. J. S. Milne. Class Field Theory. Course notes, version 4.03. [jmilne.org](https://www.jmilne.org/math/CourseNotes/CFT.pdf)
34. P. Sarnak. Class numbers of indefinite binary quadratic forms. Journal of Number Theory 15 (1982), 229–247. [doi:10.1016/0022-314X(82)90028-2](https://doi.org/10.1016/0022-314X%2882%2990028-2)
35. L. Babai and Á. Seress. On the diameter of permutation groups. European Journal of Combinatorics 13 (1992), 231–243. [doi:10.1016/S0195-6698(05)80029-0](https://doi.org/10.1016/S0195-6698%2805%2980029-0)
36. D. Dona. The diameter of products of finite simple groups. Ars Mathematica Contemporanea 22 (2022), #P4.06. [doi:10.26493/1855-3974.2614.44c](https://doi.org/10.26493/1855-3974.2614.44c)
37. S. Eberhard, E. Maini, L. Sabatini and G. Tracey. Diameter bounds for arbitrary finite groups and applications. 2026. [arXiv:2604.15303v3](https://arxiv.org/abs/2604.15303v3)
38. H. M. Stark. Some effective cases of the Brauer–Siegel theorem. Inventiones Mathematicae 23 (1974), 135–152. doi:10.1007/BF01405166. [GDZ](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0023/LOG_0016.pdf)
39. B. Green. On Landau–Siegel zeros. 2026. [hexagon:2610.00311v2](https://hexagonmath.org/2610.00311v2)
40. T. Tao. An experimental AI-math challenge: using tenth discriminant bounds to explore arguments ruling out Siegel zeroes. Blog post and comments on What's new, 20 October 2026. [What's new](https://terrytao.wordpress.com/2026/10/20/an-experimental-ai-math-challenge-using-tenth-discriminant-bounds-to-explore-arguments-ruling-out-siegel-zeroes/)
41. R. van Dijk. A Frobenius determinant proof of the non-existence of Landau–Siegel zeros. 2026. [hexagon:2610.00409v1](https://hexagonmath.org/2610.00409v1)
42. An elementary determinant bound for the tenth discriminant. Note, 2026. [github.com/twinheterodox/tenth-discriminant](https://github.com/twinheterodox/tenth-discriminant)
43. S. Kominers. Small algebraic integers and Frobenius prime sums. 2026. [hexagon:2610.00451](https://hexagonmath.org/2610.00451)
44. W. D. Banks. Landau–Siegel zeros over a base field and effective Brauer–Siegel. 2026. [arXiv:2610.31402v2](https://arxiv.org/abs/2610.31402v2)
45. C. Frei and W. Kai. Exceptional zeros of Hecke L-functions. 2026. [hexagon:2610.00466v1](https://hexagonmath.org/2610.00466v1)
46. P. W. Murphy. The Boundaries of Class. 2026. [github.com/DrMurphyIsIn/boundaries-of-class](https://github.com/DrMurphyIsIn/boundaries-of-class/tree/d7d82c3656586778391f224a82ab222b1530b106)
47. M. S. Raghunathan. On the congruence subgroup problem. II. Inventiones Mathematicae 85 (1986), 73–117. [doi:10.1007/BF01388793](https://doi.org/10.1007/BF01388793)

Numbering refers to the arXiv versions where these are linked. Reference [11] is cited as described in [3], [47] as described in [4], [39]–[42] as described in [46], [43] and [45] as described in [44], and [35] as described in [37].
