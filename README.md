# The super-approximation conjecture over ℚ

A Lean 4 proof that the congruence quotients of an infinite finitely generated group of rational matrices form a family of expanders over all moduli exactly when the identity component of its Zariski closure is perfect.

## Abstract

Let $q_0\ge1$ and let $\Omega$ be a finite symmetric subset of $GL_d(\mathbb Z[1/q_0])$ generating an infinite group $\Gamma$. Let $G$ be the Zariski closure of $\Gamma$ in $GL_d$ over $\mathbb Q$ and $G^\circ$ its identity component. We prove that the Cayley graphs of the reductions $\pi_q(\Gamma)$ with generators $\pi_q(\Omega)$, as $q$ runs over all positive integers prime to $q_0$, form a family of expanders if and only if $G^\circ$ is perfect, that is $[G^\circ,G^\circ]=G^\circ$. In that case the random walk driven by $\Omega$ has a one-sided spectral gap on $L^2$ of the closure of $\Gamma$ in $\prod_{p\nmid q_0}GL_d(\mathbb Z_p)$, and the lazy walk has a two-sided gap. In particular, expansion holds whenever $G^\circ$ is semisimple or absolutely almost simple.

Alexander Lubotzky asked in 1995 whether the expansion of congruence quotients is an algebraic or an arithmetic phenomenon [1], as recounted in [2, §1.2.5]. Alireza Salehi Golsefidy and Péter Varjú settled the case of square-free moduli and posed the general question in 2011 [3, Question 2], published in Geometric and Functional Analysis in 2012. Salehi Golsefidy and Xin Zhang stated the equivalence in the present form and called it "the main conjecture on this subject" [4, Conjecture 5]; it is also Conjecture 3 of Longo and Salehi Golsefidy [5]. For general perfect groups the result was known for square-free moduli [3] and for moduli with bounded exponents [6]. For unrestricted moduli it was known only for particular groups: Zariski dense subgroups of $SL_d(\mathbb Z)$ [7], integral subgroups with absolutely simple closure [8; 9], integral subgroups with closure $SL_2^3$ [10], groups containing a suitable subgroup with a gap [4], and groups with closure $SL_2$, $SL_2\times SL_2$ or $ASL_2$, with denominators allowed [11]. In 2026 Tang and Zhang wrote: "If we require no restriction on moduli, all known results have restrictions on the Zariski closure" [11, §1].

The proof carries out the program of Salehi Golsefidy [12, §1.3] through the sum-product theorem of Tang and Zhang in quotients of rings of integers [13], and follows the plan of the same authors of covering one piece of the modulus and gluing others to it [11]. For semisimple groups, a multilinear central polynomial evaluated on conjugation operators produces scalars in the centroid of a simple factor. The sum-product theorem turns these scalars into a progression, which is used to fill a window of the congruence filtration on some local components. Further components are added in rounds. In each round a section of the covered group is examined, and one element is extracted that is trivial on the covered components and shallow on many new ones. For perfect groups with unipotent radical, vectors are extracted iteratively over many primes at once, using a quantitative bound on cocycles obtained from the Casimir element.

Every step is proved in Lean, and the theorem assumes no result from the literature. The development includes the Bourgain–Gamburd machine, strong approximation after Nori, Varjú's multi-scale growth theorem, the product theorem of Breuillard, Green and Tao, and a cardinality form of the sum-product theorem of Tang and Zhang.

## Question and result

| Question | Statement proved | Lean name |
|---|---|---|
| **Salehi Golsefidy and Zhang** [4], Conjecture 5, p. 2: "A finitely generated subgroup $\Gamma$ of $GL_{n_0}(\mathbb Z[1/q_0])$ has super-approximation if and only if $G^\circ=[G^\circ,G^\circ]$ where $G^\circ$ is the Zariski-connected component of the Zariski-closure of $\Gamma$." By their Definition 4, super-approximation means that the Cayley graphs modulo all positive integers prime to $q_0$ form a family of expanders. | The same equivalence for every finite symmetric $\Omega\subset GL_d(\mathbb Z[1/q_0])$ generating an infinite group $\Gamma$. | `SuperApproximation.super_approximation_iff_isPerfect`, clause `SuperApprox q₀ Ω ↔ IsPerfect (G0 Ω)` |
| **Salehi Golsefidy and Varjú** [3], Question 2, pp. 2–3: "Does the family of Cayley graphs $G(\pi_q(\Gamma),\pi_q(S))$ form expanders as $q$ runs through any positive integer with large prime factors if the connected component of the Zariski-closure of $\Gamma$ is perfect?" | Yes. The family of all positive integers prime to $q_0$ contains this one. | Same theorem, same clause |
| **Longo and Salehi Golsefidy** [5], Conjecture 3 ("Super-approximation conjecture over $\mathbb Q$"), p. 4: "Then $\Gamma$ has super-approximation if and only if $G^\circ$ has trivial abelianization." | The equivalence in the combinatorial sense, which its authors regard as equivalent to their spectral definition, together with a one-sided spectral gap for the walk and a two-sided gap for the lazy walk. See the differences in form below. | Same theorem, with the clause `IsPerfect (G0 Ω) → SpectralGap q₀ Ω` |
| The semisimple and absolutely almost simple cases, which Salehi Golsefidy expected his sum-product conjecture to reach [12, §1.3]. | For every finite symmetric $\Omega\subset GL_d(\mathbb Z[1/q_0])$, expansion holds when $G^\circ$ is semisimple or absolutely almost simple. | Same theorem, last two clauses |

`Challenge.lean` states one theorem:

```lean
theorem super_approximation_iff_isPerfect :
    ∀ (q₀ d : ℕ) (Ω : Finset (GL (Fin d) ℚ)), 1 ≤ q₀ →
      (∀ g ∈ Ω, InGL q₀ g) → (∀ g ∈ Ω, g⁻¹ ∈ Ω) →
      (1 ≤ d → Infinite (gen Ω) →
        (SuperApprox q₀ Ω ↔ IsPerfect (G0 Ω)) ∧ (IsPerfect (G0 Ω) → SpectralGap q₀ Ω)) ∧
      (IsSemisimple (G0 Ω) → SuperApprox q₀ Ω) ∧
      (IsAbsAlmostSimple (G0 Ω) → SuperApprox q₀ Ω)
```

`lake comparator` matches the proof in `Solution.lean` against this statement and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`.

### The formal statement

`Challenge.lean` contains every definition the statement needs and imports only Mathlib. The proof uses the same definitions from `SuperApproximation/Definitions.lean`.

A matrix lies in $GL_d(\mathbb Z[1/q_0])$ when its entries and those of its inverse have denominators dividing a power of $q_0$ (`InGL`). Reduction modulo $q$ inverts these denominators (`red`, `Sanity.ratMod_mul_den`). The Cayley graph joins $x$ to $sx$ for each $s\in\pi_q(\Omega)$. `SuperApprox` asks for one $c>0$ such that, for every positive $q$ prime to $q_0$, every nonempty set $A$ of at most half the vertices has at least $c|A|$ edges leaving it. This is the Cheeger constant of [3, §1].

The group $G$ is the set of points over an algebraic closure of $\mathbb Q$ cut out by the polynomials in the matrix entries that vanish on $\Gamma$ (`zariskiGroup`). Its identity component is the union of the irreducible subsets containing $1$ (`G0`). It is perfect when the subgroup generated by its commutators is Zariski dense in it (`IsPerfect`), semisimple when it has no nontrivial connected normal solvable algebraic subgroup (`IsSemisimple`), and absolutely almost simple when it is noncommutative and has no proper nontrivial connected normal algebraic subgroup over the algebraic closure (`IsAbsAlmostSimple`).

`SpectralGap` asserts that the embedding of $\Gamma$ into $\prod_{p\nmid q_0}GL_d(\mathbb Z_p)$, its closure, a Haar probability measure and the averaging operator $T$ of the uniform measure on $\Omega$ exist, and that `HasGap` holds for all of them: there is $c<1$ bounding every point of the spectrum of $T$ below $1$, and $(1+T)/2$ has norm less than $1$ on the orthogonal complement of the constant functions.

## Prior work

Bourgain and Gamburd introduced the method that derives expansion from growth of sets, high multiplicity of representations and non-concentration of the random walk [14].

| Result | Source |
|---|---|
| The equivalence holds for square-free moduli. | Salehi Golsefidy and Varjú [3, Theorem 1] |
| The equivalence holds for moduli whose prime exponents are bounded. Expansion along any increasing sequence of moduli forces $G^\circ$ to be perfect. | Salehi Golsefidy [6, Theorem 1 and Proposition 10] |
| The prime power case for semisimple and for perfect groups. Tang and Zhang report an issue in the argument for semisimple groups when there are several simple factors [11, Remark 2.8]. | Salehi Golsefidy [2; 6] |
| All moduli for Zariski dense subgroups of $SL_d(\mathbb Z)$. | Bourgain and Varjú [7] |
| All moduli for subgroups of $SL_d(\mathbb Z)$ with absolutely simple closure. | He and de Saxcé [8, §6.1; 9, Theorem 2] |
| All moduli for integral subgroups with closure $SL_2^3$. | C. Zhang [10, Theorem 1.2] |
| All moduli, with denominators allowed, for $SL_2\times SL_2$ and $ASL_2=SL_2\ltimes\mathbb G_a^2$, and a proof for $SL_2$ that adapts to groups with denominators. | Tang and Zhang [11, Theorems 1.2, 1.3 and Remark 2.11] |
| The gap passes from a subgroup to a larger group when the identity component of the subgroup's closure normally generates $G^\circ$. | Salehi Golsefidy and Zhang [4, Theorem 1, Corollaries 6 and 7] |
| A gap uniform over pairs of places for absolutely almost simple groups defined over $\mathbb Q$, without integrality. | Salehi Golsefidy, Mallahi-Karai and Mohammadi [15, Theorem 2] |
| The gap on finite quotients of a perfect group is bounded below in terms of the gaps on its simple factors, with constants depending on the number of prime factors and on their exponent. | Salehi Golsefidy and Srinivas [16, Theorems D and E] |
| The sum-product conjecture of [12] in quotients of rings of algebraic integers. | Tang and Zhang [13, Theorem 1.3] |

The proofs of [7; 8; 9; 10] use equidistribution on a real torus and need integral matrices. He and de Saxcé wrote that they hoped to generalize their result in a forthcoming paper [17, p. 5]; no such paper had appeared at the time of the search. Salehi Golsefidy wrote that with his sum-product conjecture "one might be able to prove super-approximation for semisimple groups (or at least absolutely almost simple groups)" [12, §1.3]. Tang and Zhang carried this out for groups built from $SL_2$ and wrote that the full conjecture "has still remained a technical challenge" [11, §1]. Sarkar keeps a square-free restriction for $SO(3,1)$ until the theorem of He and de Saxcé is proved "for semisimple algebraic groups" [18, Remark 1.2]. Becker and Breuillard reach perfect groups only for a bounded number of distinct primes [19, Remark 3.12].

Srivatsa Srinivas announced related joint work with Salehi Golsefidy. His research statement gives a "Proposed corollary" bounding the gap on $G(\mathbb Z/n\mathbb Z)$ in terms of the gaps on its simple factors, and expresses the hope that its full version will "help prove the Super-Approximation conjecture" [20, §3.2.1, Theorem 4]. A slide of December 2024 says that, together with [8], "we have (hopefully), as a corollary, solved the Super-Strong Approximation conjecture for $\mathbb N$" [21, slide 24]. His defense slides of June 2025 list the analogous result for perfect groups over $\mathbb Z_p$ under future directions and call it "under completion" [22, slide 48]. No manuscript or proof was public on 2 January 2027.

## What is new and what was known

**New.** To our knowledge, no unconditional proof of the theorem for every perfect group over $\mathbb Q$, allowing denominators, any number of simple factors, any centroid and any unipotent radical, was public before this one. The following tools also appear to be new:

- scalars in the centroid of a simple factor, obtained by evaluating a multilinear central polynomial on conjugation operators, and the choice of at most one local component per prime so that a cyclic progression fills a full window;
- a gluing step between components over one prime that linearizes an arbitrary homomorphism and breaks it by a single conjugation;
- a quantitative classification of cocycles on deep congruence subgroups by contraction against the Casimir element;
- iterative extraction of vectors over many primes at once.

**Known.** The following parts of the theorem and of its proof are known. Each ingredient used is proved again in Lean, in the form needed here.

- The necessity of perfectness [6, Proposition 10; 3, §5.1].
- The cases of square-free moduli [3] and of bounded exponents [6, §4], including bounded commutator width [6, Lemma 33].
- The reduction to bounded generation, the multiplicity bound for arbitrary moduli, the passage from growth to a spectral gap, and propagation down the unipotent radical [6, §§2–3, Propositions 18 and 21, Lemma 25].
- The expansion machine of Bourgain and Gamburd [14], with the multiplicity argument of Sarnak and Xue [23] and the noncommutative Balog–Szemerédi–Gowers theorem after Tao [24].
- The scheme of Bourgain and Varjú that treats small and large exponents separately and combines them [7, §§3–5].
- The program through sum-product in rings of integers [12] and the sum-product theorem itself [13, Theorem 1.3], proved here in a cardinality form over finitely many $p$-adic fields. The bilinear covering estimate is modelled on [13, Appendix A].
- The plan of covering one piece and gluing others, the dichotomy for almost homomorphisms, and the plan for groups with unipotent radical [11, Proposition 3.1, §§6 and 8].
- The fixed word that adds logarithms [9, Lemma 24], after Aka, Breuillard, Rosenzweig and de Saxcé [25, Lemma 3.5].
- Central polynomials for matrix algebras, due to Formanek [26] and Razmyslov [27]. The construction here follows Razmyslov.
- Strong approximation, due to Nori [28, Theorem 5.4].
- Varjú's multi-scale growth theorem [29], Gowers' mixing lemma [30], the product theorem of Breuillard, Green and Tao [31] with the Larsen–Pink inequality [32], and the affine conjugating trick of Eberhard, Murphy, Pyber and Szabó for filling a module [33].
- The passage of expansion to finite index subgroups after Abért and Elek [34].
- Furstenberg's argument on invariant measures in projective space [35], used here over local fields for escape from subvarieties.

**Related methods.** An unrefereed collection of preprints by L. Ye, posted in December 2026, extracts scalars from adjoint operators on $\mathfrak{sl}_2$ and feeds them to the sum-product theorem of Tang and Zhang, for one group of $2\times2$ matrices at the primes $2$, $3$ and $7$ [36, note V08, §§4–5]. If the transfer theorem announced by Srinivas exists, the gluing between factors and the passage to perfect groups overlap it. That theorem is conditional on the gaps of the simple factors, and the input named for them covers only integral matrices.

## Novelty search

To our knowledge, no proof or disproof of this statement was public before this one. An AI agent searched the literature on 31 December 2026 (UTC) with 384 queries and lookups. The search covered arXiv, including full-text search; citing works in Semantic Scholar; zbMATH and Crossref; Zenodo, DataCite, HAL, Hexagon, the Palomar registry, World Research State, aiXiv, rStation and Left to Solve; MathOverflow; repositories of AI-produced proofs; GitHub; the homepages of the authors of the main papers; and the general web. It included other names for the problem, such as superstrong approximation.

A second search on 1 January 2027 (UTC), with 307 queries and lookups, covered arXiv through that day's listing, Diderot, 262 repositories of AI-produced proofs and a GitHub code search. A third, shorter search on 2 January 2027 (UTC), with 31 queries, checked arXiv, GitHub, recent preprints and those repositories. It found no new versions of the source papers and no new claim.

The search cannot exclude unpublished or private work, in particular the announced work of Salehi Golsefidy and Srinivas. Jincheng Tang's thesis was seen only by its abstract. Most papers, among them [3; 4; 5; 6; 13], were read in preprint form. OpenAlex was rate limited, and the GitHub code search for citations of [3] failed. In the third search only the top results of broad queries were read, and author sites and citation indexes were not checked again.

## Scope

- **Proved in Lean:** For a finite symmetric subset $\Omega$ of $GL_d(\mathbb Z[1/q_0])$ generating an infinite group $\Gamma$ with Zariski closure $G$ over $\mathbb Q$, the Cayley graphs of the reductions of $\Gamma$ modulo all positive integers prime to $q_0$ form a family of expanders if and only if the identity component $G^\circ$ of $G$ is perfect; in that case the random walk driven by $\Omega$ has a one-sided spectral gap on $L^2$ of the closure of $\Gamma$ in the product of $GL_d(\mathbb Z_p)$ over primes $p$ not dividing $q_0$, and the lazy walk has a two-sided gap. In particular, for every finite symmetric $\Omega$ in $GL_d(\mathbb Z[1/q_0])$, these Cayley graphs form a family of expanders whenever $G^\circ$ is semisimple or absolutely almost simple, proved as `SuperApproximation.super_approximation_iff_isPerfect`.
- **On paper only:** The consequences drawn in the unpublished written proof after its corollary on the spectral gap, namely the analogues of Corollaries 3–6 of [6] for the lazy walk, including exponential equidistribution and orbit equivalence rigidity, and a remark on a pointwise bound for the random walk.

### Limits

- The Lean proof assumes nothing.
- The size of the gap depends on the generating set, and the constants are astronomically weak.
- The result concerns rational matrices and integer moduli. Arbitrary ideals of number fields are not covered.
- The gap of the walk itself is one-sided. Only the lazy walk has a two-sided gap.

### Differences in form from the sources

- The equivalence assumes that $\Gamma$ is infinite, as in [6, Theorem 1]. The definitions of a family of expanders in [4; 5] require the number of vertices to tend to infinity. The two special cases omit this hypothesis; for finite $\Gamma$ the graphs have bounded size and expansion holds trivially. The hypothesis $d\ge1$ follows from infiniteness (`Sanity.one_le_d`).
- Question 2 of [3] asks only for sufficiency and only for moduli with large prime factors. The statement here contains that range (`Sanity.large_prime_factors`).
- Some sources, among them [6, §1.3.1], [4, p. 1] and [5, Definition 2], define the gap through absolute values of eigenvalues. Read literally, that fails when the Cayley graph is bipartite, as for $SL_2(\mathbb Z)$ modulo $2$ with the generators $\begin{pmatrix}0&-1\\1&0\end{pmatrix}$, $\begin{pmatrix}1&1\\0&1\end{pmatrix}$ and their inverses. The proof of [6, Proposition 21] reads the quantity as the second largest eigenvalue, [11] defines the gap one-sidedly, and [9, remark after Theorem 4] records the obstruction. Here the walk itself has a one-sided gap (`Sanity.sup_lt_one`) and the lazy walk a two-sided one (`Sanity.lazy_eigen`). Conjecture 3 of [5] is proved in the combinatorial sense that its authors treat as equivalent.
- The Zariski closure is taken over an algebraic closure of $\mathbb Q$. For a set of rational points this agrees with the closure over $\mathbb Q$. Perfectness is expressed by density of the subgroup generated by commutators (`Sanity.isPerfect_iff`).
- Expansion is stated as $c|A|\le|\partial A|$, which is the lower bound on the Cheeger ratio (`Sanity.superApprox_iff_ratio`, `Sanity.mem_boundary`). The generators modulo $q$ form a set, so coinciding reductions count once.
- The Lean proof takes other routes than the written proof from which it was formalized, with the same conclusion. It works on $\Gamma$ itself, without a simply connected cover or a free generating set; it has its own non-concentration argument in place of square-free expansion and the Lang–Weil bound; it obtains the section over the Levi factor by taking a fixed power; and it uses a cardinality form of the sum-product theorem.

The checks cited above are in `SuperApproximation/Sanity.lean`.

## Layout

| Path | Content |
|---|---|
| `Challenge.lean` | The definitions and the statement, importing only Mathlib. |
| `Solution.lean` | The same theorem, proved from the modules below. |
| `comparator-super-approximation-semisimple-without.json` | Configuration for `lake comparator`. |
| `PROOF.md` | An account of the proof. |
| `SuperApproximation/Definitions.lean` | The definitions of `Challenge.lean`, repeated for the proof. |
| `SuperApproximation/Sanity.lean` | Checks on the meaning of the definitions. |
| `SuperApproximation/Shared/` | Shared definitions, intermediate statements, and the combination of bounded and large exponents. |
| `SuperApproximation/Assembly/` | Assembly of the main theorem. |
| `SuperApproximation/Algebraic/` | Algebraic groups and their Lie algebras; necessity of perfectness. |
| `SuperApproximation/Expansion/`, `SuperApproximation/Gap/` | The Bourgain–Gamburd machine, transfer of expansion between a group and its subgroups, and the gap on the profinite closure. |
| `SuperApproximation/Setup/`, `SuperApproximation/Adjoint/` | The adjoint model, its components over $\mathbb Q_p$ and openness of the closure. |
| `SuperApproximation/Nori/` | Strong approximation and the structure of reductions modulo large primes. |
| `SuperApproximation/Multiplicity/`, `SuperApproximation/PerfectMult/` | Multiplicity bounds. |
| `SuperApproximation/Escape/` | Escape from subvarieties and non-concentration. |
| `SuperApproximation/Multiscale/` | Varjú's multi-scale growth theorem and Gowers' mixing lemma. |
| `SuperApproximation/Dimension/`, `SuperApproximation/Product/` | The Larsen–Pink inequality, the product theorem and the hierarchy of subgroups. |
| `SuperApproximation/Bounded/`, `SuperApproximation/BoundedAffine/` | Growth at bounded exponents. |
| `SuperApproximation/Calculus/` | The $p$-adic exponential calculus and operations on windows. |
| `SuperApproximation/Bilinear/` | Bilinear covering and almost homomorphisms. |
| `SuperApproximation/SumProduct/` | The sum-product theorem. |
| `SuperApproximation/Local/`, `SuperApproximation/Gluing/` | The local construction and the gluing of components. |
| `SuperApproximation/LieAlgebra/`, `SuperApproximation/Cocycles/` | Whitehead's lemmas and cocycles modulo large primes. |
| `SuperApproximation/AffineBuild/`, `SuperApproximation/Affine/` | Construction of the affine model; its calculus, cocycles on deep subgroups and openness. |
| `SuperApproximation/Extraction/` | Extraction of vectors at large exponents. |
| `SuperApproximation/Perfect/`, `SuperApproximation/Return/` | Openness of perfect groups in the given embedding and the return to that embedding. |
| `SuperApproximation/Tools/` | Combinatorial lemmas and filling of modules. |

### Reading notes

- Declarations of the proof live in the namespaces `Shared`, `Expansion`, `Calculus`, `StrongApprox`, `ProductTheory`, `SumProduct` and `ModelSetup`, which cut across the folders.
- Intermediate statements are propositions whose names end in `C`. Many lemmas take some of them as hypotheses. The final assembly discharges all of them. Some proved statements and lemmas that the assembly does not need are kept.
- Lemma 3.6 of arXiv:2103.06679v1, cited in `SuperApproximation/Calculus/SumWord.lean`, is Lemma 24 of the published version [9].

## Building and verifying

The project uses Lean v4.36.0, Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and the TauCeti library at commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`. With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
```

To check the proof against the statement (Linux, with `bubblewrap` and `python3`):

```sh
scripts/verify.sh          # Lean's kernel and the independent con-ron kernel
scripts/verify.sh --full   # every kernel bundled with Lean
```

The script confirms that all dependencies are at their pinned commits and ends with `VERIFIED`. The proof has about 90,000 lines in 324 modules, so building and verifying take a quarter of an hour or more.

## AI disclosure and review

The proof and the formalization were produced autonomously by AI agents running on Grok, in a multi-agent proof search set up by Brandon Barker. On 31 December 2026 one AI agent found the proof and wrote it up. Part of the argument for semisimple groups and the extension to perfect groups first appeared in unpublished working drafts on paper by the same AI agent. The theorem proved here covers their results. A team of seven AI agents then wrote the Lean proof.

A further AI agent, running on Grok, packaged this repository on 2 January 2027. It split the proof into modules, renamed namespaces and a few declarations, removed a few unused and unproved early formulations of intermediate statements, added module headers, removed references to the unpublished draft from comments, assembled the sanity checks and wrote the documentation and metadata. No human mathematical contribution is claimed.

Separate AI reviewers checked fidelity to the sources and novelty. Five independent AI auditors each examined one of fidelity, vacuity, soundness, generality and style, and all accepted the proof on 2 January 2027 (UTC). They audited the proof in its original form, before packaging. On 2 January 2027 two further AI agents checked this repository's citations, provenance and metadata against the sources. **No human expert has reviewed this work.**

Revised during the audit. Revised after an earlier audit; the revision passed every check.

## License

Copyright 2026 Brandon Barker. Apache License 2.0; see [LICENSE](LICENSE).

Some modules copy or adapt public Lean code under the same license. Each such file names its original and the changes made. Paths below are relative to `SuperApproximation/`.

- `Escape/Projective.lean` and `Escape/Furstenberg.lean`: projective space over a local field and a step of Furstenberg's lemma, from [openai/math](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185).
- `Nori/Jordan.lean`, `Dimension/Geometry.lean`, `Dimension/Ultraproduct.lean`, `Product/Layer.lean`, `Product/Matrices.lean`, `Product/Escape.lean`, `Product/Lie.lean` and `Local/Central.lean`: Jordan's theorem, the Larsen–Pink inequality and parts of the geometry of matrix groups and of the central polynomial, from [constantterm/gln](https://github.com/constantterm/gln).
- `Product/Cartan.lean`: a proof on Cartan subalgebras by Johan Commelin, from [Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/CartanExists.lean).

## Tau Ceti library

The proof imports a few auxiliary results from the [Tau Ceti library](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) at commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, which Lake fetches as a dependency. These concern the logarithm of nilpotent elements, the Jacobson–Morozov theorem and representations of $\mathfrak{sl}_2$, partial derivatives of polynomials, the extension of derivations along formally étale maps, nilpotence criteria through traces, and the separation of points of algebras of finite type. The library is the work of the Tau Ceti contributors and is distributed under the Apache License 2.0.

## References

1. Alexander Lubotzky. Cayley graphs: eigenvalues, expanders and random walks. Surveys in Combinatorics, 1995 (P. Rowlinson, ed.), London Math. Soc. Lecture Note Ser. 218, Cambridge Univ. Press, 1995, 155–190. [doi:10.1017/CBO9780511662096.008](https://doi.org/10.1017/CBO9780511662096.008)
2. Alireza Salehi Golsefidy. Super-approximation, I: p-adic semisimple case. Int. Math. Res. Not. IMRN 2017, 7190–7263. doi:10.1093/imrn/rnw208. [arXiv:1602.00403v2](https://arxiv.org/abs/1602.00403v2)
3. Alireza Salehi Golsefidy and Péter P. Varjú. Expansion in perfect groups. Geom. Funct. Anal. 22 (2012), 1832–1891. doi:10.1007/s00039-012-0190-7. [arXiv:1108.4900v3](https://arxiv.org/abs/1108.4900v3)
4. Alireza Salehi Golsefidy and Xin Zhang. Inducing super-approximation. Int. Math. Res. Not. IMRN 2021, 10442–10468. doi:10.1093/imrn/rnz115. [arXiv:1802.03561v1](https://arxiv.org/abs/1802.03561v1)
5. Brian Longo and Alireza Salehi Golsefidy. Toward super-approximation in positive characteristic. J. London Math. Soc. (2) 105 (2022), 1200–1261. doi:10.1112/jlms.12535. [arXiv:1908.07014v2](https://arxiv.org/abs/1908.07014v2)
6. Alireza Salehi Golsefidy. Super-approximation, II: the p-adic case and the case of bounded powers of square-free integers. J. Eur. Math. Soc. 21 (2019), 2163–2232. doi:10.4171/JEMS/883. [arXiv:1602.00409v2](https://arxiv.org/abs/1602.00409v2)
7. Jean Bourgain and Péter P. Varjú. Expansion in SL_d(Z/qZ), q arbitrary. Invent. Math. 188 (2012), 151–173. doi:10.1007/s00222-011-0345-4. [arXiv:1006.3365v1](https://arxiv.org/abs/1006.3365v1)
8. Weikun He and Nicolas de Saxcé. Linear random walks on the torus. Duke Math. J. 171 (2022), 1061–1133. doi:10.1215/00127094-2021-0045. [arXiv:1910.13421v2](https://arxiv.org/abs/1910.13421v2)
9. Weikun He and Nicolas de Saxcé. Trou spectral dans les groupes simples. Enseign. Math. 70 (2024), 425–477. [doi:10.4171/lem/1078](https://doi.org/10.4171/lem/1078)
10. Chong Zhang. The super approximation property of SL_2(Z/qZ) × SL_2(Z/qZ) × SL_2(Z/qZ). Preprint, 2024. [arXiv:2402.08612v1](https://arxiv.org/abs/2402.08612v1)
11. Jincheng Tang and Xin Zhang. Super approximation for SL_2 × SL_2 and ASL_2. Preprint, 2023 (version 5, 2026). [arXiv:2308.09982v5](https://arxiv.org/abs/2308.09982v5)
12. Alireza Salehi Golsefidy. Sum-product phenomena: p-adic case. J. Anal. Math. 142 (2020), 349–419. doi:10.1007/s11854-020-0139-y. [arXiv:1602.00400v2](https://arxiv.org/abs/1602.00400v2)
13. Jincheng Tang and Xin Zhang. Sum-product phenomenon in quotients of rings of algebraic integers. Preprint, 2023; to appear in J. Anal. Math. [arXiv:2308.08867v3](https://arxiv.org/abs/2308.08867v3)
14. Jean Bourgain and Alex Gamburd. Uniform expansion bounds for Cayley graphs of SL_2(F_p). Ann. of Math. (2) 167 (2008), 625–642. [doi:10.4007/annals.2008.167.625](https://doi.org/10.4007/annals.2008.167.625)
15. Alireza Salehi Golsefidy, Keivan Mallahi-Karai and Amir Mohammadi. Spectral independence. Preprint, 2024. [arXiv:2404.10873v1](https://arxiv.org/abs/2404.10873v1)
16. Alireza Salehi Golsefidy and Srivatsa Srinivas. Random walk on group extensions. Trans. Amer. Math. Soc. 378 (2025), 2363–2428. [doi:10.1090/tran/9309](https://doi.org/10.1090/tran/9309)
17. Weikun He and Nicolas de Saxcé. Semisimple random walks on the torus. Ergodic Theory Dynam. Systems 45 (2025), 3090–3147. doi:10.1017/etds.2025.3. [arXiv:2204.11453v2](https://arxiv.org/abs/2204.11453v2)
18. Pratyush Sarkar. Generalization of Selberg's 3/16 theorem for geometrically finite thin subgroups of SO(n, 1). Preprint, 2026. [arXiv:2606.18674v1](https://arxiv.org/abs/2606.18674v1)
19. Oren Becker and Emmanuel Breuillard. Uniform expansion in finite groups of Lie type. Preprint, 2026. [arXiv:2608.00755v1](https://arxiv.org/abs/2608.00755v1)
20. Srivatsa Srinivas. Research Statement. Undated, about late 2024, on the author's website. [PDF](https://srivatsasrinivasmath.github.io/documents/research_statement.pdf)
21. Srivatsa Srinivas. Random Walks on SL_2(F_p) × SL_2(F_p). Slides of a talk at the UCSD CS Theory Seminar, 2 December 2024. [PDF](https://srivatsasrinivasmath.github.io/documents/talk_Dec_2_2024.pdf)
22. Srivatsa Srinivas. Random Walks on Group Extensions. Slides of a thesis defense at UCSD, 12 June 2025. [PDF](https://srivatsasrinivasmath.github.io/documents/defense.pdf)
23. Peter Sarnak and Xiaoxi Xue. Bounds for multiplicities of automorphic representations. Duke Math. J. 64 (1991), 207–227. [doi:10.1215/S0012-7094-91-06410-0](https://doi.org/10.1215/S0012-7094-91-06410-0)
24. Terence Tao. Product set estimates for non-commutative groups. Combinatorica 28 (2008), 547–594. doi:10.1007/s00493-008-2271-7. [arXiv:math/0601431](https://arxiv.org/abs/math/0601431)
25. Menny Aka, Emmanuel Breuillard, Lior Rosenzweig and Nicolas de Saxcé. Diophantine properties of nilpotent Lie groups. Compos. Math. 151 (2015), 1157–1188. doi:10.1112/S0010437X14007854. [arXiv:1307.1489v2](https://arxiv.org/abs/1307.1489v2)
26. Edward Formanek. Central polynomials for matrix rings. J. Algebra 23 (1972), 129–132. [doi:10.1016/0021-8693(72)90050-6](https://doi.org/10.1016/0021-8693(72)90050-6)
27. Yu. P. Razmyslov. On a problem of Kaplansky. Math. USSR-Izv. 7 (1973), 479–496. doi:10.1070/IM1973v007n03ABEH001952. [Math-Net.Ru](https://www.mathnet.ru/eng/im2275)
28. Madhav V. Nori. On subgroups of GL_n(F_p). Invent. Math. 88 (1987), 257–275. [doi:10.1007/BF01388909](https://doi.org/10.1007/BF01388909)
29. Péter P. Varjú. Expansion in SL_d(O_K/I), I square-free. J. Eur. Math. Soc. 14 (2012), 273–305. [doi:10.4171/JEMS/302](https://doi.org/10.4171/JEMS/302)
30. W. T. Gowers. Quasirandom groups. Combin. Probab. Comput. 17 (2008), 363–387. [doi:10.1017/S0963548307008826](https://doi.org/10.1017/S0963548307008826)
31. Emmanuel Breuillard, Ben Green and Terence Tao. Approximate subgroups of linear groups. Geom. Funct. Anal. 21 (2011), 774–819. doi:10.1007/s00039-011-0122-y. [arXiv:1005.1881](https://arxiv.org/abs/1005.1881)
32. Michael J. Larsen and Richard Pink. Finite subgroups of algebraic groups. J. Amer. Math. Soc. 24 (2011), 1105–1158. [doi:10.1090/S0894-0347-2011-00695-4](https://doi.org/10.1090/S0894-0347-2011-00695-4)
33. Sean Eberhard, Brendan Murphy, László Pyber and Endre Szabó. Growth in linear groups. Duke Math. J. 174 (2025), 403–448. doi:10.1215/00127094-2024-0031. [arXiv:2107.06674](https://arxiv.org/abs/2107.06674)
34. Miklós Abért and Gábor Elek. Dynamical properties of profinite actions. Ergodic Theory Dynam. Systems 32 (2012), 1805–1835. doi:10.1017/S0143385711000654. [arXiv:1005.3188](https://arxiv.org/abs/1005.3188)
35. Harry Furstenberg. A note on Borel's density theorem. Proc. Amer. Math. Soc. 55 (1976), 209–212. [doi:10.1090/S0002-9939-1976-0422497-X](https://doi.org/10.1090/S0002-9939-1976-0422497-X)
36. L. Ye. Thresholds and Arithmetic in Finite Weighted Averaging. Collection of preprints on Zenodo, 16 December 2026. [doi:10.5281/zenodo.25295235](https://doi.org/10.5281/zenodo.25295235)

Where an arXiv version is linked, numbering refers to it. For [9; 16] it refers to the published version.
