# A power saving for the thin part of congruence arithmetic locally symmetric spaces

A Lean 4 proof of the conjecture of Frączyk, Hurtado and Raimbault for irreducible lattices: in a fixed semisimple Lie group, the thin part of radius $\beta\log V$ of an irreducible congruence arithmetic locally symmetric space of volume $V$ has volume at most $V^{1-\alpha}$.

## Abstract

Let $G$ be a connected adjoint semisimple Lie group without compact factors, $K$ a maximal compact subgroup and $X=G/K$ its symmetric space, with Haar measure normalized through the compact dual as in [1, §2.3] and with a fixed $G$-invariant Riemannian metric. For a lattice $\Gamma\subset G$ put $M=\Gamma\backslash X$ and $V=\operatorname{vol}(M)$. The $R$-thin part $M_{\le R}$ is the set of points $\Gamma x$ such that $d(x,\gamma x)\le 2R$ for some $\gamma\ne1$ in $\Gamma$. We prove that there are $\alpha,\beta,V_0>0$, depending only on $G$ and the metric, such that every irreducible congruence arithmetic lattice $\Gamma\subset G$ with $V\ge V_0$ satisfies

$$\operatorname{vol}(M_{\le\beta\log V})\le V^{1-\alpha}.$$

Torsion is allowed, $\Gamma$ may be uniform or nonuniform, and the degree of the trace field is unrestricted.

Mikołaj Frączyk, Sebastian Hurtado and Jean Raimbault stated this bound as Conjecture 1.1 in February 2022, in the first version of [2], and again in February 2026 as Conjecture 1.1 of [1], where they call it "the best possible quantitative refinement" of their Theorem A. That theorem gives qualitative Benjamini–Schramm convergence: for each fixed $R$ the volume of $M_{\le R}$ is $o(V)$. They describe their own quantitative results as "much weaker (in different ways each) than what would be needed to address this conjecture" [1, §1.3.1]. Frączyk had conjectured a power saving at each fixed radius in 2016 (Conjecture 1.5 of arXiv:1612.05354v1, the first version of [3]), and Raimbault listed the bound in 2022 as future work needing new ideas [4, p. 18]. A bound of the same shape was known for congruence subgroups of one fixed cocompact lattice [5, Theorem 1.12]. Across commensurability classes the known savings held at a fixed radius in some families of type $A_1$ [8] or at a radius linear in the degree of the trace field [3, Theorem 3; 2, Theorem D].

The proof has three parts. An effective reduction, driven by a uniform spectral gap obtained from a contracting random walk, bounds the volume of the thin part by the volume of the points at which short elements of $\Gamma$ span a full matrix algebra, up to an exponentially small error. When the degree of the trace field is large compared with $\log V$, an analogue of the known degree bound applies. Otherwise an arithmetic estimate counts the orbits of short spanning families. The number of orbits inside one class of the normalizer saves a power of the index of $\Gamma$ in that normalizer, and a lower bound for the covolume, read off from one torus packet or, in dimension three, from integral quaternions, converts this into a power saving in $V$. The argument uses neither the adelic trace formula nor Prasad's volume formula. [PROOF.md](PROOF.md) describes it.

Every step is proved in Lean, and the theorem assumes no result from the literature. The development includes the theorem of Borel and Harish-Chandra on finiteness of covolume, taken from a public Lean development, Borel's density theorem, a height gap through almost laws, a form of strong approximation modulo large primes, Frączyk's character bound, and a comparison of residues of Dedekind zeta functions by the derivative determinant method.

## Question and result

| Question | Statement proved | Lean name |
|---|---|---|
| **Frączyk, Hurtado and Raimbault** [1], Conjecture 1.1, §1.3.1, p. 6: "Let $G$ be a semisimple Lie group. There exists $\alpha,\beta>0$ such that for any congruence arithmetic lattice $\Gamma$ in $G$ and $M=\Gamma\backslash X$ the following holds $\operatorname{vol}(M_{\le\beta\log\operatorname{vol}(M)})\le\operatorname{vol}(M)^{1-\alpha}$." First stated in arXiv:2202.13619v1, Conjecture 1.1, §1.5.1, p. 9. | The same inequality for every irreducible congruence arithmetic lattice of covolume at least $V_0$ in a connected adjoint semisimple Lie group without compact factors. | `ThinPart.power_saving_thin_part` |

`Challenge.lean` states one theorem:

```lean
theorem power_saving_thin_part :
    ∀ (n : ℕ) (c : Bracket n ℝ), IsAdmissible c →
    ∀ K : Subgroup (AdjointGroup c), IsMaxCompact K →
    ∀ μ : Measure (AdjointGroup c), IsNormalizedHaar c μ →
    ∀ Q : Mat n ℝ, IsInvMetric c K Q → IsNormalizedMetric c K μ Q →
    ∃ α β V₀ : ℝ, 0 < α ∧ 0 < β ∧ 0 < V₀ ∧
      ∀ Γ : Subgroup (AdjointGroup c), ContainsCongruenceSubgroup c Γ →
      DiscreteTopology Γ →
      ∀ F : Set (AdjointGroup c), IsFundamentalDomain Γ F μ → μ F ≠ ∞ →
        V₀ ≤ (μ F).toReal →
        μ (F ∩ thinPart c K Q Γ (β * Real.log (μ F).toReal)) ≤
          ENNReal.ofReal ((μ F).toReal ^ (1 - α))
```

`lake comparator` matches the proof in `Solution.lean` against this statement and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`.

### The formal statement

`Challenge.lean` contains every definition the statement needs and imports only Mathlib. The proof uses the same definitions from `ThinPart/Definitions.lean`.

- A Lie algebra is given by its structure constants. `IsAdmissible c` says that $c$ defines a nonzero real semisimple Lie algebra, by Cartan's criterion, with no nonzero ideal on which the Killing form is negative definite. `AdjointGroup c` is the identity component of its automorphism group.
- `IsNormalizedHaar c μ` says that $\mu$ is the Haar measure defined by the complex volume form that gives mass one to the adjoint group of a compact real form.
- `IsInvMetric` describes a $G$-invariant Riemannian metric by a $K$-invariant inner product on $\mathfrak g/\mathfrak k$, and `dist` is the infimum of the lengths of $C^1$ paths. `thinPart` is the preimage in $G$ of $M_{\le R}$.
- `ContainsCongruenceSubgroup c Γ` asks for an absolutely simple Lie algebra $\mathfrak g_k$ over a number field $k$, an identification of $\mathfrak g_k\otimes_{\mathbb Q}\mathbb R$ with $\mathfrak g$ times a compact algebra, and a faithful $k$-rational representation of $\mathfrak g_k$ defining a central cover $H$, such that $\Gamma$ contains the image of a principal congruence subgroup of $H(k)$. Absolute simplicity encodes irreducibility. Together with discreteness and finite covolume this defines the irreducible congruence arithmetic lattices.
- Volumes are measured on a fundamental domain $F$ of $\Gamma$ in $G$.

## Prior work

| Result | Source |
|---|---|
| $\operatorname{vol}(M_{<R})\le e^{cR}V^{1-\mu}$ for congruence subgroups of one fixed cocompact arithmetic lattice, with $c,\mu$ depending on that lattice. | Abért, Bergeron, Biringer, Gelander, Nikolov, Raimbault and Samet [5, Theorem 1.12] |
| $\operatorname{vol}(M_{\le\varepsilon\log V})\le V^{1-\delta}$ for torsion-free congruence covers of one fixed Bianchi orbifold. | Raimbault [7, Theorem 3.1 and §3.1.1] |
| A power saving at each fixed radius for some families of type $A_1$ with quadratic or cubic trace field, without explicit dependence on the radius. | Raimbault [8, Theorems A, C and D] |
| For torsion-free congruence arithmetic lattices in $\mathrm{PGL}_2(\mathbb R)$ and $\mathrm{PGL}_2(\mathbb C)$, at radius $C+\eta[k:\mathbb Q]$, the thin part has volume $\ll V^{11/12}\Delta_k^{-4/9}$. | Frączyk [3, Theorem 3] |
| $\operatorname{vol}(M_{\le\eta[k:\mathbb Q]})\le Ve^{-c[k:\mathbb Q]}$ for irreducible arithmetic lattices in every $G$. | Frączyk, Hurtado and Raimbault [2, Theorem D] |
| Qualitative Benjamini–Schramm convergence for congruence arithmetic lattices in every $G$, and a bound for a partial trace at fixed degree of the trace field. The reduction to regular elements "does not give an effective bound". | Frączyk, Hurtado and Raimbault [1, Theorems A and 5.6] |
| A reduction through invariant random subgroups for Shimura curves and arithmetic three-orbifolds, which gives no rate. | Frączyk and Raimbault [9] |
| A height gap of order $\log V/[k:\mathbb Q]^2$ in products of $\mathrm{PGL}_2$, and qualitative convergence. | Belolipetsky and Hurtado [10, Theorems 1.1 and 6.1] |
| A rate $O((\log^*V)^{-1/8})$ at fixed radius for all lattices in a simple higher rank group. The authors remark that "under number-theoretic assumptions" one could expect "a single logarithm of the covolume". | Gekhtman, Machado, Solan and Yifrach [11, Theorem 1.2] |
| An approximation of open subgroups of $p$-adic groups by congruence subgroups, for the study of congruence towers. | Finis and Lapid [6] |
| Density bounds for multiplicities across families of quaternion lattices of bounded degree. | Frączyk, Harcos, Maga and Milićević [12] |

The first version of [2] remarked that the conjecture was proved for $\mathrm{PGL}_2(\mathbb C)$ and $\mathrm{PGL}_2(\mathbb R)$ in [3]. That paper treats a radius linear in $[k:\mathbb Q]$, and [1, §1.3.1] corrects the remark.

## What is new and what was known

**New.** To our knowledge, no proof of the power saving at a radius proportional to $\log V$, with one pair of constants for all commensurability classes and all degrees of the trace field in a given $G$, was public before this one. This repository is the first public presentation of the result and of its method. The following parts of the method also appear to be new:

- an effective reduction to points at which short elements span a full algebra, obtained from a contracting random walk on Plücker vectors;
- an arithmetic bound $e^{C(R+[k:\mathbb Q])}V^{1-\alpha_0}$, uniform in degree and level, obtained by counting orbits of short spanning families in place of the trace formula;
- a graded bound for the number of cosets fixed by such a family in deep congruence levels;
- a lower bound for the covolume obtained from one torus packet, with class numbers and regulators of Galois lattices compared through a balanced product of residues, or in dimension three from integral quaternions.

**Known.** The cases listed under prior work were known. The definitions of the measure, the thin part and congruence lattices follow [1, §§2.3–2.5]. The following ingredients are known and are proved again in Lean, in the form needed here:

- The growth of volumes under a uniform spectral gap [2, Theorem 4.1 and Lemma 4.2]. The gap itself is obtained here from a contracting walk. For a related uniform gap see [13].
- The bound in large degree [2, Theorem D], proved here for congruence lattices through almost laws in compact groups, after Thom [22], and the height gap that Chen, Hurtado and Lee derive from them [23].
- The character method for counting fixed cosets and the character bound of Frączyk [3, §§5.1 and 5.3], together with a weak form of the lower bounds of Landazuri and Seitz for character degrees [24].
- Finiteness of the covolume of arithmetic groups [14], Borel's density theorem [15], and the argument of Ramanathan [16], as given by Borel [17, Theorem 5], that a group containing a finite index subgroup preserving a lattice has integral traces.
- Self-adjoint coordinates for a semisimple Lie algebra, after Mostow [18], obtained by minimizing the norm of the structure constants after Kempf and Ness [19] and Lauret [20].
- Positivity of the top Lyapunov exponent [21], in the elementary form of a contracting negative moment.
- Strong approximation modulo large primes, in the spirit of Nori [34], and for quaternion algebras after Platonov [35]. The quaternion modules also prove facts from Voight [36], Milne [37] and Serre [38].

The comparison of residues of Dedekind zeta functions rests on the derivative determinant of Green [25], the auxiliary inert prime suggested by Pratt in the comments on Tao's blog [26], and the finite-field proof of nonvanishing of van Dijk [27]. The code follows the note [28], which also builds on a comment of Silberman in the same thread. These attributions are taken from Murphy's repository [31]. Kominers extended the method to Galois extensions of $\mathbb Q$ [29], and Banks observed that it also runs over a general base field [30, Remark 7.1]; these two attributions are taken from [30]. Character tables, Artin induction and the density of primes in ideal classes come from the TauCeti library.

**The earlier written proof.** The formalization started from an unpublished written proof by an AI agent, which kept the same three-part plan and used a different arithmetic argument. That argument followed the adelic setup and class count of [1] and the adelic trace strategy of [3]. It used the volume formula of Prasad [39], the bounds on volumes and indices of Borel and Prasad [40], Margulis and Rohlfs [41] and Belolipetsky and Emery [42], the torus volumes of Ullmo and Yafaev [43], and Stark's analysis of exceptional zeros [32]; compare [33]. The Lean proof uses none of these results, apart from the normalization of Haar measure that [1] takes from [39]. The consequences for multiplicities listed under Scope apply the argument of [1, §8.3] with the trace inequality of DeGeorge and Wallach [44, §3.2], known here through [3, §10.2] and [5, §6.10], and the asymptotics of matrix coefficients of Knop, Krötz and Schlichtkrull [46]. Savin [45, Main Theorem] had extended the limit formula of DeGeorge and Wallach to cusp forms along towers of congruence subgroups.

**Earlier work from the same proof search.** Two earlier Lean developments, produced by AI agents in the same proof search, contribute auxiliary code for classical facts. From [48] come modules on quaternion algebras, strong approximation and the Hasse norm theorem, parts of two modules on class numbers and archimedean absolute values, and an adaptation of the determinant method. From [49] come modules on truncated power series and the Baker–Campbell–Hausdorff formula, and parts of modules on ultraproducts, root groups, Hankel determinants and generation over finite fields. Two auxiliary modules on classical facts about nilpotent exponentials, sl₂ triples and filtered matrices (`ThinPart/LieArith/CvExp.lean` and `CvFilt.lean`) come from an unpublished Lean development written by AI agents in the same proof search. Section 9 of [PROOF.md](PROOF.md) lists the files.

## Novelty search

To our knowledge, no proof or disproof of this statement was public before this one. An AI agent searched the literature on 31 December 2026 (UTC) with about 440 queries and lookups, and a second search on 2 January 2027 (UTC) made about 380. They covered arXiv, including full-text search and the listings of the authors in the area; citing works in OpenAlex and Semantic Scholar; World Research State, Diderot, rStation, Zenodo, Hexagon, the Palomar registry, alphaXiv, aiXiv, HAL, DataCite, Left to Solve and LiuXiv; MathOverflow; more than 260 repositories of AI-produced proofs; GitHub code, issues and repositories; the homepages of Frączyk, Hurtado, Raimbault, Belolipetsky, Gekhtman, Machado, Solan, Yifrach and others; and the general web. A shorter search later on 2 January 2027 checked arXiv, GitHub, recent preprints and the repositories of AI-produced proofs, and found no new versions of the closest papers and no new claim.

The search cannot exclude unpublished or private work. The homepage of Finis could not be reached, and the pages of Hurtado, Belolipetsky and Gekhtman were out of date, so their arXiv listings stood in. [2] was read in its arXiv versions. Two older papers on multiplicities, by Sarnak and Xue and the second paper of DeGeorge and Wallach, and [44] were seen only through later descriptions. [11] is titled as a first part and announces further applications, none of which was public. In the last search only the top results of broad queries were read, and its index of recent preprints mostly covers entries since 20 December 2026.

## Scope

- **Proved in Lean:** Theorem 1.1 of the written proof, the power saving $\operatorname{vol}(M_{\le\beta\log V})\le V^{1-\alpha}$ for the volume of the thin part of irreducible congruence arithmetic locally symmetric spaces (the Frączyk–Hurtado–Raimbault conjecture for irreducible lattices), proved as `ThinPart.power_saving_thin_part`. The Lean proof follows a different route from Sections 2–7 of the written proof: it keeps the same three-part plan (effective reduction, bound in large degree, arithmetic bound) and replaces the adelic trace formula and Prasad's volume formula by counts of orbits of short spanning families.
- **On paper only:** Corollary 1.2 (the same bound in real rank at least 2 for irreducible lattices with a small congruence kernel, including the cases resting on the Margulis–Platonov conjecture); Corollary 7.2 (bounds for multiplicities of a fixed non-square-integrable irreducible unitary representation in $L^2(\Gamma\backslash G)$ for cocompact $\Gamma$, and the deduced Betti number bounds); the remark after Theorem 1.1 that only finitely many classes have covolume below $V_0$ and that they can be included after rescaling the measure; the intermediate results of the written proof in the form stated there, namely Proposition 2.6 (uniform spectral gap), Theorem 2.8 (effective reduction to good elements for every lattice contained in $\mathbf G(k)$, congruence or not), Corollary 2.9 (the known degree bound for all cocompact irreducible arithmetic lattices), Lemma 4.1 (upper bounds for Artin $L$-values uniform in the degree) and Propositions 5.5, 6.4 and 7.1 (orbital integral and partial trace bounds). Lean proves analogues of Theorem 2.8, Corollary 2.9, Lemma 4.1 and Proposition 7.1 in its own terms for congruence lattices.

### Limits

- The theorem concerns irreducible congruence arithmetic lattices in one fixed group $G$.
- The constants $\alpha$, $\beta$ and $V_0$ are not computed, and the values of $\alpha$ and $\beta$ that the proof gives are small.
- The remaining supporting lemmas of Sections 2–6 of the written proof also stay outside Lean in the form stated there.
- The consequences left on paper have limits of their own. The multiplicity and Betti number bounds hold for cocompact lattices only, the former for one fixed representation and the latter outside the middle degree $\tfrac12\dim X$. Beyond congruence lattices the bound needs a small congruence kernel. A central kernel is dual to the metaplectic kernel, and so has order polynomial in the degree, when the Margulis–Platonov conjecture holds [47, Theorems 2(1) and 3].

### Differences in form from the sources

- **Irreducibility.** The printed conjecture omits irreducibility. It is needed, because for products $\Gamma_1\times\Gamma_2$ with $\Gamma_1$ fixed a positive proportion of the volume stays thin; compare [8, §1.1.2]. [1] states the hypothesis in Theorem B and Lemmas 5.8 and 5.11, and [2] in Theorem D.
- **Threshold.** The inequality is asserted for $V\ge V_0$. Some threshold is implicit in the conjecture, since the inequality cannot hold for $V\le1$.
- **Group.** $G$ is a connected adjoint group without compact factors, as in [1, §3] and [2, §2.1].
- **Measure.** The compact dual is taken in adjoint form, which changes volumes by a factor depending only on $G$. Volumes are computed on a fundamental domain in $G$; with $K$ of mass one they agree with volumes on $\Gamma\backslash X$.
- **Metric.** [1, §2.4] scales the metric so that its volume agrees with the quotient measure. The condition `IsNormalizedMetric` asks for the density $\nu(K)$ where that normalization asks for $1/\nu(K)$. Since the basis of the Lie algebra of $K$ is free, every invariant metric satisfies it, including every correctly normalized one. The proof does not use the condition, and the constants are chosen after the metric.
- **Thin part.** The radius is measured by $d(x,\gamma x)\le2R$, as in the formula with $B(2R)$ in [1, §2.4.2]. Another formula there has $R/2$; a fixed factor only rescales $\beta$.
- **Congruence lattices.** A lattice contains the image of a principal congruence subgroup of any central cover defined by a faithful representation. This includes the adjoint group of [1, §2.5] and the simply connected group of [1, §5]. Commensurability follows from discreteness and is proved in Lean.

`ThinPart/Sanity.lean` checks some of these definitions: $\mathfrak{sl}_2(\mathbb R)$ is admissible and $\mathfrak{so}_3$ is not (`Sanity.sl2_admissible`, `Sanity.so3_not_admissible`); the data of `ContainsCongruenceSubgroup` exist for $\mathrm{PSL}_2(\mathbb R)$ and a unipotent translation lies in the congruence subgroup (`Sanity.sl2_contains`, `Sanity.uni_mem`); the distance is left invariant (`Sanity.d_mul`); and the thin part agrees with the description by balls, contains the singular locus and descends to the quotient (`Sanity.thin_iff_ball`, `Sanity.fixed_mem_thin`, `Sanity.mul_mem_thin`).

## Layout

| Path | Content |
|---|---|
| `Challenge.lean` | The definitions and the statement, importing only Mathlib. |
| `Solution.lean` | The same theorem, proved from `ThinPart/`. |
| `comparator-thin-part-power-saving.json` | Configuration for `lake comparator`. |
| `ThinPart/Definitions.lean` | The definitions used in the statement. |
| `ThinPart/Shared/` | Intermediate statements and the assembly of the proof; strong approximation (`Exp/`), the transfer between covers (`Tr/`), the torus packet (`Tor/`, `Tm/`), residues of zeta functions (`Res/`) and their continuation (`Zf/`). |
| `ThinPart/GapTheory/` | The contracting walk, the uniform gap, the reduction, the bound in large degree, the filtration of the cover and the covolume bound in dimension three. |
| `ThinPart/LieArith/` | Rationality and commensurability, counting of spanning families, anisotropic tori and the model of the simply connected cover. |
| `ThinPart/LevelTheory/` | The level bound: fixed cosets along congruence filtrations, characters and transfer through ultraproducts. |
| `ThinPart/OrbitGeom/` | Distances and volumes, orbits of spanning families, archimedean places, and class numbers and regulators of Galois lattices. |
| `ThinPart/WeightModel/` | A canonical model of the fundamental representations and the choice of an isotropic torus. |
| `ThinPart/BorelHarishChandra/` | The theorem of Borel and Harish-Chandra, copied from openai/math. |
| `ThinPart/Quaternion/` | Quaternion algebras, strong approximation and the Hasse norm theorem. |
| `ThinPart/Library.lean`, `ThinPart/LibraryAll.lean` | Collected imports from Mathlib and TauCeti. |
| `ThinPart/Sanity.lean` | Checks on the meaning of the definitions; outside the compared target. |
| `TauCeti/` | Modules of the TauCeti library used by the proof. |
| `PROOF.md` | Account of the proof. |
| `formalization.yaml` | Metadata on provenance, automation and review. |
| `scripts/verify.sh` | Build and verification script. |
| `.github/workflows/` | Automatic rebuild, and a Palomar preflight. |

### Reading notes

- Declarations mostly live in namespaces named after their folders. The folder `ThinPart/Quaternion/` uses `GapTheory.QF` and `ThinPart/BorelHarishChandra/` keeps the original `OAI` namespaces.
- Intermediate statements are propositions whose names end in `C`, often called contracts in the comments. Every contract that the main theorem uses is proved. The contracts `ExcessC`, `LevelC`, `IndexC` and `CovolC` in `ThinPart/Shared/Split.lean` belong to an earlier plan and are unused, as are the lemmas in `ThinPart/Shared/Glue.lean` that take them as hypotheses.
- Numbered lemmas, propositions, theorems and corollaries in comments, and "the written proof", refer to the unpublished written proof from which this was formalized.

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

The script confirms that all dependencies are at their pinned commits and ends with `VERIFIED`. The proof has about 135,000 lines in about 800 modules, besides about 1,900 modules of TauCeti. Building and verifying take considerable time and memory; exporting the proof may need a raised `vm.max_map_count`.

## AI disclosure and review

The proof and the formalization were produced autonomously by AI agents running on Grok, in a multi-agent proof search set up by Brandon Barker. On 30 December 2026 one AI agent found the proof and wrote it up. A team of six AI agents then wrote the Lean proof, replacing the arithmetic part of that argument by the route described in [PROOF.md](PROOF.md).

Further AI agents, running on Grok, packaged this repository on 2 January 2027. They split the proof into modules in a new folder and renamed namespaces, added module headers, made small edits needed for that conversion, assembled the sanity checks and wrote the documentation. No human mathematical contribution is claimed.

Separate AI reviewers checked fidelity to the sources and novelty. Five independent AI auditors each examined one of fidelity, vacuity, soundness, generality and style, and all accepted the proof on 2 January 2027. They audited the proof in its original form, before packaging. On 2 January 2027 two further AI agents checked this repository's citations, provenance and metadata against the sources. **No human expert has reviewed this work.**

## License

Copyright 2026 Brandon Barker. Apache License 2.0; see [LICENSE](LICENSE). Code taken from others keeps its notices, and each file concerned names its original and the changes made.

- `ThinPart/BorelHarishChandra/` is copied from `lean/OAI/NumberTheory/ArithmeticGroups/Lattices` in [openai/math](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185), Apache License 2.0. Import paths were renamed and proofs adapted to Lean v4.36.0 where needed.
- `ThinPart/Shared/Zf/` is copied from `lean/PolynomialFactoring/Zeta` in the note `notes/000182-polynomial-factoring-under-grh` of [anthropics/crypto-notes](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9), written by Claude, copyright 2026 Anthropic PBC. The original is dual-licensed under the MIT License or CC0 1.0, and each file carries the MIT notice. Module and namespace names were changed and notation was expanded.
- `ThinPart/Shared/Res/Dt.lean`, `DtNum.lean` and `Det.lean` are adapted from Peter W. Murphy, *The Boundaries of Class* [31], Apache License 2.0.
- Two lemmas in `ThinPart/LevelTheory/Count.lean` and parts of `ThinPart/GapTheory/UnitaryLaw.lean` are copied or adapted from [constantterm/gln](https://github.com/constantterm/gln), Apache License 2.0.
- One proof in `ThinPart/LieArith/Reg.lean` is copied from Johan Commelin's `Mathlib/Algebra/Lie/CartanExists.lean`, copyright 2024 Johan Commelin, Apache License 2.0.
- The code from [48] and [49] is under the same license.

The modules in `TauCeti/` keep their own copyright notices; see the next section.

## Tau Ceti library

The folder `TauCeti/` holds the modules of the [Tau Ceti library](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) that this proof imports, taken from commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` with their module names unchanged. They are the work of the Tau Ceti contributors and of the other copyright holders named in each file's header, which is kept as published. They are distributed under the Apache License 2.0; its text is in `LICENSE`. One file, `TauCeti/NumberTheory/ClassFieldTheory/Brauer/MaximalUnramified.lean`, is modified: the proof of one step in the private theorem `exists_relBrInfl_eq_layerInv_eq` was replaced on 2027-01-01, following a suggestion in Tau Ceti issue 75050, so that Lean's kernel can check the proof again from an export. That file carries a modification notice. No statement or definition was changed, and every other file is unmodified. The Tau Ceti project has not reviewed or endorsed this repository.

## References

Numbering of cited results follows the arXiv versions where one is given.

1. Mikołaj Frączyk, Sebastian Hurtado and Jean Raimbault. Benjamini–Schramm convergence of arithmetic locally symmetric spaces. 2026. [arXiv:2602.01784v1](https://arxiv.org/abs/2602.01784v1)
2. Mikołaj Frączyk, Sebastian Hurtado and Jean Raimbault. Topological complexity of arithmetic locally symmetric spaces. Invent. Math. 244 (2026), 143–164. [doi:10.1007/s00222-025-01394-1](https://doi.org/10.1007/s00222-025-01394-1), [arXiv:2202.13619v2](https://arxiv.org/abs/2202.13619v2)
3. Mikołaj Frączyk. Strong limit multiplicity for arithmetic hyperbolic surfaces and 3-manifolds. Invent. Math. 224 (2021), 917–985. [doi:10.1007/s00222-020-01021-1](https://doi.org/10.1007/s00222-020-01021-1), [arXiv:1612.05354v3](https://arxiv.org/abs/1612.05354v3)
4. Jean Raimbault. Paysage des variétés hyperboliques. Habilitation thesis, Aix-Marseille Université, 2022. [author's site](https://www.i2m.univ-amu.fr/perso/jean.raimbault/papiers/HDR.pdf)
5. Miklós Abért, Nicolas Bergeron, Ian Biringer, Tsachik Gelander, Nikolay Nikolov, Jean Raimbault and Iddo Samet. On the growth of L²-invariants for sequences of lattices in Lie groups. Ann. of Math. 185 (2017), 711–790. [doi:10.4007/annals.2017.185.3.1](https://doi.org/10.4007/annals.2017.185.3.1), [arXiv:1210.2961v4](https://arxiv.org/abs/1210.2961v4)
6. Tobias Finis and Erez Lapid. An approximation principle for congruence subgroups. J. Eur. Math. Soc. 20 (2018), 1075–1138. [doi:10.4171/JEMS/783](https://doi.org/10.4171/JEMS/783), [arXiv:1308.3604v4](https://arxiv.org/abs/1308.3604v4)
7. Jean Raimbault. Analytic, Reidemeister and homological torsion for congruence three-manifolds. 2013. [arXiv:1307.2845v2](https://arxiv.org/abs/1307.2845v2)
8. Jean Raimbault. On the convergence of arithmetic orbifolds. Ann. Inst. Fourier 67 (2017), 2547–2596. [doi:10.5802/aif.3143](https://doi.org/10.5802/aif.3143), [arXiv:1311.5375v2](https://arxiv.org/abs/1311.5375v2)
9. Mikołaj Frączyk and Jean Raimbault. Betti numbers of Shimura curves and arithmetic three-orbifolds. Algebra Number Theory 13 (2019), 2359–2382. [doi:10.2140/ant.2019.13.2359](https://doi.org/10.2140/ant.2019.13.2359), [arXiv:1810.10515v1](https://arxiv.org/abs/1810.10515v1)
10. Mikhail Belolipetsky and Sebastian Hurtado. A strong height gap theorem for PGL₂. 2025. [arXiv:2507.22266v1](https://arxiv.org/abs/2507.22266v1)
11. Ilya Gekhtman, Simon Machado, Omri Solan and Yuval Yifrach. Applications of almost stationarity I: quantitative growth of injectivity radius and Stück–Zimmer theorem. 2026. [arXiv:2608.01382v2](https://arxiv.org/abs/2608.01382v2)
12. Mikołaj Frączyk, Gergely Harcos, Péter Maga and Djordje Milićević. The density hypothesis for horizontal families of lattices. Amer. J. Math. 146 (2024), 107–160. [doi:10.1353/ajm.2024.a917540](https://doi.org/10.1353/ajm.2024.a917540), [arXiv:2007.13961v1](https://arxiv.org/abs/2007.13961v1)
13. Aleksander Skenderi. Zariski density of discrete subgroups via critical exponents and unitary representations. 2026. [arXiv:2608.04966v1](https://arxiv.org/abs/2608.04966v1)
14. Armand Borel and Harish-Chandra. Arithmetic subgroups of algebraic groups. Ann. of Math. 75 (1962), 485–535. [doi:10.2307/1970210](https://doi.org/10.2307/1970210)
15. Armand Borel. Density properties for certain subgroups of semi-simple groups without compact components. Ann. of Math. 72 (1960), 179–188. [doi:10.2307/1970150](https://doi.org/10.2307/1970150)
16. K. G. Ramanathan. Discontinuous groups II. Nachr. Akad. Wiss. Göttingen Math.-Phys. Kl. (1964), 145–164.
17. Armand Borel. Density and maximality of arithmetic subgroups. J. reine angew. Math. 224 (1966), 78–89. [doi:10.1515/crll.1966.224.78](https://doi.org/10.1515/crll.1966.224.78), [GDZ](https://gdz.sub.uni-goettingen.de/download/pdf/PPN243919689_0224/LOG_0008.pdf)
18. G. D. Mostow. Self-adjoint groups. Ann. of Math. 62 (1955), 44–55. [doi:10.2307/2007099](https://doi.org/10.2307/2007099)
19. George Kempf and Linda Ness. The length of vectors in representation spaces. Algebraic geometry (Copenhagen 1978), Lecture Notes in Math. 732 (1979), 233–243. [doi:10.1007/BFb0066647](https://doi.org/10.1007/BFb0066647)
20. Jorge Lauret. On the moment map for the variety of Lie algebras. J. Funct. Anal. 202 (2003), 392–423. [doi:10.1016/S0022-1236(02)00108-8](https://doi.org/10.1016/S0022-1236%2802%2900108-8)
21. Hillel Furstenberg. Noncommuting random products. Trans. Amer. Math. Soc. 108 (1963), 377–428. [doi:10.1090/S0002-9947-1963-0163345-0](https://doi.org/10.1090/S0002-9947-1963-0163345-0)
22. Andreas Thom. Convergent sequences in discrete groups. Canad. Math. Bull. 56 (2013), 424–433. [doi:10.4153/CMB-2011-155-3](https://doi.org/10.4153/CMB-2011-155-3), [arXiv:1003.4093v3](https://arxiv.org/abs/1003.4093v3)
23. Lvzhou Chen, Sebastian Hurtado and Homin Lee. A height gap in GL_d(Q̄) and almost laws. Groups Geom. Dyn. 19 (2025), 899–912. [doi:10.4171/GGD/800](https://doi.org/10.4171/GGD/800), [arXiv:2110.15404v1](https://arxiv.org/abs/2110.15404v1)
24. Vicente Landazuri and Gary M. Seitz. On the minimal degrees of projective representations of the finite Chevalley groups. J. Algebra 32 (1974), 418–443. [doi:10.1016/0021-8693(74)90150-1](https://doi.org/10.1016/0021-8693%2874%2990150-1)
25. B. Green. On Landau–Siegel zeros. 2026. [hexagon:2610.00311v2](https://hexagonmath.org/2610.00311v2)
26. Terence Tao. An experimental AI-math challenge: using tenth discriminant bounds to explore arguments ruling out Siegel zeroes. Blog post and comments on What's new, 20 October 2026. [What's new](https://terrytao.wordpress.com/2026/10/20/an-experimental-ai-math-challenge-using-tenth-discriminant-bounds-to-explore-arguments-ruling-out-siegel-zeroes/)
27. R. van Dijk. A Frobenius determinant proof of the non-existence of Landau–Siegel zeros. 2026. [hexagon:2610.00409v1](https://hexagonmath.org/2610.00409v1)
28. An elementary determinant bound for the tenth discriminant. Note, 2026. [github.com/twinheterodox/tenth-discriminant](https://github.com/twinheterodox/tenth-discriminant)
29. Scott Kominers. Small algebraic integers and Frobenius prime sums. 2026. [hexagon:2610.00451](https://hexagonmath.org/2610.00451)
30. W. D. Banks. Landau–Siegel zeros over a base field and effective Brauer–Siegel. 2026. [arXiv:2610.31402v2](https://arxiv.org/abs/2610.31402v2)
31. Peter W. Murphy. The Boundaries of Class. 2026. [github.com/DrMurphyIsIn/boundaries-of-class](https://github.com/DrMurphyIsIn/boundaries-of-class/tree/d7d82c3656586778391f224a82ab222b1530b106)
32. H. M. Stark. Some effective cases of the Brauer–Siegel theorem. Invent. Math. 23 (1974), 135–152. [doi:10.1007/BF01405166](https://doi.org/10.1007/BF01405166)
33. Peter Jaehyun Cho, Robert J. Lemke Oliver and Asif Zaman. Effective Brauer–Siegel theorems for Artin L-functions. 2025. [arXiv:2510.02309](https://arxiv.org/abs/2510.02309)
34. Madhav V. Nori. On subgroups of GL_n(F_p). Invent. Math. 88 (1987), 257–275. [doi:10.1007/BF01388909](https://doi.org/10.1007/BF01388909)
35. V. P. Platonov. The problem of strong approximation and the Kneser–Tits conjecture for algebraic groups. Math. USSR-Izv. 3 (1969), 1139–1147. [doi:10.1070/IM1969v003n06ABEH000838](https://doi.org/10.1070/IM1969v003n06ABEH000838)
36. John Voight. Quaternion algebras. Graduate Texts in Mathematics 288, Springer, 2021. [doi:10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4)
37. J. S. Milne. Class Field Theory. Course notes, version 4.03. [jmilne.org](https://www.jmilne.org/math/CourseNotes/CFT.pdf)
38. Jean-Pierre Serre. Local Fields. Graduate Texts in Mathematics 67, Springer, 1979. [doi:10.1007/978-1-4757-5673-9](https://doi.org/10.1007/978-1-4757-5673-9)
39. Gopal Prasad. Volumes of S-arithmetic quotients of semi-simple groups. Publ. Math. IHÉS 69 (1989), 91–114. [doi:10.1007/BF02698841](https://doi.org/10.1007/BF02698841), [Numdam](https://www.numdam.org/item/PMIHES_1989__69__91_0/)
40. Armand Borel and Gopal Prasad. Finiteness theorems for discrete subgroups of bounded covolume in semi-simple groups. Publ. Math. IHÉS 69 (1989), 119–171. [doi:10.1007/BF02698843](https://doi.org/10.1007/BF02698843), [Numdam](https://www.numdam.org/item/PMIHES_1989__69__119_0/)
41. G. A. Margulis and J. Rohlfs. On the proportionality of covolumes of discrete subgroups. Math. Ann. 275 (1986), 197–205. [doi:10.1007/BF01458457](https://doi.org/10.1007/BF01458457), [GDZ](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0275/LOG_0037.pdf)
42. Mikhail Belolipetsky and Vincent Emery. On volumes of arithmetic quotients of PO(n,1)°, n odd. Proc. Lond. Math. Soc. 105 (2012), 541–570. [doi:10.1112/plms/pds009](https://doi.org/10.1112/plms/pds009), [arXiv:1001.4670v2](https://arxiv.org/abs/1001.4670v2)
43. Emmanuel Ullmo and Andrei Yafaev. Nombre de classes des tores de multiplication complexe et bornes inférieures pour les orbites galoisiennes de points spéciaux. Bull. Soc. Math. France 143 (2015), 197–228. [doi:10.24033/bsmf.2683](https://doi.org/10.24033/bsmf.2683), [arXiv:1209.0942v2](https://arxiv.org/abs/1209.0942v2)
44. David L. DeGeorge and Nolan R. Wallach. Limit formulas for multiplicities in L²(Γ\G). Ann. of Math. 107 (1978), 133–150. [doi:10.2307/1971140](https://doi.org/10.2307/1971140)
45. Gordan Savin. Limit multiplicities of cusp forms. Invent. Math. 95 (1989), 149–159. [doi:10.1007/BF01394147](https://doi.org/10.1007/BF01394147), [GDZ](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0095/LOG_0015.pdf)
46. Friedrich Knop, Bernhard Krötz and Henrik Schlichtkrull. The tempered spectrum of a real spherical space. Acta Math. 218 (2017), 319–383. [doi:10.4310/ACTA.2017.v218.n2.a3](https://doi.org/10.4310/ACTA.2017.v218.n2.a3), [arXiv:1509.03429v3](https://arxiv.org/abs/1509.03429v3)
47. Gopal Prasad and Andrei S. Rapinchuk. Developments on the congruence subgroup problem after the work of Bass, Milnor and Serre. Collected works of John Milnor V (2010), 307–325. [arXiv:0809.1622v2](https://arxiv.org/abs/0809.1622v2)
48. B. Barker. The congruence subgroup property for quaternion division algebras over number fields in S-rank at least two. Lean 4 project. [GitHub](https://github.com/ProjectBarks/proofs/tree/54d78f8210d5464d6b79b65cfadf8bf9d4a711d4)
49. B. Barker. The super-approximation conjecture over ℚ. Lean 4 project. [GitHub](https://github.com/ProjectBarks/proofs/tree/5c86eff0c78070ea96c291d2182620ced4f6a010)
