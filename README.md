# Finite-time blowup for wave maps from 3+1 dimensional Minkowski space into the hyperbolic plane

A Lean 4 proof of Krieger's conjecture that smooth initial data for wave maps from $\mathbb R^{1+3}$ into the hyperbolic plane can lead to breakdown in finite time.

## Abstract

Let $\mathbb H^2=\{Z=X+iY:Y>0\}$ be the hyperbolic plane with the metric $h=(dX^2+dY^2)/Y^2$ of curvature $-1$, and write $|V|_h=|V|/Y$ for the length of a tangent vector $V$ at $Z$. A smooth map $Z$ from Minkowski space $\mathbb R^{1+3}$ into $\mathbb H^2$ is a wave map if
$$
\Box Z=-\frac{i\,\partial Z\cdot\partial Z}{Y},\qquad \Box=-\partial_t^2+\Delta,\qquad \partial Z\cdot\partial Z=-(\partial_tZ)^2+\nabla Z\cdot\nabla Z.
$$
In components this is $\Box X=2\,\partial X\cdot\partial Y/Y$ and $\Box Y=(\partial Y\cdot\partial Y-\partial X\cdot\partial X)/Y$, the Euler–Lagrange equations of $\int|\partial Z|_h^2$.

In three space dimensions the equation is energy supercritical. Krieger proved that data of small critical norm $\dot H^{3/2}$ give global smooth solutions [Kri03]. In 2005 he conjectured that there are large smooth data whose wave map breaks down in finite time, noting that breakdown in $3+1$ dimensions was known "only for special targets [3] not including the hyperbolic plane" [Kri06, Section 1]. Twenty years later Glogić, Hofmanová and Luongo wrote that for targets of constant negative curvature "the existence of blowup remains a major open problem" [GHL25, Section 1.4].

The Lean theorem proves that there exist smooth radial Cauchy data $(Z_0,Z_1)$ at time $t=-1$ on $\mathbb R^3$, with $Z_0$ constant and $Z_1=0$ outside a ball, and a constant $g_0>0$, such that the corresponding wave map $Z$ is smooth on $[-1,0)\times\mathbb R^3$ and satisfies $|\partial_tZ(t,0)|_h=g_0/(-t)$. Every smooth wave map on $[-1,T)\times\mathbb R^3$ with the same data agrees with $Z$ for $t<\min(T,0)$, and no smooth wave map on $[-1,T)\times\mathbb R^3$ with $T>0$ has these data or extends $Z$. The maximal forward smooth lifespan therefore ends at $t=0$. Inside the backward light cone $|x|\le-t$ the solution has the form
$$
Z(t,x)=(-t)^w f\!\left(\frac{|x|}{-t}\right)
$$
for some $w>0$ and some $f:[0,1]\to\mathbb H^2$. Such a map is continuously self-similar up to an isometry: rescaling spacetime by $\ell>0$ is compensated by the isometry $Z\mapsto\ell^wZ$ of $\mathbb H^2$. This is the hyperbolic-class ansatz that Álvarez-Gaumé and Hatefi introduced for the Einstein–axion–dilaton system [AGH12].

The proof constructs one smooth profile $f$ whose imaginary part at the center is small compared with its real part. Near the center the profile equation is then close to the radial Gelfand equation in three dimensions, whose solutions spiral into an equilibrium with exponent $-\tfrac12+i\sqrt7/2$. Away from the center the profile is close to the explicit solution $Z=-t+ir$, which has $w=1$ and is singular on the axis. A change of $w$ away from $1$ excites, in the linearization about $-t+ir$, an oscillation with the same exponent. That the amplitude of this oscillation is nonzero follows by comparing a hypothetical solution regular at both ends with two explicit polynomial test functions. Solutions shot from the center and from the light cone are matched at an intermediate point by varying three parameters, and the Poincaré–Miranda theorem gives a match. Outside the light cone the solution is obtained from a global solver for the radial equation in characteristic form. Uniqueness follows from a weighted energy estimate. [PROOF.md](PROOF.md) gives the details.

The result concerns existence only. The written proof also gives a countable family of such profiles with large index, extensions to higher dimensions and to quotients of hyperbolic space, and data of arbitrarily small energy. These remain on paper.

## Question and result

The single compared theorem is `HyperbolicWaveMap.exists_finite_time_blowup`. The rows below the first name the auxiliary theorems in the namespace `WaveMapProof` that supply parts of it. Locations in [Kri06] refer to arXiv:math/0503048v1.

| Original question | Statement proved in Lean | Lean name |
|---|---|---|
| [Kri06, Section 1, p. 2], second conjecture: "Let $n=3$. There exist (large) smooth initial data $(x,y),(\partial_tx,\partial_ty):\mathbb R^3\times\{0\}\to\mathbb H^2\times T\mathbb H^2$, which lead to breakdown in finite time." | There are smooth radial Cauchy data at $t=-1$, constant and at rest outside a ball, whose wave map is smooth on $[-1,0)\times\mathbb R^3$ with speed $g_0/(-t)$ at the origin in the hyperbolic metric, is unique, and has no smooth continuation beyond $t=0$. | `HyperbolicWaveMap.exists_finite_time_blowup` |
| [GHL25, Section 1.4], on $d\ge3$: "For targets of constant negative curvature, on the other hand, the existence of blowup remains a major open problem." | The same theorem, for the target $\mathbb H^2$ of curvature $-1$ in $d=3$. | `HyperbolicWaveMap.exists_finite_time_blowup` |
| [Kri06, Section 1, p. 2]: data "which lead to breakdown in finite time". | Two smooth wave maps with the same Cauchy data agree, and no smooth wave map with the constructed data exists on $[-1,T)\times\mathbb R^3$ for any $T>0$. | `WaveUniq.unique`, `WaveUniq.no_wave_map_beyond` |
| [AGH12, (9)] and [AH20, (15)]: the hyperbolic-class ansatz $(-t)^wf(r/(-t))$, studied there numerically with gravity. | On Minkowski space there is a profile $f$ with $w>0$ that is smooth through the center and across the light cone. | `Fwd.matching`, `Frame.regularity` |

`lake comparator` matches the proof in `Solution.lean` against the statement in `Challenge.lean` and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Prior work

**The question.** In two space dimensions wave maps into $\mathbb H^2$ with smooth data of arbitrary size stay smooth for all time; see Sterbenz and Tataru [ST10, Corollary 1.4] and the series begun by Tao [Tao08]. In three dimensions Krieger proved global regularity for data small in $\dot H^{3/2}$ [Kri03]. Because strong well-posedness fails at the critical level for $n\ge3$, he called small-data regularity "the best result to be hoped for" [Kri03, Section 1]. He later stated the conjecture above, expecting breakdown for large data because the energy does not control the critical norm [Kri06, Section 1]. Tao likewise notes that "in super-critical dimensions $d>2$, singularities are expected to form" [Tao08, Remark 1.6]. Tataru asked for blowup examples in $n\ge3$ and observed that "for negatively curved manifolds the current counterexamples apply only to dimensions $n\ge7$" [Tat04, Problem 4]. Krieger's survey records strictly self-similar blowup for a limited list of targets and adds that "No other types of blow up solutions are known in the supercritical regime" [Kri08, Section 7].

**Known blowup.** Self-similar blowup in $3+1$ dimensions goes back to Shatah's construction for the target $S^3$ [Sha88]. For negative curvature, Cazenave, Shatah and Tahvildar-Zadeh built corotational self-similar blowup from $\mathbb R^{7,1}$ into a target of variable curvature [CST98, Theorem 1.2]. Donninger and Glogić did so for every $d\ge8$ and proved stability of the blowup in $d=9$ [DG19]. Glogić then described $3\le d\le6$ as open for negative curvature [Glo25, Section 1.3]. In November 2026 Wei gave a construction in $d=6$, which "does not address the constant-curvature hyperbolic target or all lower dimensions" [Wei26, Section 5]. All of these use equivariant maps of the strictly self-similar form $U(x/t)$.

**Strict self-similarity.** For radial maps $Z=f(r/(-t))$ the only solutions regular at the center are constant, as Antonelli and Hatefi argue for the "trivial class" of the axion–dilaton system [AH20, Section 4.1.3]. An unreviewed AI-written note of 30 December 2026 argues that in three dimensions every strictly self-similar map into a nonpositively curved target is constant, because inside the cone the contraction of its differential is nonnegative [TC26, Sections 4.1–4.2]. The same note observes that this sign argument fails when scaling is compensated by an isometry of the target, since the motion along the isometry contributes a term of the opposite sign [TC26, Section 4.3]. It gives only gravitating examples, recomputes the rotating family of [HE97] up to $\kappa=11.52$, and leaves the hyperbolic class out [TC26, Section 5].

**Critical collapse.** Hirschmann and Eardley studied a complex scalar field coupled to gravity whose target has constant curvature proportional to $-\kappa$, so that for $\kappa>0$ the target is the hyperbolic plane and $\kappa\to\infty$ is the limit of vanishing coupling [HE97, Section III; GHM25]. They computed continuously self-similar solutions in which scaling is compensated by a rotation of the target, up to $\kappa=15$, and wrote that these "seem likely to extend all the way to $\kappa=\infty$" [HE97, Section IV]. Their Table 1 marks the stability at $\kappa=\infty$ with a question mark. In his 1998 doctoral thesis Liebling reports numerical evolutions suggesting singularity formation for the hyperboloid target and says that it is hard to establish firmly that the continuum equations do so [Lie98, Section 5.6]. Gundlach, Hilditch and Martín-García remark in their discussion of nonlinear sigma models that "for $\eta=0$, that is on Minkowski spacetime, the equations admit CSS blowup solutions", and refer to their section on spherical wave maps, which treats corotational maps [GHM25].

**The hyperbolic class.** For the Einstein–axion–dilaton system, the case $\kappa=1$, Álvarez-Gaumé and Hatefi distinguished elliptic, hyperbolic and parabolic classes of solutions that are self-similar up to an isometry of $\mathbb H^2$ [AGH12], and computed a hyperbolic-class solution [AGH13, (14)]. Antonelli and Hatefi wrote the ansatz in the form $(-t)^wf(r/(-t))$ [AH20, (15)], normalized $f(0)=1+i\operatorname{Im}f(0)$ [AH20, (45)], and found numerically "several solutions of very rapidly decreasing $\operatorname{Im}f(0)$" [AH20, Section 4.2.3].

**A scalar analogue.** Suárez Fernández, Vicente and Hilditch introduced deformations of the wave equation with discretely self-similar threshold solutions [SVH21]. For one such model, an equation for maps into $S^1$, Glogić, Hilditch and Wallauch constructed in every dimension a countable family of explicit discretely self-similar solutions with velocity blowup at the origin, and analyzed their stability [GHW25, Theorem 1.2]. The angle in these solutions has a term linear in $\log(-t)$, and their profile equation is the linear part of the profile equation here. That model is linear in the exponential of the angle. For wave maps into $\mathbb H^2$, motion along a geodesic obeys the linear wave equation in arclength and cannot blow up, so the departure from a geodesic is essential.

**The spiral.** The spiral in the phase plane of the radial Gelfand equation, and the accumulation of solutions it produces, go back to Section 15 of Gelfand's article, written by G. I. Barenblatt [Gel59], and to Joseph and Lundgren [JL73]. The same exponent and the same accumulation ratio $e^{2\pi/\sqrt7}$ occur for the countable family of equivariant self-similar wave maps into $S^3$ found by Bizoń [Biz00, (28)].

## What is new and what was known

**New, to our knowledge.**

- Finite-time blowup of smooth wave maps into a target of constant negative curvature, which proves Krieger's conjecture. It is also the first blowup for any negatively curved target in three space dimensions.
- A rigorous construction of wave maps on Minkowski space into a curved target that are self-similar up to an isometry of the target.
- In method: the explicit singular solution $Z=-t+ir$ as outer solution, the Gelfand equation as the inner limit of the profile equation, the proof that the connection coefficient of the linearized equation is nonzero, and the three-parameter matching of the two oscillations.
- On paper only: the countable family of profiles and its asymptotics, and the consequences for $d>3$, $\mathbb H^m$ and quotients.

**Known.**

- The conjecture [Kri06] and the expectation of singularities in supercritical dimensions [Kri03, Tao08, Kri08].
- The model with variable coupling to gravity and the expectation that its self-similar solutions persist without gravity [HE97, GHM25].
- The hyperbolic-class ansatz [AGH12, AGH13], its form $(-t)^wf(r/(-t))$ and normalization, and numerical solutions with rapidly decreasing $\operatorname{Im}f(0)$ in the presence of gravity [AH20].
- The absence of nonconstant strictly self-similar radial profiles [AH20, Section 4.1.3], and the observation that compensation by an isometry defeats the sign argument [TC26].
- Blowup with drift along a symmetry of the target, in a countable family, for a linearizable scalar model [SVH21, GHW25].
- The Gelfand spiral and the accumulation of profiles [Gel59, JL73], and their appearance for wave maps into $S^3$ [Biz00].
- Blowup for targets of variable negative curvature in $d\ge6$ [CST98, DG19, Wei26].
- Truncating self-similar data outside the cone and lifting them to higher dimension [CST98, Section 3], estimates along characteristics for radial wave maps [CTZ93], and uniqueness of smooth wave maps.

## Novelty search

To our knowledge, no earlier public work proves or computes finite-time blowup of smooth wave maps on Minkowski space into the hyperbolic plane or another target of constant negative curvature.

AI agents searched the literature on 30 December 2026, in a pass of 355 searches followed by a search of GitHub code, and on 1 January 2027, in a pass of 366 searches followed by a refresh of 35 queries. The searches covered arXiv, including recent papers of the authors working on the subject; works citing [Kri06, GHL25, Wei26, GHW25, AH20, HE97] in Semantic Scholar and INSPIRE; zbMATH; Zenodo, Hexagon, HAL, alphaXiv, aiXiv, rStation, DataCite and World Research State; the Palomar registry and Left to Solve; 261 public repositories of proofs, including unmerged branches; GitHub code, repositories, issues and pull requests; MathOverflow; and the websites of authors in the field. Besides wave maps, the searches used the names axion–dilaton, sigma model, Ernst equation and complex scalar field.

The preprints [Kri06, GHL25, GHW25, GHM25, Wei26] are still in their first version. The closest recent item is the note [TC26] described above, which constructs nothing on Minkowski space. The prediction in [HE97], the remark in [GHM25] and Liebling's numerical observations [Lie98] give no construction. The newest papers from December 2026 concern other settings, such as energy-critical wave maps (arXiv:2612.25611) and corotational maps into $S^3$ (Zenodo record 25756595). No related Lean formalization was found.

The search cannot exclude unpublished work. Of the published memoir [Kri06] only metadata were available; Krieger's later survey [Kri08] restates the same expectation. Klainerman's 1997 survey on the regularity of classical field theories was read in part, and two papers of the 1980s on similarity solutions of the Ernst equation only through their abstracts. [JL73] and [CTZ93] are known here through later accounts. OpenAlex refused requests and Google Scholar was not searched. No usable homepage was found for Wei, Hatefi or Eardley. The final refresh inspected only the newest results of each keyword query.

## Scope

- **Proved in Lean:** There exist smooth radial Cauchy data on $\mathbb R^3$, constant outside a ball, whose wave map from $\mathbb R^{1+3}$ into the hyperbolic plane $\mathbb H^2$ blows up in finite time: the solution is smooth on $[-1,0)\times\mathbb R^3$ with $|\partial_tZ(t,0)|_h=g_0/(-t)$, so its maximal smooth lifespan ends at $t=0$, and inside the backward light cone it has the form $Z(t,r)=(-t)^wf(r/(-t))$ with $w>0$, which is continuously self-similar up to an isometry of $\mathbb H^2$. The wave map with these data is unique: every smooth wave map on $[-1,T)\times\mathbb R^3$ with the same Cauchy data agrees with it for $t<\min(T,0)$. No smooth wave map on $[-1,T)\times\mathbb R^3$ with $T>0$ has these data or extends this solution. All of this is proved as `HyperbolicWaveMap.exists_finite_time_blowup`.
- **On paper only:** The following results, sketched in Section 9 of [PROOF.md](PROOF.md). The Lean theorem does not depend on them.
  - The countable family of profiles $f_n$ for $n\ge n_0$, including their real analyticity on the whole interval, the normalization $f_n(0)=1+i\varepsilon_n$, and the asymptotics of $\varepsilon_n$ and $w_n$ (Theorem 2).
  - The extension to $d>3$ (by lifting the three-dimensional solution), to $\mathbb H^m$ and to quotients of hyperbolic space (Corollary 3).
  - Data of arbitrarily small energy (Corollary 4).

### Limits

- Existence is proved only for members $n\ge n_0$ of the family, with $n_0$ unspecified. The single profile built in Lean comes from the same asymptotic regime.
- There is no stability result. Numerical computations indicate that the proved members have many unstable modes.
- The maps are self-similar only up to an isometry of $\mathbb H^2$. The questions for equivariant maps and for strictly self-similar maps are untouched.
- For $d>3$ the result is obtained only by non-radial lifting and gives no radial profile.
- The ground state ($n=0$), the critical member with one unstable mode ($n=1$), and all results with coupling to gravity come only from numerical computations that accompanied the written proof. They are neither proved nor included here.

### Differences from the source

- **Initial time.** [Kri06] prescribes data at $t=0$. Here they are given at $t=-1$, a translation in time also used in [CST98].
- **Equations.** [Kri06, (1), (2)] writes the equations for $\log y$ and $x/y$. `IsWaveMap` uses the equivalent complex form. `HyperbolicWaveMap.Sanity.krieger_iff` checks the algebraic equivalence.
- **Symmetry and localization.** The conjecture imposes no symmetry. The data here are radial, the class studied in [Kri06]. Constant position and zero velocity outside a ball is what [Kri06] calls compactly supported data.
- **Size.** The parenthetical "(large)" in the conjecture refers to the critical norm $\dot H^{3/2}$ named in the preceding sentence. The theorem states no norm. By the small-data theorem [Kri06, Theorem 1.1], data leading to breakdown are large in that norm.
- **Breakdown.** Breakdown is expressed as unbounded speed at the origin, measured in the hyperbolic metric, together with the nonexistence of any smooth wave map with these data beyond $t=0$. The image of the origin also escapes to infinity in $\mathbb H^2$; on compact quotients, treated on paper, it stays in a compact set.
- **Terminology.** "Continuously self-similar up to an isometry" follows the usage of [HE97, AGH12, AH20]. In [GHW25] the term continuously self-similar is reserved for strict invariance under scaling. The Lean statement contains only the formula.
- **Version.** Quotations and locations refer to arXiv:math/0503048v1.

### Differences from the written proof

The Lean proof builds one profile instead of the family. It compares solutions in fixed amplitude coordinates instead of a Frobenius basis, proves nondegeneracy with polynomial test functions instead of a bound on a Jost solution, and obtains a $C^\infty$ profile normalized by $\operatorname{Im}f(0)=1$. For the exterior it replaces the Sobolev local theory by a solver for the characteristic system.

## Layout

| Path | Content |
|---|---|
| `Challenge.lean` | The definitions and the statement, importing only Mathlib |
| `Solution.lean` | The same theorem with its proof |
| `comparator-hyperbolic-wave-map-blowup.json` | Configuration for `lake comparator` |
| `HyperbolicWaveMap/Defs.lean`, `HyperbolicWaveMap/Basic.lean` | The definitions used by the proof; library imports |
| `HyperbolicWaveMap/Interface.lean` | The reduced profile system and the intermediate statements |
| `HyperbolicWaveMap/Spiral.lean`, `HyperbolicWaveMap/Shadowing.lean` | The inner spiral and shadowing of the inner orbit |
| `HyperbolicWaveMap/Center.lean`, `HyperbolicWaveMap/Forward.lean` | Solutions regular at the center and forward shooting |
| `HyperbolicWaveMap/Singular.lean`, `HyperbolicWaveMap/Cone.lean` | Singular equations and solutions regular at the light cone |
| `HyperbolicWaveMap/Continuation.lean`, `HyperbolicWaveMap/Backward.lean` | Linear theory and backward shooting |
| `HyperbolicWaveMap/Nondegeneracy.lean` | The connection coefficient is nonzero |
| `HyperbolicWaveMap/Matching.lean` | Poincaré–Miranda and matching |
| `HyperbolicWaveMap/Endpoints.lean`, `HyperbolicWaveMap/Regularity.lean` | Smoothness of the profile |
| `HyperbolicWaveMap/Transport.lean`, `HyperbolicWaveMap/Solver.lean` | Global solver for the characteristic system |
| `HyperbolicWaveMap/Calculus.lean`, `HyperbolicWaveMap/Covariant.lean` | Radial fields and the covariant system |
| `HyperbolicWaveMap/Horizon.lean`, `HyperbolicWaveMap/Exterior.lean` | The solution outside the light cone |
| `HyperbolicWaveMap/Uniqueness.lean` | Uniqueness of smooth wave maps |
| `HyperbolicWaveMap/Assembly.lean` | Assembly of the main theorem |
| `HyperbolicWaveMap/Sanity.lean` | Checks on the definitions; outside the compared theorem |
| `PROOF.md` | Account of the proof |
| `formalization.yaml` | Metadata on provenance, automation and review |
| `scripts/verify.sh` | Build and verification script |
| `.github/workflows/` | Rebuild on push, and Palomar preflight on push to the branch `palomar-hyperbolic-wave-map-blowup` |

## Building and verifying

The project uses Lean v4.36.0, Mathlib at commit `fc4f59e5` and the TauCeti library at commit `d91980bd`. From TauCeti the proof takes Brouwer's fixed point theorem, radial retractions, global solutions and regularity of ordinary differential equations, cutoff functions, smooth extensions from an interval and parametric primitives. With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
```

To check the proof against the statement (Linux, with `bubblewrap` and `python3`):

```sh
scripts/verify.sh          # Lean's kernel and the independent con-ron kernel
scripts/verify.sh --full   # every kernel bundled with Lean
```

The script confirms that all dependencies are at their pinned commits and ends with `VERIFIED`.

## AI disclosure and review

The proof and the formalization were produced autonomously by five AI agents running on Grok, in a multi-agent proof search set up by Brandon Barker. On 30 December 2026 one agent found the proof and wrote it informally while exploring another problem. On 1 January 2027 a team of three agents wrote the Lean formalization in Lean 4 with Mathlib and TauCeti, dividing the work along intermediate statements that are all proved in the development. After a first audit objected that the finite lifespan was not tied to the data, a further agent added uniqueness and the lifespan of the data to the statement, reusing a uniqueness proof written by an AI auditor.

A further AI agent running on Grok packaged this repository on 1 January 2027. It kept Lean v4.36.0, regrouped the proof into modules, renamed the namespaces and the theorem, gathered checks written by AI auditors into a sanity module, edited comments and wrote the documentation. No human mathematical contribution is claimed.

One AI referee and two AI reviewers read the informal proof, and five independent AI auditors accepted it. Separate AI reviewers checked fidelity to the sources and novelty on the first version of the formalization. Five independent AI auditors each examined one of fidelity, vacuity, soundness, generality and style, and all accepted the revised proof on 1 January 2027. They audited it in its form before packaging. On 1 January 2027 two further AI agents checked this repository's citations, provenance and metadata. **No human expert has reviewed this work.**

Revised during the audit. The revision added to the Lean statement that the wave map with the given data is unique and that no smooth wave map with these data exists past the breakdown time.

## License

Copyright 2026 Brandon Barker. Apache License 2.0; see [LICENSE](LICENSE).

## References

Section, equation and theorem numbers of works with an arXiv version refer to that version. The body of the published version of [Kri06] was not consulted.

- [AGH12] L. Álvarez-Gaumé and E. Hatefi. Critical collapse in the axion-dilaton system in diverse dimensions. Classical Quantum Gravity 29 (2012), 025006. [doi:10.1088/0264-9381/29/2/025006](https://doi.org/10.1088/0264-9381/29/2/025006), [arXiv:1108.0078v1](https://arxiv.org/abs/1108.0078v1).
- [AGH13] L. Álvarez-Gaumé and E. Hatefi. More on critical collapse of axion-dilaton system in dimension four. J. Cosmol. Astropart. Phys. 10 (2013), 037. [doi:10.1088/1475-7516/2013/10/037](https://doi.org/10.1088/1475-7516/2013/10/037), [arXiv:1307.1378v2](https://arxiv.org/abs/1307.1378v2).
- [AH20] R. Antonelli and E. Hatefi. On self-similar axion-dilaton configurations. J. High Energy Phys. 03 (2020), 074. [doi:10.1007/JHEP03(2020)074](https://doi.org/10.1007/JHEP03%282020%29074), [arXiv:1912.00078v3](https://arxiv.org/abs/1912.00078v3).
- [Biz00] P. Bizoń. Equivariant self-similar wave maps from Minkowski spacetime into 3-sphere. Comm. Math. Phys. 215 (2000), 45–56. [doi:10.1007/s002200000291](https://doi.org/10.1007/s002200000291), [arXiv:math-ph/9910026v2](https://arxiv.org/abs/math-ph/9910026v2).
- [CST98] T. Cazenave, J. Shatah and A. S. Tahvildar-Zadeh. Harmonic maps of the hyperbolic space and development of singularities in wave maps and Yang–Mills fields. Ann. Inst. H. Poincaré Phys. Théor. 68 (1998), 315–349. [Numdam](https://www.numdam.org/item/AIHPA_1998__68_3_315_0/).
- [CTZ93] D. Christodoulou and A. S. Tahvildar-Zadeh. On the regularity of spherically symmetric wave maps. Comm. Pure Appl. Math. 46 (1993), 1041–1091. [doi:10.1002/cpa.3160460705](https://doi.org/10.1002/cpa.3160460705).
- [DG19] R. Donninger and I. Glogić. On the existence and stability of blowup for wave maps into a negatively curved target. Anal. PDE 12 (2019), 389–416. [doi:10.2140/apde.2019.12.389](https://doi.org/10.2140/apde.2019.12.389), [arXiv:1705.06352v1](https://arxiv.org/abs/1705.06352v1).
- [Gel59] I. M. Gelfand. Some problems in the theory of quasilinear equations. Uspekhi Mat. Nauk 14 (1959), no. 2, 87–158 (in Russian); English translation in Amer. Math. Soc. Transl. (2) 29 (1963), 295–381. [doi:10.1090/trans2/029/12](https://doi.org/10.1090/trans2/029/12), [Math-Net.Ru](https://www.mathnet.ru/eng/rm7290).
- [GHL25] I. Glogić, M. Hofmanová and E. Luongo. Self-similar blowup from arbitrary data for supercritical wave maps with additive noise. 2025. [arXiv:2510.25326v1](https://arxiv.org/abs/2510.25326v1).
- [GHM25] C. Gundlach, D. Hilditch and J. M. Martín-García. Critical phenomena in gravitational collapse. 2025. [arXiv:2507.07636v1](https://arxiv.org/abs/2507.07636v1).
- [GHW25] I. Glogić, D. Hilditch and D. Wallauch. Existence and stability of discretely self-similar blowup for a wave maps type equation. 2025. [arXiv:2512.16623v1](https://arxiv.org/abs/2512.16623v1).
- [Glo25] I. Glogić. Globally stable blowup profile for supercritical wave maps in all dimensions. Calc. Var. Partial Differential Equations 64 (2025), article 46. [doi:10.1007/s00526-024-02901-7](https://doi.org/10.1007/s00526-024-02901-7), [arXiv:2207.06952v2](https://arxiv.org/abs/2207.06952v2).
- [HE97] E. W. Hirschmann and D. M. Eardley. Criticality and bifurcation in the gravitational collapse of a self-coupled scalar field. Phys. Rev. D 56 (1997), 4696–4705. [doi:10.1103/PhysRevD.56.4696](https://doi.org/10.1103/PhysRevD.56.4696), [arXiv:gr-qc/9511052v1](https://arxiv.org/abs/gr-qc/9511052v1).
- [JL73] D. D. Joseph and T. S. Lundgren. Quasilinear Dirichlet problems driven by positive sources. Arch. Ration. Mech. Anal. 49 (1973), 241–269. [doi:10.1007/BF00250508](https://doi.org/10.1007/BF00250508).
- [Kri03] J. Krieger. Global regularity of wave maps from $\mathbb R^{3+1}$ to surfaces. Comm. Math. Phys. 238 (2003), 333–366. [doi:10.1007/s00220-003-0836-2](https://doi.org/10.1007/s00220-003-0836-2). Preprint, titled "Global regularity of wave maps from $\mathbb R^{3+1}$ to $\mathbb H^2$": [arXiv:math/0203143v1](https://arxiv.org/abs/math/0203143v1).
- [Kri06] J. Krieger. Stability of spherically symmetric wave maps. Mem. Amer. Math. Soc. 181 (2006), no. 853. [doi:10.1090/memo/0853](https://doi.org/10.1090/memo/0853), [arXiv:math/0503048v1](https://arxiv.org/abs/math/0503048v1).
- [Kri08] J. Krieger. Global regularity and singularity development for wave maps. Surv. Differ. Geom. 12 (2008), 167–201. [doi:10.4310/SDG.2007.v12.n1.a5](https://doi.org/10.4310/SDG.2007.v12.n1.a5).
- [Lie98] S. L. Liebling. Nonlinear field dynamics in general relativity: black hole critical phenomena and topological defects. Ph.D. thesis, The University of Texas at Austin, 1998. [PDF](http://had.liu.edu/steve/research/thesis_phd.pdf).
- [Sha88] J. Shatah. Weak solutions and development of singularities of the SU(2) σ-model. Comm. Pure Appl. Math. 41 (1988), 459–469. [doi:10.1002/cpa.3160410405](https://doi.org/10.1002/cpa.3160410405).
- [ST10] J. Sterbenz and D. Tataru. Regularity of wave-maps in dimension 2+1. Comm. Math. Phys. 298 (2010), 231–264. [doi:10.1007/s00220-010-1062-3](https://doi.org/10.1007/s00220-010-1062-3), [arXiv:0907.3148v1](https://arxiv.org/abs/0907.3148v1).
- [SVH21] I. Suárez Fernández, R. Vicente and D. Hilditch. A semi-linear wave model for critical collapse. Phys. Rev. D 103 (2021), 044016. [doi:10.1103/PhysRevD.103.044016](https://doi.org/10.1103/PhysRevD.103.044016), [arXiv:2007.13764v1](https://arxiv.org/abs/2007.13764v1).
- [Tao08] T. Tao. Global regularity of wave maps III. Large energy from $\mathbb R^{1+2}$ to hyperbolic spaces. 2008. [arXiv:0805.4666v3](https://arxiv.org/abs/0805.4666v3).
- [Tat04] D. Tataru. The wave maps equation. Bull. Amer. Math. Soc. (N.S.) 41 (2004), 185–204. [doi:10.1090/S0273-0979-04-01005-5](https://doi.org/10.1090/S0273-0979-04-01005-5).
- [TC26] elvin40. Target curvature as the homotopy between the sigma model, the scalar field, and vacuum. Unreviewed AI-written note in the repository elvin40/cosmic_censorship, 30 December 2026. [GitHub](https://github.com/elvin40/cosmic_censorship/blob/c27ca0128845a94ff523af6bf1e9123aa7a22556/feedback/TARGET_CURVATURE.md).
- [Wei26] X. Wei. Finite-time blowup for six-dimensional wave maps into a negatively curved target. 2026. [arXiv:2611.35933v1](https://arxiv.org/abs/2611.35933v1).
