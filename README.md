# Global weak solutions, scaling laws and self-similar solutions with infinite mass for the wave kinetic equation

A Lean 4 proof that the isotropic four-wave kinetic equation of the cubic nonlinear Schrödinger equation has global weak solutions for data of infinite mass, that these solutions obey the scaling laws conjectured by Escobedo and Velázquez, and that self-similar solutions with a condensate exist.

## Abstract

We consider the isotropic four-wave kinetic equation associated with the three-dimensional cubic nonlinear Schrödinger equation. For the mass density $g(t,x)=\sqrt x\,f(t,x)$, where $f$ is the wave spectrum and $x=|k|^2$, it reads
$$
\partial_tg_1=\iint\min_i\sqrt{x_i}\,\Bigl[\Bigl(\frac{g_1}{\sqrt{x_1}}+\frac{g_2}{\sqrt{x_2}}\Bigr)\frac{g_3g_4}{\sqrt{x_3x_4}}-\Bigl(\frac{g_3}{\sqrt{x_3}}+\frac{g_4}{\sqrt{x_4}}\Bigr)\frac{g_1g_2}{\sqrt{x_1x_2}}\Bigr]dx_3\,dx_4,\qquad x_2=x_3+x_4-x_1,
$$
with $g_i=g(t,x_i)$.
Escobedo and Velázquez [EV15] introduced a weak formulation for measure-valued solutions in which an atom at $x=0$, the condensate, takes part in the interactions. They proved global existence of weak solutions for data of finite mass. For data decaying like $x^{-\rho}$ with $1/2<\rho<1$, whose mass is infinite, they left global existence open [EV15, Sections 2.5 and 5.2]. In this range, which contains the Kolmogorov–Zakharov exponent $\rho=2/3$ of the inverse mass cascade, they conjectured that the characteristic frequency $R(t)$ of the transfer grows like $t^{1/(2\rho-1)}$ and the mass $M(t)$ accumulated at low frequencies like $t^{(1-\rho)/(2\rho-1)}$, with self-similar solutions describing the transfer [EV15, Section 5.1.2]. Kierkels and Velázquez later wrote that "dimensional analysis alone is insufficient to determine the exact scaling law for $M$" and took the second exponent only as an upper bound for it [KV16, Section 1].

For a nonnegative Radon measure $g$ on $[0,\infty)$ put $W_g(r)=\int(r-x)_+\,dg(x)$, $P_g(r)=W_g(r)/r$ and $N_g(r)=g([0,r])$. Fix $1/2<\rho<1$ and let $\beta=1/(2\rho-1)$, $\gamma=(1-\rho)\beta$ and $\Lambda(t)=(A^2t)^\beta$. The class $\mathcal X_\rho$ consists of the measures with $\|g\|_\rho=\sup_{r\ge1}r^{\rho-2}W_g(r)<\infty$. A weak solution is a vaguely continuous curve $t\mapsto g_t$ in $\mathcal X_\rho$, bounded in norm on compact time intervals, that satisfies the integral identity of [EV15, Definition 2.2] for compactly supported $C^2$ test functions. We write $W(t,r)$ for $W_{g_t}(r)$, and likewise for $P$ and $N$. The Lean theorem proves the following for every $1/2<\rho<1$.

1. **Global existence.** Every $g_0\in\mathcal X_\rho$ starts a weak solution on $[0,\infty)$. There is $C=C(\rho)>0$ such that every weak solution on $[0,\infty)$ with $\|g_0\|_\rho\le A$ satisfies, for all $t\ge0$, $0\le W(t,r)-W(0,r)\le CA^3t\,r^{3-3\rho}$ when $r\ge\max\{1,(CA^2t)^\beta\}$ and $N(t,r)\le CA\max\{r,1,\Lambda(t)\}^{1-\rho}$ when $r>0$.
2. **Scaling laws.** For $0<\kappa\le1$ there are $c,C,\Lambda_*>0$, depending only on $\rho$ and $\kappa$, such that every weak solution on $[0,\infty)$ with $\kappa Ar^{2-\rho}\le W(0,r)\le Ar^{2-\rho}$ for all $r\ge1$ satisfies $cA\Lambda^{1-\rho}\le P(t,8)\le N(t,8)\le CA\Lambda^{1-\rho}$ and $c\Lambda\le R(t)\le C\Lambda$ whenever $t>0$ and $\Lambda=\Lambda(t)\ge\Lambda_*$. Here the front $R(t)$ is the supremum of $\{r\ge1:W(t,r)\ge2W(0,r)\}\cup\{1\}$.
3. **Self-similar solutions.** Call $\Phi\in\mathcal X_\rho$ a profile if $\int\psi\,dg_t=t^\gamma\int\psi(t^\beta x)\,d\Phi(x)$ defines a weak solution on $(0,\infty)$. There are a profile $\Phi$ and $B,r_0>0$ with $W_\Phi(r)\ge r^{2-\rho}$ for all $r>0$ and $W_\Phi(r)\le r^{2-\rho}+Br^{3-3\rho}$ for all $r\ge r_0$. Every nonzero profile is absolutely continuous on $(0,\infty)$ and has $\Phi(\{0\})>0$.

The proof expresses the equation through the family $W(\cdot,r)$ and its time derivative $D(\cdot,r)$, the integral of an explicit nonnegative kernel against $g^{\otimes3}$. Every test function is a superposition of the ramps $(r-\cdot)_+$, so weak solutions are exactly the solutions of $\partial_tW=D$. Triples far above $r$ contribute little to $D(r)$, which gives $D(r)\le C_0A^3r^{3-3\rho}$ from a bound on $W$ beyond $r$. A bootstrap confined to frequencies beyond the moving scale $\Lambda(t)$ replaces the Gronwall argument that fails for the cubic nonlinearity, and solutions are limits of explicit Euler schemes on lattices. A lower bound on the kernel shows that the growth of $W(\cdot,r)$ pays for the mass in a shell near $r$. Summing these budgets over geometric shells, relative to the mass currently below a radius of order $\Lambda$, which itself grows, forces mass into $[0,8]$. The profile is a limit of stationary solutions of a lattice scheme with upwind transport, found by Brouwer's fixed point theorem inside a polytope cut out by barriers for $W$. [PROOF.md](PROOF.md) gives the details.

## Question and result

The single compared theorem `WaveKinetic.global_existence_scaling_profiles` states `KernelSpec ∧ ∀ ρ : ℝ, 1 / 2 < ρ → ρ < 1 → Existence ρ ∧ Scaling ρ ∧ Profiles ρ`. The table names the part that answers each question. All locations refer to arXiv:1305.5746v1 [EV15].

| Original question | Statement proved in Lean | Lean name |
|---|---|---|
| Section 5.2: "Prove of [sic] disprove global existence of weak solutions of the Wave Turbulence Equation without finite mass (cf. Section 2.5)." | For every $1/2<\rho<1$, each $g_0\in\mathcal X_\rho$ starts a weak solution in $\mathcal X_\rho$ on $[0,\infty)$, and every such solution obeys the bounds on $W(t,r)-W(0,r)$ and $N(t,r)$ stated above. | `Existence`, proved by `Frame.existC` and `Laws.aprioriC` |
| Section 5.2: "Prove or disprove rigorously the asymptotic results conjectured for the transfer of mass and energy in Section 5.1." Section 5.1.2 predicts $R=t^{1/(2\rho-1)}$ and $M=t^{(1-\rho)/(2\rho-1)}$ for $1/2<\rho<1$. | For data with $W(0,r)$ comparable to $Ar^{2-\rho}$ and every weak solution, once $\Lambda$ is large, $P(t,8)$ and $N(t,8)$ are comparable to $A\Lambda^{1-\rho}$ and the front $R(t)$ is comparable to $\Lambda=(A^2t)^{1/(2\rho-1)}$. | `Scaling`, proved by `Laws.scalingC` |
| Section 5.1.2 proposes the form $M(t)\delta_0+R^{-\rho}G(t,\cdot/R)$ in (5.10) and expects self-similar solutions. Section 5.1.3: "A rigorous construction of the self-similar solutions described in this and previous Sections is not currently available." | A self-similar profile with the tail $x^{-\rho}$ in integrated form exists. Every nonzero profile in $\mathcal X_\rho$ is absolutely continuous on $(0,\infty)$ and has an atom at $0$. | `Profiles`, proved by `Frame.profExistC` and `Laws.structC` |
| Proposition 2.21, Lemma 2.23 and Lemma 2.4: the symmetrized collision kernel, its ordered form and its continuous extension to the boundary. | The ordered kernel used in the statement equals the average over the six permutations inside the octant and is continuous on $[0,\infty)^3$. | `KernelSpec`, proved by `Frame.kernelC` |

The second question concerns all of Section 5.1 of [EV15]. The Lean theorem covers the range $1/2<\rho<1$ with interacting condensate; see [Scope](#scope).

`lake comparator` matches the proof in `Solution.lean` against the statement in `Challenge.lean` and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Prior work

**Dimensional arguments.** Scaling arguments for the long-time transfer of mass and energy in this equation go back to Pomeau [Pom92], who, as described in [KV16, Section 1], treated the cases of finite energy and of a Kolmogorov–Zakharov tail. Dyachenko, Newell, Pushkarev and Zakharov [DNPZ92, (3.75)] derived exponents for a front driven by a constant production of particles; for this equation they give a frequency scale like $t^3$ with mass like $t$, the values of the laws above at $\rho=2/3$. General accounts are in [ZLF92, Naz11].

**The theory of Escobedo and Velázquez.** The weak formulation with interacting condensate [EV15, Section 2.1] follows Lu's measure-valued solutions of the Boltzmann–Nordheim equation [Lu04]. The monotonicity of integrals of convex test functions, on which the growth of $W$ rests, was found by Lu [Lu13] for that equation, according to [EV15n, Section 4], and carried over in [EV15, Section 2.5.2]. Escobedo and Velázquez proved local existence of mild solutions for $\rho>1/2$ [EV15, Theorem 2.16] and global existence of weak solutions for finite mass [EV15, Theorem 2.18]. Their Chapter 2 uses the opposite sign for $\rho$; we use the sign of their Chapter 5 throughout. Of the infinite-mass case they wrote that global weak solutions could likely be obtained, "but the proof would require a careful study of the transfer of mass taking place at the region $\omega\rightarrow\infty$" and that "due to the cubic nonlinearity of the problem a simple Gronwall argument does not allow to obtain global existence" [EV15, Section 2.5]. They already used ramp test functions [EV15, Lemma 2.25 and Theorem 2.39] and a representation of the mass flux [EV15, Section 2.7]. For finite mass and energy they bounded from above the speed at which energy moves to large frequencies [EV15, Proposition 3.11]. The Kolmogorov–Zakharov spectrum with a linearly growing atom at the origin solves the equation only in their other formulation, in which the condensate does not interact [EV15, Corollary 2.34].

**The quadratic limit.** For finite mass, most collisions at large times involve the condensate, and the equation is formally approximated by a quadratic coagulation–fragmentation equation. Kierkels and Velázquez constructed self-similar solutions of that equation with finite energy [KV15] and with tails $x^{-\rho}$, $1<\rho<2$ [KV16]. For $1/2<\rho<1$ they observed that terms cubic in the non-condensed part cannot be ignored, expected self-similar solutions of the form $M(t)\delta_0+t^{-\rho\beta}\Phi(t^{-\beta}x)$, and suggested $M\sim t^\alpha$ with $\alpha\le(1-\rho)/(2\rho-1)$ [KV16, Section 1]. Kierkels's thesis derives the same exponents and a profile equation formally, and adds that "it is by no means obvious that the mass of the condensate should grow as the power law" [Kie16, Section 4.3].

**Later work on the cubic equation.** Global solutions with infinite mass are known for small perturbations of fixed spectra: nonsingular Rayleigh–Jeans equilibria [EM26b] and the Kolmogorov–Zakharov spectrum without condensate [Wan26]. Earlier work near the latter concerns the linearized equation [EMV07], local existence [EMV08] and stationary perturbations [CDG24]. In August 2026 Escobedo and Menegaki described global weak solutions as constructed "for a large class of initial measures with total finite mass" [EM26b, Section 1.5.2]. Dolce and Grande [DG24] obtained a $t^{-1/2}$ bound on the mass outside the lowest site for data supported on the positive integers, and studied a quadratic toy model. Condensation and energy transfer with finite mass are treated in [EM26a, ST26a, ST26b] and, for a product kernel, in [LL26b]. Costa, Krstulovic and Nazarenko [CKN26] studied the inverse cascade with and without condensate by theoretical arguments supported by numerical simulation.

## What is new and what was known

**New, to our knowledge.**

- Global weak solutions for every initial measure in $\mathcal X_\rho$, with a quantitative bound on the drift of the tail beyond the scale $\Lambda(t)$.
- Two-sided proofs of the laws $R\asymp t^{1/(2\rho-1)}$ and $M\asymp t^{(1-\rho)/(2\rho-1)}$ for every weak solution in the class whose initial tail is comparable to $x^{-\rho}$. This fixes the exponent for $M$ that [KV16] left undetermined.
- Existence of a self-similar solution of the full cubic equation in this range, and the facts that every nonzero profile is absolutely continuous away from the origin and carries a condensate.
- In method: the decay of the ramp kernel for distant triples, used to bound the influx from infinity; the bootstrap confined to frequencies beyond the front; the treatment of shell budgets when the mass itself grows in time; and the lattice fixed point inside barriers for $W$.

**Known.**

- The questions, the conjectured exponents and the form of the self-similar solutions [EV15, Sections 5.1.2 and 5.2; KV16, Section 1; Kie16, Section 4.3], after the dimensional arguments of [Pom92, DNPZ92].
- Measure-valued solutions of the Boltzmann–Nordheim equation [Lu04], instantaneous condensation from data singular at the origin [Lu13], and the monotonicity property for convex test functions [Lu13, EV15n].
- The weak formulation with interacting condensate, the symmetrized kernel and its continuous extension, the monotonicity formula, the ramp test function, the flux representation and the upper bound on the speed of energy transfer [EV15]. The part `KernelSpec` of the theorem restates known facts [EV15, Proposition 2.21, Lemmas 2.4 and 2.23]. The class $\mathcal X_\rho$ also contains measures of finite mass, for which global existence was known [EV15, Theorem 2.18].
- For the quadratic limit equation: summing budgets over geometric shells, the $\sqrt r$ bound near the origin and the estimates for instantaneous condensation [KV15, Section 3.2]; the family of functionals $V(r)=\int\min\{x,r\}\,dg(x)$ [KV16, (2.1)]; and the construction of profiles in an invariant set together with the analysis of their regularity and tails [KV16, Sections 3–5]. The proof adapts these arguments.
- The construction of self-similar profiles through an invariant convex set and a fixed point theorem, from coagulation theory [EMR05, Theorem 1.2; FL05; NV13; NTV16]. Fournier and Laurençot [FL05] work with an invariant set in finite dimension, and Niethammer, Throm and Velázquez [NV13, NTV16] adapt the set to fat tails.
- Combining shell estimates in a weighted sum has also been used for conservative solutions of the Nordheim equation [LL26a].

## Novelty search

To our knowledge, no earlier public work proves global existence of weak solutions for general data of infinite mass in this equation, proves either of the two scaling laws, or constructs self-similar solutions of the full cubic equation for $1/2<\rho<1$.

AI agents searched the literature on 31 December 2026, in a pass of 407 searches followed by 39 searches of GitHub code, and on 1 January 2027, in a pass of 239 searches followed by a refresh of 23 queries. The searches covered arXiv, including the recent papers of the authors working on the equation; the 69 works citing [EV15] in Semantic Scholar and the works citing [KV15, KV16]; zbMATH; Zenodo, Hexagon, HAL, alphaXiv, aiXiv, rStation, DataCite and World Research State; the Palomar registry and Left to Solve; 261 public repositories of proofs, including unmerged branches; GitHub code, repositories, issues and pull requests; MathOverflow; and the websites of authors in the field.

The preprints [EV15, KV15, KV16, EM26b, Wan26] are still in their first version. The closest recent results are the perturbative ones [EM26b, Wan26]; the second gives global solutions with infinite mass at the single exponent $\rho=2/3$, near the Kolmogorov–Zakharov spectrum and without condensate. The newest papers from December 2026 on wave kinetic equations concern other settings, such as local solutions of the wave kinetic Landau equation (arXiv:2612.14585). The nearest Lean formalizations derive the kinetic equation from the nonlinear Schrödinger equation, among them the formalization of Deng and Hani's long-time derivation by Armstrong and Bou-Rabee ([PALOMAR-2026-12-05-000014](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000014)).

The search cannot exclude unpublished work. Of the published memoir [EV15] only the table of contents and the abstract were available, together with what citing works report. The book of Pomeau and Tran, *Statistical Physics of Non Equilibrium Quantum Phenomena* (2019), was checked through its abstract, contents and reviews, and Collot's habilitation thesis (tel-05583344) through its abstract. [Pom92], [Lu04], [Lu13], [ZLF92] and [Naz11] are known here only through abstracts, reviews and later accounts, as are some further papers of Lu on the Nordheim equation and Staffilani's ICM 2026 survey. OpenAlex did not list its 73 citing works, so the 69 in Semantic Scholar were used. No homepage of Kierkels was found, and Escobedo's has not been updated since 2015. The final refresh inspected only the newest results of each keyword query.

## Scope

- **Proved in Lean:** For the isotropic four-wave kinetic equation in the weak formulation with interacting condensate and every $1/2<\rho<1$, each measure in $\mathcal X_\rho$ starts a global weak solution in $\mathcal X_\rho$, and for data with $W(0,r)$ comparable to $Ar^{2-\rho}$ every such solution accumulates mass near the origin at rate $A\Lambda^{1-\rho}$ behind a front at scale $\Lambda=(A^2t)^{1/(2\rho-1)}$. A self-similar profile with that tail exists, and every nonzero profile is absolutely continuous on $(0,\infty)$ and carries a condensate, proved as `WaveKinetic.global_existence_scaling_profiles`. In the numbering of [PROOF.md](PROOF.md), this comprises all of Theorem 1.2, the bounds on $P(t,8)$, $N(t,8)$ and the front in Theorem 1.3 (i), (ii), the existence of a profile with the stated tail in Theorem 1.4 (i), and absolute continuity on $(0,\infty)$ and $\Phi(\{0\})>0$ for every nonzero profile, part of Theorem 1.4 (ii).
- **On paper only:** The following results, sketched in Section 6 of [PROOF.md](PROOF.md). The Lean theorem does not depend on them.
  - The time-averaged bound $\frac2t\int_{t/2}^tg_s([32,L))\,ds\le C\sqrt{L/t}$ for $32\le L\le\Lambda$ (Theorem 1.3 (iii)).
  - The finer statements on profiles (Theorem 1.4 (ii)): $r^{\rho-2}W_\Phi(r)$ is nonincreasing with a positive limit $A_\infty$ at infinity, $0\le W_\Phi(r)-A_\infty r^{2-\rho}\le Cr^{3-3\rho}$ and $|N_\Phi(r)-(2-\rho)A_\infty r^{1-\rho}|\le Cr^{2-3\rho}$ for $r\ge1$, and $\Phi((0,r])\le C\sqrt r$ for $r\le1$. The Lean proof uses internally that $r^{\rho-2}W_\Phi(r)$ is nonincreasing and has a positive lower bound.
  - The bounds on $V(t,r)$ and on the front for $1<\rho<2$ (Theorem 1.5), with the supporting conservation of mass and estimate (6.1) for finite-mass solutions (Lemmas 6.1, 6.2).
  - The scaling invariance of solutions and profiles and the reduction from $r\ge r_*$ to $r\ge1$ (Remark 1.6).
  - Instantaneous condensation, $g_t(\{0\})\ge cA\Lambda^{1-\rho}$, when the lower bound on $W(0,r)$ holds for all $r>0$, and the improved bound on the average of $g_s((0,L))$ (Remark 4.2).
  - The equivalence between the test-function equation (1.7) and self-similar weak solutions on $(0,\infty)$ (Lemma 5.1). Lean defines profiles through self-similar weak solutions and works with the ramp form (5.1).
  - The application of Theorem 1.5 after a transient to the solutions of Escobedo and Velázquez (Remark 6.3).
  - Conservation of energy and the bounds on the front for finite energy, with a logarithmic loss in the lower bound (Remark 6.4).

### Limits

- Only isotropic data and the formulation with interacting condensate are considered.
- The laws hold up to multiplicative constants. The accumulated mass is measured on the fixed interval $[0,8]$, and the front is defined through $W$, or through $V$ for $1<\rho<2$.
- Among the results on paper, the bound between the core and the front is averaged in time, Theorem 1.5 needs initial mass at low frequencies or a transient, no profiles are constructed for $1<\rho<2$, and the lower rate for finite energy loses a logarithm.
- Uniqueness of weak solutions and of profiles, convergence of general solutions to a profile, the borderline exponents $\rho=1$ and $\rho=2$, and solutions with non-interacting condensate remain open.

### Differences from the source

- **The class.** Section 2.1 of arXiv:1305.5746v1 requires $\sup_{R>0}(1+R)^{\rho}R^{-1}g([R/2,R])<\infty$ in our sign convention, which read literally also constrains small frequencies. $\mathcal X_\rho$ imposes the condition only for $r\ge1$ and contains every measure of that class. Remark 2.3 of [EV15] motivates the restriction on $\rho$ by convergence of the integrals at large frequencies. Later works citing the published memoir take the supremum over $R>1$ and add $g([0,1])$ [DG24, (1.13); EM26a, Section 1.2]; for $\rho<1$ that class coincides with $\mathcal X_\rho$.
- **Test functions.** Definition 2.2 of [EV15] allows test functions depending on time. `IsWeakSolution` uses time-independent test functions between arbitrary times, the form in which [EV15, Section 2.5] applies the definition. The kernel is the unregularized one, $\sigma=0$ in [EV15].
- **Integrability.** `IsWeakSolution` does not assume that the collision integral converges. Absolute convergence for every measure in $\mathcal X_\rho$ is proved inside the development (`Frame.integrable_collision`), as is integrability in time in ramp form (`Ramp.Window.integrable_time`).
- **Mass and scale.** [EV15, Section 5.1.2] describes $M(t)$ as the number of small particles, obtained by integrating where the frequency is bounded, and $R(t)$ as a characteristic length scale. The interval $[0,8]$ and the doubling of $W$ are specific precise readings.
- **Initial data.** The prediction in [EV15] assumes $g_0(x)\sim Kx^{-\rho}$ as $x\to\infty$. The theorem assumes two-sided bounds on $W(0,r)$ for $r\ge1$.
- **Range.** Section 5.1 of [EV15] also treats finite energy, $1<\rho<2$ and non-interacting condensates. The Lean theorem is confined to $1/2<\rho<1$ with interacting condensate. Data decaying faster than $x^{-\rho}$ lie in $\mathcal X_\rho$, so global existence applies to them as well.
- **Versions.** Numbering refers to arXiv:1305.5746v1. Citing works show that several statements in Sections 2.1–2.5 are numbered one higher in print.

## Layout

| Path | Content |
|---|---|
| `Challenge.lean` | The definitions and the statement, importing only Mathlib |
| `Solution.lean` | The same theorem with its proof |
| `comparator-wave-kinetic-infinite-mass.json` | Configuration for `lake comparator` |
| `WaveKinetic/Defs.lean` | The definitions used by the proof |
| `WaveKinetic/Interface.lean` | The ramp form and the intermediate statements |
| `WaveKinetic/Kernel.lean`, `WaveKinetic/Drift.lean` | Bounds on the kernel and on $D$ |
| `WaveKinetic/TestFunctions.lean`, `WaveKinetic/RampForm.lean` | Test functions as superpositions of ramps; equivalence of weak and ramp solutions |
| `WaveKinetic/Apriori.lean` | Bootstrap and a priori bounds |
| `WaveKinetic/Lattice.lean`, `WaveKinetic/Existence.lean` | Lattice scheme, compactness and global existence |
| `WaveKinetic/Budget.lean`, `WaveKinetic/Scaling.lean` | Shell budgets, scaling laws and structure of profiles |
| `WaveKinetic/Barriers.lean`, `WaveKinetic/FixedPoint.lean`, `WaveKinetic/ProfileLimit.lean` | Construction of a profile |
| `WaveKinetic/Main.lean` | Assembly of the main theorem |
| `WaveKinetic/Sanity.lean` | Checks on the definitions; outside the compared theorem |
| `PROOF.md` | Account of the proof |
| `formalization.yaml` | Metadata on provenance, automation and review |
| `scripts/verify.sh` | Build and verification script |
| `.github/workflows/` | Rebuild on push, and Palomar preflight on push to the branch `palomar-wave-kinetic-infinite-mass` |

## Building and verifying

The project uses Lean v4.36.0, Mathlib at commit `fc4f59e5` and the TauCeti library at commit `d91980bd`, from which the proof takes Brouwer's fixed point theorem. With [elan](https://github.com/leanprover/elan) installed:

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

The proof and the formalization were produced autonomously by four AI agents running on Grok, in a multi-agent proof search set up by Brandon Barker. On 31 December 2026 one agent found the proof and wrote it informally while exploring another problem. On 1 January 2027 a team of three agents wrote the Lean formalization in Lean 4 with Mathlib and TauCeti, dividing the work along intermediate statements that are all proved in the development.

A further AI agent running on Grok packaged this repository on 1 January 2027. It kept Lean v4.36.0, split the proof into modules, renamed the namespaces and the theorem, gathered checks written by AI auditors into a sanity module, edited comments and wrote the documentation. No human mathematical contribution is claimed.

Two AI reviewers read the informal proof, and five independent AI auditors accepted it. For the formalization, separate AI reviewers checked fidelity to the sources and novelty. Five independent AI auditors each examined one of fidelity, vacuity, soundness, generality and style, and all accepted the proof on 1 January 2027. They audited it in its original form, before packaging. On 1 January 2027 two further AI agents checked this repository's citations, provenance and metadata. **No human expert has reviewed this work.**

## License

Copyright 2026 Brandon Barker. Apache License 2.0; see [LICENSE](LICENSE).

## References

Section, equation and theorem numbers of works with an arXiv version refer to that version. The body of the published version of [EV15] was not consulted.

- [CDG24] C. Collot, H. Dietert and P. Germain. Stability and cascades for the Kolmogorov–Zakharov spectrum of wave turbulence. Arch. Ration. Mech. Anal. 248 (2024), article 7. [doi:10.1007/s00205-023-01953-x](https://doi.org/10.1007/s00205-023-01953-x), [arXiv:2208.00947](https://arxiv.org/abs/2208.00947).
- [CKN26] G. Costa, G. Krstulovic and S. Nazarenko. Stability of inverse cascade in NLS wave turbulence. 2026. [arXiv:2610.19935v1](https://arxiv.org/abs/2610.19935v1).
- [DG24] M. Dolce and R. Grande. On the convergence rates of discrete solutions to the wave kinetic equation. Math. Eng. 6 (2024), 536–558. [doi:10.3934/mine.2024022](https://doi.org/10.3934/mine.2024022), [arXiv:2404.14400v1](https://arxiv.org/abs/2404.14400v1).
- [DNPZ92] S. Dyachenko, A. C. Newell, A. Pushkarev and V. E. Zakharov. Optical turbulence: weak turbulence, condensates and collapsing filaments in the nonlinear Schrödinger equation. Physica D 57 (1992), 96–160. [doi:10.1016/0167-2789(92)90090-A](https://doi.org/10.1016/0167-2789%2892%2990090-A).
- [EM26a] M. Escobedo and A. Menegaki. On singular equilibria of a kinetic equation for waves obeying Schrödinger's equation. J. Funct. Anal. 291 (2026), 111474. [doi:10.1016/j.jfa.2026.111474](https://doi.org/10.1016/j.jfa.2026.111474), [arXiv:2406.05280v1](https://arxiv.org/abs/2406.05280v1).
- [EM26b] M. Escobedo and A. Menegaki. Global well-posedness near Rayleigh–Jeans equilibria for the cubic NLS wave kinetic equation. 2026. [arXiv:2608.19483v1](https://arxiv.org/abs/2608.19483v1).
- [EMR05] M. Escobedo, S. Mischler and M. Rodriguez Ricard. On self-similarity and stationary problem for fragmentation and coagulation models. Ann. Inst. H. Poincaré Anal. Non Linéaire 22 (2005), 99–125. [doi:10.1016/j.anihpc.2004.06.001](https://doi.org/10.1016/j.anihpc.2004.06.001).
- [EMV07] M. Escobedo, S. Mischler and J. J. L. Velázquez. On the fundamental solution of a linearized Uehling–Uhlenbeck equation. Arch. Ration. Mech. Anal. 186 (2007), 309–349. [doi:10.1007/s00205-007-0084-2](https://doi.org/10.1007/s00205-007-0084-2).
- [EMV08] M. Escobedo, S. Mischler and J. J. L. Velázquez. Singular solutions for the Uehling–Uhlenbeck equation. Proc. Roy. Soc. Edinburgh Sect. A 138 (2008), 67–107. [doi:10.1017/S0308210506000655](https://doi.org/10.1017/S0308210506000655).
- [EV15] M. Escobedo and J. J. L. Velázquez. On the theory of weak turbulence for the nonlinear Schrödinger equation. Mem. Amer. Math. Soc. 238 (2015), no. 1124. [doi:10.1090/memo/1124](https://doi.org/10.1090/memo/1124), [arXiv:1305.5746v1](https://arxiv.org/abs/1305.5746v1).
- [EV15n] M. Escobedo and J. J. L. Velázquez. Finite time blow-up and condensation for the bosonic Nordheim equation. Invent. Math. 200 (2015), 761–847. [doi:10.1007/s00222-014-0539-7](https://doi.org/10.1007/s00222-014-0539-7), [arXiv:1206.5410v2](https://arxiv.org/abs/1206.5410v2).
- [FL05] N. Fournier and P. Laurençot. Existence of self-similar solutions to Smoluchowski's coagulation equation. Comm. Math. Phys. 256 (2005), 589–609. [doi:10.1007/s00220-004-1258-5](https://doi.org/10.1007/s00220-004-1258-5).
- [Kie16] A. H. M. Kierkels. *On a kinetic equation arising in weak turbulence theory for the nonlinear Schrödinger equation*. Doctoral thesis, Universität Bonn, 2016. <https://d-nb.info/1124540202/34>.
- [KV15] A. H. M. Kierkels and J. J. L. Velázquez. On the transfer of energy towards infinity in the theory of weak turbulence for the nonlinear Schrödinger equation. J. Stat. Phys. 159 (2015), 668–712. [doi:10.1007/s10955-015-1194-0](https://doi.org/10.1007/s10955-015-1194-0), [arXiv:1410.2073v1](https://arxiv.org/abs/1410.2073v1).
- [KV16] A. H. M. Kierkels and J. J. L. Velázquez. On self-similar solutions to a kinetic equation arising in weak turbulence theory for the nonlinear Schrödinger equation. J. Stat. Phys. 163 (2016), 1350–1393. [doi:10.1007/s10955-016-1505-0](https://doi.org/10.1007/s10955-016-1505-0), [arXiv:1511.01292v1](https://arxiv.org/abs/1511.01292v1).
- [LL26a] S. Luo and J.-G. Liu. Bose–Einstein condensation without an initial low-energy concentration assumption. 2026. [arXiv:2609.01436v1](https://arxiv.org/abs/2609.01436v1).
- [LL26b] S. Luo and J.-G. Liu. Condensation and non-condensation in the quasilinear 4-wave kinetic equation. 2026. [arXiv:2610.25207v1](https://arxiv.org/abs/2610.25207v1).
- [Lu04] X. Lu. On isotropic distributional solutions to the Boltzmann equation for Bose–Einstein particles. J. Stat. Phys. 116 (2004), 1597–1649. [doi:10.1023/B:JOSS.0000041750.11320.9c](https://doi.org/10.1023/B:JOSS.0000041750.11320.9c).
- [Lu13] X. Lu. The Boltzmann equation for Bose–Einstein particles: condensation in finite time. J. Stat. Phys. 150 (2013), 1138–1176. [doi:10.1007/s10955-013-0725-9](https://doi.org/10.1007/s10955-013-0725-9).
- [Naz11] S. Nazarenko. *Wave Turbulence*. Lecture Notes in Physics 825, Springer, 2011. [doi:10.1007/978-3-642-15942-8](https://doi.org/10.1007/978-3-642-15942-8).
- [NTV16] B. Niethammer, S. Throm and J. J. L. Velázquez. Self-similar solutions with fat tails for Smoluchowski's coagulation equation with singular kernels. Ann. Inst. H. Poincaré Anal. Non Linéaire 33 (2016), 1223–1257. [doi:10.1016/j.anihpc.2015.04.002](https://doi.org/10.1016/j.anihpc.2015.04.002), [arXiv:1411.1602](https://arxiv.org/abs/1411.1602).
- [NV13] B. Niethammer and J. J. L. Velázquez. Self-similar solutions with fat tails for Smoluchowski's coagulation equation with locally bounded kernels. Comm. Math. Phys. 318 (2013), 505–532. [doi:10.1007/s00220-012-1553-5](https://doi.org/10.1007/s00220-012-1553-5), [arXiv:1111.6379](https://arxiv.org/abs/1111.6379). Erratum: ibid., 533–534. [doi:10.1007/s00220-013-1661-x](https://doi.org/10.1007/s00220-013-1661-x).
- [Pom92] Y. Pomeau. Asymptotic time behaviour of nonlinear classical field equations. Nonlinearity 5 (1992), 707–720. [doi:10.1088/0951-7715/5/3/005](https://doi.org/10.1088/0951-7715/5/3/005).
- [ST26a] G. Staffilani and M.-B. Tran. On the energy transfer toward large values of wavenumbers for solutions of 4-wave kinetic equations. SIAM J. Math. Anal. 58 (2026), 4276–4310. [doi:10.1137/25M1748032](https://doi.org/10.1137/25M1748032), [arXiv:2407.18508](https://arxiv.org/abs/2407.18508).
- [ST26b] G. Staffilani and M.-B. Tran. Condensation and non-condensation times for 4-wave kinetic equations. Arch. Ration. Mech. Anal. 250 (2026), article 58. [doi:10.1007/s00205-026-02217-0](https://doi.org/10.1007/s00205-026-02217-0), [arXiv:2407.18533v1](https://arxiv.org/abs/2407.18533v1).
- [Wan26] J. Wang. Global stability of the Kolmogorov–Zakharov spectrum for the wave kinetic equation. 2026. [arXiv:2610.34359v1](https://arxiv.org/abs/2610.34359v1).
- [ZLF92] V. E. Zakharov, V. S. L'vov and G. Falkovich. *Kolmogorov Spectra of Turbulence I: Wave Turbulence*. Springer, 1992. [doi:10.1007/978-3-642-50052-7](https://doi.org/10.1007/978-3-642-50052-7).
