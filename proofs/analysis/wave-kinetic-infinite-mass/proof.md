# Global weak solutions, scaling laws and self-similar profiles with infinite mass for the wave kinetic equation

Brandon Barker, <https://brandonbarker.me/proofs/>

## Abstract

We consider the isotropic four-wave kinetic equation of the three-dimensional cubic nonlinear Schrödinger equation in the weak formulation of Escobedo and Velázquez, in which a condensate at zero frequency interacts with the other waves. For a nonnegative measure $g$ on $[0,\infty)$ put $W_g(r)=\int (r-x)_+\,dg(x)$. Fix $1/2<\rho<1$ and let $\mathcal{X}_\rho$ be the class of measures with $\sup_{r\ge 1} r^{\rho-2}W_g(r)<\infty$, a class that contains measures of infinite mass. Every $g_0\in\mathcal{X}_\rho$ starts a global weak solution in $\mathcal{X}_\rho$, and every such solution obeys quantitative bounds on the drift of its tail. If $\kappa A r^{2-\rho}\le W_{g_0}(r)\le A r^{2-\rho}$ for all $r\ge 1$, with $0<\kappa\le 1$, then for every weak solution and all large $\Lambda=(A^2t)^{1/(2\rho-1)}$ the mass on $[0,8]$ is comparable to $A\Lambda^{1-\rho}$ and the front at which $W$ has doubled is comparable to $\Lambda$. These bounds have the exponents of the laws $t^{(1-\rho)/(2\rho-1)}$ and $t^{1/(2\rho-1)}$ predicted by Escobedo and Velázquez. We construct a self-similar profile $\Phi$ in this class with $r^{2-\rho}\le W_\Phi(r)\le r^{2-\rho}+Br^{3-3\rho}$ for large $r$, and show that every nonzero self-similar profile in the class is absolutely continuous away from the origin and has an atom at the origin. The proofs express the equation through the monotone family $W(\cdot,r)$. All results have been formalized in Lean.

*2020 Mathematics Subject Classification.* Primary 45G05, 35Q20; Secondary 35B40, 35D30, 35C06.

*Key words and phrases.* Wave kinetic equation, weak turbulence, weak solutions, infinite mass, scaling laws, self-similar solutions, condensation, formal verification.

## 1. Introduction

### 1.1. The equation and the question

Weak turbulence theory describes the statistical evolution of weakly interacting waves by a kinetic equation for the wave spectrum [29, 21]. For the cubic nonlinear Schrödinger equation in three dimensions and for isotropic spectra, the equation takes a simple form in the variable $x=\lvert k\rvert^2$, where $k$ is the wave vector, and the mass density $g(t,x)=\sqrt x\,f(t,x)$, where $f$ is the spectrum. Following [11, (1.7), (1.8)],

$$\begin{aligned}\partial_tg_1=\iint\min_{1\le i\le4}\sqrt{x_i}\,\Bigl[&\Bigl(\frac{g_1}{\sqrt{x_1}}+\frac{g_2}{\sqrt{x_2}}\Bigr)\frac{g_3g_4}{\sqrt{x_3x_4}}\\&-\Bigl(\frac{g_3}{\sqrt{x_3}}+\frac{g_4}{\sqrt{x_4}}\Bigr)\frac{g_1g_2}{\sqrt{x_1x_2}}\Bigr]dx_3\,dx_4,\end{aligned} \tag{1.1}$$

where $x_2=x_3+x_4-x_1$, $g_i=g(t,x_i)$, and the integral runs over $x_2,x_3,x_4>0$. Formally, the mass $\int g\,dx$ and the energy $\int xg\,dx$ are conserved [16, Section 1].

Solutions of (1.1) tend to move mass toward low frequencies, where it may collect in an atom at $x=0$, called the condensate, while energy moves toward high frequencies. Escobedo and Velázquez [11, Section 2.1] introduced a weak formulation for measure-valued solutions in which the condensate takes part in the interactions. It is modeled on Lu's measure-valued solutions of the Boltzmann–Nordheim equation [17], as [11, Section 2.1] records. For a test function $\varphi$ and $x,y,z>0$, let $\mathcal K[\varphi](x,y,z)$ be the average over the six permutations $(p,q,s)$ of $(x,y,z)$ of

$$\frac{\min\{\sqrt p,\sqrt q,\sqrt s,\sqrt{(p+q-s)_+}\}}{\sqrt{pqs}}\bigl(\varphi(p+q-s)+\varphi(s)-\varphi(p)-\varphi(q)\bigr), \tag{1.2}$$

extended by continuity to $[0,\infty)^3$. This symmetrized kernel and its continuous extension are taken from [11, Lemma 2.4 and Proposition 2.21]. We write $\langle g^{\otimes3},\mathcal K[\varphi]\rangle$ for $\iiint\mathcal K[\varphi]\,dg\,dg\,dg$.

Throughout, section, equation and theorem numbers of works with an arXiv version refer to the arXiv version listed in the bibliography; those of [9, 13] refer to the authors' manuscripts. Of the printed memoir [11] only the table of contents and the abstract were available to us; works citing the printed version indicate that several statements in its Sections 2.1–2.5 carry a number one higher than in arXiv:1305.5746v1. Chapter 2 of [11] uses the opposite sign for the exponent $\rho$. We follow the convention of its Chapter 5, in which $g$ decays like $x^{-\rho}$.

Escobedo and Velázquez proved local existence of mild solutions for data decaying like $x^{-\rho}$ with $\rho>1/2$ [11, Theorem 2.16], a threshold they regard as optimal in a suitable sense [11, Remark 2.17], and global existence of weak solutions for data of finite mass with $1<\rho<2$ [11, Theorem 2.18]. Of the range $\rho>1/2$ in general they wrote that global weak solutions could likely be obtained, “but the proof would require a careful study of the transfer of mass taking place at the region $\omega\rightarrow\infty$” (their $\omega$ is our $x$), and that “due to the cubic nonlinearity of the problem a simple Gronwall argument does not allow to obtain global existence” [11, Section 2.5].

For initial data $g_0(x)\sim Kx^{-\rho}$ as $x\to\infty$, they predicted [11, Section 5.1.2] that the number $M(t)$ of particles at small frequencies increases while a characteristic frequency scale $R(t)$ grows, and proposed the form $g(t,\cdot)=M(t)\delta_0+R^{-\rho}G(t,\cdot/R)$ [11, (5.10)]. For $1<\rho<2$, where the total mass is finite, the predicted law is $R=t^{1/\rho}$. For $1/2<\rho<1$, where it is infinite, the laws are $R=t^{1/(2\rho-1)}$ and $M=t^{(1-\rho)/(2\rho-1)}$, which are said to give “the characteristic rescaling for the self-similar solutions”. This range contains the exponent $\rho=2/3$ of the Kolmogorov–Zakharov spectrum for the inverse mass cascade. They added that “a rigorous construction of the self-similar solutions described in this and previous Sections is not currently available” [11, Section 5.1.3]. Their list of open problems [11, Section 5.2] includes “Prove of \[sic\] disprove global existence of weak solutions of the Wave Turbulence Equation without finite mass” and “Prove or disprove rigorously the asymptotic results conjectured for the transfer of mass and energy in Section 5.1”.

This paper addresses the first question for $1/2<\rho<1$ and the part of the second that concerns the same range and an interacting condensate. We work in a class of measures defined by a bound on the growth of the integrated mass. Every initial measure in this class starts a global weak solution (Theorem 1.2). When the integrated mass of the initial datum grows like that of $x^{-\rho}$, every weak solution obeys both predicted laws up to multiplicative constants, for specific definitions of the scale and of the accumulated mass (Theorem 1.3). A self-similar solution exists, and every nonzero self-similar profile in the class carries a condensate (Theorem 1.4). All results of this paper have been formalized in Lean [30]; Appendix A gives the correspondence. The nearest existing Lean formalizations, among them that of Armstrong and Bou-Rabee [1], concern the derivation of the kinetic equation from the Schrödinger equation.

### 1.2. Earlier work

*Dimensional arguments.* Scaling arguments for the long-time behavior of (1.1) go back to Pomeau [24]. According to [16, Section 1], he treated the cases of finite energy and of a Kolmogorov–Zakharov tail; see also [11, Section 5.1.1]. Dyachenko, Newell, Pushkarev and Zakharov [5, Section 3.6, (3.75), p. 123] derived exponents for a self-similar front moving toward small wave numbers and driven by a constant production of particles. For the three-dimensional Schrödinger equation these give a frequency scale growing like $t^3$ with mass growing like $t$, which are the values at $\rho=2/3$ of the laws above. General treatments are the monographs [29, 21], which we know through their tables of contents, reviews and later accounts.

*Monotonicity and related facts.* The integral of a convex test function against a solution is nondecreasing in time. Lu [18] found this property for the Boltzmann–Nordheim equation, according to [12, Section 4], and [11, Section 2.5.2] carried it over to (1.1). Ramp test functions are used in [11, Lemma 2.25 and Theorem 2.39], and [11, Section 2.7, Lemma 2.36] represents the collision term through a mass flux. For finite mass, weak solutions converge to a Dirac mass [11, Theorem 3.2]. Lu [18] obtained instantaneous condensation for the Boltzmann–Nordheim equation from data singular at the origin, as [11, Section 3.4] records. When the energy is finite as well, [11, Proposition 3.11 and Remark 3.12] bounds from above the speed at which energy moves to large frequencies. The Kolmogorov–Zakharov spectrum together with a linearly growing atom at the origin solves (1.1) in the other formulation of [11], in which the condensate does not interact [11, Corollary 2.34].

*The quadratic limit.* When the mass is finite, most collisions at large times involve one particle of the condensate, and (1.1) is formally approximated by a quadratic coagulation–fragmentation equation [11, Section 5.1.1]. Kierkels and Velázquez constructed self-similar solutions of that equation with finite energy [15, Theorem 1.23] and with tails $x^{-\rho}$ for $1<\rho<2$ [16, Theorem 2.24]; see also [15, Remark 3.14] for an explicit measure of infinite mass satisfying the weak form of that equation. For $1/2<\rho<1$ they observed that terms cubic in the non-condensed part cannot be ignored and expected self-similar solutions of the form $M(t)\delta_0+t^{-\rho/(2\rho-1)}\Phi(x/t^{1/(2\rho-1)})$. They added that “dimensional analysis alone is insufficient to determine the exact scaling law for $M$. However, it suggests that $M\sim t^\alpha$ for $\alpha\le\frac{1-\rho}{2\rho-1}$” [16, Section 1]. In [16], $M$ denotes the mass located at the origin. Kierkels's thesis [14, Section 4.3, pp. 74–75] derives the same exponents and a profile equation formally, and notes that “it is by no means obvious that the mass of the condensate should grow as the power law”.

*Later work on the cubic equation.* Global solutions with infinite mass have been constructed near specific spectra: for small perturbations of nonsingular Rayleigh–Jeans equilibria, with exponential relaxation [7], and of the Kolmogorov–Zakharov spectrum without condensate [28, Theorem 1.3]. Earlier work near the latter concerns the linearized equation [9, Theorem 2.2], local existence for data behaving like this spectrum near the origin [10, Theorem 2.1], and stationary perturbations [2]. In 2026 Escobedo and Menegaki summarized the global weak theory as having been constructed “for a large class of initial measures with total finite mass” [7, Section 1.5.2]. For data supported on the positive integers, Dolce and Grande [4, Theorem 1.1] obtained a $t^{-1/2}$ bound on the mass outside the lowest site, and they also studied a quadratic toy model. Condensation and energy transfer with finite mass are treated in [6], [25, Theorem 3] and [26], and for a product kernel in [20, Theorems 1.5 and 1.6]; forthcoming work on conservation and loss of energy for the solutions constructed there is announced in [20, Remark 1.7]. Costa, Krstulovic and Nazarenko [3] studied the inverse cascade with and without condensate by theoretical arguments supported by numerical simulation.

### 1.3. Setting

Let $\mathcal M_+$ be the set of nonnegative Radon measures on $[0,\infty)$, that is, Borel measures that are finite on compact sets. We equip it with the vague topology, given by duality with the continuous compactly supported functions $C_c([0,\infty))$. For $g\in\mathcal M_+$ and $r>0$ put

$$W_g(r)=\int(r-x)_+\,dg(x),\qquad P_g(r)=\frac{W_g(r)}r,\qquad N_g(r)=g([0,r]). \tag{1.3}$$

We call $W_g$ the *ramp transform* of $g$. The quantity $P_g(r)=\int(1-x/r)_+\,dg$ is a smoothed version of the mass below $r$.

Fix $1/2<\rho<1$ and set

$$\begin{gathered}\beta=\frac1{2\rho-1},\qquad\gamma=(1-\rho)\beta,\\ \lVert g\rVert_\rho=\sup_{r\ge1}r^{\rho-2}W_g(r),\qquad\mathcal X_\rho=\{g\in\mathcal M_+:\lVert g\rVert_\rho<\infty\}.\end{gathered} \tag{1.4}$$

For an amplitude $A\ge0$ and $t\ge0$ put $\Lambda(t)=(A^2t)^\beta$. The condition defining $\mathcal X_\rho$ constrains only radii $r\ge1$. If $\lVert g\rVert_\rho\le A$, then $N_g(r)\le4Ar^{1-\rho}$ for $r\ge1/2$, by (2.1) below. The class contains measures of infinite mass: the profile constructed in Theorem 1.4(i) satisfies $N_\Phi(r)\ge P_\Phi(r)\ge r^{1-\rho}$. For a curve $t\mapsto g_t$ we write $W(t,r)$ for $W_{g_t}(r)$, and likewise $P(t,r)$ and $N(t,r)$.

**Definition 1.1.** Let $I\subset[0,\infty)$ be an interval. A *weak solution* of (1.1) on $I$ is a vaguely continuous map $I\ni t\mapsto g_t\in\mathcal X_\rho$ such that $\sup_{t\in J}\lVert g_t\rVert_\rho<\infty$ for every compact interval $J\subset I$ and

$$\begin{gathered}\int\varphi\,dg_t-\int\varphi\,dg_s=\int_s^t\langle g_\tau^{\otimes3},\mathcal K[\varphi]\rangle\,d\tau\\ \text{for all }s<t\text{ in }I\text{ and }\varphi\in C_c^2([0,\infty)).\end{gathered} \tag{1.5}$$

Here $C_c^2([0,\infty))$ consists of the twice continuously differentiable functions on $[0,\infty)$ that vanish for large $x$. The collision integral converges absolutely for every measure in $\mathcal X_\rho$. Along every curve satisfying the other requirements of the definition, its expression through ramp functions is integrable on $[s,t]$; see Lemma 2.6 and its proof. We use only the intervals $I=[0,\infty)$ and $I=(0,\infty)$.

### 1.4. Main results

**Theorem 1.2** (Global existence and control of the tail). Let $1/2<\rho<1$. For every $g_0\in\mathcal X_\rho$ there exists a weak solution on $[0,\infty)$ with initial value $g_0$. Moreover, there is a constant $C>0$ depending only on $\rho$ such that every weak solution on $[0,\infty)$ with $\lVert g_0\rVert_\rho\le A$ satisfies, for all $t\ge0$,

$$\begin{gathered}0\le W(t,r)-W(0,r)\le CA^3t\,r^{3-3\rho}\\ \text{for all }r\ge\max\{1,(CA^2t)^\beta\},\end{gathered} \tag{1.6}$$

$$N(t,r)\le CA\max\{r,1,\Lambda(t)\}^{1-\rho}\quad\text{for all }r>0. \tag{1.7}$$

For a weak solution $g$ on $[0,\infty)$ and $t\ge0$ define the *front*

$$R(t)=\sup\bigl(\{r\ge1:W(t,r)\ge2W(0,r)\}\cup\{1\}\bigr), \tag{1.8}$$

the supremum of the radii at which the ramp transform has at least doubled.

**Theorem 1.3** (Scaling laws). Let $1/2<\rho<1$ and $0<\kappa\le1$. There are constants $c,C,\Lambda_*>0$ depending only on $\rho$ and $\kappa$ with the following property. Let $g$ be a weak solution on $[0,\infty)$ such that $\kappa Ar^{2-\rho}\le W(0,r)\le Ar^{2-\rho}$ for all $r\ge1$, and let $t>0$ satisfy $\Lambda=\Lambda(t)=(A^2t)^\beta\ge\Lambda_*$. Then

- (i) $cA\Lambda^{1-\rho}\le P(t,8)\le N(t,8)\le CA\Lambda^{1-\rho}$;
- (ii) the set defining $R(t)$ in (1.8) is bounded above and $c\Lambda\le R(t)\le C\Lambda$.

Since $\Lambda(t)^{1-\rho}=(A^2t)^\gamma$, these bounds have the exponents of the laws $R=t^{1/(2\rho-1)}$ and $M=t^{(1-\rho)/(2\rho-1)}$ predicted in [11, Section 5.1.2]. The exponent $\gamma$, which [16, Section 1] suggested as an upper bound for the growth exponent of the mass at the origin, is attained by the mass on $[0,8]$. Theorem 1.3 does not assert that this mass sits at the origin itself. In the different setting of forced simulations with an undamped condensate, [3, Section 5.1, (28), (29)] reports linear growth of the condensate, a propagating thermalization front, and decay like $t^{-1/2}$ of the spectrum at fixed wave number.

For $\Phi\in\mathcal M_+$ and $t>0$ define the measure $g_t$ by

$$\int\psi\,dg_t=t^\gamma\int\psi(t^\beta x)\,d\Phi(x)\qquad\text{for all }\psi\in C_c([0,\infty)). \tag{1.9}$$

Thus $g_t$ is $t^\gamma$ times the image of $\Phi$ under $x\mapsto t^\beta x$. A *self-similar profile*, or simply a *profile*, is a measure $\Phi\in\mathcal X_\rho$ for which $t\mapsto g_t$ is a weak solution on $(0,\infty)$.

**Theorem 1.4** (Self-similar profiles). Let $1/2<\rho<1$.

- (i) There exist a profile $\Phi$ and constants $B,r_0>0$ such that $W_\Phi(r)\ge r^{2-\rho}$ for all $r>0$ and $W_\Phi(r)\le r^{2-\rho}+Br^{3-3\rho}$ for all $r\ge r_0$.
- (ii) Every nonzero profile $\Phi$ is absolutely continuous with respect to Lebesgue measure on $(0,\infty)$ and satisfies $\Phi(\{0\})>0$.

Since $3-3\rho<2-\rho$, the bounds in part (i) describe, in integrated form, a tail decaying like $x^{-\rho}$. Part (ii) is the measure-valued counterpart of the decomposition into a condensate and a rescaled density anticipated in [11, Section 5.1.2] and [16, Section 1].

### 1.5. Relation to the questions as posed

*The class.* In our sign convention, [11, Section 2.1] requires $\sup_{r>0}(1+r)^\rho r^{-1}g([r/2,r])<\infty$, which read literally also constrains small frequencies. The restriction on $\rho$ is motivated in [11, Remark 2.3] by convergence of the integrals at large frequencies, and [11, Section 2.1] notes that this range includes data of infinite mass. Later works citing the printed memoir take the supremum over $r>1$ and add $g([0,1])$ [4, (1.13)], [6, Section 1.2]. Our class $\mathcal X_\rho$ instead bounds $r^{\rho-2}W_g(r)$ for $r\ge1$, in the manner of the norm used for $1<\rho\le2$ in [16, (2.1), (2.2)]. The formal proof is carried out entirely in $\mathcal X_\rho$ and does not compare the two classes. It shows that $\lVert g\rVert_\rho\le A$ implies $N_g(r)\le4Ar^{1-\rho}$ for $r\ge1/2$.

*Test functions.* Definition 2.2 of [11] allows test functions depending on time. We use time-independent test functions between arbitrary times, the form in which [11, Section 2.5] applies the definition. Our kernel is the unregularized one, $\sigma=0$ in [11].

*Initial data, mass and scale.* The prediction in [11, Section 5.1.2] assumes $g_0(x)\sim Kx^{-\rho}$ as $x\to\infty$, whereas Theorem 1.3 assumes two-sided bounds on $W(0,r)$ for $r\ge1$. There $M(t)$ is described as the number of small particles, obtained by integrating where the frequency is bounded, and $R(t)$ as a characteristic length scale. The interval $[0,8]$ and the doubling of $W$ are specific precise readings of these notions.

*Range.* Section 5.1 of [11] also treats finite energy, the range $1<\rho<2$ and non-interacting condensates. Theorems 1.2–1.4 concern $1/2<\rho<1$ with interacting condensate. The condition defining $\mathcal X_\rho$ is one-sided, so Theorem 1.2 covers every measure whose ramp transform grows at most like $r^{2-\rho}$.

### 1.6. What is new

To our knowledge the following are new: global weak solutions for every initial measure in $\mathcal X_\rho$, with the quantitative bound (1.6) on the drift of the tail; two-sided proofs of both scaling laws for every weak solution in the class for which $W(0,r)$ is comparable to $Ar^{2-\rho}$, which fixes the growth exponent of the accumulated mass; the existence of a self-similar solution of the full cubic equation in this range; and the facts that every nonzero profile is absolutely continuous away from the origin and carries a condensate.

The questions, the exponents and the form of the self-similar solutions were known [11, Sections 5.1.2 and 5.2], [16, Section 1], [14, Section 4.3], after [24, 5]. So were measure-valued solutions and instantaneous condensation for the Boltzmann–Nordheim equation [17, 18], and the weak formulation, the symmetrized kernel, the monotonicity formula, the ramp test function, the flux representation and the upper bound on the speed of energy transfer [18, 12, 11]. For measures of finite mass, global existence was known [11, Theorem 2.18], and $\mathcal X_\rho$, being defined by a one-sided bound, also admits finite measures such as the lattice approximations used in Section 3. Several of our arguments adapt those developed for the quadratic limit equation: summing budgets over geometric shells, which [15, Section 3.2] uses for a $\sqrt r$ bound on the mass near the origin and for its estimates on instantaneous condensation; the description of power-law tails through a family of functionals indexed by a radius [16, (2.1)]; and the construction of profiles in an invariant set together with the analysis of their regularity and tails [16, Sections 3–5]. The construction of profiles through an invariant convex set and a fixed point theorem comes from coagulation theory [8, Theorem 1.2], [13, 23, 22]. A weighted combination of shell estimates has also been used for conservative solutions of the Nordheim equation [19, Section 5].

In method, the new elements are the use of the decay of the ramp kernel for distant triples to bound the influx from infinity, the bootstrap confined to frequencies beyond the front, the treatment of shell budgets when the mass itself grows in time, and the lattice fixed point inside barriers for $W$.

### 1.7. Outline of the proofs

Everything rests on the family $W(\cdot,r)$. Along solutions each $W(\cdot,r)$ is nondecreasing, and its derivative $D(\cdot,r)$ is the integral against $g^{\otimes3}$ of an explicit nonnegative kernel $k_r$. Every test function is a superposition of the ramps $(r-\cdot)_+$, so weak solutions are exactly the solutions of $\partial_tW=D$ (Section 2).

Triples whose largest entry $c$ is much larger than $r$ contribute $O(r/c)$ to $k_r$. As a result $D(r)\le C_0A^3r^{3-3\rho}$ whenever $W(q)\le Aq^{2-\rho}$ for $q\ge r$. The relative drift $A^2t\,r^{1-2\rho}$ is small beyond the scale $\Lambda(t)$, and a bootstrap confined to that region replaces the Gronwall argument that fails for the cubic nonlinearity. Solutions are obtained as limits of explicit Euler schemes on lattices (Section 3).

Conversely, $k_r$ is bounded below when one entry lies below $r/4$ and the other two lie in $[r,5r/4)$. The growth of $W(\cdot,r)$ therefore pays for the mass in that shell. Summing such budgets over geometric shells, relative to the mass currently below a radius of order $\Lambda$, forces mass into $[0,8]$. The lower bound on the front follows directly from this accumulated mass, and the upper bound from (1.6) (Section 4).

The profile is a limit of stationary solutions of a lattice scheme with upwind transport, found by Brouwer's fixed point theorem inside a polytope cut out by barriers for $W$. For every nonzero profile, the amplitude $r^{\rho-2}W_\Phi(r)$ is nonincreasing and bounded below by a positive constant, the profile equation gives absolute continuity, and shell budgets near the origin force an atom there (Section 5).

### 1.8. Limits

We consider only isotropic data and the formulation with interacting condensate. The class of data is defined through $W$ for $r\ge1$. The laws hold up to multiplicative constants, with the accumulated mass measured on the fixed interval $[0,8]$ and the front defined through $W$. We do not address uniqueness of weak solutions or of profiles, convergence of general solutions to a profile, the borderline exponents $\rho=1$ and $\rho=2$, or solutions with non-interacting condensate.

## 2. The ramp transform

Throughout Sections 2–5 the exponent $\rho\in(1/2,1)$ is fixed. We use repeatedly the elementary relations

$$P_g(r)\le N_g(r)\le \frac{W_g(2r)}{r}=2P_g(2r),\qquad P_g(r)\le P_g(r')\quad\text{for }0<r\le r', \tag{2.1}$$

which hold because $(1-x/r)_+\le \mathbf 1_{[0,r]}(x)\le (2r-x)_+/r$ for $x\ge0$ and $(1-x/r)_+$ is nondecreasing in $r$. The function $W_g$ is continuous and nondecreasing, $W_g(r)=\int_0^r N_g(q)\,dq$ for $r\ge0$, and $(v-u)N_g(u)\le W_g(v)-W_g(u)\le(v-u)g([0,v))$ for $0\le u\le v$.

### 2.1. The kernel

For $(x,y,z)\in[0,\infty)^3$ let $a\le b\le c$ be its increasing rearrangement and put $d=b-a$, $l=c-b$ and $e=a+b-c$. For $b>0$ define

$$\begin{aligned}\mathcal K[\varphi](x,y,z)=\frac13\Bigl[&\frac{\varphi(c+d)+\varphi(c-d)-2\varphi(c)}{\sqrt{bc}}\\&+\sqrt{\frac{e_+}{abc}}\bigl(\varphi(c)+\varphi(e)-\varphi(a)-\varphi(b)\bigr)\Bigr],\end{aligned} \tag{2.2}$$

where the second term is read as $0$ if $e\le0$, and set $\mathcal K[\varphi]=0$ if $b=0$. For $a>0$ this is the permutation average (1.2). Indeed, the two permutations with $s=a$ contribute the factor $\sqrt a/\sqrt{abc}=1/\sqrt{bc}$ and the difference $\varphi(c+d)+\varphi(a)-\varphi(b)-\varphi(c)$, the two with $s=b$ contribute the same factor and $\varphi(c-d)+\varphi(b)-\varphi(a)-\varphi(c)$, and the two with $s=c$ contribute $\sqrt{e_+/abc}$ and the second difference in (2.2). This is the ordered form of [11, Lemma 2.23]. If $e>0$, then $l<a\le b$, so $b>c/2$, and $e\le a$.

For $r>0$ and the ramp $\varphi=(r-\cdot)_+$ the two differences in (2.2) are the tent and the trapezoid

$$T_r=(d-\lvert r-c\rvert)_+,\qquad \Pi_r=\min\{r-e,\,l,\,c-r\}_+,$$

as one checks by considering the position of $r$ relative to the four points involved. We write

$$k_r=\mathcal K[(r-\cdot)_+]=\frac13\Bigl[\frac{T_r}{\sqrt{bc}}+\sqrt{\frac{e_+}{abc}}\,\Pi_r\Bigr],\qquad D_g(r)=\langle g^{\otimes3},k_r\rangle, \tag{2.3}$$

with the same conventions, and $D(t,r)=D_{g_t}(r)$. We call $D$ the *drift*. The nonnegativity of $k_r$ is the monotonicity property for convex test functions, found by Lu [18] for the Boltzmann–Nordheim equation according to [12, Section 4] and carried over to the present equation in [11, Section 2.5.2]. Ramp test functions appear in [11, Lemma 2.25 and Theorem 2.39]. A related description of the collision term through a mass flux is given in [11, Section 2.7].

Let $\theta_S(x)=\min\{1,\sqrt{S/x}\}$ for $S>0$ and $x\ge0$, with $\theta_S(0)=1$.

**Lemma 2.1.** Let $r>0$.

- (i) $0\le k_r\le1$, and $k_r=0$ if $2c\le r$.

- (ii) If $c\ge2r$, then $k_r\le (r/c)\,\theta_r(a)$ when $c<2b$ and $k_r=0$ when $c\ge2b$.

- (iii) $k_r(x,y,z)\le\theta_{2r}(x)\,\theta_{2r}(y)\,\theta_{2r}(z)$.

- (iv) If $a\le r/4$ and $r\le b\le c\le\frac54r$, then $k_r\ge2/15$. Consequently, for every $g\in\mathcal X_\rho$,

  $$D_g(r)\ge\frac25\,N_g(r/4)\,g([r,5r/4))^2 .$$

*Proof.* (i) We have $T_r\le d\le b\le\sqrt{bc}$. If $e>0$, then $\Pi_r\le l<b\le\sqrt{bc}$ and $e\le a$. Hence $3k_r\le2$. Both $T_r$ and $\Pi_r$ vanish for $r\ge c+d$, and $c+d\le2c$.

(ii) If $T_r>0$, then $c-b+a=c-d<r$, so $a<r$, $c<2b$ and $T_r\le r-(c-d)\le r$. If $\Pi_r>0$ and $e>0$, then $e<r$, $c<2b$, $\Pi_r\le r-e\le r$ and $\sqrt{e/a}\le\min\{1,\sqrt{r/a}\}=\theta_r(a)$. When $c<2b$ we have $1/\sqrt{bc}\le\sqrt2/c\le3/(2c)$. Each of the two terms in (2.3) is therefore at most $\frac32(r/c)\theta_r(a)$.

(iii) If $c\le2r$, the right-hand side equals $1$. If $c>2r$ and $c<2b$, then $\theta_{2r}(b)\theta_{2r}(c)\ge\theta_{2r}(c)^2=2r/c$ and $\theta_{2r}(a)\ge\theta_r(a)$, so (ii) applies.

(iv) Here $d\ge3r/4$ and $0\le c-r\le r/4$, so $T_r\ge r/2$ and $T_r/\sqrt{bc}\ge2/5$. The three sets in which exactly one coordinate lies in $[0,r/4]$ and the other two in $[r,5r/4)$ are disjoint. □

**Lemma 2.2.** For $u>0$ define, when $b>0$,

$$\sigma_u=\frac13\Bigl[\frac{\mathbf 1_{(c-d,\,c+d]}(u)}{\sqrt{bc}}+\sqrt{\frac{e_+}{abc}}\,\mathbf 1_{(e,\,c]}(u)\Bigr],$$

and put $\sigma_u=0$ when $b=0$. Then $\lvert k_v-k_u\rvert\le\int_u^v\sigma_q\,dq$ for $0\le u\le v$. Moreover, for $R>0$ the integral $\int_0^R\sigma_q\,dq$ is at most $2$ if $c<2R$, at most $(R/c)\theta_R(a)$ if $c\ge2R$ and $c<2b$, and $0$ otherwise. In all cases it is at most $2\,\theta_{2R}(x)\theta_{2R}(y)\theta_{2R}(z)$.

*Proof.* As functions of $r$, $T_r$ and $\Pi_r$ are $1$-Lipschitz and vanish outside $(c-d,c+d)$ and $(e,c)$. Let $c<2R$. The first interval has length $2d\le2\sqrt{bc}$. If $e>0$, the second has length $c-e\le c$ and its weight is at most $1/\sqrt{bc}\le3/(2c)$. So three times the integral is at most $2+3/2$. Let $c\ge2R$. The first interval meets $[0,R]$ only if $c-d<R$, and the second only if $e<R$. The argument of Lemma 2.1(ii), with $r=R$ and the overlap bounded by $R$, bounds each term by $\frac32(R/c)\theta_R(a)$. The last claim follows as in Lemma 2.1(iii). □

### 2.2. Upper bounds on the drift

**Lemma 2.3.** Let $g\in\mathcal M_+$, $A\ge0$, $c_\theta=2/(\rho-1/2)$ and $C_0=(c_\theta2^{1-\rho})^3$.

- (i) If $S>0$ and $W_g(q)\le Aq^{2-\rho}$ for all $q\ge S$, then $\int\theta_S\,dg\le c_\theta AS^{1-\rho}$.
- (ii) If $Q>0$ and $W_g(q)\le Aq^{2-\rho}$ for all $q\ge Q$, then $D_g(r)\le C_0A^3r^{3-3\rho}$ for all $r\ge Q$.
- (iii) If $\lVert g\rVert_\rho\le A$ and $R>0$, then $D_g(u)\le B(\rho,A,R)$ for all $0<u\le R$, where $B$ is a constant depending only on its arguments.
- (iv) If $\lVert g\rVert_\rho\le A$, $r>0$ and $T\ge\max\{1,r\}$, the contribution to $D_g(r)$ of the triples with $c\ge2T$ is at most $3B_1\bigl(c_\theta A\sqrt r\,T^{1/2-\rho}\bigr)^2$, where $B_1$ depends only on $\rho$, $A$ and $r$. In particular this contribution tends to $0$ as $T\to\infty$, uniformly over such $g$.

*Proof.* (i) We claim that $\theta_S(x)\le\int_S^\infty2\sqrt S\,q^{-5/2}(q-x)_+\,dq$ for $x\ge0$. Let $m=\max\{x,S\}$. For $q\ge2m$ we have $(q-x)_+\ge q/2$, so the integral is at least $\sqrt S\int_{2m}^\infty q^{-3/2}\,dq=\sqrt2\sqrt{S/m}\ge\theta_S(x)$. Integrating against $g$ and applying Tonelli's theorem,

$$\int\theta_S\,dg\le2\sqrt S\int_S^\infty q^{-5/2}W_g(q)\,dq\le2A\sqrt S\int_S^\infty q^{-1/2-\rho}\,dq=c_\theta AS^{1-\rho}.$$

This is where the hypothesis $\rho>1/2$ is used.

(ii) By Lemma 2.1(iii) and (i) with $S=2r$, $D_g(r)\le(\int\theta_{2r}\,dg)^3\le C_0A^3r^{3-3\rho}$.

(iii) For any $S>0$ and $q\ge S$ we have $W_g(q)\le A_Sq^{2-\rho}$ with $A_S=A\min\{S,1\}^{\rho-2}$, since $W_g(q)\le W_g(1)\le A$ for $q<1$. As $\theta_{2u}\le\theta_{2R}$ for $u\le R$, Lemma 2.1(iii) gives $D_g(u)\le(\int\theta_{2R}\,dg)^3$, and (i) applies with $S=2R$ and amplitude $A_{2R}$.

(iv) Let $\vartheta(x)=\mathbf 1_{x\ge T}\sqrt{r/x}\le\sqrt{r/T}\,\theta_T(x)$, so that $\int\vartheta\,dg\le c_\theta A\sqrt r\,T^{1/2-\rho}$ by (i). If $c\ge2T$ and $c<2b$, then $b>T$ and $k_r\le(r/c)\theta_r(a)\le\theta_r(a)\vartheta(b)\vartheta(c)$ by Lemma 2.1(ii). Summing over the three choices of the coordinate carrying $\theta_r$ gives a separable majorant on $\{c\ge2T\}$, whose integral is $3(\int\theta_r\,dg)(\int\vartheta\,dg)^2$. The first factor is bounded as in (iii). □

### 2.3. Test functions and the ramp identity

Let $\varphi\in C_c^2([0,\infty))$ vanish on $[R,\infty)$, where $R>0$. Taylor's formula with integral remainder gives $\varphi(x)=\int_0^R(u-x)_+\varphi''(u)\,du$ for $x\ge0$. Since all arguments of $\varphi$ in (2.2) are nonnegative (when $e>0$ for the second term), we have for $g\in\mathcal M_+$

$$\int\varphi\,dg=\int_0^RW_g(u)\varphi''(u)\,du,\qquad \mathcal K[\varphi]=\int_0^Rk_u\,\varphi''(u)\,du. \tag{2.4}$$

Conversely, for every continuous $\eta$ vanishing on $[R,\infty)$, the function $x\mapsto\int_x^R\int_q^R\eta(u)\,du\,dq$ belongs to $C_c^2([0,\infty))$, has second derivative $\eta$, and equals $\int_0^R(u-x)_+\eta(u)\,du$ for $x\ge0$, so that the identities (2.4) hold for it with $\eta$ in place of $\varphi''$.

**Lemma 2.4.** For $r>0$ the kernel $k_r$ is continuous on $[0,\infty)^3$. For $\varphi\in C_c^2([0,\infty))$ the function (2.2) is the continuous extension of the permutation average (1.2) to $[0,\infty)^3$.

*Proof.* Rearrangement is continuous, so it suffices to work on $\{0\le a\le b\le c\}$. If $T_r>0$, then $c>r/2$ and $T_r/\sqrt{bc}\le b/\sqrt{bc}\le\sqrt{2b/r}$. If $\Pi_r>0$ and $e>0$, then $c>r$, $b>c/2$, $\Pi_r<a\le b$ and $\sqrt{e/(abc)}\,\Pi_r\le\sqrt{ea/(bc)}\le\sqrt{e/c}\le\sqrt{e/r}$. Near the sets $\{b=0\}$ and $\{e\le0\}$, where the weights are singular, each term is thus dominated by a continuous function vanishing there, and elsewhere both terms are continuous. Hence $k_r$ is continuous. For $u\le R$ we have $k_u\lvert \varphi''(u)\rvert\le\lvert \varphi''(u)\rvert$, and dominated convergence in (2.4) gives continuity of $\mathcal K[\varphi]$. □

Lemma 2.4 restates known facts [11, Lemma 2.4, Proposition 2.21 and Lemma 2.23].

**Definition 2.5.** A *solution in ramp form* on a time interval $I$ is a curve $t\mapsto g_t\in\mathcal X_\rho$ on $I$ whose norms $\lVert g_t\rVert_\rho$ are bounded on compact subintervals of $I$, such that $t\mapsto D(t,r)$ is continuous on $I$ for every $r>0$ and

$$W(t,r)-W(s,r)=\int_s^tD(\tau,r)\,d\tau\qquad\text{for }s<t\text{ in }I\text{ and }r>0. \tag{2.5}$$

**Lemma 2.6.** Let $g\in\mathcal X_\rho$.

- (i) $D_g$ is finite, nonnegative and continuous on $(0,\infty)$. For $\varphi\in C_c^2([0,\infty))$ vanishing on $[R,\infty)$, with $R>0$, the integral $\langle g^{\otimes3},\mathcal K[\varphi]\rangle$ converges absolutely and equals $\int_0^RD_g(u)\varphi''(u)\,du$. For $0<r_1<r_2$ there is an integrable $h\ge0$ on $[r_1,r_2]$ with $\lvert D_g(v)-D_g(u)\rvert\le\int_u^vh$ whenever $r_1\le u\le v\le r_2$.
- (ii) If $(g_j)$ is a sequence in $\mathcal M_+$ with uniformly bounded norms $\lVert g_j\rVert_\rho$ and $W_{g_j}(q)\to W_g(q)$ for every $q>0$, then $D_{g_j}(r)\to D_g(r)$ for every $r>0$ and $\int\psi\,dg_j\to\int\psi\,dg$ for every $\psi\in C_c([0,\infty))$.
- (iii) For $I=[0,\infty)$ and for $I=(0,\infty)$, a curve is a weak solution on $I$ if and only if it is a solution in ramp form on $I$.

*Proof.* (i) Finiteness and the uniform bound on $(0,R]$ are Lemma 2.3(iii). The majorant $\lvert \varphi''(u)\rvert\theta_{2R}(x)\theta_{2R}(y)\theta_{2R}(z)$ of $k_u\varphi''(u)$ is integrable on $(0,R]\times[0,\infty)^3$, so Fubini's theorem applies to (2.4). Take $h(q)=\langle g^{\otimes3},\sigma_q\rangle$. By Lemma 2.2 and Tonelli's theorem, $\int_0^{r_2}h\le2(\int\theta_{2r_2}\,dg)^3<\infty$ and $h$ dominates the increments of $D_g$. Continuity follows.

(ii) For a mesh $\delta>0$, the piecewise linear hat functions at the nodes $i\delta$ are linear combinations of ramps, so their integrals against $g_j$ converge to those against $g$. Choose $T\ge\max\{1,r\}$ and use the nodes $i\delta$, $0\le i\le n$, with $n\delta\ge2T$. The sum $\chi$ of the corresponding hat functions equals $1$ on $[0,n\delta]$ and $0$ on $[(n+1)\delta,\infty)$. The interpolant of $k_r$ is a finite combination of tensor products of hat functions, so its integral converges. By uniform continuity of $k_r$ on a fixed cube, for small $\delta$ the interpolant differs from $k_r\chi^{\otimes3}$ by at most $\varepsilon\chi^{\otimes3}$, for given $\varepsilon>0$. The integral of $\chi$ is at most $W_{g_j}$ at a fixed radius, which is controlled by the bound on the norms, and the part discarded by the cutoff is controlled by Lemma 2.3(iv). The same argument in one variable gives the claim for $\psi$.

(iii) Fix $s<t$ in $I$ and a bound on the norms over $[s,t]$. If $t\mapsto D(t,u)$ is continuous for each $u>0$, then $(\tau,u)\mapsto D(\tau,u)$ is jointly measurable and bounded on $[s,t]\times(0,R]$, and $\int_s^tD(\tau,u)\,d\tau$ is continuous in $u>0$ by dominated convergence. For a solution in ramp form, (ii) gives vague continuity, and integrating (2.5) against $\varphi''(u)$ and exchanging integrals gives (1.5) by (i) and (2.4). Conversely, for a weak solution the ramps are admissible in the definition of vague continuity, so (ii) gives continuity of $t\mapsto D(t,r)$. Apply (1.5) to the test function whose second derivative is a triangular bump $\eta_\varepsilon\ge0$ of unit mass supported in $[r,r+\varepsilon]$. This gives $\int\eta_\varepsilon(u)[W(t,u)-W(s,u)]\,du=\int\eta_\varepsilon(u)\int_s^tD(\tau,u)\,d\tau\,du$. Letting $\varepsilon\to0$ yields (2.5), since both integrands are continuous in $u$. □

In particular, for each $r>0$ the functions $t\mapsto W(t,r)$ and $t\mapsto P(t,r)$ are nondecreasing along every weak solution on $[0,\infty)$ or $(0,\infty)$.

## 3. A priori bounds and global existence

### 3.1. The bootstrap beyond the front

As observed in [11, Section 2.5], a simple Gronwall argument does not give global existence because of the cubic nonlinearity. We instead control $W$ only beyond a radius that grows with time, using that Lemma 2.3(ii) bounds $D(r)$ from information on $W$ at radii $q\ge r$ alone. The lemma is stated so that it also covers the Euler scheme of Section 3.2.

**Lemma 3.1.** Let $C_1=\max\{1,27C_0\}$ and $C=\max\{C_1,8C_1^\gamma\}$. Let $T\ge0$, $A\ge0$, and let $g_t,\tilde g_t\in\mathcal M_+$ for $t\in[0,T]$ satisfy $\lVert g_0\rVert_\rho\le A$, $\sup_{t\in[0,T]}\lVert g_t\rVert_\rho<\infty$, $W_{\tilde g_t}(r)\le W(t,r)$ for $r\ge1$, and

$$0\le W(t,r)-W(s,r)\le\int_s^tD_{\tilde g_\tau}(r)\,d\tau\qquad\text{for }0\le s\le t\le T,\ r\ge1,$$

the integrand being integrable. Then (1.6) and (1.7) hold with this $C$ for every $t\in[0,T]$.

*Proof.* The hypotheses are inherited by subintervals $[0,t]$, so it suffices to treat $t=T$. By Lemma 2.3(ii), if $Q\ge1$, $U\ge0$ and $W(\tau,r)\le Ur^{2-\rho}$ for all $\tau\in[s,t]$ and $r\ge Q$, then $W(t,r)-W(s,r)\le C_0U^3(t-s)r^{3-3\rho}$ for $r\ge Q$.

Suppose first $A>0$ and put $Q=\max\{1,(C_1A^2T)^\beta\}$. Then $C_1A^2T\le Q^{2\rho-1}$, and since $r^{2\rho-1}r^{3-3\rho}=r^{2-\rho}$ we get $C_1A^3Tr^{3-3\rho}\le Ar^{2-\rho}$ for $r\ge Q$. Call $t\in[0,T]$ good if $W(\tau,r)\le3Ar^{2-\rho}$ for all $\tau\in[0,t]$ and $r\ge Q$. If $t$ is good, then for $r\ge Q$

$$W(t,r)-W(0,r)\le27C_0A^3t\,r^{3-3\rho}\le C_1A^3t\,r^{3-3\rho}\le Ar^{2-\rho},$$

so $W(t,r)\le2Ar^{2-\rho}$. Let $M$ bound the norms on $[0,T]$ and $\delta=A/(C_0M^3+1)$. Over an interval of length at most $\delta$ the increase of $W(\cdot,r)$ is at most $Ar^{3-3\rho}\le Ar^{2-\rho}$ for $r\ge1$. Hence if $t$ is good, so is $\min\{T,t+\delta\}$. As $0$ is good, induction shows that $T$ is good. This proves (1.6) with constant $C_1$ and the bound $W(T,r)\le2Ar^{2-\rho}$ for $r\ge Q$. If $A=0$, apply the result with arbitrarily small positive amplitudes in place of $A$.

For (1.7) let $r>0$, $q=\max\{r,Q\}$ and $\bar r=\max\{r,1,\Lambda(T)\}$. Then $q\le C_1^\beta\bar r$, and by (2.1)

$$N(T,r)\le N(T,q)\le\frac{W(T,2q)}q\le\frac{2A(2q)^{2-\rho}}q\le8Aq^{1-\rho}\le8C_1^\gamma A\,\bar r^{\,1-\rho}.$$

Replacing $C_1$ by the larger constant $C$ weakens (1.6). □

### 3.2. The lattice approximation

Fix a mesh $h>0$ and $n\in\mathbb N$, and consider the sites $x_i=ih$, $0\le i\le n$. A vector $m=(m_i)_{0\le i\le n}$ with $m_i\ge0$ represents the measure $\mu_m=\sum_im_i\delta_{x_i}$. For an ordered triple of indices $i\le j\le k$ with $2k\le n$, let $\mathbf e(i,j,k)$ be the vector that realizes (2.2) on the lattice: writing $\delta_i$ for the $i$-th unit vector and evaluating the weights at $(x_i,x_j,x_k)$,

$$\mathbf e(i,j,k)=\frac{\delta_{k+j-i}+\delta_{k-j+i}-2\delta_k}{3\sqrt{x_jx_k}}+\frac13\sqrt{\frac{(x_i+x_j-x_k)_+}{x_ix_jx_k}}\bigl(\delta_k+\delta_{i+j-k}-\delta_i-\delta_j\bigr),$$

with the conventions of (2.2). Set $\mathbf e(i,j,k)=0$ if $2k>n$. The lattice collision operator is

$$\mathcal Q(m)=\sum_{0\le i,j,k\le n}m_im_jm_k\,\mathbf e(\text{rearrangement of }i,j,k).$$

Write $D_m(r)=\sum_i(r-x_i)_+\,\mathcal Q_i(m)$ for the truncated drift.

**Lemma 3.2.** Let $m\ge0$ have total mass $M=\sum_im_i$.

- (i) $\sum_i\mathcal Q_i(m)=0$.
- (ii) $0\le D_m(r)\le D_{\mu_m}(r)$, and for every $S$ with $2S\le nh$ the difference $D_{\mu_m}(r)-D_m(r)$ is at most the contribution to $D_{\mu_m}(r)$ of triples with $c\ge S$.
- (iii) $\mathcal Q_i(m)\ge-(3M^2/h)\,m_i$ for every $i$.

*Proof.* Each event $\mathbf e$ has zero sum, and its pairing with the ramp is $k_r$ for retained triples and $0$ for the discarded ones, all of which have $c>nh/2$. For (iii), both weights in $\mathbf e$ are at most $1/(3h)$, so each site of a triple loses at rate at most $1/h$. Summing over the three positions of the site in the triple gives the bound. □

Given an initial vector $m^0\ge0$ of mass $M$ and a time step $\delta>0$ with $3\delta M^2/h\le1$, the explicit Euler scheme $m^{j+1}=m^j+\delta\,\mathcal Q(m^j)$ stays nonnegative and conserves mass. For $t\in[j\delta,(j+1)\delta)$ let $g_t$ be the measure of the interpolant $m^j+(t-j\delta)\mathcal Q(m^j)$ and $\tilde g_t=\mu_{m^j}$. Then $W_{\tilde g_t}(r)\le W(t,r)$ and $W(t,r)-W(s,r)$ is the integral over $[s,t]$ of the piecewise constant function equal to $D_{m^j}(r)$ on the $j$-th step, which lies in $[0,D_{\tilde g_\tau}(r)]$. Since $W(t,r)\le rM\le Mr^{2-\rho}$ for $r\ge1$, Lemma 3.1 applies.

### 3.3. Passage to the limit

**Lemma 3.3.** Let $g_j\in\mathcal M_+$ with $\lVert g_j\rVert_\rho\le A$ for all $j$. If $N_{g_j}(q)$ converges for every rational $q$, there is $g\in\mathcal M_+$ with $\lVert g\rVert_\rho\le A$ and $W_{g_j}(r)\to W_g(r)$ for all $r>0$. In particular every sequence with uniformly bounded norms has a subsequence along which $W$ converges pointwise to $W_g$ for some $g$ with the same bound.

*Proof.* By (2.1) the functions $N_{g_j}$ are uniformly bounded on compact sets. Extend the limit on the rationals to a nondecreasing function on $\mathbb R$, zero on $(-\infty,0)$, and let $g$ be the measure whose distribution function is its right-continuous version. Then $N_{g_j}\to N_g$ at every continuity point of $N_g$, and $W_{g_j}(r)=\int_0^rN_{g_j}\to W_g(r)$ by dominated convergence. The norm bound passes to the limit. The last claim follows by diagonal extraction. □

*Proof of Theorem 1.2.* Let $g_0\in\mathcal X_\rho$ with $\lVert g_0\rVert_\rho\le A$. For $j\ge0$ take the scheme with $h=1/(j+1)$ and $n=(j+1)^2$, so that $nh=j+1$. Its initial vector moves the mass of $g_0$ on $((i-1)h,ih]$ to the site $x_i$, keeps the mass at $0$, and discards the mass beyond $nh$. The time step is $\delta=h/(1+3M^2/h)$, where $M$ is the mass of this vector. Write $g^j_t$ and $\tilde g^j_t$ for the curves above and $W^j(t,r)$ for $W_{g^j_t}(r)$. Moving mass to the right does not increase $W$, and $W_{g_0}(r-h)\le W^j(0,r)\le W_{g_0}(r)$ once $nh\ge r$.

Lemma 3.1 with amplitude $A+1$ and the bound on $W$ by $r$ times $N$ give, for each $T$, a bound on $\lVert g^j_t\rVert_\rho$ uniform in $j$ and $t\in[0,T]$: for $r\ge1$, $W^j(t,r)\le rN_{g^j_t}(r)\le C(A+1)\max\{1,\Lambda'(T)\}^{1-\rho}r^{2-\rho}$, where $\Lambda'$ is computed with amplitude $A+1$. By Lemma 2.3(iii), for each $r>0$ the functions $t\mapsto W^j(t,r)$ are Lipschitz on $[0,T]$ uniformly in $j$.

Extract a subsequence along which $N_{g^j_t}(q)$ converges for all rational $t\ge0$ and $q$. By Lemma 3.3, $W^j(t,r)$ converges for rational $t$ and all $r>0$, and by the uniform Lipschitz bound for all $t\ge0$. For each $t$ a further subsequence has a limit $g_t$ by Lemma 3.3, and $W^j(t,r)\to W_{g_t}(r)$ along the whole extracted sequence. We take $g_0$ itself at $t=0$.

Since $0\le W^j(t,r)-W_{\tilde g^j_t}(r)\le\delta D_{\tilde g^j_t}(r)$ and $\delta\to0$, also $W_{\tilde g^j_t}(r)\to W(t,r)$. By Lemma 2.6(ii), $D_{\tilde g^j_t}(r)\to D(t,r)$, and by Lemmas 3.2(ii) and 2.3(iv) the truncated drift differs from $D_{\tilde g^j_t}(r)$ by an amount tending to $0$ uniformly in $t\in[0,T]$. Dominated convergence gives (2.5) for the limit. Continuity of $t\mapsto D(t,r)$ follows from Lemma 2.6(ii) and the Lipschitz bound. Lemma 2.6(iii) shows that $g$ is a weak solution.

Finally, for any weak solution on $[0,\infty)$, Lemma 2.6(iii) and Lemma 3.1 with $\tilde g=g$ give (1.6) and (1.7). □

## 4. The scaling laws

The lower bound on the accumulated mass rests on the following principle. By Lemma 2.1(iv), mass sitting in a shell $[r,5r/4)$ drives the growth of $W(\cdot,r)$ at a rate proportional to its square, so the total growth of $W(\cdot,r)$ is a budget for the time integral of the squared shell mass. Combining such budgets over geometric shells by a weighted Cauchy–Schwarz inequality is adapted from the analysis of the quadratic limit equation in [15, Section 3.2, Lemmas 3.11–3.13]; a weighted combination of shell estimates is also used for the Nordheim equation in [19, Section 5]. There the total mass is fixed. Here the mass below a given radius grows in time, and we compare the shell masses with the current value of $P(\cdot,R)$ through a doubling argument.

**Lemma 4.1.** Let $\tau\ge0$, $S>0$, and let $F,B,X$ be real functions on $[0,\tau]$ such that $F$ is nondecreasing, $F(0)>0$, and for all $0\le a\le b\le\tau$:

- (i) $B(b)-B(a)\le SF(b)$;
- (ii) if $c\ge0$ and $X\ge c$ on $[a,b]$, then $c^2(b-a)\le S\bigl(B(b)-B(a)\bigr)$.

If $16S^2<F(0)\tau$, then $X(s)\le F(s)/2$ for some $s\in[0,\tau]$.

*Proof.* Suppose $X>F/2$ on $[0,\tau]$. If $0\le a\le b\le\tau$ and $F(b)\le2F(a)$, then $X\ge F(a)/2$ on $[a,b]$, so $(F(a)/2)^2(b-a)\le2S^2F(a)$, that is, $(b-a)F(a)\le8S^2$. We claim that $(\tau-a)F(a)\le16S^2$ for every $a\in[0,\tau]$, which for $a=0$ contradicts the hypothesis. We prove the claim by induction on $n$ under the assumption $F(\tau)\le2^nF(a)$. For $n=0$ it follows from the previous estimate. Assume it for $n$, let $F(\tau)\le2^{n+1}F(a)$, and suppose $(\tau-a)F(a)>16S^2$. Put $L=8S^2/F(a)$, so that $\tau-a>2L$. Then $F(\tau-L)>2F(a)$, for otherwise $(\tau-L-a)F(a)\le8S^2$. Hence $F(\tau)\le2^nF(\tau-L)$, and the induction hypothesis gives $L\,F(\tau-L)\le16S^2$. But $L\,F(\tau-L)>2L\,F(a)=16S^2$. □

**Corollary 4.2.** Let $F$ be as in Lemma 4.1. For $i$ in a nonempty finite set let $w_i>0$ and let $f_i,m_i$ be functions on $[0,\tau]$ with $m_i$ square integrable, such that for $0\le a\le b\le\tau$

$$f_i(b)-f_i(a)\le F(b),\qquad\int_a^bm_i^2\le w_i^2\bigl(f_i(b)-f_i(a)\bigr).$$

If $16(\sum_iw_i)^2<F(0)\tau$, then $\sum_im_i(s)\le F(s)/2$ for some $s\in[0,\tau]$.

*Proof.* Apply Lemma 4.1 with $S=\sum_iw_i$, $B=\sum_iw_if_i$ and $X=\sum_im_i$. By the Cauchy–Schwarz inequality $X^2\le S\sum_im_i^2/w_i$, and $\int_a^bm_i^2/w_i\le w_i(f_i(b)-f_i(a))$. □

Now let $g$ be a weak solution on $[0,\infty)$ with $\kappa Ar^{2-\rho}\le W(0,r)\le Ar^{2-\rho}$ for $r\ge1$, where $A,\kappa>0$. For $r\ge4$ put $c_r=\frac25P(0,r/4)>0$ and $\tilde m(s,r)=\sqrt{D(s,r)/c_r}$. Since $N(s,r/4)\ge P(s,r/4)\ge P(0,r/4)$, Lemma 2.1(iv) gives $g_s([r,5r/4))\le\tilde m(s,r)$. The majorant $\tilde m(\cdot,r)$ is continuous, which avoids any question of measurability of the shell mass, and by (2.5)

$$c_r\int_a^b\tilde m(s,r)^2\,ds=W(b,r)-W(a,r).$$

Let $r_j=4(5/4)^j$ and $G=(5/4)^{\rho/2}/\bigl((5/4)^{\rho/2}-1\bigr)$.

**Lemma 4.3.** Let $R\ge8$ and $t>0$. If $320\,G^2R^{2\rho-1}<\kappa^2A^2t$, then $P(t,8)\ge\frac14\kappa AR^{1-\rho}$.

*Proof.* Let $n$ be minimal with $r_n\ge R$, so that $r_j<R$ for $j<n$. Since $g_s([0,4))\le2P(s,8)$,

$$P(s,R)\le g_s([0,R))\le2P(s,8)+\sum_{j<n}\tilde m(s,r_j). \tag{4.1}$$

Apply Corollary 4.2 with $\tau=t/2$, $F=P(\cdot,R)$, $f_j=P(\cdot,r_j)$, $m_j=\tilde m(\cdot,r_j)$ and $w_j=\sqrt{10/(\kappa A)}\,r_j^{\rho/2}$. We have $f_j(b)-f_j(a)\le P(b,r_j)\le P(b,R)$. As $P(0,r/4)\ge\kappa A(r/4)^{1-\rho}\ge\frac14\kappa Ar^{1-\rho}$, we get $c_r\ge\frac1{10}\kappa Ar^{1-\rho}$ and therefore $\int_a^b\tilde m(s,r)^2\,ds\le\frac{10}{\kappa A}r^\rho\bigl(P(b,r)-P(a,r)\bigr)$. Summing the geometric series, $\sum_{j<n}r_j^{\rho/2}\le GR^{\rho/2}$, so

$$16\Bigl(\sum_{j<n}w_j\Bigr)^2\le\frac{160\,G^2R^\rho}{\kappa A}<\kappa AR^{1-\rho}\,\frac t2\le F(0)\tau.$$

At the time $s\in[0,t/2]$ given by the corollary, (4.1) yields $2P(s,8)\ge F(s)/2\ge\frac12\kappa AR^{1-\rho}$, and $P(t,8)\ge P(s,8)$. □

*Proof of Theorem 1.3.* Let $C_E$ be the constant of Theorem 1.2. Choose $\eta\in(0,1]$ with $640\,G^2\eta^{2\rho-1}\le\kappa^2$, put $c_0=\frac14\kappa\eta^{1-\rho}$, choose $c_1\in(0,1]$ with $c_1^{1-\rho}\le c_0/2$ and $c_2\ge1$ with $c_2^{2\rho-1}>C_E/\kappa+C_E$. Set $c=\min\{c_0,c_1\}$, $C=\max\{c_2,C_E\}$ and $\Lambda_*=\max\{8/\eta,8/c_1\}$. Let $t>0$ with $\Lambda=\Lambda(t)\ge\Lambda_*$; then $A>0$, $\Lambda\ge8$ and $\Lambda^{2\rho-1}=A^2t$.

Lemma 4.3 with $R=\eta\Lambda$ gives $P(t,8)\ge c_0A\Lambda^{1-\rho}$. The inequality $P(t,8)\le N(t,8)$ is in (2.1), and (1.7) gives $N(t,8)\le C_EA\Lambda^{1-\rho}$.

For the lower bound on the front take $r=c_1\Lambda\ge8$. Then $W(t,r)=rP(t,r)\ge rP(t,8)\ge c_0A\Lambda^{1-\rho}r\ge2Ar^{2-\rho}\ge2W(0,r)$. Thus this lower bound is a direct consequence of the accumulated mass. For the upper bound let $r>c_2\Lambda$. Then $r^{2\rho-1}>c_2^{2\rho-1}A^2t$, so (1.6) applies and $W(t,r)-W(0,r)\le C_EA^3t\,r^{3-3\rho}<\kappa Ar^{2-\rho}\le W(0,r)$. Hence the set defining $R(t)$ is bounded above by $c_2\Lambda$ and contains $c_1\Lambda$. □

## 5. Self-similar profiles

### 5.1. The profile equation in ramp form

Let $\Phi\in\mathcal X_\rho$ and let $g_t$ be its self-similar evolution (1.9). We drop the subscript $\Phi$ and write $W,P,N,D$ for $W_\Phi,P_\Phi,N_\Phi,D_\Phi$ in this section. The kernel (2.3) is invariant under scaling, $k_{\lambda r}(\lambda x,\lambda y,\lambda z)=k_r(x,y,z)$ for $\lambda>0$. Hence for $t,r>0$

$$W(t,r)=t^{\gamma+\beta}W(t^{-\beta}r),\qquad D(t,r)=t^{3\gamma}D(t^{-\beta}r). \tag{5.1}$$

The exponents satisfy $\gamma+\beta=(2-\rho)\beta$ and $2\gamma-\beta=-1$. For each $t>0$ the measure $g_t$ lies in $\mathcal X_\rho$: if $\lVert \Phi\rVert_\rho\le A$ and $m=\max\{1,t^\beta\}$, then $W(q)\le W(mq)\le Am^{2-\rho}q^{2-\rho}$ for $q\ge t^{-\beta}$, and (5.1) gives $\lVert g_t\rVert_\rho\le Am^{2-\rho}$. Put $a(u)=u^{\rho-2}W(u)$ and

$$\nu(u)=(2-\rho)\frac{W(u)}u-\frac{D(u)}{\beta u}\qquad\text{for }u>0.$$

**Lemma 5.1.** Let $\Phi\in\mathcal X_\rho$.

- (i) Suppose that $\Phi$ is a profile. Then for every $u>0$ the functions $a$ and $W$ are differentiable at $u$, with

  $$a'(u)=-\beta^{-1}u^{\rho-3}D(u) \tag{5.2}$$

  and $W'(u)=\nu(u)=N(u)$. Solving $\nu(u)=N(u)$ for $D(u)$ gives

  $$D(u)=\beta\bigl[(2-\rho)W(u)-uN(u)\bigr]. \tag{5.3}$$

- (ii) Suppose that for all $0<u\le v$

  $$vW(v)-uW(u)=\int_u^v\bigl((3-\rho)W(q)-\beta^{-1}D(q)\bigr)\,dq. \tag{5.4}$$

  Then $\Phi$ is a profile.

*Proof.* By Lemma 2.6(iii), $\Phi$ is a profile if and only if $t\mapsto g_t$ is a solution in ramp form on $(0,\infty)$.

(i) By (2.5) and the continuity of $D(\cdot,1)$, the function $t\mapsto W(t,1)$ has derivative $D(t,1)$ at every $t>0$. For $u>0$ put $t=u^{1-2\rho}$, so that $t^{-\beta}=u$ and $t^{\gamma+\beta}=u^{\rho-2}$. Then $a(u)=W(t,1)$ by (5.1). Since $dt/du=-\beta^{-1}t/u$ and $t^{3\gamma+1}u^{-1}=u^{\rho-3}$, the chain rule gives (5.2). Differentiating $W(u)=u^{2-\rho}a(u)$ yields $W'(u)=\nu(u)$. Finally, if $W$ has a derivative at $u$, the increment bounds stated after (2.1) show that this derivative is at least $N(u)$, by difference quotients from the right, and at most $\Phi([0,u))$, which does not exceed $N(u)$, by difference quotients from the left.

(ii) The integrand in (5.4) is continuous on $(0,\infty)$ by Lemma 2.6(i). Hence $u\mapsto uW(u)$ has derivative $(3-\rho)W(u)-\beta^{-1}D(u)$, and $W'(u)=\nu(u)$. Fix $r>0$ and let $u=t^{-\beta}r$. Differentiating (5.1) and using $\gamma+\beta-1=3\gamma$, we find

$$\frac d{dt}W(t,r)=t^{3\gamma}\bigl[(\gamma+\beta)W(u)-\beta u\,\nu(u)\bigr]=t^{3\gamma}D(u)=D(t,r).$$

The right-hand side is continuous in $t>0$, so integration gives (2.5). As $D\ge0$, each $W(\cdot,r)$ is nondecreasing, and on a compact interval $[s,t]\subset(0,\infty)$ the norms $\lVert g_\tau\rVert_\rho$ are bounded by $\lVert g_t\rVert_\rho$. □

### 5.2. Construction of a profile

We follow the strategy, developed for coagulation equations [8, Theorem 1.2], [13, Theorem 1.3], [23], [22, Theorems 1.1 and 1.3] and adapted to the quadratic limit equation in [16, Section 3], of finding a profile as a fixed point in an invariant convex set. As in [13] the set is finite-dimensional, and as in [23, 22] it encodes a prescribed fat tail. Here the set is cut out by barriers for the ramp transform, and the dynamics is one explicit Euler step of a lattice scheme.

#### Discrete transport

On the lattice of Section 3.2 write $W_k(m)=\sum_{i\le n}(x_k-x_i)_+m_i$ for $0\le k\le n+1$, so that $W_{k+1}(m)-W_k(m)=h\sum_{i\le k}m_i$. For a sequence $w$ put $(\mathcal Lw)_k=\beta[k(w_{k+1}-w_k)-(2-\rho)w_k]$. Given $\bar N\ge0$, define the upwind operator

$$(\mathcal Tm)_i=-\gamma m_i-\beta i\,m_i+\beta(i+1)m_{i+1}\mathbf 1_{i<n}+\gamma\bar N\,\mathbf 1_{i=n}. \tag{5.5}$$

Then $\sum_i(\mathcal Tm)_i=\gamma(\bar N-\sum_im_i)$, and

$$W_k(\mathcal Tm)=(\mathcal LW(m))_k\qquad\text{for }k\le n. \tag{5.6}$$

Indeed, for $k\le n$ the inflow at site $n$ does not contribute, and pairing with $f_i=(x_k-x_i)_+$ gives $\sum_im_i[-\gamma f_i+\beta i(f_{i-1}-f_i)]$. For $i\le k$ we have $i(f_{i-1}-f_i)=ih=kh-f_i$, and for $i>k$ both sides vanish. So the sum is $-\gamma W_k+\beta[k(W_{k+1}-W_k)-W_k]$, and $\gamma+\beta=(2-\rho)\beta$.

#### Barriers

Let $B=4\cdot8^3C_0$ and $r_0=\max\{1,B^\beta\}$, and put $\ell_k=x_k^{2-\rho}$, $v_k=x_k^{3-3\rho}$, $u_k=\ell_k+Bv_k$ and $\bar N=(\ell_{n+1}-\ell_n)/h$. Assume $h>0$, $16\beta h\le Br_0^{2-2\rho}$ and $x_n\ge r_0$. For $k\ge1$ and $p\ge1$, Bernoulli's inequality gives $k(x_{k+1}^p-x_k^p)\ge px_k^p$. For $k\ge2$ and $0\le p\le2$ we have $k(x_{k+1}^p-x_k^p)\le(p+4/k)x_k^p$, because $(1+s)^p\le e^{ps}\le1+ps+p^2s^2$ for $0\le s\le1/2$. Consequently:

- (i) $(\mathcal L\ell)_k\ge0$ for all $k$.
- (ii) If $x_k\ge r_0$, then $Bv_k\le\ell_k$, since $B\le r_0^{2\rho-1}$, and $16\beta\ell_k\le kBv_k$, since $x_kv_k=x_k^{2-2\rho}\ell_k$. Together these give $16\beta\le k$, so $k\ge2$.
- (iii) If $x_k\ge r_0$, then $(\mathcal Lu)_k+\frac B4v_k\le0$. Indeed $(\mathcal L\ell)_k\le\frac{4\beta}k\ell_k\le\frac B4v_k$, and $(\mathcal Lv)_k\le(\frac{4\beta}k-1)v_k$ because $\beta((3-3\rho)-(2-\rho))=-1$, while $\frac{4\beta}kBv_k\le\frac{4\beta}k\ell_k$. Adding these estimates gives $(\mathcal Lu)_k\le-\frac B2v_k$.

**Lemma 5.2.** Under these assumptions on $B$, $r_0$, $h$ and $n$, let $\mathcal P$ be the set of vectors $m\ge0$ with $\sum_im_i=\bar N$, $W_k(m)\ge\ell_k$ for $k\le n$, and $W_k(m)\le u_k$ for all $k\le n$ with $x_k\ge r_0$. There is $m\in\mathcal P$ with $\mathcal Tm+\mathcal Q(m)=0$. Every $m\in\mathcal P$ satisfies $W_{\mu_m}(q)\le8q^{2-\rho}$ for $q\ge r_0$.

*Proof.* The set $\mathcal P$ is defined by finitely many linear constraints and is bounded, hence compact and convex. It is nonempty: the vector with $\sum_{i\le k}m_i=(\ell_{k+1}-\ell_k)/h$ is nonnegative by convexity of $x\mapsto x^{2-\rho}$, has mass $\bar N$ and satisfies $W_k(m)=\ell_k$.

Let $m\in\mathcal P$. Both barriers also hold at $k=n+1$, because $W_{n+1}-W_n=\ell_{n+1}-\ell_n$ and $v$ is nondecreasing. For $r_0\le q<x_n$ take the first node $x_k\ge q$; then $x_k\le2q$ and $W_{\mu_m}(q)\le u_k\le2x_k^{2-\rho}\le8q^{2-\rho}$. For $q\ge x_n$, the bound $n(\ell_{n+1}-\ell_n)\le4\ell_n$ gives $\bar N\le4x_n^{1-\rho}$, so $W_{\mu_m}(q)\le q\bar N\le4q^{2-\rho}$. By Lemmas 3.2(ii) and 2.3(ii), $0\le D_m(x_k)\le8^3C_0v_k=\frac B4v_k$ when $x_k\ge r_0$.

Let $\varepsilon=(3\bar N^2/h+\beta(n+2))^{-1}$ and $m'=m+\varepsilon(\mathcal Tm+\mathcal Q(m))$. Since $(\mathcal Tm)_i\ge-\beta(n+1)m_i$ and by Lemma 3.2, $m'\ge0$ and $m'$ has mass $\bar N$. For any sequence $w$ and any $\zeta\ge0$ with $w_k,w_{k+1}\ge0$,

$$w_k+\varepsilon\bigl((\mathcal Lw)_k+\zeta\bigr)=\bigl(1-\varepsilon\beta(k+2-\rho)\bigr)w_k+\varepsilon(\beta kw_{k+1}+\zeta)\ge0.$$

By (5.6), $W_k(m')=W_k+\varepsilon((\mathcal LW)_k+D_m(x_k))$. Applying the display to $w=W-\ell$ with $\zeta=(\mathcal L\ell)_k+D_m(x_k)$ preserves the lower barrier, and applying it to $w=u-W$ with $\zeta=-(\mathcal Lu)_k-D_m(x_k)$ preserves the upper barrier. Thus the continuous map $m\mapsto m'$ sends $\mathcal P$ into itself, and Brouwer's theorem gives a fixed point. □

#### Limit

*Proof of Theorem 1.4(i).* Take a sequence of lattices as above with $h\to0$ and $x_n\to\infty$, and fixed points $m$ given by Lemma 5.2. For $1\le q<r_0$ we have $W_{\mu_m}(q)\le W_{\mu_m}(r_0)\le8r_0^{2-\rho}$, so $\lVert \mu_m\rVert_\rho\le8r_0^{2-\rho}$. By Lemma 3.3 a subsequence satisfies $W_{\mu_m}\to W_\Phi$ pointwise for some $\Phi\in\mathcal X_\rho$. The functions $W_{\mu_m}$ are uniformly Lipschitz on compact sets, so the barriers pass to the limit.

By (5.6), $D_m(x_k)=\beta[(2-\rho)W_k-k(W_{k+1}-W_k)]$ for $k<n$, which rearranges to

$$x_{k+1}W_{k+1}-x_kW_k=h\bigl[(2-\rho)W_k+W_{k+1}-\beta^{-1}D_m(x_k)\bigr].$$

Sum over $k$ and write the result as an integral of a step function. For fixed $q>0$ let $y$ be the largest node not exceeding $q$. Rescaling the lattice by the factor $q/y\to1$ moves $y$ to $q$ without changing the value of the drift, and the rescaled measures still converge to $\Phi$ in the sense of $W$. As in the proof of Theorem 1.2, $D_m(y)\to D_\Phi(q)$. Dominated convergence, using Lemma 2.3(iii), yields (5.4). By Lemma 5.1(ii), $\Phi$ is a profile. □

### 5.3. Structure of arbitrary profiles

The arguments of this subsection adapt those of [16, Section 4, Lemmas 4.1 and 4.2] for the quadratic limit equation. The estimate near the origin follows the pattern of [15, Section 3.2]. Let $\Phi$ be a nonzero profile.

**Lemma 5.3.** The amplitude $a(u)=u^{\rho-2}W(u)$ is nonincreasing and bounded below by a positive constant on $(0,\infty)$. Moreover $D(r)\le\gamma W(r)$ for all $r>0$.

*Proof.* Monotonicity follows from (5.2), since $D\ge0$. If $a(r)=0$ for some $r$, then $W$ vanishes on $[r,\infty)$, hence everywhere, and $\Phi=0$. So $a>0$. For fixed $r>0$ and all $q\ge r$ we have $W(q)\le a(r)q^{2-\rho}$, so Lemma 2.3(ii) and (5.2) give $-a'(q)\le\beta^{-1}C_0a(r)^3q^{-2\rho}$. Therefore $q\mapsto a(q)-C_0a(r)^3q^{1-2\rho}$ is nondecreasing on $[r,\infty)$. Now choose $r\ge1$ with $2C_0a(1)^2<r^{2\rho-1}$, so that $C_0a(r)^2r^{1-2\rho}\le1/2$. Then $a(q)\ge a(r)-C_0a(r)^3r^{1-2\rho}\ge a(r)/2$ for $q\ge r$, and by monotonicity $a\ge a(r)/2$ on $(0,\infty)$. Finally $rN(r)\ge W(r)$ and (5.3) give $D(r)\le\beta(1-\rho)W(r)=\gamma W(r)$. □

*Proof of Theorem 1.4(ii).* *Absolute continuity.* Fix $0<r_1<r_2$ and let $h$ be as in Lemma 2.6(i). For $r_1\le u\le v\le r_2$, (5.3) gives

$$\begin{aligned}r_1\Phi((u,v])&\le vN(v)-uN(u)\\& =(2-\rho)\bigl(W(v)-W(u)\bigr)+\beta^{-1}\bigl(D(u)-D(v)\bigr)\\&\le\int_u^v\bigl((2-\rho)N(r_2)+\beta^{-1}h\bigr).\end{aligned}$$

A finite measure on $(r_1,r_2]$ dominated on all intervals $(u,v]$ by an absolutely continuous measure is itself absolutely continuous. Exhausting $(0,\infty)$ by countably many such intervals proves the claim.

*Condensate.* Let $A>0$ be the lower bound of Lemma 5.3. For $0<r\le R$, Lemmas 2.1(iv) and 5.3, $N(r/4)\ge A(r/4)^{1-\rho}\ge\frac A4r^{1-\rho}$ and $W(r)\le rP(R)$ give

$$\begin{gathered}\frac A{10}r^{1-\rho}\,\Phi([r,5r/4))^2\le\gamma rP(R),\\ \text{so}\quad\Phi([r,5r/4))\le\sqrt{10\gamma/A}\,\sqrt{P(R)}\,r^{\rho/2}.\end{gathered}$$

Summing over $r=R(4/5)^{j+1}$, $j\ge0$, we obtain $\Phi((0,R))\le K'\sqrt{P(R)}\,R^{\rho/2}$ with $K'$ independent of $R$. If $\Phi(\{0\})=0$, then $P(R)\le\Phi((0,R))$, whence $AR^{1-\rho}\le P(R)\le K'^2R^\rho$. This is impossible for small $R$ because $\rho>1/2$. □

## Appendix A. Correspondence with the Lean formalization

The Lean formalization is available at the commit cited in [30], and a copy of its Lean sources accompanies this paper as ancillary files. It uses Lean v4.36.0, Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and the TauCeti library [27] at commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, and consists of 8,378 lines. The file `Challenge.lean` contains the definitions and the statement of a single theorem, `global_existence_scaling_profiles`, and imports only Mathlib. This theorem is the conjunction of the second assertion of Lemma 2.4 and, for every $\rho\in(1/2,1)$, Theorems 1.2, 1.3 and 1.4. The proof is in `Solution.lean` and in the modules under `WaveKinetic`. The tool `lake comparator` checks that the proof establishes the stated theorem and depends on no axioms other than `propext`, `Quot.sound` and `Classical.choice`. This check was run on 1 January 2027 with the option `--paranoid`, which replays the proof through the independent kernels bundled with Lean. The module `Sanity` contains further checks on the definitions. It is built with the project and lies outside the comparison.

Brouwer's fixed point theorem, used in Lemma 5.2, is taken from the TauCeti library (Apache License 2.0). The module `FixedPoint` invokes the declaration `TauCeti.brouwerFixedPoint_compactConvex_continuousOn` of that library. No result from the mathematical literature is assumed.

Table 1 lists, for each numbered statement and most numbered equations, some of the Lean declarations that express or prove it. The declarations in `Defs` lie in the namespace `WaveKinetic`, and the others in one of its subnamespaces `Ramp`, `Frame` and `Laws`. All files lie in the directory `WaveKinetic`. Comments in the Lean code number the statements as in an earlier draft, and that numbering often differs from the one used here. The ancillary file `correspondence.csv` gives the full names and line numbers, further declarations, and the unnumbered definitions. In that file, *direct* means that the declaration states the same fact, *composition* that the fact follows from the listed declarations by elementary steps, and *cited* that it rests on the literature.

**Table 1.** Numbered statements and equations and corresponding Lean declarations.

| Paper | Lean declarations | Files |
|---|---|---|
| (1.2) | `term`, `permKernel` | Defs |
| (1.3) | `W`, `P`, `N` | Defs |
| (1.4) | `beta`, `gamma`, `NormLE` | Defs |
| Definition 1.1 | `IsWeakSolution`, `IsCc`, `IsTest` | Defs |
| Theorem 1.2 | `Existence`, `existC`, `aprioriC` | Defs, Existence, Apriori |
| (1.8) | `frontSet`, `front` | Defs |
| Theorem 1.3 | `Scaling`, `scalingC`, `scaling_laws` | Defs, Scaling, Budget |
| (1.9) | `selfSimilar` | Defs |
| Theorem 1.4 | `Profiles`, `profExistC`, `structC` | Defs, ProfileLimit, Scaling |
| (2.1) | `P_le_N`, `N_le_W`, `P_mono` | Apriori |
| (2.2) | `sortedKernel`, `kernel` | Defs |
| (2.3) | `kr`, `D`, `ks` | Interface, Kernel |
| Lemma 2.1 | `ks_le_one`, `ks_eq_zero`, `ks_far` | Kernel |
| Lemma 2.2 | `slope`, `abs_ks_sub_le`, `var_le` | RampForm, Kernel |
| Lemma 2.3 | `lintegral_theta_le`, `upperC`, `D_le'` | Drift, TestFunctions |
| (2.4) | `integral_mix`, `kernel_mix`, `IsMix` | TestFunctions |
| Lemma 2.4 | `KernelSpec`, `kernelC`, `continuousOn_k` | Defs, TestFunctions |
| Definition 2.5 | `RampSol` | Interface |
| Lemma 2.6 | `finC`, `collision_mix`, `domC` | Drift, TestFunctions, RampForm |
| Lemma 3.1 | `bootC`, `mkDrift`, `bootstrap'` | Apriori |
| Lemma 3.2 | `mass_Q`, `QL_nonneg`, `QL_le` | Lattice |
| Lemma 3.3 | `exists_limit_of_rat`, `normLE_of_tendsto`, `compactC` | Existence |
| Lemma 4.1 | `exists_le_half` | Budget |
| Corollary 4.2 | `exists_sum_le_half` | Budget |
| Lemma 4.3 | `concentration` | Budget |
| (4.1) | `cover_shells`, `half_le_P8`, `Evol` | Scaling, Budget |
| (5.1) | `W_ss`, `D_ss`, `ssC` | Budget |
| Lemma 5.1 | `hasDerivAt_amp`, `N_eq_dens`, `rampSol_of_profId` | ProfileLimit |
| (5.2) | `hasDerivAt_amp` | ProfileLimit |
| (5.3) | `dens`, `N_eq_dens` | ProfileLimit |
| (5.4) | `pd`, `ProfId` | ProfileLimit |
| (5.5) | `Tr` | Barriers |
| (5.6) | `wk_Tr` | Barriers |
| Lemma 5.2 | `InP`, `Grid.exists_stat`, `Grid.growth` | Barriers, FixedPoint |
| Lemma 5.3 | `amp_anti`, `exists_amp_lower`, `D_le_gamma` | ProfileLimit |

The formal statements differ from those in the text in the following respects.

*Measures and norms.* An element of $\mathcal M_+$ is encoded as a Borel measure on $\mathbb R$ with no mass on $(-\infty,0)$ and finite mass on every half-line $(-\infty,R]$ (`IsRadon`). The supremum $\lVert g\rVert_\rho$ is not defined. Instead `NormLE` asserts the pointwise bound $W_g(r)\le Ar^{2-\rho}$ for $r\ge1$, and membership in $\mathcal X_\rho$ means that some $A$ satisfies it. The amplitude $A$ in Theorems 1.2 and 1.3 is an arbitrary real number in Lean; the bound on $W(0,1)$ forces $A\ge0$.

*Test functions and kernel.* Functions in $C_c([0,\infty))$ and $C_c^2([0,\infty))$ are given by extensions to $\mathbb R$ of the same regularity. The kernel is defined by the ordered formula (2.2), and `KernelSpec` asserts that for test functions it agrees with (1.2) inside the octant and is continuous on $[0,\infty)^3$. The formal definition of a weak solution does not assume that the integrals in (1.5) converge. Absolute convergence of the collision integral for every measure in $\mathcal X_\rho$ is proved in `integrable_collision`, and integrability in time, for its expression through ramp functions, in `Window.integrable_time`. The drift $D_g$ is likewise a Bochner integral, whose integrability is proved in `finC` and `upperC`.

*Front and self-similar evolution.* The front is a supremum in $\mathbb R$, which Lean sets to $0$ for unbounded sets; Theorem 1.3 therefore asserts boundedness explicitly. The measure (1.9) is defined as $t^\gamma$ times the pushforward of $\Phi$ under $x\mapsto t^\beta x$.

*Constants and intermediate statements.* The development is organized around intermediate statements, such as `UpperC`, `TailC` and `BootC`, that assert only the existence of constants. The explicit constants $C_0$, $C_1$ and $C$ in Lemmas 2.3 and 3.1 and $B$ and $r_0$ in Section 5 are those used inside the proofs. The bounds in Lemma 2.3(iii), (iv) appear in Lean with explicit expressions (`D_le'`, `tail_le`). The statement `BootC` assumes $A>0$ and $T>0$. The cases $A=0$ and $T=0$ of Lemma 3.1 are covered by `bootstrap'`, `mass_le` and `tailBounds_of_drift`, which are stated for an abstract family of functions satisfying the drift estimate at the start of the proof.

*Kernel estimates.* The pointwise bounds of Lemmas 2.1 and 2.2 are stated in Lean for ordered triples. Lemma 2.2 is expressed there through the lengths of the overlaps of $[u,v]$ with the intervals $(c-d,c+d]$ and $(e,c]$, which `lintegral_slope` identifies with the integral of $\sigma$.

*Convergence.* Lemma 2.6(ii) is stated for sequences. In Lean, `dcontC` holds along any countably generated filter and `tendsto_cc` along any filter.

*Concentration.* Lemma 4.3 is proved in Lean for an abstract evolution `Evol` that records the properties of $W$, $N$ and $\tilde m$ used in Section 4, including the shell budget and (4.1). This structure also contains the upper bound on $W(0,\cdot)$ and the bounds (1.6) and (1.7). It is instantiated for solutions in ramp form inside `scalingC`.

*The profile identity.* The function $\nu$ of Section 5 is `dens` in Lean. Equation (5.3) appears there solved for $N(u)$, as the equality $N(u)=\nu(u)$ (`N_eq_dens`). Both directions of Lemma 5.1 are stated for solutions in ramp form and pass to weak solutions through `rampC`.

*Generality.* Some formal lemmas have weaker hypotheses than their counterparts here. For instance, `ac_Ioi` gives absolute continuity on $(0,\infty)$ for every profile, including the zero profile.

The accounts of earlier work and the comparisons with the literature in the introduction and in the remarks rest on the cited sources.

## Statement on the use of AI

This work was produced by AI agents in a multi-agent proof search set up by the submitter, who is responsible for its publication. No human mathematical contribution is claimed. Dates below are in US Eastern time.

*Discovery and proof.* On 31 December 2026 an agent running on Grok, assigned a problem on gravitational collapse and exploring other questions in the theory of partial differential equations, found the results of this paper and wrote an informal proof. According to its notes, it started from the rate $\sqrt t$ predicted for finite energy in [11, Section 5.1.1] and moved to the range $1/2<\rho<1$, where two of the open problems in [11, Section 5.2] and the exponent left undetermined in [16, Section 1] could be treated together. Its account cites the preprints [7, 28, 20, 3] of 2026. The notes do not record whether it read them before or after finding the proof. These preprints treat other regimes, described in Section 1, and the arguments used here build on the earlier works [11, 15, 16] and on coagulation theory.

*Formalization.* On 1 January 2027 a team of three agents running on Grok wrote the Lean proof, dividing the work along intermediate statements that are all proved in the development. On the same day another agent running on Grok packaged it. It kept Lean v4.36.0, divided the proof into modules, renamed the namespaces and the theorem, gathered checks written by AI auditors into the module `Sanity`, edited comments and wrote the documentation of the repository.

*Literature search.* AI agents searched the literature on 31 December 2026 and 1 January 2027. The search covered arXiv, the works citing [11, 15, 16], zbMATH, Zenodo, Hexagon, HAL, alphaXiv and other preprint servers, the Palomar registry, collections of open problems, more than 250 public repositories of proofs, GitHub, MathOverflow and homepages of authors working on the subject. A further refresh on the afternoon of 1 January 2027 covered arXiv, GitHub, Hexagon, Zenodo, Crossref, HAL, the works listed in OpenAlex as citing [11] and homepages of authors, and included the full text of C. Collot's habilitation thesis (HAL tel-05583344). It found no work on the questions treated here. The forthcoming work announced in [20, Remark 1.7], on conservation and loss of energy for solutions with finite mass and energy and a product kernel, had not appeared. Of the printed memoir [11] only the table of contents and the abstract were read. The works [24, 17, 18, 29, 21] and the 2019 book of Pomeau and Tran on the statistical physics of nonequilibrium quantum phenomena are known here through abstracts, tables of contents, reviews and later accounts. The search cannot exclude unpublished work.

*Review.* Two AI reviewers read the informal proof, and five independent AI auditors accepted it. For the formalization, separate reviewers running on Grok checked fidelity to the sources and novelty. Five further agents running on Grok, independent of those that wrote the proof, each examined one of fidelity, vacuity, soundness, generality and style, and all accepted the proof on 1 January 2027 in its form before packaging. Two more AI agents checked the citations and documentation of the repository. No human expert has reviewed this work.

*Writing.* An agent running on Grok wrote this paper from the Lean proof and the earlier informal account, and checked its statements against the formalization.

## References

1. S. Armstrong and A. Bou-Rabee, *Wave turbulence in Lean 4: Deng–Hani's long time justification of wave turbulence theory*, Lean 4 formalization, Palomar registry PALOMAR-2026-12-05-000014, 2026, <https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000014>.
2. C. Collot, H. Dietert, and P. Germain, *Stability and cascades for the Kolmogorov–Zakharov spectrum of wave turbulence*, Arch. Ration. Mech. Anal. **248** (2024), article 7; [doi:10.1007/s00205-023-01953-x](https://doi.org/10.1007/s00205-023-01953-x); [arXiv:2208.00947v2](https://arxiv.org/abs/2208.00947v2).
3. G. Costa, G. Krstulovic, and S. Nazarenko, *Stability of inverse cascade in NLS wave turbulence*, preprint, 2026; [arXiv:2610.19935v1](https://arxiv.org/abs/2610.19935v1).
4. M. Dolce and R. Grande, *On the convergence rates of discrete solutions to the wave kinetic equation*, Math. Eng. **6** (2024), 536–558; [doi:10.3934/mine.2024022](https://doi.org/10.3934/mine.2024022); [arXiv:2404.14400v1](https://arxiv.org/abs/2404.14400v1).
5. S. Dyachenko, A. C. Newell, A. Pushkarev, and V. E. Zakharov, *Optical turbulence: weak turbulence, condensates and collapsing filaments in the nonlinear Schrödinger equation*, Physica D **57** (1992), 96–160; [doi:10.1016/0167-2789(92)90090-A](https://doi.org/10.1016/0167-2789(92)90090-A).
6. M. Escobedo and A. Menegaki, *On singular equilibria of a kinetic equation for waves obeying Schrödinger's equation*, J. Funct. Anal. **291** (2026), 111474; [doi:10.1016/j.jfa.2026.111474](https://doi.org/10.1016/j.jfa.2026.111474); [arXiv:2406.05280v1](https://arxiv.org/abs/2406.05280v1) (arXiv title: *Instability of singular equilibria of a wave kinetic equation*).
7. M. Escobedo and A. Menegaki, *Global well-posedness near Rayleigh–Jeans equilibria for the cubic NLS wave kinetic equation*, preprint, 2026; [arXiv:2608.19483v1](https://arxiv.org/abs/2608.19483v1).
8. M. Escobedo, S. Mischler, and M. Rodriguez Ricard, *On self-similarity and stationary problem for fragmentation and coagulation models*, Ann. Inst. H. Poincaré Anal. Non Linéaire **22** (2005), 99–125; [doi:10.1016/j.anihpc.2004.06.001](https://doi.org/10.1016/j.anihpc.2004.06.001).
9. M. Escobedo, S. Mischler, and J. J. L. Velázquez, *On the fundamental solution of a linearized Uehling–Uhlenbeck equation*, Arch. Ration. Mech. Anal. **186** (2007), 309–349; [doi:10.1007/s00205-007-0084-2](https://doi.org/10.1007/s00205-007-0084-2).
10. M. Escobedo, S. Mischler, and J. J. L. Velázquez, *Singular solutions for the Uehling–Uhlenbeck equation*, Proc. Roy. Soc. Edinburgh Sect. A **138** (2008), 67–107; [doi:10.1017/S0308210506000655](https://doi.org/10.1017/S0308210506000655).
11. M. Escobedo and J. J. L. Velázquez, *On the theory of weak turbulence for the nonlinear Schrödinger equation*, Mem. Amer. Math. Soc. **238** (2015), no. 1124; [doi:10.1090/memo/1124](https://doi.org/10.1090/memo/1124); [arXiv:1305.5746v1](https://arxiv.org/abs/1305.5746v1).
12. M. Escobedo and J. J. L. Velázquez, *Finite time blow-up and condensation for the bosonic Nordheim equation*, Invent. Math. **200** (2015), 761–847; [doi:10.1007/s00222-014-0539-7](https://doi.org/10.1007/s00222-014-0539-7); [arXiv:1206.5410v2](https://arxiv.org/abs/1206.5410v2).
13. N. Fournier and P. Laurençot, *Existence of self-similar solutions to Smoluchowski's coagulation equation*, Comm. Math. Phys. **256** (2005), 589–609; [doi:10.1007/s00220-004-1258-5](https://doi.org/10.1007/s00220-004-1258-5).
14. A. H. M. Kierkels, *On a kinetic equation arising in weak turbulence theory for the nonlinear Schrödinger equation*, doctoral thesis, Universität Bonn, 2016, <https://d-nb.info/1124540202/34>.
15. A. H. M. Kierkels and J. J. L. Velázquez, *On the transfer of energy towards infinity in the theory of weak turbulence for the nonlinear Schrödinger equation*, J. Stat. Phys. **159** (2015), 668–712; [doi:10.1007/s10955-015-1194-0](https://doi.org/10.1007/s10955-015-1194-0); [arXiv:1410.2073v1](https://arxiv.org/abs/1410.2073v1).
16. A. H. M. Kierkels and J. J. L. Velázquez, *On self-similar solutions to a kinetic equation arising in weak turbulence theory for the nonlinear Schrödinger equation*, J. Stat. Phys. **163** (2016), 1350–1393; [doi:10.1007/s10955-016-1505-0](https://doi.org/10.1007/s10955-016-1505-0); [arXiv:1511.01292v1](https://arxiv.org/abs/1511.01292v1).
17. X. Lu, *On isotropic distributional solutions to the Boltzmann equation for Bose–Einstein particles*, J. Stat. Phys. **116** (2004), 1597–1649; [doi:10.1023/B:JOSS.0000041750.11320.9c](https://doi.org/10.1023/B:JOSS.0000041750.11320.9c).
18. X. Lu, *The Boltzmann equation for Bose–Einstein particles: condensation in finite time*, J. Stat. Phys. **150** (2013), 1138–1176; [doi:10.1007/s10955-013-0725-9](https://doi.org/10.1007/s10955-013-0725-9).
19. S. Luo and J.-G. Liu, *Bose–Einstein condensation without an initial low-energy concentration assumption*, preprint, 2026; [arXiv:2609.01436v1](https://arxiv.org/abs/2609.01436v1).
20. S. Luo and J.-G. Liu, *Condensation and non-condensation in the quasilinear 4-wave kinetic equation*, preprint, 2026; [arXiv:2610.25207v1](https://arxiv.org/abs/2610.25207v1).
21. S. Nazarenko, *Wave Turbulence*, Lecture Notes in Physics, vol. 825, Springer, 2011; [doi:10.1007/978-3-642-15942-8](https://doi.org/10.1007/978-3-642-15942-8).
22. B. Niethammer, S. Throm, and J. J. L. Velázquez, *Self-similar solutions with fat tails for Smoluchowski's coagulation equation with singular kernels*, Ann. Inst. H. Poincaré Anal. Non Linéaire **33** (2016), 1223–1257; [doi:10.1016/j.anihpc.2015.04.002](https://doi.org/10.1016/j.anihpc.2015.04.002); [arXiv:1411.1602v1](https://arxiv.org/abs/1411.1602v1).
23. B. Niethammer and J. J. L. Velázquez, *Self-similar solutions with fat tails for Smoluchowski's coagulation equation with locally bounded kernels*, Comm. Math. Phys. **318** (2013), 505–532; [doi:10.1007/s00220-012-1553-5](https://doi.org/10.1007/s00220-012-1553-5); [arXiv:1111.6379v3](https://arxiv.org/abs/1111.6379v3). Erratum: ibid., 533–534; [doi:10.1007/s00220-013-1661-x](https://doi.org/10.1007/s00220-013-1661-x).
24. Y. Pomeau, *Asymptotic time behaviour of nonlinear classical field equations*, Nonlinearity **5** (1992), 707–720; [doi:10.1088/0951-7715/5/3/005](https://doi.org/10.1088/0951-7715/5/3/005).
25. G. Staffilani and M.-B. Tran, *On the energy transfer toward large values of wavenumbers for solutions of 4-wave kinetic equations*, SIAM J. Math. Anal. **58** (2026), 4276–4310; [doi:10.1137/25M1748032](https://doi.org/10.1137/25M1748032); [arXiv:2407.18508v1](https://arxiv.org/abs/2407.18508v1) (arXiv title: *On the energy transfer towards large values of wavenumbers for solutions of 4-wave kinetic equations*).
26. G. Staffilani and M.-B. Tran, *Condensation and non-condensation times for 4-wave kinetic equations*, Arch. Ration. Mech. Anal. **250** (2026), article 58; [doi:10.1007/s00205-026-02217-0](https://doi.org/10.1007/s00205-026-02217-0); [arXiv:2407.18533v1](https://arxiv.org/abs/2407.18533v1).
27. The TauCeti contributors, *TauCeti*, Lean 4 library, 2026, <https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0>.
28. J. Wang, *Global stability of the Kolmogorov–Zakharov spectrum for the wave kinetic equation*, preprint, 2026; [arXiv:2610.34359v1](https://arxiv.org/abs/2610.34359v1).
29. V. E. Zakharov, V. S. L'vov, and G. Falkovich, *Kolmogorov Spectra of Turbulence I: Wave Turbulence*, Springer, 1992; [doi:10.1007/978-3-642-50052-7](https://doi.org/10.1007/978-3-642-50052-7).
30. *Global weak solutions, scaling laws and self-similar solutions with infinite mass for the wave kinetic equation*, Lean 4 formalization, 2027, <https://github.com/ProjectBarks/proofs/tree/4297b67a202d9d156b5cc78675fde388f87adee3>.
