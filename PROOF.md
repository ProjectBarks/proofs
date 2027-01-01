# Proof outline

Part I describes the Lean development in `WidomContinuum/`. Part II reproduces the informal proof from which it was made, with its original numbering. Section, equation, lemma and proposition numbers in the comments of the Lean files refer to Part II. Bracketed keys such as [An17] refer to the list at the end of this file.

# Part I. The Lean proof

Names in code font below are relative to the namespace `WidomContinuum.Proof`, which has the subnamespaces `Core` (with `Core.Fekete` and `Core.Glue`), `Geom` (with `Geom.Koebe`), `Ker` and `Wt`. The definitions of the statement live in `WidomContinuum` and the checks in `WidomContinuum.Sanity`.

## The statement (`Challenge.lean`, `Defs.lean`)

`WidomContinuum.widom_bounded` states

```lean
∃ C : ℝ, ∀ K : Set ℂ, IsCompact K → IsConnected K → K.Nontrivial →
  0 < capacity K ∧ ∀ n : ℕ, 1 ≤ n → widom K n ≤ C
```

- `capacity K` is the supremum of $\exp(-E(\mu))$ over Borel probability measures $\mu$ supported on $K$, where $E(\mu)=\iint\log(1/|z-w|)\,d\mu\,d\mu$. On a compact set finite energy means that the diagonal is null for $\mu\times\mu$ and that $\log|z-w|$ is integrable. Measures of infinite energy would contribute $0$ and are left out, so the value is $0$ when no measure has finite energy. This is the definition in [Ru24, §3.3].
- `maxNorm K p` is $\sup_K|p|$, `chebyshev K n` is the infimum of `maxNorm K p` over monic complex polynomials $p$ of degree $n$, and `widom K n` is `chebyshev K n / capacity K ^ n`.
- The constant $C$ is chosen before $K$ and $n$. The conjunct `0 < capacity K` ensures that the quotient is genuine.

## Architecture (`Setting.lean`)

All estimates are made for a connected filled lemniscate $L=\{z:\prod_i|z-x_i|\le1\}$ of capacity one. The structure `Core.Setting` holds its roots, the exterior conformal map $\psi$ from $\{|w|>1\}$ onto $\mathbb C\setminus L$ with $\prod_i(\psi(w)-x_i)=w^N$, and the function $h$, holomorphic on the unit disc, with $h(0)=1$ and $\psi(w)=w\,h(1/w)$. The Green function is $G(z)=N^{-1}\log\max(\prod_i|z-x_i|,1)$.

The proof is divided into parts, each stated as a proposition in `Setting.lean` and proved in a later module. No part is assumed.

| Proposition | Content | Proved by | Module |
|---|---|---|---|
| `Core.DistortionC` | Bounded size, (2.3), Lemma 5, Lemma 7 | `Ker.distortion` | `Distortion.lean` |
| `Core.GreenC` | Lemmas 3, 4 and 8 | `Geom.greenC` | `Green.lean` |
| `Core.KernelC` | Lemma 6 | `Ker.kernel` | `Kernel.lean` |
| `Core.WeightC` | Proposition 9 | `Core.Glue.weightC'` | `Weight.lean` |
| `Core.DualC` | (2.1), (2.2) and Section 5 | `Core.dualC` | `Duality.lean` |

The assembly uses `Core.Glue.weightC'`, a variant of `Core.WeightC` in which the top dyadic scale is fixed before the constant of `Core.GreenC` is known. Integrals over the level line are written with $d\theta=s\,d\lambda$.

## Capacity and reduction to a lemniscate (`Capacity.lean`, `Energy.lean`, `ExteriorMap.lean`, `Reduction.lean`)

`Core.Fekete.logCapacity_eq` proves the Fekete–Szegő theorem: on a compact set the energy capacity equals the transfinite diameter.

Given $K$ and $n$, `Core.exists_scale_factor` chooses $R=2^{1/n}\operatorname{cap}(K)$, so $R^n=2\operatorname{cap}(K)^n$. `Core.exists_enclosure` takes Fekete points $y_1,\dots,y_N$ of $K$ (`Core.Fekete.exists_zeros`) with $\prod_i|z-y_i|<R^N$ on $K$. After scaling by $1/R$, the set $K/R$ lies inside the lemniscate $L$ with roots $x_i=y_i/R$. The set $L$ is connected (`Core.isConnected_lemniscate`) because each relatively clopen piece of $L$ contains a root (`Core.exists_root_of_piece`) and all roots lie in the connected set $K/R$.

`Core.Fekete.exists_exterior_map` constructs the conformal map $\psi$ with $\psi(w)/w\to1$ at infinity from the polynomial $\prod_i(z-x_i)$, and `Core.Fekete.exists_inverted` writes it through $h$. `Core.exists_setting` fills every field of `Core.Setting`. This replaces the Riemann mapping theorem and the filling of holes in Section 2.

A monic polynomial $q$ of degree $n$ bounded by $C$ on $L$ gives the monic polynomial $R^nq(z/R)$ (`Core.exists_rescale`), bounded by $2C\operatorname{cap}(K)^n$ on $K$.

## Distortion and packing (`Koebe.lean`, `Distortion.lean`)

`Koebe.lean` proves Koebe's distortion and growth theorems (`Geom.Koebe.distortion`, `Geom.Koebe.growth`), and `Geom.Koebe.quarter` derives the one-quarter theorem.

- **(2.3).** `Geom.ExtMap.le_dist` and `Geom.ExtMap.dist_le` give $\frac14(|w|-1)|\psi'(w)|\le d(\psi(w))\le4(|w|-1)|\psi'(w)|$.
- **Lemma 5.** `Geom.ExtMap.level_distortion` chains steps in logarithmic coordinates and obtains the exponent $b=126$ and the constant $128^{32}$.
- **Diameter.** `Ker.diam_le` shows that any two points of $L$ are at distance at most $4$, by applying the one-quarter theorem to $u\mapsto u/(h(u)-au)$, which omits $1/(c-a)$.
- **Lemma 7.** `Ker.packing` compares the area of the image of the strip $s<u<\frac98s$ above the level line with the area of a disc.
- `Ker.distortion` collects these with $D=6$ as a bound on all distances between points of $L$ and the level line.

## The localized kernel (`Kernel.lean`)

`Ker.jackson` is a Jackson kernel, the $k$-th power of a Fejér kernel, with $k=3b+1$. `Ker.moment_le` is (3.1). `Ker.exists_poly` shows that the Cauchy kernel $1/(\psi(w)-z)$ smoothed by this kernel is a polynomial in $z$ on $L$, by expanding $1/(h(u)-zu)$ geometrically in the inverted coordinate $u=1/w$. `Ker.err_le` bounds the error $e$ by $O(d/|\zeta-z|)$. `Ker.kernel` takes $Q_\zeta=e^3$, of degree at most $lm$ with $l=3(3b+1)=1137$. Here $l$ plays the role of $3\ell$ in Part II.

## Green function and mass (`Green.lean`)

`Geom.supG E x r` is $S(x,r)$, the maximum of $G$ on the closed disc of radius $r$ about $x$.

- **Lemma 3.** `Geom.ray_double` follows a ray of $\psi$ outward from height $u$ to $2u$. By (2.3) the speed along the ray is at most a constant times the distance to $x$ divided by the height, so Gronwall's inequality bounds the growth of that distance by $2^{20}$. Starting from a point where $S(x,r)$ is attained, `Geom.two_mul_supG_le` gives $2S(x,r)\le S(x,2^{20}r)$ for $r\le1$. This avoids the barrier argument and the boundary bumping theorem.
- **A substitute for the equilibrium measure.** In place of $\mu$ the proof uses harmonic measure on a very low level line $\{G=\varepsilon\}$. `Geom.avg_lev` shows that its potential is $\max(G,\varepsilon)$: the single zero of $u\mapsto h(u)-zu$ is factored out and the mean value property is applied to the logarithm of the remaining factor. `Geom.meanV_eq` computes circular means by Fubini's theorem.
- **Lemma 4.** Replacing the factors of roots inside a disc by factors without zeros there gives a harmonic majorant of $G$, and the bound $3$ on the Poisson kernel gives $G\le3\times$(circular mean) in the disc of half the radius (`Geom.G_le_avg`). `Geom.supG_le_mass` then bounds $S(x,r)$ directly by the smoothed mass.
- **Discretization.** `Geom.exists_level` chooses $\varepsilon$, and `Geom.exists_atoms` replaces the measure by finitely many equally weighted samples, each moved to a nearest point of $L$.
- **Lemma 8.** `Geom.exists_beta` builds the majorant $\beta$ at each point, and `Wt.sum_beta_le` sums it geometrically over dyadic scales. `Geom.greenC` packages the result as `Core.MassData`. The condition $M(x,r)\ge1$ is replaced by `Core.Active`, which says that some point of the level line lies within $r$ of $x$.

## The multiscale weight (`Weight.lean`)

`Wt.wt` is the weight (4.1), summed over a finite dyadic grid that starts at or below the least distance from the level line to $L$ and ends at a scale at least $D$ (`Wt.exists_grid`). Both estimates of Proposition 9 reduce pointwise to one majorant `Wt.maj`, $\sum_{r\ge|\zeta-v|}(d/r)^2\beta(v,r)$:

- `Wt.Pair.ratio_le` bounds $a(\theta,v)/y(\theta)$ by $128$ times the majorant;
- `Wt.Pair.dens_le` bounds the charge density `Wt.dens` of the weight by $2048$ times the majorant.

Integrating the majorant uses the packing bound at each scale and then the summability of $\beta$. This gives `Wt.Setting.ratio_bound` and `Wt.Setting.wt_bound`. `Core.Glue.weightC'` specializes them to the atomic measure and produces a measurable weight bounded above and below by positive constants (`Core.GoodWeight`).

## Duality and the dual bound (`Duality.lean`)

`Core.dualC` argues by contradiction. Suppose every monic polynomial of degree $n$ exceeds $A$ somewhere on $L$.

- By compactness in the space of coefficients this already happens on a finite subset (`Core.exists_finite_witness`).
- The Hahn–Banach theorem on the quotient of the finite-dimensional sup-norm space gives complex weights $c_i$ with $\sum|c_i|\le1$, $\sum c_iz_i^j=0$ for $j<n$ and $|\sum c_iz_i^n|\ge A$ (`Core.exists_dual_finite`). This replaces the Riesz representation theorem in (2.1).
- `Core.cauchy_eq` is (2.2).
- `Core.exists_H` constructs the function $H$ of Section 5 in the coordinate $u=1/w$, holomorphic on the unit disc with $H(0)=\sum c_iz_i^n$.
- Jensen's formula bounds $\log|H(0)|$ by the mean of $\log|H|$ on the level line (`Core.log_norm_le_circleAverage`).
- On the level line $|H|\lesssim yY$. `Core.log_le_majorant` uses $\log t\le t$, so $\log A$ is at most a constant plus the means of $y$ and $Y$, both bounded by Proposition 9.

## Assembly (`Assembly.lean`)

`Core.lemniscate_bound` bounds the Chebyshev numbers of every `Core.Setting` by $C=\max(C_u,D^{2l})$, where $C_u$ is the constant from `Core.dualC`. For $n<2l$ it uses $(z-z_0)^n$ with $z_0\in L$. Otherwise it takes $m=\lfloor n/l\rfloor\ge2$ and $s=1/m$, so that the kernel has degree at most $n$ and $ns\le2l$.

`Core.main_of_parts` returns $2C$. The capacity of $K$ is positive: for distinct $a,b\in K$ the transfinite diameter is at least $|a-b|/(2D)$, since otherwise an enclosure at that scale would put two points of $L$ at distance $2D$. `main` supplies the four proved parts, and `Solution.lean` uses it.

With $D=6$ and $l=1137$ the constant produced is at least $2\cdot6^{2274}$, about $10^{1770}$. The theorem asserts only that some constant exists.

## Map from the informal proof to Lean

| Informal proof | Lean |
|---|---|
| Capacity, normalization, exterior map | `Core.Fekete.logCapacity_eq`, `Core.Fekete.exists_exterior_map`, `Core.exists_enclosure` |
| (2.1), (2.2) | `Core.exists_finite_witness`, `Core.exists_dual_finite`, `Core.cauchy_eq` |
| (2.3) | `Geom.ExtMap.le_dist`, `Geom.ExtMap.dist_le` |
| Lemma 3 | `Geom.ray_double`, `Geom.two_mul_supG_le` |
| Lemma 4 | `Geom.G_le_avg`, `Geom.supG_le_mass` |
| Lemma 5 | `Geom.ExtMap.level_distortion` |
| (3.1), Lemma 6 | `Ker.moment_le`, `Ker.exists_poly`, `Ker.kernel` |
| Lemma 7 | `Ker.packing` |
| Lemma 8 | `Geom.exists_beta`, `Wt.sum_beta_le`, `Geom.greenC` |
| Proposition 9 | `Wt.Setting.wt_bound`, `Wt.Setting.ratio_bound`, `Core.Glue.weightC'` |
| Section 5 | `Core.exists_H`, `Core.dualC`, `Core.lemniscate_bound` |
| Theorem 1 | `Core.main_of_parts`, `main`, `WidomContinuum.widom_bounded` |
| Remark in Section 5, Theorem 2, Section 6 | Not formalized |

## Checks on the definitions (`Sanity.lean`)

These declarations in `WidomContinuum.Sanity` are built by default and are outside the compared theorem.

- `tendsto_diameter`: on a compact set the $n$-th diameters converge to `capacity K`.
- `one_le_widom`: Szegő's bound $W_n(K)\ge1$ for compact $K$ of positive capacity.
- `explicit_form`: the main theorem with an explicit monic polynomial bounded pointwise on $K$.
- `bounded_of_capacity_pos` and `bounded_of_capacity_one`: the forms asked in [Ru24, Problem 5.1] and [Po71, Problem 4.4].
- `segment_covered`, `circle_covered`, `disc_covered`, `sine_curve_covered`: segments, circles, discs and the topologist's sine curve have positive capacity and $W_n\ge1$.

## Reused code

`Capacity.lean`, `Energy.lean` and `ExteriorMap.lean` are adapted from `lean/Conjectures/DiscriminantsAndCapacity/` of [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/e68cb248dd59feb96c6c278a80d44930f5b14be8/lean/Conjectures/DiscriminantsAndCapacity) (MIT License). `Koebe.lean` is adapted from `lean/ComplexDynamics/MLC/Koebe.lean` of [DRMacIver/topology-by-example](https://github.com/DRMacIver/topology-by-example/blob/5380078afe051ba62315f5f731f5b65161a4b9e9/lean/ComplexDynamics/MLC/Koebe.lean) (Apache License 2.0). The header of each file records the changes.

# Part II. The informal proof

This is the informal proof as written before the formalization. Theorem 1 is the theorem proved in Lean. Theorem 2, its proof in Section 6 and the remark at the end of Section 5 are on paper only. Theorem, section and equation numbers of cited papers follow the linked preprints, or the author manuscripts for [CSZ22], [To14] and [TV15].

**Abstract.** Let $K\subset\mathbb C$ be a continuum of positive diameter and $W_n(K)=\|T_n\|_K/\operatorname{cap}(K)^n$ its $n$-th Widom factor, where $T_n$ is the monic polynomial of degree $n$ of least supremum norm on $K$. We prove that $W_n(K)\le C$ with a constant independent of $K$ and $n$. This answers a question of Pommerenke from 1970. For every compact plane set of positive capacity with finitely many connected components the Widom factors are likewise bounded, by a constant depending on the set.

## 1. Introduction

For an infinite compact set $K\subset\mathbb C$ let $t_n(K)=\inf\|p\|_K$, the infimum over monic polynomials of degree $n$, where $\|p\|_K=\sup_K|p|$. The infimum is attained at the Chebyshev polynomial $T_n$. If the logarithmic capacity $\operatorname{cap}(K)$ is positive, the Widom factors $W_n(K)=t_n(K)/\operatorname{cap}(K)^n$ satisfy $W_n(K)\ge1$ and $W_n(K)^{1/n}\to1$ [Ra95, §5.5]. One asks when they stay bounded.

At an Oberwolfach meeting in February 1970 Pommerenke asked for a continuum with unbounded Widom factors, adding that a proof of nonexistence would be preferable [Po71, Problem 4.4], [Po72, Problem 4.4]. A counterexample attributed in [Po72] to D. Wrase, based on a construction of Clunie [Cl59], was apparently never published, and Andrievskii cast doubt on it [An17]. Boundedness is classical for smooth curves and arcs [Wi69], see also [To14], and for convex sets, where $W_n(K)\le2$ by [KP67] (see [Ru24, Theorem 3.7]). It is known for piecewise Dini-smooth boundaries without zero exterior angles [TV15], for quasismooth boundaries [An16], for quasiconformal arcs and quasidisks [An17, AN19], for piecewise quasiconformal boundaries whose exteriors are John domains [An17, Theorem 4], and on the real line for all regular Parreau–Widom sets [CSZ17]. For an arbitrary finite union of continua Andrievskii proved $W_n(K)=O(\log n)$ [An17, Theorem 1]. Christiansen, Simon and Zinchenko called the question for a single continuum "one of the most important open questions in the theory of Chebyshev polynomials" and proposed candidate counterexamples with comb-like and inaccessible boundaries [CSZ20, §5]. They posed it for finitely many components in [CSZ22, Open Problem 3.1]. Rubin's survey opens its list of problems with it [Ru24, Problem 5.1]; see also [La26, Ba26].

**Theorem 1.** There is an absolute constant $C$ such that $W_n(K)\le C$ for every compact connected $K\subset\mathbb C$ with more than one point and every $n\ge1$.

**Theorem 2 (on paper only).** Let $K\subset\mathbb C$ be compact with $\operatorname{cap}(K)>0$ and finitely many connected components. Then $\sup_nW_n(K)<\infty$.

Values close to $4$ occur on symmetric stars [CER23], and the constant produced by our proof is far larger. Theorem 1 is the case of connected sets in [Ru24, Problem 5.2], which asks for $W_n(K)\le C\exp(\mathrm{PW}(K))$ on regular Parreau–Widom sets in the plane. For sets with infinitely many components that question remains open, and the constant in Theorem 2 depends on the mutual position of the components.

**Method.** Andrievskii [An17] takes the Faber integral $(2\pi i)^{-1}\int\Phi(\zeta)^n(\zeta-z)^{-1}d\zeta$ over a level line $\{\log|\Phi|\approx1/n\}$ and subtracts from the Cauchy kernel a polynomial kernel of Dzyadyk type. The resulting monic polynomial is bounded at $z\in K$ by

$$
\int\Bigl(\frac{d(\zeta)}{|\zeta-z|}\Bigr)^{k}\frac{|d\zeta|}{|\zeta-z|},\qquad d(\zeta)=\operatorname{dist}(\zeta,K).
$$

Andrievskii bounds this integral by $O(\log n)$ using an estimate of Kövari and Pommerenke [An17, §3]. Adding separate bounds for the dyadic annuli about $z$ likewise leads in general only to an estimate of logarithmic size.

We insert a positive weight. In dual form, $t_n(K)=\int z^n\,d\nu$ for a measure $\nu$ of variation one on $K$ annihilating lower degrees, and $\log t_n(K)$ is at most the *mean* over the level line, with respect to harmonic measure, of the logarithm of a weighted Cauchy transform of $\nu$. (In primal form this amounts to multiplying $\Phi^n$ by an outer function, as in Widom's weighted Faber polynomials.) It therefore suffices to find a weight $y$ on the level line whose mean is bounded and for which the integral above, divided by $y$, is bounded uniformly in $z$.

The weight adds, over dyadic scales $r\ge d(\zeta)$, the terms $(d(\zeta)/r)^2U(\zeta,r)^{1/2}$, where $sU(\zeta,r)$ is a smoothed equilibrium measure of the disk of radius $r$ about $\zeta$ and $s\approx1/n$ is the height of the level line. Two facts about plane continua make this work. The part of the level line inside a disk of radius $r$, measured in units for which one unit occupies area about $d^2$, has total mass $\sum d^2\lesssim r^2$. And the maximum of the Green function on concentric disks about a point of $K$ grows at least like a power of the radius. The second fact makes the contributions of successive annuli decay geometrically, and it also ensures that the cost of $y$, charged to equilibrium measure, is summable over scales. Smoothing the equilibrium measure allows costs at nearby centers to be compared with no doubling assumption.

The reduction to a localized kernel on a level line is Andrievskii's [An17, §§2–3], as is the passage to several components by polynomial cutoffs. For completeness, and to have constants independent of $K$, we construct the kernel from scratch in §3; kernels of this kind go back to Dzyadyk [Dz77] and local distortion estimates of the kind in Lemma 5 to Belyi [Be77], see [AB02].

The use of duality, of an outer weight and of a sum of Green values at critical points goes back to Widom [Wi69, §§3, 5, 8]; see [Ru24, §3.1], [CSZ22, §3] and [La26, §§1, 6–7]. Widom replaces Faber polynomials by the polynomial part of $\Phi^n$ times an extremal function [Wi69, (3.6)], and determines that function through a dual problem in which the residue at infinity of a function in $H^1$ is maximized [Wi69, §5]. He removes a weight by dividing by its outer function, whose value at infinity is the geometric mean of the weight [Wi69, (5.20)]. After [Wi69, (5.21)] he divides the dual function by the outer function and by the derivative of the complex Green function, cancels the poles of this quotient at the critical points by Green factors, and compares the value at infinity of the resulting subharmonic function with that of its harmonic majorant. For a finite union of smooth curves his method gives an asymptotic upper bound by the geometric mean of the weight times the exponential of the sum of the Green function over its critical points [Wi69, §8], [CSZ22, (3.6)]. The function $\mathcal U$ in §6 and the outer function $O$ in the remark of §5 follow this pattern. Andrievskii already inserted Green factors of Widom's type into the integral to which he applies his kernel [An17, (2.1)–(2.2)]. Weighted Faber polynomials have also been used to obtain upper bounds on piecewise smooth curves [MRW25] and on arcs [BERW26], [Ru24, §3.2].

What appears to be new is the application of the geometric mean over the level line, through duality or an outer weight, to the error of the localized kernel, together with the multiscale weight and its two estimates.

## 2. Preliminaries

Throughout §§2–5, $K$ is a continuum with $\operatorname{cap}(K)=1$. Filling in the bounded components of the complement changes neither $t_n(K)$ nor the capacity, so we assume $\Omega=\overline{\mathbb C}\setminus K$ is connected. Let $\Phi:\Omega\to\{|w|>1\}$ be conformal with $\Phi(z)=z+O(1)$ at infinity, $\psi=\Phi^{-1}$, $G=\log|\Phi|$ extended by $0$ on $K$, and $\mu$ the equilibrium measure, so that $G(z)=\int\log|z-v|\,d\mu(v)$ and $G$ is continuous and subharmonic on $\mathbb C$. Since $K$ lies in a disk of radius $\operatorname{diam}K$ and $\operatorname{cap}(K)\ge\frac14\operatorname{diam}K$ [Ra95, Theorem 5.3.2], we have $1\le\operatorname{diam}K\le4$.

We write $B(x,r)=\{v:|v-x|\le r\}$, $d(\zeta)=\operatorname{dist}(\zeta,K)$, and $S(x,r)=\max_{B(x,r)}G$. Constants $c,C$ are absolute and may change from line to line; $a\lesssim b$ means $a\le Cb$ and $a\asymp b$ means $a\lesssim b\lesssim a$.

**Duality.** By the Hahn–Banach and Riesz theorems there is a complex Borel measure $\nu$ on $K$ with

$$
|\nu|(K)=1,\qquad\int z^j\,d\nu=0\ \ (0\le j<n),\qquad A:=\int z^n\,d\nu=t_n(K);\tag{2.1}
$$

compare the extremal signatures of [RS61]. Its Cauchy transform $\mathcal C(\zeta)=\int(\zeta-z)^{-1}d\nu(z)$ satisfies $\mathcal C(\zeta)=A\zeta^{-n-1}+O(|\zeta|^{-n-2})$ at infinity. If $Q$ is any polynomial of degree at most $n$ with $Q(\zeta)=1$, then $(1-Q(z))/(\zeta-z)$ is a polynomial in $z$ of degree less than $n$, so

$$
\mathcal C(\zeta)=\int\frac{Q(z)}{\zeta-z}\,d\nu(z).\tag{2.2}
$$

**Growth of the Green function.** Any positive exponent would do in the next lemma; the sharp exponent $\frac12$ is Beurling's [GM05, Ch. III, §9]. We include a short elementary argument.

**Lemma 3.** There are absolute $C,\alpha>0$ such that $S(x,r)\le C(r/R)^\alpha S(x,R)$ whenever $x\in K$ and $0<r\le R\le\frac12$.

*Proof.* Let $\rho=R/8$ and let $E$ be the connected component of $K\cap B(x,\rho)$ containing $x$. As $K\not\subset B(x,\rho)$, the component $E$ meets $\partial B(x,\rho)$ by the boundary bumping theorem for continua. Hence $\rho/4\le\operatorname{cap}(E)\le\rho$. Let $G_E(v)=\int\log|v-w|\,d\mu_E(w)-\log\operatorname{cap}(E)$ be its Green function. Then $G_E\ge\log7$ on $\partial B(x,R)$ and $G_E\le\log\frac92$ on $B(x,R/64)$. The function $G-S(x,R)G_E/\log7$ is subharmonic in the interior of $B(x,R)$ off the polynomial hull of $E$ and nonpositive on its boundary, while $G=0$ on that hull. So $S(x,R/64)\le\theta S(x,R)$ with $\theta=\log\frac92/\log7<1$. Iterate. $\square$

**Lemma 4.** If $x\in K$ and $0<2r\le\frac12$, then $\mu(B(x,2r))\ge c\,S(x,r)$.

*Proof.* The circular mean $\mathcal A(t)=(2\pi)^{-1}\int_0^{2\pi}G(x+te^{i\phi})\,d\phi$ equals $\int_0^t\mu(B(x,\tau))\,d\tau/\tau$, because $G(x)=0$. The Poisson integral of $G$ in the disk $B(x,2r)$ majorizes $G$, and Harnack's inequality gives $S(x,r)\le3\mathcal A(2r)$. Choose $t_0=r/C_0$ by Lemma 3 so that $S(x,t_0)\le\frac16S(x,r)$. Then $S(x,r)\le\frac12S(x,r)+3\mu(B(x,2r))\log(2C_0)$. $\square$

**Distortion.** Let $|w|>1$, $\delta_w=|w|-1$, $\zeta=\psi(w)$. Koebe's one-quarter theorem for $\psi$ on the disk $\{|w'-w|<\delta_w\}$ and for $\Phi$ on $\{|\zeta'-\zeta|<d(\zeta)\}$ gives

$$
\tfrac14\delta_w|\psi'(w)|\le d(\psi(w))\le4\delta_w|\psi'(w)|.\tag{2.3}
$$

By Koebe's distortion theorem, if $|w'-w|\le\delta_w/2$ then $|\psi'(w')|\asymp|\psi'(w)|$, so $d(\psi(w'))\asymp d(\zeta)$ and $|\psi(w')-\zeta|\lesssim d(\zeta)$.

## 3. A localized polynomial kernel

**Lemma 5.** There are absolute $C,b>0$ with the following property. Let $0<s\le\frac12$, $w=e^{s+i\theta}$, $|t|\le\pi$, $\zeta=\psi(w)$, $\zeta_t=\psi(we^{it})$ and $\tau=1+|t|/s$. Then

$$
|\zeta_t-\zeta|\le C\tau^b\,d(\zeta),\qquad d(\zeta_t)\ge C^{-1}\tau^{-b}\,d(\zeta).
$$

*Proof.* In coordinates $w=e^{u+i\phi}$, $u>0$, changing $u$ or $\phi$ by at most $\frac18\min(u,1)$ moves $w$ by at most $\delta_w/2$. Join $(s,\theta)$ to $(s,\theta+t)$ by going radially out to height $h=\max(s,|t|)$, around at height $h$, and radially back in. This takes $O(1+\log\tau)$ such steps. Each step changes $d$ by a bounded factor and moves the image point by $\lesssim d$. $\square$

Fix an integer $\ell$ with $2\ell\ge3b+2$. For an integer $m\ge2$ let

$$
J_m(t)=\gamma_m\Bigl(\frac{\sin(mt/2)}{\sin(t/2)}\Bigr)^{2\ell},\qquad\frac1{2\pi}\int_{-\pi}^{\pi}J_m(t)\,dt=1,
$$

a trigonometric polynomial of degree $\ell(m-1)$. From $cm\le|\sin(mt/2)/\sin(t/2)|$ for $|t|\le1/m$ and $|\sin(mt/2)/\sin(t/2)|\le\min(m,\pi/|t|)$ for $|t|\le\pi$ one gets $\gamma_m\asymp m^{1-2\ell}$ and $J_m(t)\lesssim m(1+m|t|)^{-2\ell}$. Consequently

$$
\frac1{2\pi}\int_{-\pi}^{\pi}J_m(t)(1+m|t|)^{3b}\,dt\lesssim1.\tag{3.1}
$$

**Lemma 6.** Let $m\ge2$, $s=1/m$, $|w|=e^s$ and $\zeta=\psi(w)$. There is a polynomial $Q_\zeta$ of degree at most $3\ell m$ with $Q_\zeta(\zeta)=1$ and $|Q_\zeta(z)|\le C\bigl(d(\zeta)/|\zeta-z|\bigr)^3$ for all $z\in K$.

*Proof.* For $z\in K$ and $|w|>1$ expand $(\psi(w)-z)^{-1}=\sum_{j\ge0}P_j(z)w^{-j-1}$. Here $P_j(z)=(2\pi i)^{-1}\oint w^j(\psi(w)-z)^{-1}dw$ over a large circle, and expanding in powers of $z/\psi(w)$ shows that $P_j$ is a polynomial of degree $j$. Put

$$
p(z)=\frac1{2\pi}\int_{-\pi}^{\pi}\frac{J_m(t)\,dt}{\zeta_t-z},\qquad e(z)=1-(\zeta-z)p(z)=\frac1{2\pi}\int_{-\pi}^{\pi}J_m(t)\frac{\zeta_t-\zeta}{\zeta_t-z}\,dt.
$$

Only terms with $j+1\le\ell(m-1)$ survive in $p$, so $e$ is a polynomial of degree at most $\ell m$ and $e(\zeta)=1$.

Fix $z\in K$ and write $d=d(\zeta)$, $\rho=|\zeta-z|\ge d$, $\Delta=|\zeta_t-\zeta|$, $d_t=d(\zeta_t)$. If $\Delta\le\rho/2$ then $\Delta/|\zeta_t-z|\le2\Delta/\rho$; otherwise $\Delta/|\zeta_t-z|\le\Delta/d_t\le2\Delta^2/(\rho d_t)$. By Lemma 5 both are $\lesssim(d/\rho)\tau^{3b}$, and (3.1) yields $|e(z)|\lesssim d/\rho$. Take $Q_\zeta=e^3$. $\square$

## 4. The weight

In this section $m\ge2$, $s=1/m$, $\zeta(\theta)=\psi(e^{s+i\theta})$, $d(\theta)=d(\zeta(\theta))$, and $d\lambda=d\theta/s$ on $[0,2\pi)$, so $\lambda$ has total mass $2\pi/s$. Since $s=G(\zeta(\theta))\ge\log d(\theta)$, we have $d(\theta)<2$, and $|\zeta(\theta)-z|<6$ for $z\in K$. Put

$$
a(\theta,z)=\Bigl(\frac{d(\theta)}{|\zeta(\theta)-z|}\Bigr)^4,\qquad M(x,r)=\frac{S(x,r)}s.
$$

**Lemma 7 (packing).** For every $c\in\mathbb C$ and $R>0$,

$$
\int_{\{\theta:\ \zeta(\theta)\in B(c,R),\ d(\theta)\le R\}}d(\theta)^2\,d\lambda\le CR^2.
$$

In particular $\int d^2\,d\lambda\le C$.

*Proof.* The map $(u,\theta)\mapsto\psi(e^{u+i\theta})$ is injective on $[s,\frac98s]\times[0,2\pi)$. By the remarks after (2.3), on this strip $|\psi'(e^{u+i\theta})|\asymp d(\theta)/s$ and $|\psi(e^{u+i\theta})-\zeta(\theta)|\lesssim d(\theta)$. Restricted to the $\theta$ in question, its image has area $\gtrsim\int s\,(d/s)^2\,d\theta$ and lies in $B(c,CR)$. The last claim follows by taking $c\in K$ and $R=6$. $\square$

Let $\mathcal R=\{2^k:k\in\mathbb Z,\ k\le5\}$. For $c\in\mathbb C$ and $r>0$ define

$$
\kappa_r(c,v)=\Bigl(1+\frac{|c-v|}r\Bigr)^{-6},\qquad U(c,r)=\frac1s\int\kappa_r(c,v)\,d\mu(v),
$$

and the weight

$$
y(\theta)=\sum_{r\in\mathcal R,\ r\ge d(\theta)}\Bigl(\frac{d(\theta)}r\Bigr)^2U(\zeta(\theta),r)^{1/2}.\tag{4.1}
$$

The triangle inequality and scaling give, for $t\ge r$,

$$
\kappa_t(c,v)\le(t/r)^6\kappa_r(c,v),\qquad\kappa_r(c',v)\ge\Bigl(1+\frac{|c-c'|}r\Bigr)^{-6}\kappa_r(c,v),\tag{4.2}
$$

and $U$ inherits both inequalities. Moreover $U$ is nondecreasing in $r$.

**Lemma 8.** Let $x\in K$. For $r\in\mathcal R$ put $\beta(x,r)=M(x,r)^{-1/2}$ if $r\le\frac14$ and $\beta(x,r)=1$ if $r>\frac14$. Then $U(x,r)^{-1/2}\le C\beta(x,r)$ whenever $M(x,r)\ge1$, and

$$
\sum_{r\in\mathcal R,\ M(x,r)\ge1}\beta(x,r)\le C.
$$

*Proof.* If $r\le\frac14$, then $\kappa_r\ge3^{-6}$ on $B(x,2r)$, so $U(x,r)\gtrsim M(x,r)$ by Lemma 4. If $r>\frac14$, then $\kappa_r(x,v)\ge17^{-6}$ for all $v\in K$ and $U(x,r)\gtrsim1/s\ge1$. There are boundedly many $r\in\mathcal R$ above $\frac14$. For the others, Lemma 3 shows that $M(x,r)$ at least doubles every fixed number of dyadic steps, so the sum is dominated by a geometric series. $\square$

**Proposition 9.** The weight (4.1) satisfies

$$
\int y\,d\lambda\le\frac Cs\qquad\text{and}\qquad\sup_{z\in K}\int\frac{a(\theta,z)}{y(\theta)}\,d\lambda\le C.
$$

*Proof of the second bound.* Fix $z\in K$ and group $\theta$ according to the dyadic $R$ with $R\le|\zeta(\theta)-z|<2R$; thus $R<8$. The scale $r=4R$ belongs to $\mathcal R$ and exceeds $d(\theta)$, and $U(\zeta(\theta),r)\gtrsim U(z,r)$ by (4.2). Hence $y(\theta)\gtrsim(d/R)^2U(z,r)^{1/2}$ and

$$
\frac{a(\theta,z)}{y(\theta)}\lesssim\Bigl(\frac dR\Bigr)^2U(z,r)^{-1/2}.
$$

If the group is nonempty then $M(z,r)\ge1$. By Lemma 7, applied in $B(z,2R)$, and Lemma 8 the group contributes $\lesssim\beta(z,4R)$. Sum over $R$. $\square$

*Proof of the first bound.* Write $U(\zeta,r)^{1/2}=s^{-1}\int\kappa_r(\zeta,v)U(\zeta,r)^{-1/2}d\mu(v)$. By Fubini,

$$
\int y\,d\lambda=\frac1s\int_K\sum_{r\in\mathcal R}I(v,r)\,d\mu(v),\qquad I(v,r)=\int_{d(\theta)\le r}\Bigl(\frac dr\Bigr)^2\frac{\kappa_r(\zeta,v)}{U(\zeta,r)^{1/2}}\,d\lambda.
$$

Fix $v\in K$. Split the $\theta$ with $d(\theta)\le r$ into the sets $\Theta_0=\{|\zeta-v|\le r\}$ and $\Theta_j=\{2^{j-1}r<|\zeta-v|\le2^jr\}$, $j\ge1$. Let $t=2^jr$. On $\Theta_j$ we have $\kappa_r(\zeta,v)\lesssim2^{-6j}$ and, by (4.2), $U(\zeta,r)\ge2^{-6j}U(\zeta,t)\gtrsim2^{-6j}U(v,t)$. Also $\int_{\Theta_j}(d/r)^2d\lambda\lesssim4^j$ by Lemma 7. If $\Theta_j$ is nonempty then $M(v,t)\ge1$ and, as $|\zeta-v|<6$, either $j=0$ or $t<12$; in both cases $t\in\mathcal R$. So the contribution of $\Theta_j$ to $I(v,r)$ is

$$
\lesssim4^j\cdot2^{-6j}\cdot2^{3j}\,U(v,t)^{-1/2}\lesssim2^{-j}\beta(v,t).
$$

Summing over $j$ and $r=2^{-j}t$ and applying Lemma 8,

$$
\sum_rI(v,r)\lesssim\sum_{j\ge0}2^{-j}\sum_{t\in\mathcal R,\ M(v,t)\ge1}\beta(v,t)\lesssim1.\qquad\square
$$

## 5. Proof of Theorem 1

If $n<6\ell$, then $t_n(K)\le\|(z-z_0)^n\|_K\le4^n$ for $z_0\in K$. Otherwise let $m=\lfloor n/(3\ell)\rfloor\ge2$ and $s=1/m$, so that $ns\le6\ell$. Take $\nu$ as in (2.1). The function

$$
H(w)=w^{n+1}\psi'(w)\,\mathcal C(\psi(w))
$$

is holomorphic on $\{|w|>1\}$, including at infinity where $H(\infty)=A$. By subharmonicity of $\log|H|$,

$$
\log A\le\frac1{2\pi}\int_0^{2\pi}\log|H(e^{s+i\theta})|\,d\theta.
$$

By (2.2), Lemma 6 and (2.3),

$$
|H(e^{s+i\theta})|\lesssim e^{(n+1)s}\frac{d(\theta)}s\int\frac{d(\theta)^3}{|\zeta(\theta)-z|^4}\,d|\nu|(z)\lesssim\frac1s\int a(\theta,z)\,d|\nu|(z).
$$

With $Y(\theta)=s^{-1}\int a(\theta,z)y(\theta)^{-1}d|\nu|(z)$ this is $\lesssim y(\theta)Y(\theta)$. Jensen's inequality, Fubini and Proposition 9 give

$$
\log A\le C+\log\Bigl(\frac s{2\pi}\int y\,d\lambda\Bigr)+\log\Bigl(\frac s{2\pi}\int Y\,d\lambda\Bigr)\le C'.
$$

Thus $W_n(K)=A\le e^{C'}$. $\square$

**Remark.** In primal terms, let $O$ be the outer function in $\{|w|>e^s\}$ with $|O|=1/y$ on the boundary. The polynomial $(2\pi i)^{-1}\int_{|w|=e^s}w^nO(w)Q_{\psi(w)}(z)(\psi(w)-z)^{-1}\psi'(w)\,dw$ has leading coefficient $O(\infty)$, and Proposition 9 bounds its norm on $K$ divided by $|O(\infty)|$. Here one needs $Q_\zeta$ to depend measurably on $\zeta$, which the construction in Lemma 6 ensures. Inserting an outer weight into the Faber integral is Widom's device [Wi69, §§3, 5, 8].

## 6. Several components

Let $E\subset\mathbb C$ be as in Theorem 2, with $\operatorname{cap}(E)=1$. Replace each connected component of $E$ by its polynomial hull and discard hulls contained in others. The resulting set is $K\cup F$, where $K=K_1\cup\dots\cup K_q$ is a union of disjoint full continua of positive diameter and $F$ is finite and disjoint from $K$; it has the same capacity and the same $t_n$ as $E$. If $P$ is monic of degree $n-|F|$, then $P(z)\prod_{\xi\in F}(z-\xi)$ vanishes on $F$ and has norm at most $C_E\|P\|_K$ on $K$. As $\operatorname{cap}(K)=1$, it suffices to bound $t_n(K)$ for large $n$. By Theorem 1 we may assume $q\ge2$. In this section constants may depend on $K$.

Let $G$ be the Green function of $\Omega=\overline{\mathbb C}\setminus K$ and $G_i,\psi_i,\mu_i$ the corresponding objects for $K_i$. Lemma 6 and Proposition 9 apply to $K_i/\operatorname{cap}(K_i)$; the quantities $a$, $y$, $\lambda$ used below are those computed for this normalized set, in whose coordinates the grid $\mathcal R$ is fixed. Choose $t_0\in(0,1]$ such that the sets $V_i=\{G_i\le t_0\}$ are pairwise disjoint.

*Comparison in collars.* In the collar $\{0<G_i<t_0\}$ use coordinates $\zeta=\psi_i(e^{u+i\theta})$ and put $h(u,\theta)=G(\zeta)$. Then $c_*u\le h\le u$: the upper bound holds everywhere, and the lower one follows from the maximum principle with $c_*t_0=\min_i\min_{\partial V_i}G$. Extending $h$ to negative $u$ as an odd function gives a harmonic function on $\{|u|<t_0\}$ with $|h|\le|u|$ and $\partial_uh(0,\theta)\ge c_*$. Interior estimates in disks of radius $t_0/2$ centered on $\{u=0\}$ bound the second derivatives of $h$ by $C/t_0$ for $|u|<t_0/4$. Hence there is $t_1\in(0,t_0/4)$ with

$$
\tfrac12c_*\le|\nabla_{(u,\theta)}h|\le C\qquad(0<u\le t_1),\tag{6.1}
$$

the lower bound by the estimate for second derivatives and the upper bound by the mean value estimate for $h$ on the disk of radius $u$ about $(u,\theta)$. In particular $G$ has no critical points where some $G_i\le t_1$. Its critical points lie in a compact subset of $\Omega$, so there are finitely many.

*Cutoff.* The union of $V_i$ and $K\setminus K_i$ has connected complement. By the Bernstein–Walsh theorem ([Wa69, pp. 75–76], used in the same way in [An17, §2]) there are $\eta>0$ and, for each $N$ and $i$, a polynomial $\chi$ of degree at most $N$ with $|\chi-1|\le Ce^{-\eta N}$ on $V_i$ and $|\chi|\le Ce^{-\eta N}$ on $K\setminus K_i$. Let $\Gamma=\max_i\max_KG_i$, choose $\sigma\in(0,\frac12)$ with $\sigma\Gamma\le\eta/4$, and for large $n$ put $m=\lfloor\sigma n/(3\ell)\rfloor$, $s=1/m\le t_1$, $N=n-3\ell m\ge n/2$.

For $\zeta$ on $L_i=\{G_i=s\}$ let $Q^0_\zeta$ be given by Lemma 6 for $K_i$ and set $Q_\zeta=Q^0_\zeta\,\chi/\chi(\zeta)$. Then $\deg Q_\zeta\le n$, $Q_\zeta(\zeta)=1$ and $|Q_\zeta|\lesssim|Q^0_\zeta|$ on $K_i$. On $K\setminus K_i$, Bernstein's lemma [Ra95, Theorem 5.5.7] gives $|Q^0_\zeta|\lesssim e^{3\ell m\Gamma}\le e^{\eta n/4}$ while $|\chi|\lesssim e^{-\eta n/2}$, so $|Q_\zeta|\lesssim e^{-\eta n/4}$. With $\nu$ as in (2.1) for $K$, $d=\operatorname{dist}(\zeta,K_i)$ and $a_i,y_i,\lambda_i$ the objects of §4 for $K_i/\operatorname{cap}(K_i)$, the contribution of $K\setminus K_i$ to $\frac ds|\mathcal C(\zeta)|$ is $O(ne^{-\eta n/4})$, because $|\zeta-z|\ge\operatorname{dist}(V_i,K\setminus K_i)>0$ there and $d/s=O(n)$. Thus (2.2) yields for large $n$

$$
\frac ds\,|\mathcal C(\zeta)|\lesssim1+\frac1s\int_{K_i}a_i(\theta,z)\,d|\nu|(z).\tag{6.2}
$$

*Jensen's inequality.* Let $\Omega'=\{G_i>s\text{ for all }i\}\cup\{\infty\}$, $G'$ its Green function with pole at infinity, $g'(\cdot,\xi)$ the one with pole at $\xi$, and $\omega$ its harmonic measure at infinity. In the $i$-th collar $h'=G'\circ\psi_i(e^{u+i\theta})$ vanishes at $u=s$ and satisfies $h'\le t_0\le2(t_0-s)$ at $u=t_0$, so $h'\le2(u-s)$ and $d\omega=\partial_uh'\,d\theta/2\pi\le d\theta/\pi$ on $L_i$.

The function $2\partial G/\partial z$ is holomorphic in $\Omega\setminus\{\infty\}$, has modulus $|\nabla G|$ and behaves like $1/z$ at infinity. Let $\xi$ run over its zeros in $\Omega'$, counted with multiplicity. Then

$$
\mathcal U=\log|\mathcal C|+nG-\log|\nabla G|-\sum_\xi g'(\cdot,\xi)
$$

(compare the argument after [Wi69, (5.21)]) is subharmonic in $\Omega'$ with $\mathcal U(\infty)=\log A-\sum_\xi G'(\xi)$, and the last sum vanishes on $\partial\Omega'$. Therefore

$$
\log A\le\sum_\xi G(\xi)+ns+\int_{\partial\Omega'}\log\frac{|\mathcal C|}{|\nabla G|}\,d\omega.
$$

On $L_i$, (6.1) and (2.3) give $|\nabla G|=|\nabla h|/(e^s|\psi_i'|)\asymp s/d$. Put $Y_i=s^{-1}\int_{K_i}a_i y_i^{-1}d|\nu|$. By (6.2), $|\mathcal C|/|\nabla G|\lesssim(1+y_i)(1+Y_i)$ on $L_i$, and so

$$
\int_{L_i}\log\frac{|\mathcal C|}{|\nabla G|}\,d\omega\le C+\frac s\pi\int(y_i+Y_i)\,d\lambda_i\le C'
$$

by Proposition 9. Since $ns$ and $\sum_\xi G(\xi)$ are bounded independently of $n$, so is $A=t_n(K)$. $\square$

## References

- [AB02] V. V. Andrievskii and H.-P. Blatt. Discrepancy of Signed Measures and Polynomial Approximation. Springer Monographs in Mathematics, Springer, 2002. [doi:10.1007/978-1-4757-4999-1](https://doi.org/10.1007/978-1-4757-4999-1).
- [An16] V. V. Andrievskii. Chebyshev polynomials on a system of continua. Constr. Approx. 43 (2016), 217–229. [doi:10.1007/s00365-015-9280-8](https://doi.org/10.1007/s00365-015-9280-8), [arXiv:1404.3340v1](https://arxiv.org/abs/1404.3340v1).
- [An17] V. V. Andrievskii. On Chebyshev polynomials in the complex plane. Acta Math. Hungar. 152 (2017), 505–524. [doi:10.1007/s10474-017-0720-8](https://doi.org/10.1007/s10474-017-0720-8), [arXiv:1701.06202v1](https://arxiv.org/abs/1701.06202v1).
- [AN19] V. Andrievskii and F. Nazarov. On the Totik–Widom property for a quasidisk. Constr. Approx. 50 (2019), 497–505. [doi:10.1007/s00365-018-9452-4](https://doi.org/10.1007/s00365-018-9452-4), [arXiv:1802.06948v1](https://arxiv.org/abs/1802.06948v1).
- [Ba26] T. Bayraktar. The Parreau–Widom constant and critical escape in polynomial dynamics. 2026. [arXiv:2612.01919v1](https://arxiv.org/abs/2612.01919v1).
- [Be77] V. I. Belyi. Conformal mappings and the approximation of analytic functions in domains with a quasiconformal boundary. Math. USSR Sb. 31 (1977), 289–317. [doi:10.1070/SM1977v031n03ABEH002304](https://doi.org/10.1070/SM1977v031n03ABEH002304).
- [BERW26] B. Buchecker, B. Eichinger, O. Rubin and A. Wennman. Chebyshev polynomials on a Jordan arc. 2026. [arXiv:2608.13445v2](https://arxiv.org/abs/2608.13445v2).
- [CER23] J. S. Christiansen, B. Eichinger and O. Rubin. Extremal polynomials and sets of minimal capacity. Constr. Approx. 62 (2025), 523–563. [doi:10.1007/s00365-024-09690-4](https://doi.org/10.1007/s00365-024-09690-4), [arXiv:2312.12992v1](https://arxiv.org/abs/2312.12992v1) (preprint titled *Extremal polynomials and polynomial preimages*).
- [Cl59] J. Clunie. On schlicht functions. Ann. of Math. (2) 69 (1959), 511–519. [doi:10.2307/1970020](https://doi.org/10.2307/1970020).
- [CSZ17] J. S. Christiansen, B. Simon and M. Zinchenko. Asymptotics of Chebyshev polynomials, I: subsets of $\mathbb R$. Invent. Math. 208 (2017), 217–245. [doi:10.1007/s00222-016-0689-x](https://doi.org/10.1007/s00222-016-0689-x), [arXiv:1505.02604v1](https://arxiv.org/abs/1505.02604v1).
- [CSZ20] J. S. Christiansen, B. Simon and M. Zinchenko. Asymptotics of Chebyshev polynomials, IV. Comments on the complex case. J. Anal. Math. 141 (2020), 207–223. [doi:10.1007/s11854-020-0120-9](https://doi.org/10.1007/s11854-020-0120-9), [arXiv:1812.10667v1](https://arxiv.org/abs/1812.10667v1).
- [CSZ22] J. S. Christiansen, B. Simon and M. Zinchenko. Widom factors and Szegő–Widom asymptotics, a review. Oper. Theory Adv. Appl. 289 (2022), 301–319. [doi:10.1007/978-3-031-13851-5_14](https://doi.org/10.1007/978-3-031-13851-5_14), [arXiv:2112.06450v1](https://arxiv.org/abs/2112.06450v1).
- [Dz77] V. K. Dzyadyk. Introduction to the Theory of Uniform Approximation of Functions by Polynomials. Nauka, Moscow, 1977 (in Russian).
- [GM05] J. B. Garnett and D. E. Marshall. Harmonic Measure. Cambridge University Press, 2005. [doi:10.1017/CBO9780511546617](https://doi.org/10.1017/CBO9780511546617).
- [KP67] T. Kövari and Ch. Pommerenke. On Faber polynomials and Faber expansions. Math. Z. 99 (1967), 193–206. [doi:10.1007/BF01112450](https://doi.org/10.1007/BF01112450).
- [La26] S. Lahiry. Extremal functions and Widom factors on compact Riemann surfaces. 2026. [arXiv:2607.21260v2](https://arxiv.org/abs/2607.21260v2).
- [MRW25] E. Miña-Díaz, O. Rubin and A. Wennman. Norms of Chebyshev and Faber polynomials on curves with corners and cusps. 2025. [arXiv:2509.22588v1](https://arxiv.org/abs/2509.22588v1).
- [Po71] Ch. Pommerenke (compiler). Probleme aus der Funktionentheorie. Jahresber. Deutsch. Math.-Verein. 73 (1971), 2. Abt., 1–5. [EuDML](https://eudml.org/doc/146607).
- [Po72] Ch. Pommerenke. Problems in complex function theory. Bull. London Math. Soc. 4 (1972), 354–366. [doi:10.1112/blms/4.3.354](https://doi.org/10.1112/blms/4.3.354).
- [Ra95] T. Ransford. Potential Theory in the Complex Plane. Cambridge University Press, 1995. [doi:10.1017/CBO9780511623776](https://doi.org/10.1017/CBO9780511623776).
- [RS61] T. J. Rivlin and H. S. Shapiro. A unified approach to certain problems of approximation and minimization. J. Soc. Indust. Appl. Math. 9 (1961), 670–699. [doi:10.1137/0109056](https://doi.org/10.1137/0109056).
- [Ru24] O. Rubin. Chebyshev polynomials in the complex plane and on the real line. 2026. [arXiv:2411.14175v2](https://arxiv.org/abs/2411.14175v2).
- [To14] V. Totik. Asymptotics of Christoffel functions on arcs and curves. Adv. Math. 252 (2014), 114–149. [doi:10.1016/j.aim.2013.10.026](https://doi.org/10.1016/j.aim.2013.10.026).
- [TV15] V. Totik and T. Varga. Chebyshev and fast decreasing polynomials. Proc. Lond. Math. Soc. (3) 110 (2015), 1057–1098. [doi:10.1112/plms/pdv014](https://doi.org/10.1112/plms/pdv014).
- [Wa69] J. L. Walsh. Interpolation and Approximation by Rational Functions in the Complex Domain. Amer. Math. Soc. Colloq. Publ. 20, 5th ed., 1969. [doi:10.1090/coll/020](https://doi.org/10.1090/coll/020).
- [Wi69] H. Widom. Extremal polynomials associated with a system of curves in the complex plane. Adv. Math. 3 (1969), 127–232. [doi:10.1016/0001-8708(69)90005-X](https://doi.org/10.1016/0001-8708(69)90005-X).
