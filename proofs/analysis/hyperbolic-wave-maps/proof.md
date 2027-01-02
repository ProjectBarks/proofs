# Finite-time blowup for wave maps from $3+1$ dimensional Minkowski space into the hyperbolic plane

Brandon Barker, <https://brandonbarker.me/proofs/>

## Abstract

We prove that wave maps from $3+1$ dimensional Minkowski space into the hyperbolic plane can break down in finite time, as conjectured by Krieger in 2005. There are smooth radial Cauchy data at time $t=-1$, constant with zero velocity outside a ball, whose wave map $Z$ is smooth on $[-1,0)\times\mathbb{R}^3$ and whose speed at the origin, measured in the hyperbolic metric, equals $g_0/(-t)$ for a constant $g_0>0$. Every smooth wave map with these data agrees with $Z$, and none exists beyond $t=0$. Inside the backward light cone the solution has the form $Z=(-t)^w f(r/(-t))$ with $w>0$, so that rescaling spacetime is compensated by an isometry of the hyperbolic plane. This ansatz is known from numerical studies of critical gravitational collapse. We construct the profile $f$ in a reduced first-order system, by matching a core governed by a spiral of the kind known from the radial Gelfand equation to a perturbation of an explicit constant solution of that system at $w=1$. The exterior is obtained from a global solver for the radial equation in characteristic form, and uniqueness from a weighted energy estimate. All results of this paper have been formalized in Lean.

*2020 Mathematics Subject Classification.* Primary 35L71; Secondary 58J45, 35B44, 35C06, 35L05.

*Key words and phrases.* Wave maps, hyperbolic plane, finite-time blowup, self-similar solutions, Gelfand equation, formal verification.

## 1. Introduction

### 1.1. The question

Let $\mathbb{H}^2=\{Z=X+iY\in\mathbb{C}: Y>0\}$ be the hyperbolic plane with the metric $h=(dX^2+dY^2)/Y^2$ of curvature $-1$, and write $\lvert V\rvert_h=\lvert V\rvert/Y$ for the length of a tangent vector $V$ at $Z$. A smooth map $Z$ from Minkowski space $\mathbb{R}^{1+3}$ into $\mathbb{H}^2$ is a *wave map* if

$$\Box Z=-\frac{i\,\partial Z\cdot\partial Z}{Y},\qquad \Box=-\partial_t^2+\Delta,\qquad \partial Z\cdot\partial Z=-(\partial_tZ)^2+\nabla Z\cdot\nabla Z, \tag{1.1}$$

where the contraction is complex bilinear. In components, $\Box X=2\,\partial X\cdot\partial Y/Y$ and $\Box Y=(\partial Y\cdot\partial Y-\partial X\cdot\partial X)/Y$. Wave maps are the critical points of the action $\int\lvert \partial Z\rvert_h^2$ [24, p. 1].

The wave map equation is invariant under the rescaling $Z(t,x)\mapsto Z(\ell t,\ell x)$, and in three space dimensions the conserved energy is supercritical with respect to this rescaling [26, Section 1]. In two space dimensions the energy is invariant, and wave maps into $\mathbb{H}^2$ with smooth data of arbitrary size remain smooth for all time; see Sterbenz and Tataru [33, Corollary 1.4], Krieger and Schlag [26, Theorem 1.1] and the series begun by Tao [35]. In three space dimensions Krieger proved that smooth data of small critical norm $\dot H^{3/2}$ lead to global smooth solutions [23]. Since strong well-posedness fails at the critical regularity when the dimension is at least three, he described small-data regularity as “the best result to be hoped for” [23, Section 1].

In 2005 Krieger stated the following conjecture [24, Section 1, p. 2]: “Let $n=3$. There exist (large) smooth initial data $(x,y),(\partial_tx,\partial_ty)\colon\mathbb{R}^3\times\{0\}\to\mathbb{H}^2\times T\mathbb{H}^2$, which lead to breakdown in finite time.” He expected breakdown for large data because the energy does not control the critical norm, and he added that breakdown in $3+1$ dimensions was known “only for special targets \[3\] not including the hyperbolic plane”, his reference \[3\] being [6]. Singularities in supercritical dimensions were widely expected. Tao notes that “in super-critical dimensions $d>2$, singularities are expected to form” [35, Remark 1.6]. Tataru had asked for blowup examples in dimension at least three and observed that “for negatively curved manifolds the current counterexamples apply only to dimensions $n\ge7$” [36, Problem 4, p. 189]. Krieger's later survey records strictly self-similar blowup for a limited list of targets and concludes that “No other types of blow up solutions are known in the supercritical regime” [25, Section 7]. In 2025 Glogić, Hofmanová and Luongo wrote that for targets of constant negative curvature “the existence of blowup remains a major open problem” [16, Section 1.4].

### 1.2. Main result

We prove Krieger's conjecture. A function on $\mathbb{R}^3$ is *radial* if it depends on $x$ only through $\lvert x\rvert$. A *smooth wave map on $[-1,T)\times\mathbb{R}^3$* is a $C^\infty$ map $Z\colon[-1,T)\times\mathbb{R}^3\to\mathbb{H}^2$ that satisfies (1.1) at every point, with time derivatives at $t=-1$ taken from the right.

**Theorem 1.1.** There exist $C^\infty$ radial maps $Z_0\colon\mathbb{R}^3\to\mathbb{H}^2$ and $Z_1\colon\mathbb{R}^3\to\mathbb{C}$, a constant $g_0>0$ and a smooth wave map $Z$ on $[-1,0)\times\mathbb{R}^3$ with the following properties.

- (a) There are $R\in\mathbb{R}$ and $c\in\mathbb{C}$ such that $Z_0(x)=c$ and $Z_1(x)=0$ whenever $\lvert x\rvert>R$.

- (b) $Z(-1,x)=Z_0(x)$ and $\partial_tZ(-1,x)=Z_1(x)$ for all $x$, and $\lvert \partial_tZ(t,0)\rvert_h=g_0/(-t)$ for $-1\le t<0$.

- (c) If $T\in\mathbb{R}$ and $W$ is a smooth wave map on $[-1,T)\times\mathbb{R}^3$ with $W(-1,x)=Z_0(x)$ and $\partial_tW(-1,x)=Z_1(x)$ for all $x$, then $W=Z$ on $[-1,\min\{T,0\})\times\mathbb{R}^3$.

- (d) For every $T>0$ there is no smooth wave map $W$ on $[-1,T)\times\mathbb{R}^3$ with these initial data, and none that agrees with $Z$ on $[-1,0)\times\mathbb{R}^3$.

- (e) There are $w>0$ and $f\colon[0,1]\to\mathbb{H}^2$ such that

  $$Z(t,x)=(-t)^w f\Bigl(\frac{\lvert x\rvert}{-t}\Bigr)\qquad\text{whenever }-1\le t<0\text{ and }\lvert x\rvert\le -t. \tag{1.2}$$

By (b)–(d) the maximal forward smooth lifespan of the data $(Z_0,Z_1)$ ends exactly at $t=0$. The competing maps in (c) and (d) need not be radial or localized. By (e), $Z(\ell t,\ell x)=\ell^wZ(t,x)$ whenever $\ell>0$, $\lvert x\rvert\le-t$ and both $t$ and $\ell t$ lie in $[-1,0)$: rescaling spacetime is compensated by the isometry $Z\mapsto\ell^wZ$ of $\mathbb{H}^2$. In the literature on critical collapse such maps are called continuously self-similar [19, 1, 4]; we say that they are *self-similar up to an isometry*. In [15, Section 1.1] the term continuously self-similar is reserved for strict invariance under scaling.

All results of this paper have been formalized in Lean [39]. Appendix A gives the correspondence and the differences in formulation.

### 1.3. Relation to the conjecture

The conjecture prescribes data at $t=0$. We prescribe them at $t=-1$, a translation in time also used in [6, p. 322]. Krieger writes the Euler–Lagrange equations of the action for $\log y$ and $x/y$ [24, (1), (2)]. With the chain rule expressions for $\Box\log y$ and $\Box(x/y)$ inserted, they are algebraically equivalent to the component form of (1.1). The conjecture imposes no symmetry; our data are radial, the class studied in [24, Definition 1.2]. Constant position with zero velocity outside a ball is a standard form of localized data [26, Section 1]. The parenthetical “(large)” refers to the critical norm named in the preceding sentence of [24]. Theorem 1.1 states no norm. The link to this word rests on Krieger's small-data theorem [24, Theorem 1.1], which gives a global smooth wave map whenever that norm is small, so that data leading to breakdown cannot be small in this sense. We express breakdown as unbounded speed at the origin, measured in the hyperbolic metric, together with the nonexistence of any smooth wave map with the same data beyond $t=0$. By (e), $Z(t,0)=(-t)^wf(0)$, which approaches the boundary point $0$ of the half plane as $t\to0$.

### 1.4. Known blowup and strict self-similarity

Self-similar blowup in $3+1$ dimensions goes back to Shatah's construction for the target $S^3$ [31], which we know through [25, Section 7] and [16, Section 1.4]. For negative curvature, Cazenave, Shatah and Tahvildar-Zadeh constructed corotational self-similar blowup from $\mathbb{R}^{7,1}$ into a target of variable curvature [6, Theorem 1.2]. Donninger and Glogić did so for every $d\ge8$ and proved stability of the blowup in $d=9$ [9, Theorems 2.2 and 3.1]. Glogić then described $3\le d\le6$ as open for negative curvature [14, Section 1.3]. In November 2026 Wei gave a construction in $d=6$ [38, Theorem 1.1], which “does not address the constant-curvature hyperbolic target or all lower dimensions” [38, Section 5]. All of these constructions use equivariant maps of the strictly self-similar form $U(x/t)$.

For the radial case $Z=f(r/(-t))$, obtained from (1.2) in the limit $w\to0$, Antonelli and Hatefi argue in the setting of the axion–dilaton system that the only solutions regular at the center are constant [4, Section 4.1.3]. Without symmetry, an unreviewed AI-written note [11, Sections 4.1–4.2, Theorem B] and an unreviewed AI-written research archive [32, note N, (6b)], both of December 2026, argue that in three dimensions every strictly self-similar map into a complete, simply connected, nonpositively curved target that is regular up to the light cone is constant. Inside the cone their argument uses that the map is annihilated by the timelike scaling vector field, so that the contraction of its differential is nonnegative [11, Section 4.2]. The note [11] observes that this sign argument fails when scaling is compensated by an isometry of the target, because the motion along the isometry contributes a term of the opposite sign [11, Section 4.3]. Its examples are gravitating: it recomputes the rotating family of [19] up to $\kappa=11.52$ and leaves the hyperbolic class out [11, Section 5]. A related reversal of sign between spacelike and timelike gradients appears in [32, note of the third seat in round 3, Sections 0 and 1.4; note R2/Chen 6, Section 1] for the hyperbolic target arising in reductions of the vacuum Einstein equations. Maps of the form (1.2) with $w>0$ are of this compensated kind.

### 1.5. Critical collapse

The ansatz (1.2) comes from the study of critical gravitational collapse. Hirschmann and Eardley studied a complex scalar field coupled to gravity whose target has constant curvature proportional to $-\kappa$, so that for $\kappa>0$ the target is the hyperbolic plane [19, Section III]. After normalizing the curvature, $\kappa\to\infty$ is the limit of vanishing coupling to gravity [17, Section IV.A.3]. They computed solutions in which scaling is compensated by a rotation of the target [19, (20)], up to $\kappa=15$, and wrote that these “seem likely to extend all the way to $\kappa=\infty$” [19, Section IV]. Their Table 1 marks the stability at $\kappa=\infty$ with a question mark. Hirschmann and Wang mention in general that self-similarity may be accompanied by a symmetry of the target [20, section “The model and the spacetime solution”]. In his 1998 doctoral thesis Liebling reports numerical evolutions suggesting singularity formation for the hyperboloid target and says that it is hard to establish firmly that the continuum equations do so [28, Section 5.6]. Gundlach, Hilditch and Martín-García remark that “for $\eta=0$, that is on Minkowski spacetime, the equations admit CSS blowup solutions” [17, Section IV.A.3], referring to their section on spherical wave maps, which treats corotational maps [17, Section VI.D].

For the Einstein–axion–dilaton system, which is the case $\kappa=1$, Álvarez-Gaumé and Hatefi distinguished elliptic, hyperbolic and parabolic classes of solutions that are self-similar up to an isometry of $\mathbb{H}^2$ [1, p. 2 and (9)], and computed a hyperbolic-class solution [2, (14)]. Antonelli and Hatefi wrote the ansatz in the form (1.2) [4, (15)], normalized $f(0)=1+i\operatorname{Im}f(0)$ [4, (45)], and found numerically “several solutions of very rapidly decreasing $\operatorname{Im}f(0)$” [4, Section 4.2.3]. Critical exponents for such solutions were computed in [3, 18]. All of these solutions are numerical and coupled to gravity.

### 1.6. A scalar analogue and the spiral

Suárez Fernández, Vicente and Hilditch introduced deformations of the wave equation with discretely self-similar threshold solutions [34, Section III]. For one such model, an equation for maps into $S^1$, Glogić, Hilditch and Wallauch constructed in every dimension a countable family of explicit discretely self-similar solutions with velocity blowup at the origin, and analyzed their stability [15, Theorems 1.2 and 1.3]. In these solutions the angle contains a term linear in $\log(-t)$. The underlying self-similar functions solve the linear wave equation [15, Remark 1.8]. In three dimensions their profile equation [15, after (1.14)] corresponds, under the change of variable $\varsigma=z^2$, to the linear part of our profile equation (2.1). For wave maps, Krieger calls geodesic those of the form $\gamma\circ v$, where $\gamma$ is a geodesic of $\mathbb{H}^2$ and $v$ solves the linear wave equation [24, p. 3].

The spiral in the phase plane of the radial Gelfand equation, and the accumulation of solutions it produces, go back to Section 15 of Gelfand's article, written by G. I. Barenblatt [13, (15.16)–(15.17)], and to Joseph and Lundgren [21], whose work we know through [22, p. 3 and (3.5)]. This oscillation is classical for isothermal spheres [7, (24)] and also occurs, with accumulation ratio $e^{2\pi/\sqrt7}$, for the countable family of equivariant self-similar wave maps into $S^3$ found by Bizoń [5, Theorem 1, (22), (28)].

### 1.7. What is new

To our knowledge, Theorem 1.1 is the first proof of finite-time blowup of smooth wave maps into a target of constant negative curvature, and the first for any negatively curved target in three space dimensions. It is also the first rigorous construction of wave maps on Minkowski space into a curved target that are self-similar up to an isometry of the target. The conjecture, the expectation of singularities, the model with variable coupling and the expectation that its solutions persist without gravity, the ansatz and its normalization, the absence of strictly self-similar radial profiles, blowup with drift in a linearizable scalar model, the Gelfand spiral, and blowup for variable negative curvature in $d\ge6$ were known, as described above. So were the truncation of self-similar data outside the cone [6, pp. 321–322], estimates along characteristics for radial wave maps [8], known to us through [25, Section 6.1], and uniqueness of smooth wave maps [25, Section 1]. The observation that compensation by an isometry defeats the sign argument for strictly self-similar maps is due independently to the author of [11]; see the statement on the use of AI at the end of the paper. New in method are the use of an explicit constant solution of the reduced profile system at $w=1$ as outer solution, the appearance of a spiral of Gelfand type as the inner limit of that system, the proof that the connection coefficient of the linearized equation is nonzero, and the three-parameter matching of the two oscillations.

### 1.8. Limits

Theorem 1.1 asserts existence only. The single profile constructed in its proof comes from an asymptotic regime in which the core size $\varepsilon$ of Section 3 is small, and the proof gives no explicit bound on how small. We prove no stability result. The solution is self-similar only up to an isometry of $\mathbb{H}^2$, and the questions for equivariant maps and for strictly self-similar maps are untouched. The theorem concerns three space dimensions and the target $\mathbb{H}^2$.

### 1.9. Outline of the proof

Write $z=r/(-t)$. We work with a reduced first-order system for three quantities $(G,q,p)$ from which a profile can be recovered (Section 2). When the core around the center is small, this system is close, near the center, to a planar system whose solutions spiral into an equilibrium with exponent $\lambda=-\frac12+i\sqrt7/2$, as for the radial Gelfand equation in three dimensions (Section 3). Away from the center the solution is close to the constant solution $(G,q,p)=(1,1,0)$ at $w=1$, which is singular at the center. Solutions regular at the light cone form a two-parameter family (Section 4). Moving $w$ away from $1$ excites, in the linearization about this constant solution, an oscillation with the same exponent $\lambda$ (Section 5). That its amplitude $K$ is nonzero follows by comparing a hypothetical solution regular at both ends with two explicit polynomial test functions (Section 6). Solutions shot from the center and from the light cone are matched at an intermediate point by varying three parameters, and the Poincaré–Miranda theorem gives a match. The matched solution yields a profile that is smooth through the center and across the light cone (Section 7). Outside the light cone the solution is obtained from a global solver for the radial equation in characteristic form, and uniqueness follows from a weighted energy estimate (Section 8).

## 2. The profile equations

### 2.1. The reduced system

Let $r$ denote the distance from the origin in $\mathbb{R}^3$, and put $z=r/(-t)$ and $\Lambda=1-z^2$. To express smoothness through the center we write profiles in the variable $\varsigma=z^2$ and consider the *profile equation*

$$4\varsigma(1-\varsigma)g''+(6-6\varsigma+4w\varsigma)g'-w(w-1)g+\frac{i}{\operatorname{Im}g}\bigl(4\varsigma\,g'^2-(wg-2\varsigma g')^2\bigr)=0. \tag{2.1}$$

**Definition 2.1.** A *smooth profile* consists of numbers $w>0$, $\eta>0$ and a $C^\infty$ map $g\colon[0,1+\eta]\to\mathbb{H}^2$ that solves (2.1) on $[0,1+\eta]$. We write $f(z)=g(z^2)$.

In Section 8 a smooth profile is used to build a wave map that equals $(-t)^wg(\lvert x\rvert^2/t^2)$ inside and slightly outside the light cone.

We construct profiles through three real functions $(G,q,p)$ on $(0,1)$. In Section 7 a profile $g=x+iy$ is recovered from such functions through the relations $wx/y=G/z$, $2y'/y=q/z^2$ and $2x'/y=p/z^2$, where primes denote derivatives in $\varsigma$. In the variable $s=\log z$, with a subscript $s$ denoting differentiation, we consider the *reduced system*

$$\begin{aligned} G_s&=G(1-q)+wzp,\\ \Lambda q_s&=G^2-wz^2-2zGp-\Lambda(p^2+q),\\ \Lambda p_s&=-\Lambda(1-q)p+zG(2q-w-1). \end{aligned} \tag{2.2}$$

A *solution* of (2.2) on a set $I\subset(-\infty,0)$ of values of $s$ is a triple of functions that is differentiable at each point of $I$ with the derivatives prescribed by (2.2). The triple is *regular at the center* if $G/z$, $q/z^2$ and $p/z^2$ converge as $s\to-\infty$. It is *regular at the light cone* if there are $G_1>0$, $c_1$ and $M$ such that $\lvert G-G_1\rvert+\lvert q-(1+w)/2\rvert+\lvert p-c_1\rvert\le M(1-z)$ for $-1\le s<0$.

### 2.2. The outer solution and amplitude coordinates

At $w=1$ the constant triple $(G,q,p)=(1,1,0)$ solves (2.2). We call it the *outer solution*. It is not regular at the center. Under the relations above, with $w=1$, it corresponds to $f(z)=1+iz$. Put $\delta=w-1$ and $V=(\xi,h,c)$, related to the triple by $G=1+\xi+zc$, $q=1+h$ and $p=c$, and consider the equation

$$\Lambda V_s=L(z)V+\delta F(z)+Q(z,V,\delta), \tag{2.3}$$

where

$$\begin{gathered} L(z)V=\begin{pmatrix}-(1+z^2)h\\2\xi-\Lambda h\\2zh\end{pmatrix},\qquad F(z)=\begin{pmatrix}z^2\\-z^2\\-z\end{pmatrix},\\ Q(z,V,\delta)=\begin{pmatrix}-(1+z^2)\xi h+z^2\xi\delta-zc(2h-\delta)\\ \xi^2-c^2\\ z\xi(2h-\delta)+c\bigl((1+z^2)h-z^2\delta\bigr)\end{pmatrix}. \end{gathered}$$

If $V$ solves (2.3) on a set $I\subset(-\infty,0)$, then the corresponding triple $(G,q,p)$ solves (2.2) on $I$ with $w=1+\delta$. We also consider the scaled equation $\Lambda V_s=LV+dF+\rho\,Q(z,V,d)$. For $\rho=0$ it is linear, and if $V$ solves the scaled equation then $\rho V$ solves (2.3) with $\delta=\rho d$.

The linearization of the inner system (3.2) below at its equilibrium is the map $(\xi,h)\mapsto(-h,2\xi-h)$, which is also the $(\xi,h)$ block of $L(0)$. Let $\omega=\sqrt7/2$, $\lambda=-\frac12+i\omega$ and $\mathbf{e}=((1+\lambda)/2,1)$. Every real pair $(\xi,h)$ equals $2\operatorname{Re}(\beta\mathbf{e})$ for a unique $\beta=\beta(\xi,h)\in\mathbb{C}$, namely $\beta=h/2+i(h/4-\xi)/\omega$, and $\beta(-h,2\xi-h)=\lambda\beta(\xi,h)$. The *amplitude* of a solution at $s$ is

$$\alpha(s)=e^{-\lambda s}\beta(\xi(s),h(s)).$$

Here $\xi=G-zp-1$ and $h=q-1$. We compare solutions shot from the center and from the light cone through the pair $(\alpha,p)$ at the point $s=-\tau_0/2$, where $\tau_0$ is a large parameter, and we write $\mu=e^{-\tau_0/2}$. The quadratic form

$$N(\xi,h)=\xi^2-\tfrac12\xi h+\tfrac12h^2=\tfrac74\lvert \beta(\xi,h)\rvert^2$$

measures the size of $(\xi,h)$, so that $\lvert \alpha\rvert^2=\frac47e^sN(\xi,h)$.

Throughout, $C$ denotes a positive constant that may change from line to line and does not depend on the small parameters under consideration.

## 3. The center and the inner spiral

### 3.1. Inner variables

Let $\varepsilon=e^{-\tau}$ be the size of the core, $e=\varepsilon^2$, $\sigma=s+\tau$ and $\zeta=e^\sigma=z/\varepsilon$. For functions $(X,q,P)$ of $\sigma$ and $\varrho=(1-e\zeta^2)^{-1}$ consider the system

$$\begin{aligned} X_\sigma&=X(1-q)-e(\zeta P+\zeta^2X)\varrho(2q-w-1),\\ q_\sigma&=X^2-q+e\varrho\bigl(\zeta^2(X^2-w)-P^2\bigr),\\ P_\sigma&=-(1-q)P+\zeta(X+e\zeta P)\varrho(2q-w-1). \end{aligned} \tag{3.1}$$

If $(X,q,P)$ solves (3.1) with $e=\varepsilon^2$ at the points $\sigma=s+\tau$ for $s$ in a set $I\subset(-\infty,0)$, then $G=X+zp$ and $p=\varepsilon P$, together with $q$, solve (2.2) on $I$. The equations (3.1) also make sense at $e=0$.

**Lemma 3.1.** There is $\sigma_0$ with $e^{\sigma_0}\le1/4$ such that for all $e\in[0,1/4]$ and $\lvert \delta\rvert\le1/2$ system (3.1) with $w=1+\delta$ has a solution on $\sigma\le\sigma_0$ for which $X/\zeta$, $q/\zeta^2$ and $P/\zeta^2$ converge as $\zeta\to0$. At $\sigma_0$ one has $\frac12e^{\sigma_0}\le X\le2e^{\sigma_0}$ and $\lvert q\rvert,\lvert P\rvert\le e^{\sigma_0}$. The values of $X$, $q$ and $P$ at $\sigma_0$ for two parameter pairs differ by at most the distance between the pairs in the maximum norm.

*Proof.* Write $v=(v_1,v_2,v_3)=(X/\zeta-1,q/\zeta,P/\zeta)$ and $\gamma=2\zeta v_2-w-1$. Then (3.1) becomes $\zeta\,\partial_\zeta v_j=-k_jv_j+\zeta\mathcal F_j(\zeta,v)$ with $k=(0,2,2)$ and

$$\mathcal F=\begin{pmatrix}-(1+v_1)v_2-e\bigl(v_3+\zeta(1+v_1)\bigr)\varrho\gamma\\ (1+v_1)^2+e\varrho\bigl(\zeta^2(1+v_1)^2-w-v_3^2\bigr)\\ v_2v_3+\bigl(1+v_1+e\zeta v_3\bigr)\varrho\gamma\end{pmatrix}.$$

We solve the integral form $v_j(\zeta)=\zeta\int_0^1\theta^{k_j}\mathcal F_j(\theta\zeta,v(\theta\zeta))\,d\theta$ on $[0,\zeta_0]$. On the admissible parameters, $\zeta\in[0,1]$ and the unit ball in $v$, the field $\mathcal F$ is bounded by some $M$ and Lipschitz with some constant $L$ in the state and in the parameters. Take $\zeta_0=1/(2M+4L+4)$. Extending $\mathcal F$ outside the unit ball by radial retraction, the integral operator is a contraction on continuous functions, and its fixed point stays in the ball of radius $1/2$ and depends Lipschitz continuously on the parameters. Differentiating $\zeta^{k_j+1}\int_0^1\theta^{k_j}\mathcal F_j(\theta\zeta,v(\theta\zeta))\,d\theta$ shows that the corresponding $(X,q,P)$ solves (3.1). As $\zeta\to0$, $X/\zeta\to1$, which fixes the meaning of $\varepsilon$, and $q/\zeta^2$ and $P/\zeta^2$ tend to one third of $\mathcal F_2(0,0)$ and $\mathcal F_3(0,0)$. The bounds at $\sigma_0=\log\zeta_0$ follow from $\lvert v_j\rvert\le1/2$ and $\zeta_0\le1/4$. □

Smoothness of the profile at the center is recovered in Section 7.

### 3.2. The spiral

At $e=0$ the first two equations of (3.1) decouple from the third and become

$$G_\sigma=G(1-q),\qquad q_\sigma=G^2-q. \tag{3.2}$$

This is the phase plane of the radial Gelfand equation $\Delta u+2e^u=0$ in three dimensions [13, (15.16)–(15.18)], [21]. There the equation is written as $v''+v'-2+2e^v=0$ for $v=u+2\log\zeta$ in the variable $\log\zeta$, with phase coordinates $e^v$ and $v'$, which correspond to $G^2$ and $2(1-q)$. This comparison serves as context and is not used in the proofs.

**Lemma 3.2.** For all $a,q_0\in\mathbb{R}$ and $G_0>0$ there is a solution of (3.2) on $[a,\infty)$ with $G(a)=G_0$, $q(a)=q_0$ and $G>0$ on $[a,\infty)$. Now let $(G,q)$ be any solution of (3.2) on $[a,\infty)$ with $G>0$ there and $(G(a),q(a))\ne(1,1)$, and define $\alpha_{\mathrm{in}}(\sigma)=e^{-\lambda\sigma}\beta(G-1,q-1)$. Then there are $C_{\mathrm{in}}\in\mathbb{C}\setminus\{0\}$ and $C\ge0$ such that $\lvert \alpha_{\mathrm{in}}(\sigma)-C_{\mathrm{in}}\rvert\le Ce^{-\sigma/2}$ for all $\sigma\ge a$.

*Proof.* The energy $E=\frac12G^2-\log G-\frac12+\frac12(q-1)^2$ has derivative $E_\sigma=-(q-1)^2$. On a sublevel set $\{E\le E_0\}$ in $\{G>0\}$ one has $e^{-(E_0+1)}\le G\le E_0+2$ and $\lvert q-1\rvert\le E_0+1$, so a global solution with $G>0$ exists. On such a set, with $\epsilon=1/(4(E_0+2))$, the function $\mathcal L=E-\epsilon(q-1)(G-1)$ satisfies $E/2\le\mathcal L\le2E$ and $\mathcal L_\sigma\le-c_0\mathcal L$ with $c_0=\epsilon/(4(1+e^{E_0+1}))$. Indeed the correction contributes the damping term $-\epsilon(G+1)(G-1)^2$, and $E$ is comparable to $(G-1)^2+(q-1)^2$ on the sublevel set. Hence $E$ decays exponentially.

Now let $\xi=G-1$ and $h=q-1$, so that $\xi_\sigma=-h-\xi h$ and $h_\sigma=2\xi-h+\xi^2$. Then $N_\sigma=-N+\xi(-\frac12\xi^2-\xi h+\frac12h^2)$, and the cubic term is at most $6\lvert \xi\rvert N$ in absolute value. Since $\lvert \xi\rvert$ decays exponentially, integrating $\lvert (e^\sigma N)_\sigma\rvert\le6\lvert \xi\rvert e^\sigma N$ shows that $e^\sigma N$ stays between two positive multiples of its value at $\sigma=a$. Finally $\partial_\sigma\alpha_{\mathrm{in}}=e^{-\lambda\sigma}\beta(-\xi h,\xi^2)$ has modulus $O(e^{\sigma/2}N)=O(e^{-\sigma/2})$. Thus $\alpha_{\mathrm{in}}$ converges at this rate, and the limit is nonzero because $\lvert \alpha_{\mathrm{in}}\rvert^2=\frac47e^\sigma N$ is bounded below. □

## 4. The light cone

### 4.1. Singular equations

Near the light cone and, in Section 7, near both endpoints we solve Briot–Bouquet equations $\ell W_\ell=JW+\ell\,\mathcal G(\ell,W/\ell)$ for $W$ with values in $\mathbb{C}^3$. Let $J$ be a real linear map such that $\mathcal K(\theta)=\theta^{-J}$ is bounded on $(0,1]$, say by $M$. For $W=\ell u$ the equation is implied by the fixed point problem

$$u(\ell)=\int_0^1\mathcal K(\theta)\,\mathcal G\bigl(\theta\ell,u(\theta\ell)\bigr)\,d\theta.$$

We work with functions that are continuous on a closed disc $\{\lvert \ell\rvert\le\ell_0\}$ and holomorphic inside. Suppose that $\mathcal G$ preserves this class, maps real arguments to real values, and on $\{\lvert u\rvert\le R\}$ is bounded by $B$ and Lipschitz in $u$ with constant $L_0$, where $ML_0\le1/2$ and $MB\le R$. Then the operator is a contraction on the closed class of such functions bounded by $R$ and real on the real axis. Its fixed point $u$ satisfies $u+\ell u_\ell=Ju+\mathcal G(\ell,u)$. If another function $v$ of this kind equals $\int_0^1\mathcal K(\theta)g(\theta\ell)\,d\theta$ with $\lvert \mathcal G(\ell,v)-g\rvert\le\eta$, then $\lvert u-v\rvert\le2M\eta$.

If $J^3=-\nu^2J$ with $\nu>0$, the kernel is

$$\mathcal K(\theta)=1-\frac{\sin(\nu\log\theta)}{\nu}J+\frac{1-\cos(\nu\log\theta)}{\nu^2}J^2,$$

which is bounded and real. When $\mathcal G(\ell,u)=\mathcal G(\ell,0)+\ell\mathcal G_1(\ell,u)$ with $\mathcal G$ and $\mathcal G_1$ holomorphic, the hypotheses hold on a sufficiently small disc.

### 4.2. Solutions regular at the light cone

In the variable $\ell=1-z$, the scaled version of (2.3) reads $\ell V_\ell=-(LV+dF+\rho Q)/((1-\ell)(2-\ell))$. At $z=1$ the map $V\mapsto-\frac12L(1)V$ is $J_0(\xi,h,c)=(h,-\xi,-h)$, which satisfies $J_0^3=-J_0$. Below, $\lvert \cdot\rvert$ on triples denotes the maximum norm.

**Lemma 4.1.** There are $s_c<0$, $C\ge0$ and $\rho_0\in(0,1/2]$ with the following properties. The linear equation $\Lambda U_s=LU+F$ has a solution $U$ on $[s_c,0)$ with $\lvert U-(\frac12,\frac12,0)\rvert\le C(1-z)$. For every $\rho\in(0,\rho_0]$ and all $\lvert d\rvert,\lvert c\rvert\le1/2$ the scaled equation $\Lambda V_s=LV+dF+\rho\,Q(z,V,d)$ has a solution $V$ on $[s_c,0)$ such that $\lvert V-V_\rho\rvert\le C(1-z)$ and $\lvert V-(dU+ce_3)\rvert\le C\rho$, where $e_3=(0,0,1)$ and

$$V_\rho=\Bigl(\frac{d+\rho c^2}{1+\sqrt{1+\rho d+\rho^2c^2}},\ \frac d2,\ c\Bigr).$$

For fixed $\rho$ the value $V(s_c)$ depends continuously on $(d,c)$.

*Proof.* The right side $LV+dF+\rho Q$ vanishes at $z=1$, $V=V_\rho$, because $d=\rho\xi_\rho^2+2\xi_\rho-\rho c^2$ for the first component $\xi_\rho$ of $V_\rho$. Writing $V=V_\rho+\ell u$ in the scaled equation, or $U=(\frac12,\frac12,0)+\ell u$ in the linear one, gives $\ell(\ell u)_\ell=J_0(\ell u)+\ell\,\mathcal G(\ell,u)$ with

$$\mathcal G(\ell,u)=d\,\mathcal G_0(\ell)+\ell\,\mathcal E(\ell)u+\rho\,\mathcal N(\ell,u),$$

where $\mathcal E(\ell)$ is linear and $\mathcal N$ is holomorphic and depends holomorphically on the parameters $(d,c)$. Explicitly, with $m(\ell)=(1-\ell)(2-\ell)$ and $B$ the bilinear form with $Q(z,V,d)=B(z;V,V,d)$,

$$\begin{aligned}m(\ell)\mathcal G_0(\ell)&=\tfrac{2-\ell}2(1,-1,0),\\ m(\ell)\mathcal E(\ell)u&=\bigl(u_2,(2-\ell)u_2-(3-\ell)u_1,(\ell-1)u_2\bigr),\\ m(\ell)\mathcal N(\ell,u)&=\tfrac{2-\ell}2(d\xi_\rho,0,-cd)-B(z;V_\rho,u,0)\\&\qquad-B(z;u,V_\rho,d)-\ell B(z;u,u,0),\end{aligned}$$

where $B(z;V,V',d')=\bigl(-(1+z^2)\xi h'+z^2\xi d'-zc(2h'-d'),\ \xi\xi'-cc',\ z\xi(2h'-d')+c((1+z^2)h'-z^2d')\bigr)$. Thus the contribution of $Q$ to the linearization is absorbed into the perturbation $\rho\mathcal N$. We use the kernel of $J_0$ throughout. For small $\ell_0$ and $\rho_0$ the hypotheses of the fixed point argument hold uniformly in the parameters. The function $du_0$, where $u_0$ is the solution for $d=1$ and $\rho=0$, is an approximate fixed point with defect $O(\rho)$, so $\lvert u-du_0\rvert\le C\rho$. The same stability estimate gives continuous dependence on the parameters. Since $\lvert V_\rho-(d/2,d/2,c)\rvert\le C\rho$, the claim follows with $s_c=\log(1-\ell_0/2)$. □

## 5. Linear theory

Solutions of (2.3) and of its scaled version are continued backward on compact intervals $[a,b]\subset(-\infty,0)$ by the global flow of a globally Lipschitz extension of the vector field. To remove the factor $1/\Lambda$ we use the clock $s-\frac12\log(1-z^2)$, in which the equation becomes $\partial V=LV+dF+\rho Q$. The flow depends continuously on $d$ and on the initial value, and it solves the equation as long as the state and $d$ stay inside a prescribed ball.

Let $\mathcal C(s,V)=(e^{-\lambda s}\beta(\xi,h),c)$, normed by the maximum of the moduli of its two components. Consider a solution of $\Lambda V_s=LV+dF+\mathcal N$. Then

$$\partial_s\mathcal C(s,V)=\Lambda^{-1}\mathcal C\bigl(s,\,(-2z^2h+dz^2,\ 2z^2\xi-dz^2,\ 2zh-dz)+\mathcal N\bigr).$$

Since $\lvert \xi\rvert+\lvert h\rvert\le Cz^{-1/2}\lvert \alpha\rvert$, for $s\le b<0$ this gives

$$\begin{aligned} \lvert \partial_s\alpha\rvert&\le C\bigl(z^2(\lvert \alpha\rvert+\lvert d\rvert)+\lvert \alpha_{\mathcal N}\rvert\bigr),\\ \lvert \partial_s\mathcal C(s,V)\rvert&\le C\bigl(z^{1/2}(\lvert \mathcal C(s,V)\rvert+\lvert d\rvert)+\lvert \mathcal C(s,\mathcal N)\rvert\bigr), \end{aligned} \tag{5.1}$$

where $\alpha_{\mathcal N}$ is the first component of $\mathcal C(s,\mathcal N)$. Moreover, if $s\le0$, $\lvert \mathcal C(s,V)\rvert\le M$ and $\lvert d\rvert\le M$, then $\lvert \mathcal C(s,Q(z,V,d))\rvert\le C_Mz^{-1/2}$, because the largest terms in $Q$ are quadratic in $(\xi,h)$.

Such inequalities are controlled by a backward Gronwall estimate. Let $K_0,m_1,m_2\ge0$ and $\lvert f(b)\rvert<c_0$, and put

$$\mathcal B(s)=\bigl(c_0+2m_1(e^{b/2}-e^{s/2})+2m_2(e^{-s/2}-e^{-b/2})\bigr)\exp\bigl(2K_0(e^{b/2}-e^{s/2})\bigr),$$

which satisfies $-\mathcal B_s=K_0e^{s/2}\mathcal B+(m_1e^{s/2}+m_2e^{-s/2})\exp(2K_0(e^{b/2}-e^{s/2}))$ and $\mathcal B(s)\le\bar{\mathcal B}=(c_0+2m_1e^{b/2}+2m_2e^{-a/2})e^{2K_0e^{b/2}}$ on $[a,b]$. If $f$ is continuous on $[a,b]$ and satisfies $\lvert f_s\rvert\le K_0e^{s/2}\lvert f\rvert+m_1e^{s/2}+m_2e^{-s/2}$ wherever $\lvert f\rvert\le\bar{\mathcal B}$, then $\lvert f\rvert<\bar{\mathcal B}$ on $[a,b]$, by comparison with $\mathcal B$. This combines continuation and estimation in one step.

**Lemma 5.1.** Let $s_c<0$, $C\in\mathbb{R}$, and let $U_0$ solve $\Lambda U_s=LU+F$ on $[s_c,0)$ with $\lvert U_0-(\frac12,\frac12,0)\rvert\le C(1-z)$. There are a solution $U$ of the same equation on $(-\infty,0)$ that agrees with $U_0$ on $[s_c,0)$, constants $K\in\mathbb{C}\setminus\{0\}$ and $\kappa\in\mathbb{R}$, and $M,D\ge0$ such that $\lvert \mathcal C(s,U)\rvert\le M$ and $\lvert \mathcal C(s,U)-(K,\kappa)\rvert\le Dz^{1/2}$ for $s\le s_c$.

*Proof.* The Gronwall estimate with $d=1$ and $\mathcal N=0$ gives a bound on $\mathcal C(s,U)$ independent of the left endpoint, hence global continuation and boundedness. By (5.1) the derivative of $\mathcal C(s,U)$ is $O(e^{s/2})$, so the limit $(K,\kappa)$ exists and is approached at that rate. Suppose $K=0$. The first inequality in (5.1) and the boundedness of $\alpha$ give $\lvert \partial_s\alpha\rvert\le Ce^{2s}$, hence $\lvert \alpha\rvert\le Cz^2$ and $\lvert \xi\rvert+\lvert h\rvert\le Cz^{3/2}$. The first two components of $U$ would then tend to $(0,0)$ as $z\to0$ and to $(\frac12,\frac12)$ as $z\to1$, which Proposition 6.1 excludes. □

## 6. The coefficient $K$ is nonzero

**Proposition 6.1.** No solution of $\Lambda\xi_s=-(1+z^2)h+z^2$, $\Lambda h_s=2\xi-\Lambda h-z^2$ on $0<z<1$ tends to $(0,0)$ as $z\to0$ and to $(\frac12,\frac12)$ as $z\to1$.

*Proof.* Put $\psi=zh$, $\varpi=2\xi-z^2$, $D=(1-z^2)\,d/dz$ and $\mathcal V=2(1+z^2)/z^2$. The system becomes $D\psi=\varpi$ and $D\varpi=2z^3-\mathcal V\psi$. Suppose that a solution with the stated limits exists. For a test function $\psi_j$ with residual $R_j=2z^3-\mathcal V\psi_j-D^2\psi_j$, the differences $\phi=\psi-\psi_j$ and $\chi=\varpi-D\psi_j$ satisfy $D\phi=\chi$ and $D\chi=R_j-\mathcal V\phi$.

*From the center.* Let $\psi_1=\frac25z^7$. Then $R_1=zS_1$ with $S_1=2z^2-\frac{88}5z^4+\frac{192}5z^6-\frac{112}5z^8$. Let $I_1(z)=\int_0^z\frac12tS_1(t)^2\,dt$ and $E_1=(1-z^2)(\chi^2+\mathcal V\phi^2)$. Writing $u=\phi/z$, a direct computation gives

$$z(E_1-I_1)'=-\tfrac12z^2(2\chi-S_1)^2-4(1+z^4)u^2\le0.$$

Since $\mathcal V\phi^2=2(1+z^2)(h-\frac25z^6)^2$, we have $E_1-I_1\to0$ as $z\to0$. Hence $E_1-I_1\le1/500$ at $z=3/4$. Dropping the term $\chi^2$ and evaluating the polynomials gives $\psi(3/4)\le0.11$.

*From the light cone.* Let $\psi_2=\frac34z^3-\frac14z^5$, so that $\psi_2(1)=\frac12$ and $D\psi_2(1)=0$. Then $R_2=(1-z^2)S_2$ with $S_2=-6z+\frac{27}2z^3-\frac{15}2z^5$. Let $I_2(z)=\int_0^z\frac14S_2(t)^2\,dt$ and $E_2=(\chi^2/\mathcal V+\phi^2)/(2-z)$. Then

$$(E_2+I_2)'=\frac{z\chi^2}{(1+z^2)^2(2-z)}+\frac{\phi^2}{(2-z)^2}+\frac1{\mathcal V}\Bigl(\frac{\chi}{2-z}+S_2\Bigr)^2+\frac{(1-z^2)S_2^2}{4(1+z^2)}\ge0.$$

As $z\to1$ we have $\psi\to\frac12$ and $\varpi\to0$, so $E_2\to0$. Hence $E_2(3/4)\le I_2(1)-I_2(3/4)+1/500$. Dropping the term $\chi^2$ and evaluating the polynomials gives $\psi(3/4)\ge0.15$.

The two bounds on $\psi(3/4)$ are incompatible. The functions $I_1$ and $I_2$ are polynomials with rational coefficients, and the identities and inequalities above can be verified in exact rational arithmetic. □

## 7. Matching and smoothness of the profile

### 7.1. Shooting from the light cone

**Lemma 7.1.** There are $K\in\mathbb{C}\setminus\{0\}$ and $\kappa\in\mathbb{R}$ with the following property. For all $C_0,\eta>0$ and all sufficiently large $\tau_0$ there is a family of triples $(G,q,p)$, indexed by $(\delta,c_1)$ with $\lvert \delta\rvert,\lvert c_1\rvert\le C_0\mu$, with the following properties. Each member solves (2.2) with $w=1+\delta$ on $[-\tau_0/2,0)$ and is regular at the light cone. At $s=-\tau_0/2$,

$$\lvert \alpha-K\delta\rvert\le\eta\mu,\qquad \lvert p-(c_1+\kappa\delta)\rvert\le\eta\mu,$$

and the value of $(G,q,p)$ there depends continuously on $(\delta,c_1)$.

*Proof.* Apply Lemma 5.1 to the solution of Lemma 4.1 and take the resulting $U$, $K$ and $\kappa$. Work first in the scaled variables of Lemma 4.1. There is $\Gamma>0$ such that whenever $a\le s_c$ and $\Gamma\rho e^{-a/2}\le1$, every solution of Lemma 4.1 extends down to $a$ and satisfies $\lvert \mathcal C(s,V-(dU+ce_3))\rvert\le\Gamma\rho e^{-a/2}$ on $[a,s_c]$. Indeed the difference solves $\Lambda W_s=LW+\rho Q(z,V,d)$, and as long as $\lvert \mathcal C(s,W)\rvert\le1$ we have $\lvert \mathcal C(s,\rho Q)\rvert\le C\rho e^{-s/2}$, so the backward Gronwall estimate applies.

Now take $\rho=2C_0\mu$, $d=\delta/\rho$, $c=c_1/\rho$ and $a=-\tau_0/2$, so that $\rho e^{-a/2}=2C_0e^{-\tau_0/4}$. The triple corresponding to $\rho V$ solves (2.2). Its coordinates at $a$ differ from $\mathcal C(a,\delta U+c_1e_3)$ by $O(\mu e^{-\tau_0/4})$, and $\mathcal C(a,\delta U+c_1e_3)$ differs from $(K\delta,c_1+\kappa\delta)$ by $O(\mu e^{-\tau_0/4})$ by Lemma 5.1. Regularity at the light cone holds with $G_1=\rho c+\sqrt{1+\rho d+\rho^2c^2}$, the bound on $[-1,s_c]$ following from boundedness. □

### 7.2. Shooting from the center

**Lemma 7.2.** Let $(G_{\mathrm{in}},q_{\mathrm{in}})$ be a solution of (3.2) on $[a,\infty)$ with $G_{\mathrm{in}}>0$ and $e^a\le1$. There are $B,C_1,C_2,\Sigma_0>0$ with the following property. Let $e\ge0$, $\sigma_1\ge0$ and $\Sigma=e\,e^{3\sigma_1}+\lvert \delta\rvert e^{\sigma_1/2}\le\Sigma_0$, and let $X,q,P$ be continuous functions on $\mathbb{R}$ with $\lvert X-G_{\mathrm{in}}\rvert,\lvert q-q_{\mathrm{in}}\rvert\le e+\lvert \delta\rvert$ and $\lvert P\rvert\le e^a$ at $\sigma=a$. Suppose that $(X,q,P)$ solves (3.1) with $w=1+\delta$ at every $\sigma\in[a,\sigma_1]$ at which $\lvert X\rvert,\lvert q\rvert\le B$ and $\lvert P\rvert\le C_1e^{\sigma/2}$. Then $(X,q,P)$ solves (3.1) on all of $[a,\sigma_1]$, and $e^{\sigma_1}N(X-G_{\mathrm{in}},q-q_{\mathrm{in}})(\sigma_1)\le C_2\Sigma$ and $\lvert P(\sigma_1)\rvert\le C_1e^{\sigma_1/2}$.

*Proof.* By Lemma 3.2, or trivially at the equilibrium, $G_{\mathrm{in}}$ is bounded below by a positive constant and $\lvert G_{\mathrm{in}}-1\rvert+\lvert q_{\mathrm{in}}-1\rvert\le Ce^{-\sigma/2}$. Let $E=e^\sigma N(X-G_{\mathrm{in}},q-q_{\mathrm{in}})$. We bootstrap the assumptions that $E$ is below a small fixed constant and $\lvert P\rvert\le C_1e^{\sigma/2}$. Under them $\lvert X-G_{\mathrm{in}}\rvert$ and $\lvert q-q_{\mathrm{in}}\rvert$ are at most $e^{-\sigma/2}$ and at most half the lower bound for $G_{\mathrm{in}}$, so for $B$ one more than a bound on $\lvert G_{\mathrm{in}}\rvert$ and $\lvert q_{\mathrm{in}}\rvert$ the curve solves (3.1). The coefficients of the quadratic part of $E_\sigma$ coming from (3.2) are then $O(e^{-\sigma/2})$, and the forcing terms of (3.1) contribute $O(e(e^\sigma+e^{3\sigma}))$, so

$$E_\sigma\le Ce^{-\sigma/2}E+Ce(e^\sigma+e^{3\sigma}).$$

Since $E(a)\le C(e+\lvert \delta\rvert)^2\le C\Sigma$, integration gives $E\le C_2\Sigma$. For $P$ we use the identity $(XP)_\sigma=\zeta\varrho(X^2-eP^2)(2q-w-1)$. Its right side is $O(e^{\sigma/2})$ because $\lvert q-1\rvert=O(e^{-\sigma/2})$ and $\lvert \delta\rvert\le e^{-\sigma/2}$. Integrating and dividing by $X$ gives $\lvert P\rvert\le\frac12C_1e^{\sigma/2}$ for a suitable $C_1$. Both bootstrap assumptions improve when $\Sigma_0$ is small, which closes the argument and shows that the curve solves (3.1) on $[a,\sigma_1]$. □

**Lemma 7.3.** There is $C_{\mathrm{in}}\in\mathbb{C}\setminus\{0\}$ with the following property. For all $C_0,\eta>0$ and all sufficiently large $\tau_0$ there is a family of triples $(G,q,p)$, indexed by $(\tau,\delta)$ with $\lvert \tau-\tau_0\rvert\le1$ and $\lvert \delta\rvert\le C_0\mu$. Each member solves (2.2) with $w=1+\delta$ on $(-\infty,-\tau_0/2]$ and is regular at the center. At $s=-\tau_0/2$,

$$\lvert \alpha-C_{\mathrm{in}} e^{\lambda\tau}\rvert\le\eta\mu,\qquad \lvert p\rvert\le\eta\mu,$$

and the value of $(G,q,p)$ there depends continuously on $(\tau,\delta)$.

*Proof.* Let $(G_{\mathrm{in}},q_{\mathrm{in}})$ be the solution of (3.2) continued from the value at $\sigma_0$ of the solution of Lemma 3.1 with $e=\delta=0$. It is not the equilibrium, and Lemma 3.2 supplies $C_{\mathrm{in}}$. For given $(\tau,\delta)$ take the solution of Lemma 3.1 with $e=e^{-2\tau}$ and continue it up to $\sigma_1=\tau-\tau_0/2$ by the global flow of a Lipschitz extension of the vector field, which depends continuously on the parameters and solves (3.1) as long as the state stays in a prescribed box. Its distance from the inner orbit at $\sigma_0$ is at most $\max\{e,\lvert \delta\rvert\}$. Here $\Sigma=O(e^{-\tau_0/4})$, so for large $\tau_0$ and a box containing the region of Lemma 7.2 that lemma applies. Returning to $(G,q,p)$, we have $\alpha(s)=e^{\lambda\tau}e^{-\lambda\sigma}\beta(X-1,q-1)$. The error in $\alpha$ is at most $Ce^{-\tau/2}(\Sigma^{1/2}+e^{-\sigma_1/2})$, and $\lvert p\rvert=e^{-\tau}\lvert P\rvert\le Ce^{-\tau/2}e^{-\sigma_1/2}$. Both are $o(\mu)$ as $\tau_0\to\infty$. □

### 7.3. Closing the shooting

**Proposition 7.4.** There are $w>0$ and a solution $(G,q,p)$ of (2.2) on $(-\infty,0)$ that is regular at the center and at the light cone.

*Proof.* Take $K$, $\kappa$ and $C_{\mathrm{in}}$ from Lemmas 7.1 and 7.3. Let $\gamma_0=\lvert C_{\mathrm{in}}\rvert/\lvert K\rvert$, $C_0=\gamma_0(\frac32\lvert \kappa\rvert+2)$ and $\eta=\min\{\lvert C_{\mathrm{in}}\rvert/20,\gamma_0/4\}$. Choose $\tau_0\ge2$, large enough for Lemmas 7.1 and 7.3, such that $C_{\mathrm{in}} e^{\lambda\tau_0}=uK$ with $u=\gamma_0\mu$. Such $\tau_0$ exist because the argument of $e^{\lambda\tau}$ runs through all values. Parametrize $\tau=\tau_0+a$, $\delta=u(1+b)$ and $c_1=u\theta$ over the box $\lvert a\rvert\le1/5$, $\lvert b\rvert\le1/2$, $\lvert \theta\rvert\le\frac32\lvert \kappa\rvert+1$. With subscripts $f$ and $b$ for the values of the two families at $s=-\tau_0/2$, put

$$\mathcal D=\frac{\alpha_b-\alpha_f}{uK}=(1+b)-e^{\lambda a}+\mathcal R_1,\qquad \mathcal G=\frac{p_b-p_f}{u}=\theta+\kappa(1+b)+\mathcal R_2.$$

The choice of $\eta$ gives $\lvert \mathcal R_1\rvert\le1/10$ and $\lvert \mathcal R_2\rvert\le1/2$. On the box, $0.85\le\operatorname{Re}e^{\lambda a}\le1.15$, and $\operatorname{Im}e^{\lambda a}$ has the sign of $a$ with modulus at least $0.12$ at $\lvert a\rvert=1/5$. Hence each component of the continuous map $(a,b,\theta)\mapsto(-\operatorname{Im}\mathcal D,\operatorname{Re}\mathcal D,\mathcal G)$ is nonpositive on the lower face and nonnegative on the upper face in the corresponding variable. By the Poincaré–Miranda theorem [12, Theorem 1], which follows from Brouwer's fixed point theorem, the map has a zero in the box. There the two solutions have the same amplitude and the same $p$, hence the same $(G,q,p)$. Gluing them at $s=-\tau_0/2$ gives the required solution, with $w=1+\delta>1$. □

### 7.4. Smoothness of the profile

**Proposition 7.5.** If there exist $w>0$ and a solution of (2.2) on $(-\infty,0)$ that is regular at the center and at the light cone, then there exists a smooth profile in the sense of Definition 2.1.

*Proof.* Let $(G,q,p)$ be such a solution, with parameter $w$. In the variable $\varsigma=z^2$ the triple $(A,B,C)=(G/z,q/z^2,p/z^2)$ satisfies

$$\begin{aligned} 2A'&=wC-AB,\\ 2\varsigma(1-\varsigma)B'&=A^2-w-2\varsigma AC-(1-\varsigma)(\varsigma C^2+3B),\\ 2\varsigma(1-\varsigma)C'&=A(2\varsigma B-w-1)-(1-\varsigma)(3C-\varsigma BC). \end{aligned} \tag{7.1}$$

On $(0,1)$ this system is regular, so the solution is $C^\infty$ there. Near either endpoint, let $\ell$ be the distance to it ($\ell=\varsigma$ or $\ell=1-\varsigma$). Then (7.1) takes the form $(1-\ell)\ell V'=F_0(V)+\ell F_1(\ell,V)$ with $F_0$ and $F_1$ quadratic in $V$. If a solution converges as $\ell\to0$, its limit is a zero of $F_0$, since otherwise $\ell V'$ would have a nonzero limit.

At the center the zeros are $(a,(a^2-w)/3,-(w+1)a/3)$, and the derivative $J$ of $F_0$ there satisfies $J^2=-\frac32J$. At the light cone the zeros with $G_1>0$ are $(G_1,(1+w)/2,c_1)$ with $w=G_1^2-2G_1c_1$, and $J^3=-G_1^2J$. In both cases $\theta^{-J}$ is bounded, and the method of Section 4 gives a real analytic solution through each such zero, defined on both sides of $\ell=0$.

Two solutions that approach the same zero $V_0$ at rate $O(\ell)$ coincide near $\ell=0$. Their difference $\Delta$ satisfies $\ell\Delta'=J\Delta+O(\ell\lvert \Delta\rvert)$. In the coordinates $(\Delta_1,\Delta_2-\frac23a\Delta_1,\Delta_3+\frac{w+1}3\Delta_1)$ at the center and $(\Delta_1,(1-c_1/G_1)\Delta_1-\Delta_3,\Delta_2)$ at the light cone, $J$ does not increase the Euclidean norm. The squared norm $E$ of $\Delta$ in these coordinates therefore satisfies $E'\le CE$ and tends to $0$, so $E=0$. At the light cone the linear rate is part of the definition of regularity. At the center it follows from convergence: $A'$ is bounded, and each of the other two coordinates $v$ satisfies $\ell v'+\frac32v=O(\ell)$, which implies $v=O(\ell)$.

Thus the solution coincides near each endpoint with an analytic solution, and the one at the light cone continues beyond $\varsigma=1$. Gluing the pieces gives a $C^\infty$ solution of (7.1) on $[0,1+\eta]$ for some $\eta>0$. Put $y(\varsigma)=\exp\int_0^\varsigma\frac12B$ and $g=(A/w+i)y$. Then $g$ is $C^\infty$ with positive imaginary part, the first equation of (7.1) gives $g'=\frac12(C+iB)y$, and substituting the other two shows that $g$ solves (2.1). Thus $(w,\eta,g)$ is a smooth profile. □

## 8. The Cauchy problem

In this section $(w,\eta,g)$ is a smooth profile and $Z_{\mathrm{ss}}(t,r)=(-t)^wg(r^2/t^2)$ is the corresponding radial field.

### 8.1. The covariant system

For fields on the $(t,r)$ plane put $D_\pm=\partial_t\pm\partial_r$ and $Y=\operatorname{Im}Z$. The *radial form* of (1.1) at a point $(t,r)$ is

$$-\partial_t^2Z+\partial_r^2Z+\tfrac2r\partial_rZ=-i\bigl(-(\partial_tZ)^2+(\partial_rZ)^2\bigr)/Y.$$

The intended unknowns for a radial wave map are $a=rD_+Z/Y$ and $b=rD_-Z/Y$. Since the construction below modifies the factor $1/r$ near the axis, we work with a general real coefficient $c$ and consider the system

$$D_-a=c\bigl(-b-i(\operatorname{Re}b)a\bigr),\qquad D_+b=c\bigl(a-i(\operatorname{Re}a)b\bigr),\qquad D_+Z=cYa, \tag{8.1}$$

together with the conditions $D_-c=c^2$ and $D_+c=-c^2$, which hold for $c=1/r$. The quadratic terms only rotate $a$ and $b$. Estimates along characteristics for radial wave maps go back to [8]; see [25, Section 6.1].

**Lemma 8.1.** Let $c$, $a$, $b$ and $Z$ be $C^\infty$ on $\mathbb{R}^2$, let $O\subset\mathbb{R}^2$ be open, and put $\Delta=D_-Z-cYb$.

- (i) Suppose that (8.1) and the two conditions on $c$ hold on $O$. Then $D_+\Delta=c\,(\operatorname{Im}\Delta)\,a$ on $O$. If $(t,r)+\theta(1,1)\in O$ for $\theta_0\le\theta\le0$, and $\Delta=0$ and $Y>0$ at $\theta=\theta_0$, then $\Delta=0$ and $Y>0$ at $(t,r)$. At every point $(t,r)\in O$ where $c=1/r$, $\Delta=0$ and $Y>0$, the field $Z$ solves the radial form of (1.1).
- (ii) Conversely, suppose that $D_+Z=cYa$ and $D_-Z=cYb$ on $O$. Let $(t,r)\in O$ be a point at which $c=1/r\ne0$, the two conditions on $c$ hold, $Y>0$ and $Z$ solves the radial form of (1.1). Then the equations (8.1) hold at $(t,r)$.

*Proof.* Using $D_\pm c=\mp c^2$ and $D_-D_+Z=D_+D_-Z$, a direct computation gives the equation for $\Delta$. Along a characteristic this is a linear homogeneous equation, so $\Delta$ stays zero. Moreover $D_+Y=cY\operatorname{Im}a$, so $Y$ stays positive. Where $\Delta=0$ and $c=1/r$, expanding $D_-D_+Z=\partial_t^2Z-\partial_r^2Z$ gives the radial form of (1.1). The converse is the same computation read backward. □

### 8.2. A global solver

**Proposition 8.2.** Let $A>0$ and $y_0\in\mathbb{R}$, and let $c\colon\mathbb{R}^2\to\mathbb{R}$, $S\colon\mathbb{R}^2\to\mathbb{C}^3$ and $u_0\colon\mathbb{R}\to\mathbb{C}^3$ be $C^\infty$, with $c$ and $S$ vanishing where $\lvert t\rvert\ge A$ or $\lvert x\rvert\ge A$ and $u_0$ vanishing where $\lvert x\rvert\ge A$. Consider the system for $u=(a,b,Z)$ on the $(t,x)$ plane

$$(D_-a,D_+b,D_+Z)=c\bigl(-b-i(\operatorname{Re}b)a,\ a-i(\operatorname{Re}a)b,\ (\operatorname{Im}Z+y_0)a\bigr)+S.$$

It has a $C^\infty$ solution $u$ on $\mathbb{R}^2$ with $u(0,\cdot)=u_0$. If $t\ge0$ and $u'$ is another $C^\infty$ map that agrees with $u_0$ on $\{0\}\times[x-t,x+t]$ and solves the system on the triangle $\{(t',x'):0\le t'\le t,\ \lvert x'-x\rvert\le t-t'\}$, then $u(t,x)=u'(t,x)$.

*Proof.* Consider more generally a semilinear transport system $(\partial_t+v_j\partial_x)u_j=\mathcal N_j(t,x,u)$ in which $\mathcal N$ is continuous, bounded, globally Lipschitz in $u$ with constant $L$, and zero for $\lvert t\rvert>A$. In the norm $\sup e^{-2(L+1)\min\{\lvert t\rvert,A\}}\lvert u\rvert$ the Duhamel operator along characteristics is a contraction with constant $1/2$, which gives a bounded continuous mild solution. The same estimate on any set that contains the backward characteristics of its points shows that a difference $d=d_0+\int g$ along characteristics with $\lvert d_0\rvert\le\epsilon$ and $\lvert g\rvert\le L\lvert d\rvert+\epsilon'$ satisfies $\lvert d\rvert\le2e^{2(L+1)A}(\epsilon+\epsilon')$. This gives uniqueness on such sets.

If $\mathcal N$ and the data are smooth and compactly supported, apply this stability estimate to spatial difference quotients. They converge to the mild solution of the linearized system, so $u$ is differentiable in $x$. Together with differentiability along characteristics this makes $u$ of class $C^1$. The pair $(u,\partial_xu)$ is a mild solution of an augmented smooth system, and induction on the order shows that $u$ is $C^\infty$.

For the system of the proposition, multiply the right side by a smooth compactly supported cutoff of the state with values in $[0,1]$. Along any mild solution of the truncated system, the rotational terms drop out of the equations for $\lvert a\rvert^2$ and $\lvert b\rvert^2$, whose growth is bounded linearly in these quantities. The stability estimate bounds $a$ and $b$, and then $Z$, independently of the cutoff. Choosing the cutoff equal to $1$ on a ball larger than this bound gives a mild solution of the original system, which is smooth by the previous paragraph. Local uniqueness follows because both solutions are mild solutions on the compact triangle, where the right side is Lipschitz along them. □

### 8.3. The exterior field

**Proposition 8.3.** For every smooth profile $(w,\eta,g)$ there are $t_0<-1$, $1\le k_0<k_1$ with $k_1^2\le1+\eta$, $R\in\mathbb{R}$, $c_\infty\in\mathbb{C}$ and a $C^\infty$ map $W$ from $\Omega=\{(t,r):t_0<t<0,\ r>k_0(-t)\}$ into $\mathbb{H}^2$ that solves the radial form of (1.1) on $\Omega$, equals $Z_{\mathrm{ss}}$ where $r<k_1(-t)$, and equals $c_\infty$ where $r-t>R$.

*Proof.* Extend $g$ to a $C^\infty$ function on $\mathbb{R}$, put $\epsilon=\min\{\eta,1\}/40$ and $k_j=1+j\epsilon$, so that $k_{10}^2\le1+\eta$. We start the evolution at $t=-2$ and solve a modified Cauchy problem separately for each $n\ge0$, using the $n$-th solution up to time $-e_n$ with $e_n=1/(n+2)$. Below, all transitions are smooth.

Fix $n$. The reference field $Z_{\mathrm{ref}}$ is $Z_{\mathrm{ss}}$ for $z\le k_8$ and is blended to the constant $i$ between $k_8$ and $k_{10}$, with $a_{\mathrm{ref}}$ and $b_{\mathrm{ref}}$ computed from it. We apply Proposition 8.2 in the shifted time $t+2$ to the state $(a,b,Z-i)$ with $y_0=1$. The coefficient is $c=\chi(z)/r$, where $\chi$ rises from $0$ to $1$ between $k_1$ and $k_2$. The source is the defect of the reference state in this system, multiplied by a factor that falls from $1$ to $0$ between $k_2$ and $k_3$. Thus beyond $k_3$ the equations are (8.1) with $c=1/r$, and the reference state solves the modified system for $z\le k_6$. To meet the hypotheses of Proposition 8.2, the quantities $-t$ and $r$ entering the coefficients are clamped away from zero outside the region used, and coefficient and source are cut off outside a large window containing $t\in[-2,-e_n]$ and $r\in[-3,20]$.

At $t=-2$ the data for $Z$ and $b$ equal the reference data for $r\le3$ and are blended to $Z=i$ and $b=0$ on $[3,4]$. We set $a=b+2r\,\partial_rZ/Y$, so that the constraint $\Delta=0$ holds initially. The data are cut off for $r<-3$.

Let $u$ be the resulting solution. By local uniqueness, $u$ equals the reference state for $-1\le r\le k_6(-t)$ and $t<-e_n$, since the backward triangle of such a point lies in the region where the reference state solves the modified system. Likewise $Z=i$ for $r-t>6$. Now take a point with $-2\le t<-e_n$, $r\ge k_4(-t)$ and $r-t\le7$. Tracing its outgoing characteristic backward, one reaches either the initial line or the cone $r=k_4(-t)$. In both cases the constraint holds and $Y>0$ there, and the segment lies where (8.1) holds. By Lemma 8.1, $Z$ is a wave map at that point.

The modified problems for different $n$ coincide on their common time interval, so their solutions agree there by local uniqueness. Gluing them gives $W$ on $\Omega$ with $t_0=-3/2$, $k_0=k_4$, $k_1=k_5$, $R=6$ and $c_\infty=i$. □

### 8.4. Uniqueness

**Proposition 8.4.** Let $Z$ and $W$ be smooth wave maps on $[-1,T)\times\mathbb{R}^3$ with $Z(-1,x)=W(-1,x)$ and $\partial_tZ(-1,x)=\partial_tW(-1,x)$ for all $x$. Then $Z=W$ on $[-1,T)\times\mathbb{R}^3$.

*Proof.* Fix $(t_1,x_0)\in[-1,T)\times\mathbb{R}^3$ and put $u=Z-W$. Then $\partial_t^2u-\Delta u=\mathcal N$ with $\mathcal N=i\bigl(\partial Z\cdot\partial Z/\operatorname{Im}Z-\partial W\cdot\partial W/\operatorname{Im}W\bigr)$. On the compact cylinder $[-1,t_1]\times\{\lvert x-x_0\rvert\le t_1+2\}$ the imaginary parts of $Z$ and $W$ are bounded below by a positive constant and their first derivatives are bounded. Hence the density $\mathfrak e=\lvert u\rvert^2+\lvert \partial_tu\rvert^2+\lvert \nabla u\rvert^2$ satisfies $\lvert \mathcal N\rvert^2\le L\mathfrak e$ there for some $L$.

Let $A=t_1+1$, $\psi(\varsigma)=(\max\{\varsigma,0\})^2$, $\Psi=\psi\bigl((A-t)^2-\lvert x-x_0\rvert^2\bigr)$ and $E(t)=\int\Psi\,\mathfrak e\,dx$. The weight $\Psi$ is $C^1$ and supported in $\lvert x-x_0\rvert\le A-t$. Writing $\langle\cdot,\cdot\rangle$ for the real inner product on $\mathbb{C}$, we have $\partial_t\mathfrak e=2\langle u,\partial_tu\rangle+2\langle\partial_tu,\mathcal N\rangle+2\sum_j\partial_j\langle\partial_tu,\partial_ju\rangle$. Differentiating under the integral and integrating by parts,

$$E'(t)=\int\Psi\bigl(2\langle u,\partial_tu\rangle+2\langle\partial_tu,\mathcal N\rangle\bigr)\,dx+\int\Bigl(\partial_t\Psi\,\mathfrak e-2\sum_j\partial_j\Psi\,\langle\partial_tu,\partial_ju\rangle\Bigr)dx.$$

The second integrand equals $-2\psi'\bigl((A-t)\mathfrak e-2\sum_j(x-x_0)_j\langle\partial_tu,\partial_ju\rangle\bigr)\le0$, because $2\lvert \sum_j(x-x_0)_j\langle\partial_tu,\partial_ju\rangle\rvert\le\lvert x-x_0\rvert\mathfrak e$. The first is at most $(2+L)\Psi\mathfrak e$. So $E'\le(2+L)E$ on $(-1,t_1)$. Since $E(-1)=0$ and $E\ge0$ is continuous, $E(t_1)=0$. As $\Psi(t_1,x_0)>0$, this gives $u(t_1,x_0)=0$. □

### 8.5. Proof of Theorem 1.1

**Lemma 8.5.** Let $g_0>0$ and let $Z$ satisfy $\lvert \partial_tZ(t,0)\rvert_h=g_0/(-t)$ for $-1\le t<0$. For $T>0$ no smooth wave map on $[-1,T)\times\mathbb{R}^3$ agrees with $Z$ on $[-1,0)\times\mathbb{R}^3$.

*Proof.* For such a map $W$ the function $t\mapsto\lvert \partial_tW(t,0)\rvert_h$ is continuous at $t=0$, hence bounded near $0$. For $-1<t<0$ it equals $g_0/(-t)$, which is unbounded near $0$. □

*Proof of Theorem 1.1.* Propositions 7.4 and 7.5 give a smooth profile $(w,\eta,g)$, and Proposition 8.3 gives the exterior field $W$. Define $Z(t,x)=(-t)^wg(\lvert x\rvert^2/t^2)$ for $\lvert x\rvert<\frac12(k_0+k_1)(-t)$ and $Z(t,x)=W(t,\lvert x\rvert)$ otherwise. The two expressions agree on a neighborhood of the interface, so $Z$ is smooth on $(t_0,0)\times\mathbb{R}^3$. Written as a function $V(t,\lvert x\rvert^2)$, the inner expression satisfies $-\partial_t^2V+6\partial_\varsigma V+4\varsigma\partial_\varsigma^2V=-i\bigl(-(\partial_tV)^2+4\varsigma(\partial_\varsigma V)^2\bigr)/\operatorname{Im}V$, which is (1.1) for the radial field, including on the axis. Outside, (1.1) follows from the radial equation for $W$.

Put $Z_0=Z(-1,\cdot)$ and $Z_1=\partial_tZ(-1,\cdot)$. These are smooth and radial, and $Z_0=c_\infty$, $Z_1=0$ for $\lvert x\rvert>\max\{R,k_1\}$. At the origin $\partial_tZ=(w/t)(-t)^wf(0)$, so $\lvert \partial_tZ(t,0)\rvert_h=g_0/(-t)$ with $g_0=w\lvert f(0)\rvert/\operatorname{Im}f(0)>0$. This proves (a), (b) and (e). Restricting both maps to $[-1,\min\{T,0\})$ and applying Proposition 8.4 gives (c). The second half of (d) is Lemma 8.5. For the first half, a smooth wave map on $[-1,T)\times\mathbb{R}^3$ with $T>0$ and data $(Z_0,Z_1)$ would agree with $Z$ on $[-1,0)\times\mathbb{R}^3$ by (c). □

## Appendix A. Correspondence with the Lean formalization

The Lean formalization is available at the commit cited in [39], and a copy of its Lean sources accompanies this paper as ancillary files. It uses Lean v4.36.0 with Mathlib at the commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and the TauCeti library [37] at the commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, and consists of 12,656 lines. The file `Challenge.lean` contains the definitions and the statement of Theorem 1.1 and imports only Mathlib. The proof is in `Solution.lean` and in the modules under `HyperbolicWaveMap`. The tool `lake comparator` checks that the proof establishes the stated theorem and depends on no axioms other than `propext`, `Quot.sound` and `Classical.choice`. This check was run on 1 January 2027 with the option `--paranoid`, which replays the proof through the independent kernels bundled with Lean. The module `Sanity` contains further checks on the definitions, among them the component form of (1.1), its algebraic equivalence with the equations of [24], and the transformation law of maps of the form (1.2). It is built with the project and lies outside the comparison.

From TauCeti, which is distributed under the Apache License 2.0, the proof takes Brouwer's fixed point theorem, radial retractions, global solutions and regularity of ordinary differential equations, cutoff functions, smooth extensions from an interval, and parametric primitives. The Poincaré–Miranda theorem used in Proposition 7.4 is derived in `Fwd.miranda` from Brouwer's theorem.

Table 1 lists, for each numbered statement and equation, the Lean declarations that express or prove it. The declarations without a prefix lie in the namespace `HyperbolicWaveMap`, and those with the prefixes `Frame`, `Fwd`, `Bwd` and `WaveUniq` in the corresponding subnamespaces of `WaveMapProof`. All files except `Solution.lean` lie in the directory `HyperbolicWaveMap`. The ancillary file `correspondence.csv` gives the full names and line numbers, and also covers definitions and steps outside numbered statements. In that file, *direct* means that the declaration states the same fact, *composition* that the fact follows from the listed declarations by elementary steps, and *cited* that a known fact used for context rests on the literature.

**Table 1.** Numbered statements and equations and the corresponding Lean declarations.

| Paper | Lean declarations | Files |
|---|---|---|
| (1.1) | `box`, `dot`, `IsWaveMap` | Defs |
| Theorem 1.1 | `exists_finite_time_blowup`, `Frame.assembly` | Solution, Assembly |
| (1.2) | `exists_finite_time_blowup` | Solution |
| (2.1) | `Frame.profileODE` | Interface |
| Definition 2.1 | `Frame.IsProfile` | Interface |
| (2.2) | `Frame.IsSol` | Interface |
| (2.3) | `Bwd.rhsV`, `Bwd.VSol` | Continuation |
| (3.1) | `Fwd.SolAt` | Shadowing |
| Lemma 3.1 | `Fwd.exists_center` | Center |
| (3.2) | `Fwd.InnerAt` | Spiral |
| Lemma 3.2 | `Fwd.exists_inner`, `Fwd.inner_spiral` | Center, Spiral |
| Lemma 4.1 | `Bwd.exists_cone` | Cone |
| (5.1) | `Bwd.exists_dco_bound` | Continuation |
| Lemma 5.1 | `Bwd.exists_linear` | Backward |
| Proposition 6.1 | `Bwd.no_connecting_solution` | Nondegeneracy |
| Lemma 7.1 | `Bwd.backward`, `Bwd.exists_shadow` | Backward |
| Lemma 7.2 | `Fwd.shadow_estimate` | Shadowing |
| Lemma 7.3 | `Fwd.forward` | Forward |
| Proposition 7.4 | `Fwd.matching` | Matching |
| Proposition 7.5 | `Frame.regularity`, `Frame.exists_curve` | Regularity |
| (7.1) | `Frame.EqS` | Regularity |
| (8.1) | `Frame.CovTrue` | Covariant |
| Lemma 8.1 | `Frame.D_defect`, `Frame.propagate`, `Frame.radialEq_of_cov`, `Frame.cov_of_radialEq` | Covariant |
| Proposition 8.2 | `Fwd.covSolver` | Solver |
| Proposition 8.3 | `Frame.reduction`, `Frame.IsExterior` | Exterior, Interface |
| Proposition 8.4 | `WaveUniq.unique` | Uniqueness |
| Lemma 8.5 | `Frame.no_extension` | Assembly |

The formal statements differ from those in the text in the following respects.

*Domains of functions.* In Lean every map is a total function. A smooth wave map on $[-1,T)\times\mathbb{R}^3$ is a function on $\mathbb{R}\times\mathbb{R}^3$ that is $C^\infty$ on $[-1,T)\times\mathbb{R}^3$ and satisfies the equation there, with derivatives taken within $\{t\ge-1\}$. Likewise $f$ in Theorem 1.1 is a function on $\mathbb{R}$ that takes values in $\mathbb{H}^2$ on $[0,1]$, and $g$ in Definition 2.1 is a function on $\mathbb{R}$ accompanied by two further functions that are required to be its first and second derivatives on $[0,1+\eta]$.

*Notation.* The variable $s=\log z$ is called $t$ in the Lean code and $\varsigma=z^2$ is called $s$. The scale $\rho$ is $k$, $\mu$ is `sc`, $\mathcal C(s,V)$ is `co`, $N$ is `nrm`, $\varpi$ is `wOf`, and the coefficient $c$ in (8.1) is $\kappa$. In the modules on shadowing the inner orbit is called $(G,k)$.

*Form of the equations.* That a smooth profile defines a wave map is proved for the glued field in the assembly of Theorem 1.1. Systems (2.2) and (2.3) appear with both sides divided by $\Lambda$, and (2.3) only in its scaled form, of which (2.3) is the case $\rho=1$. In (7.1) both sides are halved. The system of Proposition 6.1 is written in the variable $z$.

*Implications between intermediate statements.* The formal development is divided along intermediate statements. The formal counterparts of Propositions 7.4 and 8.3 and of the assembly of Theorem 1.1 are implications from the preceding intermediate statements. Since all of these are proved, the text states the conclusions directly.

*The coefficient $K$.* In the proof of Proposition 6.1 the formal argument uses the monotonicity of $E_1-I_1$ and $E_2+I_2$ between two points and works with $h$ in place of $\psi$ in the first estimate.

*Uniqueness.* The formal counterpart of Proposition 8.4 concludes agreement at each point separately and uses an explicit value of $L$.

*Context from the literature.* The facts cited in the introduction, the comparison of (3.2) with the Gelfand equation and the comparison with the profile equation of [15] serve as context and are not used in the proofs.

## Statement on the use of AI

This work was produced by AI agents in a multi-agent proof search set up by the submitter, who is responsible for its publication. No human mathematical contribution is claimed. Dates below are in US Eastern time.

*Discovery and proof.* On 30 December 2026 an agent running on Grok, while exploring questions around weak cosmic censorship, chose to study what becomes of the self-similar solutions of Hirschmann and Eardley [19] as $\kappa\to\infty$. According to the log of its commands, it first read parts of [19, 17, 20] and searched [27] by keywords. It then read passages of [3, 18, 4] and of notes in the public repository [29], and the abstract of [30], both of which concern the same gravitating solutions. Its numerical continuation showed the branch passing into the hyperbolic class and approaching a wave map without gravity. While it worked on the solutions without gravity, the agent read more of [4, 17, 29], the introduction of [9], passages of [14, 23], the abstracts of [1, 2, 38], and the results of keyword searches in [15, 38]. It explored solutions of the form (1.2) numerically and then found the existence argument. After that it consulted further literature, including [16, 5, 10], and wrote an informal proof on the same day. The conjecture in [24] was found afterwards, in the literature search described below. The log records the commands of the agent and not its reasoning.

During this work another agent in the same search wrote an unpublished note excluding strictly self-similar wave maps into nonpositively curved targets. The agent that found the proof saw a one-line announcement of that note after it had begun using the ansatz (1.2), and read the note after it had found the existence argument. Asked whether the obstruction in the note applied, it explained that compensation by an isometry reverses the sign on which the obstruction rests.

The note [11] is dated 30 December 2026, and the first commit of the repository that contains it is from 31 December 2026, after the proof had been written. The proof was found independently of it. The notes cited from [32] are dated 26 to 30 December 2026, and the commits that contain them precede the proof. Neither [11] nor [32] appears in the files or the command log of the agent that found the proof. Both were found in later literature searches.

*Formalization.* On 1 January 2027 a team of three agents running on Grok wrote the Lean proof, dividing the work along intermediate statements that are all proved in the development. After a first audit objected that the finite lifespan was not tied to the data, a further agent added uniqueness and the lifespan of the data to the statement, reusing a uniqueness proof written by an AI auditor. Another agent running on Grok then regrouped the proof into modules, renamed the namespaces and the theorem, gathered checks written by AI auditors into the module `Sanity`, and wrote the documentation of the repository.

*Literature search.* AI agents searched the literature on 30 December 2026 and 1 January 2027. The search covered arXiv, works citing the main sources in Semantic Scholar and INSPIRE, zbMATH, Zenodo, Hexagon, other preprint servers, the Palomar registry, more than 250 public repositories of proofs, GitHub, MathOverflow and homepages of authors working on the subject. It also looked for the problem under the names axion–dilaton, sigma model, Ernst equation and complex scalar field. A last refresh on the afternoon of 1 January 2027 covered arXiv, GitHub, Hexagon, Zenodo, other preprint servers, citation indexes and homepages, and found nothing new. Of the published memoir [24] only metadata were available, and quotations and locations refer to its arXiv version. Klainerman's 1997 survey on the regularity of classical field theories was read in part, and two papers of the 1980s on similarity solutions of the Ernst equation only through their abstracts. Google Scholar could not be searched, only some citation lists in OpenAlex were available, and no usable homepage was found for Wei, Hatefi or Eardley. The arguments in [11, 32] were not verified step by step. Several older works are cited through later accounts, as indicated in the text. Section, equation, theorem and page numbers of works with an arXiv version refer to the cited version. The search cannot exclude unpublished work.

*Review.* One AI referee and two AI reviewers read the informal proof, and five independent AI auditors accepted it. Separate reviewers running on Grok checked fidelity to the sources and novelty on the first version of the formalization. Five further agents running on Grok, independent of those that wrote the proof, each examined one of fidelity, vacuity, soundness, generality and style, and all accepted the revised proof on 1 January 2027, in its form before the regrouping into modules. Two more AI agents checked the citations and documentation of the repository. No human expert has reviewed this work.

*Writing.* An agent running on Grok wrote this paper from the Lean proof and its documentation and checked the statements against the formalization. Every result of the paper is proved in Lean.

## References

1. L. Álvarez-Gaumé and E. Hatefi, *Critical collapse in the axion-dilaton system in diverse dimensions*, Classical Quantum Gravity **29** (2012), 025006; [arXiv:1108.0078v1](https://arxiv.org/abs/1108.0078v1).
2. L. Álvarez-Gaumé and E. Hatefi, *More on critical collapse of axion-dilaton system in dimension four*, J. Cosmol. Astropart. Phys. **10** (2013), 037; [arXiv:1307.1378v2](https://arxiv.org/abs/1307.1378v2).
3. R. Antonelli and E. Hatefi, *On critical exponents for self-similar collapse*, J. High Energy Phys. **03** (2020), 180; [arXiv:1912.06103v3](https://arxiv.org/abs/1912.06103v3).
4. R. Antonelli and E. Hatefi, *On self-similar axion-dilaton configurations*, J. High Energy Phys. **03** (2020), 074; [arXiv:1912.00078v3](https://arxiv.org/abs/1912.00078v3).
5. P. Bizoń, *Equivariant self-similar wave maps from Minkowski spacetime into 3-sphere*, Comm. Math. Phys. **215** (2000), 45–56; [arXiv:math-ph/9910026v2](https://arxiv.org/abs/math-ph/9910026v2).
6. T. Cazenave, J. Shatah, and A. S. Tahvildar-Zadeh, *Harmonic maps of the hyperbolic space and development of singularities in wave maps and Yang–Mills fields*, Ann. Inst. H. Poincaré Phys. Théor. **68** (1998), 315–349; <https://www.numdam.org/item/AIHPA_1998__68_3_315_0/>.
7. P.-H. Chavanis, *Gravitational instability of finite isothermal spheres*, Astronom. Astrophys. **381** (2002), 340; [arXiv:astro-ph/0103159v2](https://arxiv.org/abs/astro-ph/0103159v2).
8. D. Christodoulou and A. S. Tahvildar-Zadeh, *On the regularity of spherically symmetric wave maps*, Comm. Pure Appl. Math. **46** (1993), 1041–1091; [doi:10.1002/cpa.3160460705](https://doi.org/10.1002/cpa.3160460705).
9. R. Donninger and I. Glogić, *On the existence and stability of blowup for wave maps into a negatively curved target*, Anal. PDE **12** (2019), 389–416; [arXiv:1705.06352v1](https://arxiv.org/abs/1705.06352v1).
10. R. Donninger, B. Schörkhuber, and A. Wittenstein, *Stable blowup for supercritical wave maps into perturbed spheres*, preprint, 2025, [arXiv:2503.04425v1](https://arxiv.org/abs/2503.04425v1).
11. elvin40, *Target curvature as the homotopy between the sigma model, the scalar field, and vacuum*, unreviewed AI-written note in the repository elvin40/cosmic\_censorship, dated 30 December 2026, <https://github.com/elvin40/cosmic_censorship/blob/c27ca0128845a94ff523af6bf1e9123aa7a22556/feedback/TARGET_CURVATURE.md>.
12. A. Fonda and P. Gidoni, *Generalizing the Poincaré–Miranda theorem: the avoiding cones condition*, Ann. Mat. Pura Appl. (4) **195** (2016), 1347–1371; [doi:10.1007/s10231-015-0519-6](https://doi.org/10.1007/s10231-015-0519-6); preprint version of 10 February 2015, <https://zenodo.org/records/14463318>.
13. I. M. Gelfand, *Some problems in the theory of quasilinear equations*, Uspekhi Mat. Nauk **14** (1959), no. 2, 87–158 (in Russian), <https://www.mathnet.ru/eng/rm7290>; English transl. in Amer. Math. Soc. Transl. (2) **29** (1963), 295–381; [doi:10.1090/trans2/029/12](https://doi.org/10.1090/trans2/029/12).
14. I. Glogić, *Globally stable blowup profile for supercritical wave maps in all dimensions*, Calc. Var. Partial Differential Equations **64** (2025), article 46; [arXiv:2207.06952v2](https://arxiv.org/abs/2207.06952v2).
15. I. Glogić, D. Hilditch, and D. Wallauch, *Existence and stability of discretely self-similar blowup for a wave maps type equation*, preprint, 2025, [arXiv:2512.16623v1](https://arxiv.org/abs/2512.16623v1).
16. I. Glogić, M. Hofmanová, and E. Luongo, *Self-similar blowup from arbitrary data for supercritical wave maps with additive noise*, preprint, 2025, [arXiv:2510.25326v1](https://arxiv.org/abs/2510.25326v1).
17. C. Gundlach, D. Hilditch, and J. M. Martín-García, *Critical phenomena in gravitational collapse*, preprint, 2025, [arXiv:2507.07636v1](https://arxiv.org/abs/2507.07636v1).
18. E. Hatefi and A. Kuntz, *On perturbation theory and critical exponents for self-similar systems*, Eur. Phys. J. C **81** (2021), 15; [arXiv:2010.11603v4](https://arxiv.org/abs/2010.11603v4).
19. E. W. Hirschmann and D. M. Eardley, *Criticality and bifurcation in the gravitational collapse of a self-coupled scalar field*, Phys. Rev. D **56** (1997), 4696–4705; [arXiv:gr-qc/9511052v1](https://arxiv.org/abs/gr-qc/9511052v1).
20. E. W. Hirschmann and A. Wang, *Spherical self-similar solutions in Einstein-multi-scalar gravity*, Phys. Lett. A **249** (1998), 383–388; [arXiv:gr-qc/9802065v1](https://arxiv.org/abs/gr-qc/9802065v1).
21. D. D. Joseph and T. S. Lundgren, *Quasilinear Dirichlet problems driven by positive sources*, Arch. Rational Mech. Anal. **49** (1973), 241–269; [doi:10.1007/BF00250508](https://doi.org/10.1007/BF00250508).
22. P. Korman, *Global solution curves for self-similar equations*, J. Differential Equations **257** (2014), 2543–2564; [arXiv:1610.05152v1](https://arxiv.org/abs/1610.05152v1).
23. J. Krieger, *Global regularity of wave maps from $\mathbb{R}^{3+1}$ to surfaces*, Comm. Math. Phys. **238** (2003), 333–366; preprint titled *Global regularity of wave maps from $\mathbb{R}^{3+1}$ to $\mathbb{H}^2$*, [arXiv:math/0203143v1](https://arxiv.org/abs/math/0203143v1).
24. J. Krieger, *Stability of spherically symmetric wave maps*, Mem. Amer. Math. Soc. **181** (2006), no. 853; [arXiv:math/0503048v1](https://arxiv.org/abs/math/0503048v1).
25. J. Krieger, *Global regularity and singularity development for wave maps*, Surv. Differ. Geom. **12** (2008), 167–201; [doi:10.4310/SDG.2007.v12.n1.a5](https://doi.org/10.4310/SDG.2007.v12.n1.a5).
26. J. Krieger and W. Schlag, *Concentration compactness for critical wave maps*, EMS Monographs in Mathematics, European Mathematical Society, Zürich, 2012; [arXiv:0908.2474v1](https://arxiv.org/abs/0908.2474v1).
27. S. L. Liebling, *Multiply unstable black hole critical solutions*, Phys. Rev. D **58** (1998), 084015; [arXiv:gr-qc/9805043v1](https://arxiv.org/abs/gr-qc/9805043v1).
28. S. L. Liebling, *Nonlinear field dynamics in general relativity: black hole critical phenomena and topological defects*, Ph.D. thesis, The University of Texas at Austin, 1998, <http://had.liu.edu/steve/research/thesis_phd.pdf>.
29. N. Moinvaziri, *Phase-rotating CSS critical collapse at large $D$: the axion–dilaton test*, unreviewed note in the repository nmoinvaz/choptuik-large-d, 2026, <https://github.com/nmoinvaz/choptuik-large-d/blob/8aaa3aa8a9d09d657ce6ec41f740ef1a8cdc5cdf/matter/CSS.md>.
30. J. Schilling, *Polar instabilities of the Hirschmann–Eardley solution in gravitational collapse*, manuscript in the repository jannikls/general-relativity, 28 December 2026, <https://github.com/jannikls/general-relativity/blob/0c30e25130570b8931fe217fe2b44558bfeae70c/critical-collapse-and-censorship/hirschmann-eardley-polar-instability/source/manuscript.tex>.
31. J. Shatah, *Weak solutions and development of singularities of the $SU(2)$ $\sigma$-model*, Comm. Pure Appl. Math. **41** (1988), 459–469; [doi:10.1002/cpa.3160410405](https://doi.org/10.1002/cpa.3160410405).
32. SRestia, *Strong cosmic censorship*, unreviewed AI-written research archive (in Chinese), December 2026, <https://github.com/SRestia/strong-cosmic-censorship/tree/10032356a3c8fa52a8f4a7735bb6e60b02cb3614>; [note N](https://github.com/SRestia/strong-cosmic-censorship/blob/10032356a3c8fa52a8f4a7735bb6e60b02cb3614/Claude/work/OP56-025-%E7%8B%AC%E7%AB%8B%E6%A0%87%E5%87%86%E8%BD%AE-20261226/N.md), [note of the third seat in round 3](https://github.com/SRestia/strong-cosmic-censorship/blob/10032356a3c8fa52a8f4a7735bb6e60b02cb3614/Claude/work/OP56-025-%E7%BB%99GPT%E7%9A%84%E6%83%B3%E6%B3%95-20261227/%E8%BD%AE3-%E4%B8%99.md), [note R2/Chen 6](https://github.com/SRestia/strong-cosmic-censorship/blob/10032356a3c8fa52a8f4a7735bb6e60b02cb3614/Claude/work/OP56-025-%E8%B7%A8%E6%A8%A1%E5%9E%8B%E6%8E%A5%E5%8A%9B-20261230/R2/%E8%BE%B06.md).
33. J. Sterbenz and D. Tataru, *Regularity of wave-maps in dimension $2+1$*, Comm. Math. Phys. **298** (2010), 231–264; [arXiv:0907.3148v1](https://arxiv.org/abs/0907.3148v1).
34. I. Suárez Fernández, R. Vicente, and D. Hilditch, *A semi-linear wave model for critical collapse*, Phys. Rev. D **103** (2021), 044016; [arXiv:2007.13764v1](https://arxiv.org/abs/2007.13764v1).
35. T. Tao, *Global regularity of wave maps III. Large energy from $\mathbb{R}^{1+2}$ to hyperbolic spaces*, preprint, 2008, [arXiv:0805.4666v3](https://arxiv.org/abs/0805.4666v3).
36. D. Tataru, *The wave maps equation*, Bull. Amer. Math. Soc. (N.S.) **41** (2004), 185–204; [doi:10.1090/S0273-0979-04-01005-5](https://doi.org/10.1090/S0273-0979-04-01005-5).
37. The TauCeti contributors, *TauCeti*, Lean 4 library, 2026, <https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0>.
38. X. Wei, *Finite-time blowup for six-dimensional wave maps into a negatively curved target*, preprint, 2026, [arXiv:2611.35933v1](https://arxiv.org/abs/2611.35933v1).
39. *Finite-time blowup for wave maps from $3+1$ dimensional Minkowski space into the hyperbolic plane*, Lean 4 formalization, 2027, <https://github.com/ProjectBarks/proofs/tree/a32b8b79f23bbeb039555198fdb662137253a4fc>.
