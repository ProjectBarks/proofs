# Structure of the proof

This note describes the Lean proof in `HyperbolicWaveMap/` and `Solution.lean`. Names in code font are Lean declarations. The definitions and the main theorem live in the namespace `HyperbolicWaveMap`. All other names live in the subnamespaces `Frame`, `Fwd`, `Bwd` and `WaveUniq` of `WaveMapProof`; each section says which one it uses. Citation keys refer to [README.md](README.md#references).

The numbering of sections, lemmas and formulas is the one used in the comments of the Lean code. Sections 1–8 describe what is proved in Lean. Section 9 collects the results that are proved only on paper.

## 1. Statement and plan

### Setting

Let $\mathbb H^2=\{Z=X+iY:Y>0\}$ (`H2`) carry the metric $h=(dX^2+dY^2)/Y^2$ of curvature $-1$. The length of a tangent vector $V$ at $Z$ is $|V|_h=|V|/Y$ (`hNorm`). A smooth map $Z$ from Minkowski space $\mathbb R^{1+3}$ into $\mathbb H^2$ is a wave map (`IsWaveMap`) if
$$
\Box Z=-\frac{i\,\partial Z\cdot\partial Z}{Y},\qquad \Box=-\partial_t^2+\Delta,\qquad \partial Z\cdot\partial Z=-(\partial_tZ)^2+\nabla Z\cdot\nabla Z. \tag{1.1}
$$
These operators are `box` and `dot`. The time derivative `dt` is taken within the half line $t\ge-1$, so that the equation makes sense at the initial time. In components (1.1) reads $\Box X=2\,\partial X\cdot\partial Y/Y$ and $\Box Y=(\partial Y\cdot\partial Y-\partial X\cdot\partial X)/Y$, the Euler–Lagrange equations of $\int|\partial Z|_h^2$. `Sanity.lean` checks this equivalence and the agreement with the form of the equations used by Krieger.

### Result

**Theorem 1** (`exists_finite_time_blowup`). There are smooth radial Cauchy data $(Z_0,Z_1)$ at $t=-1$ on $\mathbb R^3$, with $Z_0$ constant and $Z_1=0$ outside a ball, and a constant $g_0>0$, such that the corresponding wave map $Z$ exists and is smooth on $[-1,0)\times\mathbb R^3$ and satisfies $|\partial_tZ(t,0)|_h=g_0/(-t)$. Every smooth wave map on $[-1,T)\times\mathbb R^3$ with the same data agrees with $Z$ for $t<\min(T,0)$. For $T>0$ no smooth wave map on $[-1,T)\times\mathbb R^3$ has these data or extends $Z$. Inside the backward light cone $|x|\le-t$,
$$
Z(t,x)=(-t)^w f\!\left(\frac{|x|}{-t}\right) \tag{1.2}
$$
for some $w>0$ and some $f:[0,1]\to\mathbb H^2$.

A map of the form (1.2) is invariant under scaling of spacetime followed by the isometry $Z\mapsto\ell^wZ$ of $\mathbb H^2$. This is the hyperbolic-class ansatz of [AGH12].

### Plan

The proof builds one smooth profile $f$ and then extends the corresponding solution outside the light cone. Write $z=r/(-t)$. For a profile whose imaginary part at the center is small compared with its real part, the profile equation near the center is close to the radial Gelfand equation, whose solutions spiral into an equilibrium with exponent $\lambda=-\tfrac12+i\sqrt7/2$. Away from the center the profile is close to the explicit solution $Z=-t+ir$, which has $w=1$ and is singular on the axis. Moving $w$ away from $1$ excites an oscillation with the same exponent in the linearization about $-t+ir$. A three-parameter shooting matches the two oscillations.

`Interface.lean` states the intermediate results as propositions in `Frame`:

- `Forward`: solutions regular at the center reach a matching point with a prescribed leading amplitude (Sections 3 and 7).
- `Backward`: solutions regular at the light cone reach the same point, and their leading amplitude is a nonzero multiple of $w-1$ (Sections 4–7).
- `Match`: the two families have a common member (Section 7).
- `Regularity`: the matched solution gives a profile that is smooth through the center and across the light cone (Section 7).
- `CovSolver`, `Reduction`, `Assembly`: a global solver for the radial equation in characteristic form, the exterior field built with it, and the final field (Section 8).

`Solution.lean` composes `Fwd.forward`, `Bwd.backward`, `Fwd.matching`, `Frame.regularity`, `Fwd.covSolver`, `Frame.reduction` and `Frame.assembly`.

## 2. The profile equations

Names in this section are in `Frame` unless marked otherwise. Let $f=x+iy$, $z=r/(-t)$ and $\Lambda=1-z^2$. Substituting (1.2) into (1.1) gives
$$
\Lambda f''+\Big(\frac2z-2(1-w)z\Big)f'-w(w-1)f+\frac iy\big(f'^2-(wf-zf')^2\big)=0. \tag{2.1}
$$
The Lean code uses this equation in the variable $s=z^2$. For $g(s)=f(\sqrt s)$ it becomes
$$
4s(1-s)g''+(6-6s+4ws)g'-w(w-1)g+\frac{i}{\operatorname{Im}g}\big(4s\,g'^2-(wg-2sg')^2\big)=0
$$
(`profileODE`). A profile (`IsProfile`) is a solution $g$ of this equation with $w>0$ that is $C^\infty$ on some interval $[0,1+\eta]$, $\eta>0$, and has positive imaginary part there. That $(-t)^wg(|x|^2/t^2)$ then solves (1.1) is `inner_eqn`.

Put $G=wzx/y$, $q=zy'/y$ and $p=zx'/y$. These quantities do not change when $f$ is multiplied by a positive constant. In the variable $\log z$, which the Lean code calls `t` and which we write $s$ in this note, (2.1) on $(0,1)$ is equivalent to
$$
\begin{aligned}G_s&=G(1-q)+wzp,\\ \Lambda q_s&=G^2-wz^2-2zGp-\Lambda(p^2+q),\\ \Lambda p_s&=-\Lambda(1-q)p+zG(2q-w-1).\end{aligned}\tag{2.2}
$$
A solution of (2.2) on a set of $s$ is `IsSol`. Regular behavior at the center (`RegCenter`) means that $G/z$, $q/z^2$ and $p/z^2$ converge as $z\to0$. Regular behavior at the light cone (`RegCone`) means that $(G,q,p)$ approaches $(G_1,(1+w)/2,c_1)$ at rate $O(1-z)$ for some $G_1>0$ and $c_1$.

The map $Z=-t+ir$ corresponds to $w=1$, $f=1+iz$ and $(G,q,p)=(1,1,0)$. Put $\delta=w-1$ and $V=(\xi,h,c)$ with $\xi=G-zp-1$, $h=q-1$, $c=p$. Then (2.2) is identical to
$$
\Lambda V_s=L(z)V+\delta F(z)+Q(z,V,\delta), \tag{2.3}
$$
where
$$
L(z)V=\begin{pmatrix}-(1+z^2)h\\2\xi-\Lambda h\\2zh\end{pmatrix},\quad F(z)=\begin{pmatrix}z^2\\-z^2\\-z\end{pmatrix},\quad Q=\begin{pmatrix}-(1+z^2)\xi h+z^2\xi\delta-zc(2h-\delta)\\ \xi^2-c^2\\ z\xi(2h-\delta)+c\big((1+z^2)h-z^2\delta\big)\end{pmatrix}.
$$
These are `Bwd.linV`, `Bwd.frcV` and `Bwd.qb`. The predicate `Bwd.VSol` allows a factor $k$ in front of $Q$, so that $k=0$ is the linear equation and $k=\rho$ is (2.3) in variables scaled by $\rho$. The passage back to (2.2) is `Bwd.VSol.isSol`.

**Amplitude coordinates.** The linearization of the inner system (3.1) below is the matrix $A$ with rows $(0,-1)$ and $(2,-1)$. Let $\omega=\sqrt7/2$, $\lambda=-\tfrac12+i\omega$ and $\mathbf e=((1+\lambda)/2,1)$, so that $A\mathbf e=\lambda\mathbf e$. Every real pair $(\xi,h)$ equals $2\operatorname{Re}(\beta\mathbf e)$ for a unique $\beta\in\mathbb C$ (`beta`). The amplitude of a solution at $s=\log z$ is $\alpha(s)=e^{-\lambda s}\beta(\xi,h)$ (`amp`). The two shooting families are compared through the pair $(\alpha,p)$ at $s=-\tau_0/2$, where $\tau_0$ is a large parameter. No basis of exact solutions of the linear equation is needed. We write $\mu=e^{-\tau_0/2}$ (`sc`).

## 3. The center and the inner spiral

Names are in `Fwd`. Let $\varepsilon=e^{-\tau}$ be the size of the core, $e=\varepsilon^2$, $\sigma=s+\tau$ and $\zeta=e^\sigma=z/\varepsilon$. In the variables $X=G-zp$, $q$ and $P=p/\varepsilon$, system (2.2) reads, with $\varrho=(1-e\zeta^2)^{-1}$,
$$
\begin{aligned}X_\sigma&=X(1-q)-e(\zeta P+\zeta^2X)\varrho(2q-w-1),\\ q_\sigma&=X^2-q+e\varrho\big(\zeta^2(X^2-w)-P^2\big),\\ P_\sigma&=-(1-q)P+\zeta(X+e\zeta P)\varrho(2q-w-1).\end{aligned}
$$
These are `fX`, `fQ`, `fP` and `SolAt`. The pair $(X,q)$ is an $O(e)$ perturbation of the inner system, and the equations make sense at $e=0$.

**Lemma 3.1** (`exists_center`). There is $\sigma_0$ with $e^{\sigma_0}\le1/4$ such that for all $e\in[0,1/4]$ and $|\delta|\le1/2$ the system has a solution on $\sigma\le\sigma_0$ for which $X/\zeta$, $q/\zeta^2$ and $P/\zeta^2$ converge as $\zeta\to0$. At $\sigma_0$ one has $\tfrac12e^{\sigma_0}\le X\le2e^{\sigma_0}$ and $|q|,|P|\le e^{\sigma_0}$, and the values depend Lipschitz continuously on $(e,\delta)$.

The unknowns are $v=(X/\zeta-1,\,q/\zeta,\,P/\zeta)$, which satisfy $\zeta v_\zeta=-kv+\zeta\,\mathcal F(\zeta,v)$ with $k=(0,2,2)$. The integral form $v(\zeta)=\zeta\int_0^1\theta^k\mathcal F(\theta\zeta,v(\theta\zeta))\,d\theta$ is solved by a contraction that is uniform in the parameters (`exists_volterra_family`). The normalization $X/\zeta\to1$ fixes the meaning of $\varepsilon$. Smoothness at the center is recovered later, in Section 7.

At $e=0$ the first two equations become
$$
G_\sigma=G(1-q),\qquad q_\sigma=G^2-q \tag{3.1}
$$
(`InnerAt`). This is the phase plane system of the radial Gelfand equation $\Delta u+2e^u=0$ in three dimensions [Gel59, JL73].

**Lemma 3.2** (`exists_inner`, `inner_spiral`). Every solution of (3.1) starting at $\sigma=a$ with $G>0$ exists on $[a,\infty)$. If it is not the equilibrium $(1,1)$ and $(G-1,q-1)=2\operatorname{Re}(\alpha_{\rm in}(\sigma)e^{\lambda\sigma}\mathbf e)$, then $\alpha_{\rm in}$ has a nonzero limit $C_{\rm in}$ and $|\alpha_{\rm in}(\sigma)-C_{\rm in}|\le Ce^{-\sigma/2}$.

The energy $E=\tfrac12G^2-\log G-\tfrac12+\tfrac12(q-1)^2$ (`energy`) has derivative $-(q-1)^2$ and compact sublevel sets in $\{G>0\}$, which gives global existence. Subtracting a small multiple of $(q-1)(G-1)$ gives a strict Lyapunov function (`lyap_bounds`), so $E$ decays exponentially (`energy_decay`). The quadratic form $N(\xi,h)=\xi^2-\xi h/2+h^2/2$ (`nrm`) is proportional to $|\beta|^2$ and satisfies $N_\sigma=-N+O(|\xi|N)$. Hence $e^\sigma N$ stays between two positive multiples of its initial value (`nrm_bounds`), which keeps the limit away from zero, and the derivative of $\alpha_{\rm in}$ is $O(e^{-\sigma/2})$.

## 4. The light cone

Names are in `Bwd`.

**Singular equations.** `Singular.lean` solves Briot–Bouquet equations $\ell W_\ell=JW+\ell\,\mathcal G(\ell,W/\ell)$ holomorphically on a disc. For $W=\ell u$ and a bounded kernel $K(\theta)=\theta^{-J}$ on $(0,1]$ (`Kernel`), the equation is the fixed point problem $u(\ell)=\int_0^1K(\theta)\,\mathcal G(\theta\ell,u(\theta\ell))\,d\theta$ (`bbOp`), solved by contraction (`BB.exists_sol`). Approximate fixed points are close to the fixed point (`BB.stab`), and the fixed point is real on the real axis when the data are. For $J^3=-\nu^2J$ the kernel is an explicit combination of $1$, $\cos(\nu\log\theta)$ and $\sin(\nu\log\theta)$ (`rotK`, `exists_rotK`).

**Lemma 4.1.** In $\ell=1-z$, system (2.3) reads $\ell V_\ell=-(LV+\delta F+Q)/((1-\ell)(2-\ell))$. The right side vanishes at $\ell=0$ for $V_1=(\sqrt{1+\delta+c_1^2}-1,\ \delta/2,\ c_1)$, and its derivative there has eigenvalues $0$ and $\pm iG_1$ with $G_1=c_1+\sqrt{1+\delta+c_1^2}$. At $\delta=c_1=0$ this derivative is $J_0(\xi,h,c)=(h,-\xi,-h)$.

In Lean the equilibrium and the identities behind these facts are `par`, `par_eq` and `gNl_eq`. The solver always uses the fixed kernel of $J_0$ (`exists_K0`), and the deviation of the derivative from $J_0$ is treated as a small perturbation.

**Lemmas 4.2 and 4.3** (`exists_cone`). There is $s_c<0$ such that the linear equation $\Lambda U_s=LU+F$ has a solution $U$ on $[s_c,0)$ with $|U-(\tfrac12,\tfrac12,0)|\le C(1-z)$. Moreover, for all small $\rho>0$ and all $|d|,|c|\le1/2$, the scaled equation $\Lambda V_s=LV+dF+\rho Q(z,V,d)$ has a solution on $[s_c,0)$ that approaches its equilibrium at rate $O(1-z)$ and satisfies $|V-(dU+ce_3)|\le C\rho$, where $e_3=(0,0,1)$. Its value at $s_c$ depends continuously on $(d,c)$.

Both statements come from one abstract result on perturbed families (`Fam.exists`). The unscaled parameters are $\delta=\rho d$ and $c_1=\rho c$, so the error in unscaled variables is $O(\rho^2)$.

## 5. Linear theory

Names are in `Bwd`. Solutions of (2.3) are continued backward on compact intervals by the global flow of a Lipschitz extension of the vector field, in the clock $s-\tfrac12\log(1-z^2)$ (`exists_cont`).

Let $\mathcal C(s,V)=(e^{-\lambda s}\beta(\xi,h),\,c)$ (`co`). Along a solution of $\Lambda V_s=LV+dF+N$, the derivative of $\mathcal C(s,V)$ is the same transform applied to $N$ plus the difference between $L/\Lambda$ and the inner linearization (`dco`). For $s\le b<0$,
$$
|\partial_s\alpha|\le C\big(z^2(|\alpha|+|d|)+|\alpha_N|\big),\qquad |\partial_s\mathcal C|\le C\big(z^{1/2}(|\mathcal C|+|d|)+|\mathcal C(s,N)|\big)
$$
(`exists_dco_bound`), and $|\mathcal C(s,Q)|\le C_Mz^{-1/2}$ when $|\mathcal C(s,V)|\le M$ and $|d|\le M$ (`exists_q_bound`). A backward Gronwall inequality with an explicit barrier (`back_gronwall`) controls such inequalities.

**Lemma 5.1** (`exists_linear`). The linear solution $U$ of Section 4 extends to all $s<0$. Its coordinates $\mathcal C(s,U)$ are bounded for $s\le s_c$ and converge to a limit $(K,\kappa)$ as $s\to-\infty$, with $|\mathcal C(s,U)-(K,\kappa)|\le Cz^{1/2}$. Moreover $K\neq0$.

Global continuation and the bound follow from the Gronwall inequality (`exists_lin_global`), and the limit from the integrable bound on the derivative. If $K=0$, the sharper bound on $\partial_s\alpha$ gives $|\alpha|\le Cz^2$, so $(\xi,h)\to0$ as $z\to0$, which contradicts Proposition 6.1 (`kne_zero`).

## 6. The coefficient $K$ is nonzero

Names are in `Bwd`.

**Proposition 6.1** (`no_connecting_solution`). No solution of $\Lambda\xi_s=-(1+z^2)h+z^2$, $\Lambda h_s=2\xi-\Lambda h-z^2$ on $(0,1)$ tends to $(0,0)$ as $z\to0$ and to $(\tfrac12,\tfrac12)$ as $z\to1$.

Put $\psi=zh$, $\varpi=2\xi-z^2$, $D=(1-z^2)\,d/dz$ and $\mathcal V=2(1+z^2)/z^2$. Then $D\psi=\varpi$ and $D\varpi=2z^3-\mathcal V\psi$. Suppose such a solution exists. It is compared with two explicit polynomial test functions for $\psi$. In each case $(\Delta\psi,\Delta\varpi)$ denotes the difference between the solution and the test pair.

- From the center, the test function is $\tfrac25z^7$. The weighted energy $(1-z^2)(\Delta\varpi^2+\mathcal V\Delta\psi^2)$ minus an explicit polynomial, the integral of the squared residual, is nonincreasing (`fwd_le`) and tends to $0$ at $z=0$. This gives $\psi(3/4)\le0.11$ (`fwd_bound`).
- From the light cone, the test function is $\tfrac34z^3-\tfrac14z^5$. The weighted energy $(\Delta\varpi^2/\mathcal V+\Delta\psi^2)/(2-z)$ plus the integral of the squared residual is nondecreasing (`bwd_le`). This gives $\psi(3/4)\ge0.15$ (`bwd_bound`).

The residuals and their integrals are polynomials with rational coefficients, and the identities relating them are checked exactly (`cert1`, `cert2`). The two bounds are incompatible.

## 7. Matching

**Lemma 7.1** (`Bwd.exists_shadow`, `Bwd.backward`). In the scaled variables of Section 4, there is $\Gamma>0$ such that if $\Gamma\rho\,e^{-a/2}\le1$ then the solution extends from $s_c$ down to $a$ and $|\mathcal C(s,V-(dU+ce_3))|\le \Gamma\rho\,e^{-a/2}$ there. Consequently, for every $C_0,\eta>0$ and all large $\tau_0$, there is a family of solutions of (2.2) on $[-\tau_0/2,0)$, regular at the light cone, with $w=1+\delta$ and parameters $|\delta|,|c_1|\le C_0\mu$, such that at $s=-\tau_0/2$
$$
|\alpha-K\delta|\le\eta\mu,\qquad |p-(c_1+\kappa\delta)|\le\eta\mu,
$$
and the values there depend continuously on $(\delta,c_1)$.

The estimate is the backward Gronwall inequality applied to the difference. With $\rho$ of order $\mu=e^{-\tau_0/2}$ and $e^{a/2}=e^{-\tau_0/4}$ at the matching point, the relative error is of order $e^{-\tau_0/4}$.

**Lemma 7.2** (`Fwd.shadow_estimate`, `Fwd.forward`). Let $(G_{\rm in},q_{\rm in})$ be the inner orbit continued from the solution of Lemma 3.1 at $e=\delta=0$. For $\sigma_1\ge0$ and small $\Sigma=e\,e^{3\sigma_1}+|\delta|e^{\sigma_1/2}$, a solution of the system in inner variables that starts at $\sigma_0$ within $e+|\delta|$ of the inner orbit exists on $[\sigma_0,\sigma_1]$ and satisfies $e^{\sigma_1}N(X-G_{\rm in},q-q_{\rm in})\le C\Sigma$ and $|P|\le Ce^{\sigma_1/2}$. Consequently, for every $C_0,\eta>0$ and all large $\tau_0$, there is a family of solutions of (2.2) on $(-\infty,-\tau_0/2]$, regular at the center, with core size $e^{-\tau}$, $|\tau-\tau_0|\le1$, $w=1+\delta$ and $|\delta|\le C_0\mu$, such that at $s=-\tau_0/2$
$$
|\alpha-C_{\rm in}e^{\lambda\tau}|\le\eta\mu,\qquad |p|\le\eta\mu,
$$
with continuous dependence on $(\tau,\delta)$.

The estimate is a bootstrap on the weighted energy `Fwd.wE`. Continuation with continuous dependence uses the global flow of a Lipschitz extension of the vector field (`Fwd.exists_isFlowOn`, `Fwd.exists_extension`).

**Closing the shooting** (`Fwd.matching`). Choose a large $\tau_0$ for which $C_{\rm in}e^{\lambda\tau_0}=uK$ with $u=|C_{\rm in}/K|\mu$ (`Fwd.exists_phase`). Parametrize $\tau=\tau_0+a$, $\delta=u(1+b)$, $c_1=u\theta$ over the box $|a|\le1/5$, $|b|\le1/2$, $|\theta|\le\tfrac32|\kappa|+1$, and put
$$
\mathcal D=\frac{\alpha_b-\alpha_f}{uK}=(1+b)-e^{\lambda a}+\mathcal R_1,\qquad \mathcal G=\frac{p_b-p_f}{u}=\theta+\kappa(1+b)+\mathcal R_2.
$$
The tolerance $\eta$ is chosen so that $|\mathcal R_1|\le1/10$ and $|\mathcal R_2|\le1/2$. Then the components of $(-\operatorname{Im}\mathcal D,\operatorname{Re}\mathcal D,\mathcal G)$ have opposite signs on opposite faces of the box. The Poincaré–Miranda theorem (`Fwd.miranda`), derived from Brouwer's fixed point theorem in the TauCeti library, gives a common zero (`Fwd.exists_match_zero`). There the two solutions have the same $(G,q,p)$ (`Fwd.eq_of_amp_eq`) and glue to one solution of (2.2) on $(0,1)$ that is regular at both ends (`Fwd.matched_of_glue`).

### Smoothness of the profile

Names are in `Frame`. The matched solution is only known to be differentiable and to have the right limits. In the variable $z^2$, called $s$ in `Endpoints.lean` and `Regularity.lean`, the triple $(A,B,C)=(G/z,q/z^2,p/z^2)$ satisfies a system whose first equation is regular and whose other two are singular at $z^2=0$ and $z^2=1$ (`nA`, `nB`, `nC`). Near either endpoint, with $x$ the distance to it, this is a quadratic system $(1-x)xV'=F(x,V)$ (`QS`).

- At the center the equilibria are $(a,(a^2-w)/3,-(w+1)a/3)$ and the linearization has eigenvalues $0$ and $-3/2$. At the cone they are $(G_1,(1+w)/2,c_1)$ with $w=G_1^2-2G_1c_1$, and the eigenvalues are $0$ and $\pm iG_1$.
- The solver of Section 4 gives an analytic solution through each such equilibrium (`exists_ssol`, `exists_cen`, `exists_con`).
- Two solutions approaching the same equilibrium at a linear rate coincide (`QS.unique`, `cen_unique`, `con_unique`). In suitable coordinates the linear part does not increase a quadratic energy of the difference, so that energy satisfies $E'\le CE$ and vanishes (`energy_zero`). At the center the linear rate follows from convergence alone (`cen_rate`).

Thus the matched solution coincides near each end with an analytic solution (`center_piece`, `cone_piece`), and the one at the cone continues beyond $z=1$. Gluing the three pieces gives a $C^\infty$ curve solving the system on $[0,1+\eta]$ (`exists_curve`). With $y=\exp\int_0^{z^2}B/2$ (`yv`), the profile $g=(A/w+i)\,y$ solves the profile equation (`regularity`).

## 8. The Cauchy problem

### The covariant system

For a radial solution put $D_\pm=\partial_t\pm\partial_r$, $a=rD_+Z/Y$ and $b=rD_-Z/Y$. Then (1.1) becomes
$$
D_-a=\frac{-b-i(\operatorname{Re}b)a}r,\qquad D_+b=\frac{a-i(\operatorname{Re}a)b}r,\qquad D_+Z=\frac{Ya}r
$$
(`Frame.covN`). The quadratic terms only rotate $a$ and $b$, so $|a|$ and $|b|$ grow at most linearly, as in the estimates of [CTZ93]. The relation $D_-Z=Yb/r$ is a constraint. Its defect (`Frame.defect`) satisfies a linear homogeneous equation along outgoing characteristics, so if it vanishes and $Y>0$ at one point of such a characteristic, both properties persist along it (`Frame.propagate`). Where the constraint holds, $Z$ solves the radial wave map equation (`Frame.radialEq_of_cov`), and conversely (`Frame.cov_of_radialEq`).

### A global solver

Names are in `Fwd`. `covSolver` proves `Frame.CovSolver`: if $1/r$ is replaced by a smooth compactly supported coefficient, a smooth compactly supported source is added and the data are smooth and compactly supported, the system has a global smooth solution on the plane, and this solution agrees with any other smooth solution of the same problem in a backward dependence triangle.

For semilinear transport systems in $1+1$ dimensions with a globally Lipschitz right side supported in a bounded time interval, mild solutions are obtained by contraction in an exponentially weighted norm (`LipField.exists_mild`). The same weighted estimate gives stability (`stab`) and uniqueness on dependence domains (`mild_unique`). The spatial derivative of a mild solution solves the linearized system (`Mild.exists_xderiv`), and iterating on the augmented system gives smoothness (`Mild.smooth`). Because the quadratic terms are rotations, an energy bound (`energy_bound`) controls $a$ and $b$, and then $Z$, uniformly over cutoffs of the right side (`CovHyp.apriori`). The mild solution for a right side cut off beyond that bound never reaches the cutoff (`CovHyp.exists_mild`).

### The modified Cauchy problem

Names are in `Frame`. The profile is extended smoothly and used up to $z=1+10\epsilon$ with $\epsilon=\min(\eta,1)/40$ (`Prof`, `exists_prof`). Let $k_j=1+j\epsilon$. The evolution starts at $t=-2$ and is solved separately on a sequence of horizons, the $n$-th of which is used up to time $-e_n$ with $e_n=1/(n+2)$ (`Hor`, `hor`).

A reference field (`Hor.R`) equals the self-similar solution for $z\le k_8$ and is blended to the constant $i$ further out. The coefficient $1/r$ is switched on between $k_1$ and $k_2$ (`Hor.chi`), and a source that makes the reference field an exact solution is switched off between $k_2$ and $k_3$ (`Hor.theta`, `Hor.src`). Beyond $k_3$ the equations are the true ones, and the reference field solves the modified system inside $k_6$. At $t=-2$ the data equal the reference field for $r\le3$ and are blended to the constant $i$ at rest on $[3,4]$, with $a$ chosen so that the constraint holds.

By local uniqueness the solution equals the reference field inside the cone $k_6$ (`Sol.agree`) and equals $i$ for $r-t>6$ (`Sol.far`). Every outgoing characteristic in the region $z\ge k_4$ enters it from the initial line or from the cone $k_4$, where the constraint holds, so the solution is a wave map there (`Sol.valid`). Solutions on different horizons agree on their overlap (`Sol.compat`) and glue to one exterior field (`reduction`, `IsExterior`) on $\{-3/2<t<0,\ r>k_4(-t)\}$ that is self-similar for $r<k_5(-t)$ and equal to $i$ for $r-t>6$.

### Assembly and uniqueness

`Frame.assembly` takes the self-similar field, written as a function of $(t,|x|^2)$ so that it is smooth on the axis (`Frame.lift`, `Frame.Jet2.eqn`), and switches to the exterior field inside the overlap. The Cauchy data are the values and time derivative of this field at $t=-1$. At the origin $|\partial_tZ|_h=g_0/(-t)$ with $g_0=w|f(0)|/\operatorname{Im}f(0)$. A smooth extension beyond $t=0$ would have bounded speed at the origin on a compact time interval reaching $0$, which is impossible (`Frame.no_extension`).

`WaveUniq.unique` shows that two smooth wave maps on $[-1,T)\times\mathbb R^3$ with the same Cauchy data agree. Their difference $u$ solves $\partial_t^2u-\Delta u=\mathcal N$, where on each compact cylinder $|\mathcal N|\le C(|u|+|\partial u|)$. The energy
$$
E(t)=\int\psi\big((A-t)^2-|x-c|^2\big)\big(|u|^2+|\partial_tu|^2+|\nabla u|^2\big)\,dx,\qquad \psi(\varsigma)=(\max\{\varsigma,0\})^2,
$$
satisfies $E'\le(2+L)E$, because the flux through the shrinking boundary has a sign. Since $E(-1)=0$, the energy stays zero. `WaveUniq.agree` applies this on the common interval of existence, and `WaveUniq.no_wave_map_beyond` combines it with `Frame.no_extension`.

## 9. Results proved only on paper

The following statements come from the written proof on which the formalization is based. They are not checked in Lean.

**Theorem 2.** There are constants $\tau_*\in\mathbb R$, $C_*>0$ and $n_0$ such that for every integer $n\ge n_0$ there exist $w_n>0$, $\varepsilon_n>0$, $\eta_n>0$ and a real analytic map $f_n:[0,1+\eta_n)\to\mathbb H^2$, even at $0$, with $f_n(0)=1+i\varepsilon_n$ (the normalization of [AH20]), for which (1.2) solves (1.1) on $\{t<0,\ r<(1+\eta_n)(-t)\}$. As $n\to\infty$,
$$
\log\frac1{\varepsilon_n}=\tau_*+\frac{n\pi}\omega+o(1),\qquad w_n-1=(-1)^nC_*\,e^{-n\pi/(2\omega)}\,(1+o(1)).
$$
In particular the $w_n$ are pairwise distinct for large $n$. The written proof carries out the shooting of Section 7 around every $\tau_n=\tau_*+n\pi/\omega$ with $n$ large, using coordinates relative to a Frobenius basis of the linear equation. The remainders in $\mathcal D$ and $\mathcal G$ tend to zero, which forces $a,b\to0$ at any zero in the box. Consecutive boxes allow disjoint ranges of $|w_n-1|$. Analyticity on the whole interval follows because (2.1) is analytic and regular on $(0,1)$. The same exponent and the same kind of accumulation occur for corotational wave maps into $S^3$ [Biz00].

**Corollary 3.** (i) For every $d\ge3$ and $m\ge2$ there are smooth Cauchy data on $\mathbb R^d$, constant outside a ball, whose wave map into hyperbolic space $\mathbb H^m$ has finite maximal smooth lifespan. For $d>3$ this is obtained by lifting the three-dimensional solution: for $(x',x'')\in\mathbb R^3\times\mathbb R^{d-3}$ the map $(t,x',x'')\mapsto(-t)^wf(|x'|/(-t))$ solves (1.1) on $\{|x'|\le-t\}$, and data that agree with it on the unit ball and are trivial outside a larger ball have lifespan ending no later than $t=0$, by local well-posedness and uniqueness in the backward cone. Lifting was used for the same purpose in [CST98, Section 3]. It gives no radial profile for $d>3$. A wave map into a totally geodesic $\mathbb H^2\subset\mathbb H^m$ is a wave map into $\mathbb H^m$. (ii) The same holds with $\mathbb H^m$ replaced by any quotient $\Gamma\backslash\mathbb H^m$ by a discrete torsion-free group of isometries, in particular by any closed hyperbolic manifold. One composes the data and the solution with the covering map and uses local existence and uniqueness in domains of dependence for smooth wave maps into a Riemannian manifold.

**Corollary 4.** For every $\epsilon>0$ there are data of the kind in Theorem 1 with energy $\tfrac12\int(|\partial_tZ|_h^2+|\nabla Z|_h^2)\,dx$ below $\epsilon$. For $\vartheta>0$ the rescaled solution $Z(t/\vartheta,x/\vartheta)$ has $\vartheta$ times the energy of $Z$. Its data are given at $t=-\vartheta$, so its lifespan is $\vartheta$. The critical norm $\dot H^{3/2}$ is invariant under this rescaling, in agreement with the small-data result of [Kri03].
