# Structure of the proof

This note describes the Lean proof in `WaveKinetic/` and `Solution.lean`. Names in code font are Lean declarations. The definitions and the main theorem live in the namespace `WaveKinetic`. The other names live in its subnamespaces `Frame`, `Ramp` and `Laws`. Citation keys refer to [README.md](README.md#references), and section and theorem numbers of cited papers refer to their arXiv versions.

The numbering of theorems, lemmas and formulas is that of the written proof on which the formalization is based, and the comments in the Lean code use it. Statements proved only on paper are collected in Section 6, so some numbers are skipped before it. Sections 1–5 describe what is proved in Lean.

## 1. Statement and plan

### Setting

We consider the isotropic four-wave kinetic equation in the weak formulation with interacting condensate of [EV15]. The variable $x$ is the frequency $|k|^2$ and $g$ is a nonnegative Radon measure on $[0,\infty)$, represented as a Borel measure on $\mathbb R$ with no mass below $0$ and finite mass on bounded sets (`IsRadon`).

For a test function $\varphi$ and $x,y,z>0$, the kernel $\mathcal K[\varphi](x,y,z)$ is the average over the six permutations $(p,q,s)$ of $(x,y,z)$ of
$$
\frac{\min\{\sqrt p,\sqrt q,\sqrt s,\sqrt{(p+q-s)_+}\}}{\sqrt{pqs}}\bigl(\varphi(p+q-s)+\varphi(s)-\varphi(p)-\varphi(q)\bigr). \tag{1.2}
$$
This is `term` and `permKernel`. The kernel used in the statement, `kernel`, is the ordered formula (2.1) below, which is defined on the closed octant. We write $\langle g^{\otimes3},\mathcal K[\varphi]\rangle$ for the triple integral (`collision`).

Put $W_g(r)=\int(r-x)_+\,dg(x)$, $P_g(r)=W_g(r)/r$ and $N_g(r)=g([0,r])$ (`W`, `P`, `N`). For $1/2<\rho<1$ let $\beta=1/(2\rho-1)$ and $\gamma=(1-\rho)\beta$ (`beta`, `gamma`). The bound $\|g\|_\rho=\sup_{r\ge1}r^{\rho-2}W_g(r)\le A$ is stated pointwise (`NormLE`), and $g\in\mathcal X_\rho$ if it holds for some $A$ (`InX`). The scale is $\Lambda(t)=(A^2t)^\beta$ (`Lam`).

A weak solution in $\mathcal X_\rho$ on $I$ (`IsWeakSolution`) is a curve $t\mapsto g_t\in\mathcal X_\rho$ that is vaguely continuous, has bounded norm on compact subintervals, and satisfies
$$
\int\varphi\,dg_t-\int\varphi\,dg_s=\int_s^t\langle g_\tau^{\otimes3},\mathcal K[\varphi]\rangle\,d\tau \tag{1.4}
$$
for $s<t$ in $I$ and every $C^2$ function $\varphi$ vanishing near infinity (`IsTest`). The definition does not assume that the integrals converge. Absolute convergence of the triple integral for every $g\in\mathcal X_\rho$ is proved in `Frame.integrable_collision`, and integrability in time in `Ramp.Window.integrable_time`. We write $W(t,r)=W_{g_t}(r)$ and likewise for $P$ and $N$.

### Results

The theorem `global_existence_scaling_profiles` asserts `KernelSpec` and, for every $1/2<\rho<1$, the three statements `Existence`, `Scaling` and `Profiles`.

`KernelSpec` says that for every test function `kernel` agrees with (1.2) on the open octant and is continuous on the closed octant.

**Theorem 1.2** (`Existence`). Every $g_0\in\mathcal X_\rho$ starts a weak solution on $[0,\infty)$. There is $C>0$, depending only on $\rho$, such that every weak solution on $[0,\infty)$ with $\|g_0\|_\rho\le A$ satisfies for all $t\ge0$
$$
0\le W(t,r)-W(0,r)\le CA^3t\,r^{3-3\rho}\qquad\text{for } r\ge\max\{1,(CA^2t)^\beta\}, \tag{1.5}
$$
$$
N(t,r)\le CA\max\{r,1,\Lambda(t)\}^{1-\rho}\qquad\text{for } r>0. \tag{1.6}
$$

**Theorem 1.3** (`Scaling`). For $0<\kappa\le1$ there are $c,C,\Lambda_*>0$ depending only on $\rho$ and $\kappa$ with the following property. Let $g$ be a weak solution on $[0,\infty)$ with $\kappa Ar^{2-\rho}\le W(0,r)\le Ar^{2-\rho}$ for all $r\ge1$, and let $t>0$ with $\Lambda=\Lambda(t)\ge\Lambda_*$.

- (i) $cA\Lambda^{1-\rho}\le P(t,8)\le N(t,8)\le CA\Lambda^{1-\rho}$.
- (ii) The set $\{r\ge1:W(t,r)\ge2W(0,r)\}\cup\{1\}$ is bounded above, and its supremum $R(t)$ (`front`) satisfies $c\Lambda\le R(t)\le C\Lambda$.

A self-similar profile (`IsProfile`) is $\Phi\in\mathcal X_\rho$ whose evolution $\int\psi\,dg_t=t^\gamma\int\psi(t^\beta x)\,d\Phi(x)$ (`selfSimilar`) is a weak solution on $(0,\infty)$.

**Theorem 1.4** (`Profiles`).

- (i) There are a profile $\Phi$ and $B,r_0>0$ with $r^{2-\rho}\le W_\Phi(r)$ for all $r>0$ and $W_\Phi(r)\le r^{2-\rho}+Br^{3-3\rho}$ for all $r\ge r_0$.
- (ii) Every nonzero profile $\Phi$ is absolutely continuous with respect to Lebesgue measure on $(0,\infty)$ and satisfies $\Phi(\{0\})>0$.

### Plan

Everything is expressed through $W$ and its time derivative, the drift $D_g(r)=\langle g^{\otimes3},k_r\rangle$ (`Frame.D`), where $k_r=\mathcal K[(r-\cdot)_+]$ (`Frame.kr`). A solution in ramp form (`Frame.RampSol`) has $D(\cdot,r)$ continuous and satisfies
$$
W(t,r)-W(s,r)=\int_s^tD(\tau,r)\,d\tau\qquad\text{for } s<t \text{ in } I,\ r>0. \tag{2.4}
$$
Convergence of measures is phrased as pointwise convergence of $W$ (`Frame.WTendsto`).

`Interface.lean` states the intermediate results as propositions. `Frame.main` in `Main.lean` combines their proofs: `Frame.kernelC` for the kernel, `Ramp.rampC` to pass between weak and ramp solutions, `Frame.existC` and `Laws.aprioriC` for Theorem 1.2, `Laws.scalingC` for Theorem 1.3, and `Frame.profExistC` and `Laws.structC` for Theorem 1.4.

| Module | Content | Section |
|---|---|---|
| `Defs.lean` | The definitions of `Challenge.lean` | 1 |
| `Interface.lean` | Ramp form and intermediate statements | 1 |
| `Kernel.lean` | Pointwise bounds on the kernel | 2 |
| `Drift.lean` | Upper and lower bounds on $D$ | 2 |
| `TestFunctions.lean` | Test functions as superpositions of ramps; `KernelSpec` | 2 |
| `RampForm.lean` | Continuity and variation of $D$; equivalence of weak and ramp solutions | 2 |
| `Apriori.lean` | Bootstrap and a priori bounds | 3 |
| `Lattice.lean` | Lattice collision operator and Euler scheme | 3 |
| `Existence.lean` | Tail of $D$, compactness, global existence | 2, 3 |
| `Budget.lean` | Self-similar scaling, shell budgets, abstract scaling laws | 4, 5 |
| `Scaling.lean` | Scaling laws; structure of profiles | 4, 5 |
| `Barriers.lean` | Discrete transport, barriers, invariant polytope | 5 |
| `FixedPoint.lean` | Stationary discrete profiles | 5 |
| `ProfileLimit.lean` | Profile identity and limit of discrete profiles | 5 |
| `Main.lean` | Assembly | 1 |
| `Sanity.lean` | Checks on the definitions | 1 |

`Sanity.lean` evaluates the exponents, $W$, $P$ and $N$ on a two-atom measure, the kernel on $\varphi(x)=x^2$, the front and the self-similar evolution on explicit examples, and shows that a constant curve with nonzero collision integral is no weak solution.

## 2. The ramp transform

### The kernel

For a triple $(x,y,z)$ let $a\le b\le c$ be its increasing rearrangement, $d=b-a$, $l=c-b$ and $e=a+b-c$. For $b>0$,
$$
\mathcal K[\varphi]=\frac13\Bigl[\frac{\varphi(c+d)+\varphi(c-d)-2\varphi(c)}{\sqrt{bc}}+\sqrt{\frac{e_+}{abc}}\bigl(\varphi(c)+\varphi(e)-\varphi(a)-\varphi(b)\bigr)\Bigr], \tag{2.1}
$$
where the second term is $0$ if $e\le0$, and $\mathcal K[\varphi]=0$ if $b=0$ (`sortedKernel`, `Ramp.Ks`). `Ramp.Kperm_eq_K` identifies (2.1) with (1.2) inside the octant. This is the ordered form of [EV15, Lemma 2.23].

For the ramp $\varphi=(r-\cdot)_+$ the two differences are $T_r=(d-|r-c|)_+$ and $\Pi_r=\min\{r-e,l,c-r\}_+$ (`Ramp.tent`, `Ramp.trap`), so
$$
k_r=\frac13\Bigl[\frac{T_r}{\sqrt{bc}}+\sqrt{\frac{e_+}{abc}}\,\Pi_r\Bigr] \tag{2.2}
$$
(`Ramp.ks`, `Ramp.Ks_ramp`). Let $\theta_S(x)=\min\{1,\sqrt{S/x}\}$ (`Ramp.theta`).

**Lemma 2.1.** Let $r>0$.

- (i) $0\le k_r\le1$ (`Ramp.ks_le_one`), and $k_r=0$ if $2c\le r$ (`Ramp.ks_eq_zero`).
- (ii) If $c\ge2r$, then $k_r\le(r/c)\,\theta_r(a)$ when $c<2b$ and $k_r=0$ otherwise (`Ramp.ks_far`).
- (iii) If $a\le r/4$ and $r\le b\le c\le\frac54r$, then $k_r\ge2/15$ (`Ramp.ks_lower`). Summing over the three disjoint boxes in which one coordinate lies in $[0,r/4]$ and two in $[r,5r/4)$ gives $\frac25N_g(r/4)\,g([r,5r/4))^2\le D_g(r)$ (`Ramp.lowerC`).

Parts (i) and (ii) combine into the separable bound $k_r\le\theta_{2r}(x)\theta_{2r}(y)\theta_{2r}(z)$ (`Ramp.ks_le_theta`).

**Lemma 2.2.** The functions $T_r$ and $\Pi_r$ are $1$-Lipschitz in $r$ and vanish outside $(c-d,c+d)$ and $(e,c)$. Hence $|k_v-k_u|$ is at most the weighted overlap of $[u,v]$ with these intervals (`Ramp.abs_ks_sub_le`). For $0\le u\le v\le R$ this overlap is at most $2$ if $c<2R$, at most $(R/c)\theta_R(a)$ if $c\ge2R$ and $c<2b$, and $0$ otherwise (`Ramp.var_le`). In particular it is at most $2\,\theta_{2R}(a)\theta_{2R}(b)\theta_{2R}(c)$ (`Ramp.var_le_theta`).

### Bounds on the drift

**Lemma 2.3.** Let $g$ be a Radon measure.

- (i) If $\|g\|_\rho\le A$, $T\ge\max\{1,r\}$ and $r>0$, the contribution to $D_g(r)$ of triples with $c\ge2T$ is at most $3\,B_1B_2^2$, where $B_1$ bounds $\int\theta_r\,dg$ and $B_2=c_\theta A\sqrt r\,T^{1/2-\rho}$ bounds $\int_{x\ge T}\sqrt{r/x}\,dg$ (`Ramp.tail_le`, `Ramp.btw`). The bound tends to $0$ as $T\to\infty$, uniformly over such $g$ (`Ramp.tailC`).
- (ii) There is $C_0=C_0(\rho)$ such that if $W_g(q)\le Aq^{2-\rho}$ for all $q\ge Q>0$, then $D_g(r)\le C_0A^3r^{3-3\rho}$ for all $r\ge Q$ (`Ramp.upperC`).

For (ii), the separable bound gives $D_g(r)\le(\int\theta_{2r}\,dg)^3$ (`Ramp.D_le_of_theta`). The weight $\theta_S$ is dominated by the superposition of ramps $\int_S^\infty2\sqrt S\,q^{-5/2}(q-x)_+\,dq$ (`Ramp.wt`, `Ramp.theta_le_wt`). Integrating against $g$ and using Tonelli,
$$
\int\theta_S\,dg\le2\sqrt S\int_S^\infty q^{-5/2}W_g(q)\,dq\le c_\theta AS^{1-\rho},\qquad c_\theta=\frac2{\rho-1/2}
$$
(`Ramp.lintegral_theta_le`). This is where $\rho>1/2$ enters. Taking $S=2r$ gives $C_0=(c_\theta2^{1-\rho})^3$. For (i), Lemma 2.1(ii) shows that for $c\ge2T\ge2r$ two coordinates are at least $T$, which gives the separable majorant `Ramp.tmaj`.

For $g\in\mathcal X_\rho$ and $S<1$ the same estimate applies with the amplitude $AS^{\rho-2}$ (`Ramp.bθ`).

### Test functions and the ramp identity

Every test function is a superposition of ramps, $\varphi(x)=\int_0^R(u-x)_+\varphi''(u)\,du$ for $x\ge0$ (`Ramp.IsMix`, `Ramp.exists_isMix`). Consequently $\int\varphi\,dg=\int_0^RW_g(u)\varphi''(u)\,du$ (`Ramp.integral_mix`) and
$$
\mathcal K[\varphi]=\int_0^Rk_u\,\varphi''(u)\,du \tag{2.3}
$$
(`Ramp.kernel_mix`). The kernel $k_r$ is continuous on the closed octant, because near the singularities of the weights each term is dominated by a continuous function that vanishes there (`Ramp.continuousOn_k`). Continuity of $\mathcal K[\varphi]$ follows from (2.3) by dominated convergence (`Frame.kernelC`).

**Lemma 2.4.** Let $g\in\mathcal X_\rho$.

- (i) $D_g$ is finite, nonnegative and continuous on $(0,\infty)$ (`Ramp.finC`), and $\langle g^{\otimes3},\mathcal K[\varphi]\rangle=\int_0^RD_g(u)\varphi''(u)\,du$ with absolute convergence (`Ramp.collision_mix`, `Frame.integrable_collision`). On each $[r_1,r_2]\subset(0,\infty)$ there is an integrable $h\ge0$ with $|D_g(v)-D_g(u)|\le\int_u^vh$ for $r_1\le u\le v\le r_2$ (`Ramp.domC`).
- (ii) If $W_{g_j}\to W_g$ pointwise and the norms of the $g_j$ are uniformly bounded, then $D_{g_j}(r)\to D_g(r)$ (`Ramp.dcontC`).
- (iii) On $I=[0,\infty)$ and on $I=(0,\infty)$, weak solutions and solutions in ramp form coincide (`Ramp.rampC`).

In (i), $h$ integrates over $g^{\otimes3}$ the slope majorant `Ramp.slope` of Lemma 2.2. In (ii), hat functions built from differences of ramps (`Ramp.hat`) have integrals that converge. Their tensor products interpolate $k_r$ on a large cube (`Ramp.interp`), and the error, including the tail from Lemma 2.3(i), is uniformly small (`Ramp.D_approx`). The same interpolation gives vague convergence (`Ramp.tendsto_cc`).

For (iii), Fubini in time and radius (`Ramp.Window.swap`) turns (2.4) into (1.4) (`Ramp.weak_of_rampSol`). Conversely, apply (1.4) to the test function whose second derivative is a triangular bump of unit mass on $[r,r+\varepsilon]$ (`Ramp.bump`, `Ramp.test`). Letting $\varepsilon\to0$ gives (2.4), since both sides are continuous in $r$ (`Ramp.eq_of_bump`, `Ramp.rampSol_of_weak`).

## 3. A priori bounds and global existence

**Lemma 3.1.** Let $C_1=\max\{1,27C_0\}$ (`Laws.bootK`). Suppose that on $[0,T]$ the norms of $g_t$ are bounded, $\|g_0\|_\rho\le A$, and $0\le W(t,r)-W(s,r)\le\int_s^tD_{\tilde g_\tau}(r)\,d\tau$ for $r\ge1$, where $W_{\tilde g_\tau}\le W(\tau,\cdot)$. Then (1.5) and (1.6) hold on $[0,T]$ with a constant depending only on $\rho$ (`Laws.bootC`).

The auxiliary curve $\tilde g$ accommodates the Euler scheme below. `Laws.mkDrift` reduces the hypotheses to an abstract statement about $W$ (`Laws.Drift`): if $W\le Ur^{2-\rho}$ beyond $Q\ge1$ on $[s,t]$, then $W(t,r)-W(s,r)\le C_0U^3(t-s)r^{3-3\rho}$ there.

In `Laws.bootstrap`, put $Q=\max\{1,(C_1A^2T)^\beta\}$, so that $C_1A^2T\le Q^{2\rho-1}$. As long as $W\le3Ar^{2-\rho}$ for $r\ge Q$, the drift is at most $C_1A^3t\,r^{3-3\rho}\le Ar^{2-\rho}$, and therefore $W\le2Ar^{2-\rho}$. With $M$ a bound on the norms, a step of length $\delta=A/(C_0M^3+1)$ adds at most $Ar^{2-\rho}$, so the bound $3A$ extends by $\delta$. Induction over these steps reaches $T$. `Laws.bootstrap'` includes $A=0$.

For (1.6), $W(T,2q)\le2A(2q)^{2-\rho}$ for $q\ge Q$ and $N(T,r)\le N(T,q)\le W(T,2q)/q$ for $r\le q$, which gives the constant $8C_1^\gamma$ (`Laws.mass_le`, `Laws.massC`). The common constant in Theorem 1.2 is the larger of the two (`Laws.tailC'`). `Laws.aprioriC` applies this to ramp solutions.

### The lattice approximation

On the sites $x_i=ih$, $0\le i\le n$, a vector $m\ge0$ defines the measure $\sum_im_i\delta_{x_i}$ (`Frame.lat`). The operator `Frame.Q` is the collision operator on this lattice, with all triples having $2c>n$ dropped (`Frame.ev`). It conserves mass (`Frame.mass_Q`), its drift `Frame.QL` lies in $[0,D]$ (`Frame.QL_le`), the truncation error is carried by triples with $c>nh/2$ (`Frame.D_sub_QL_le`), and $Q_i(m)\ge-(3M^2/h)m_i$ for total mass $M$ (`Frame.Q_ge`).

`Frame.Sch` is the explicit Euler scheme $m\mapsto m+\delta Q(m)$. It stays nonnegative and conserves mass when $3\delta M^2/h\le1$ (`Frame.adv_ok`). The linear interpolation between steps (`Frame.Sch.g`) satisfies (2.4) with the truncated drift at the left node, whose measure is `Frame.Sch.gd`. The initial measure is moved up to the next site and cut off at $nh$ (`Frame.disc`), which does not increase $W$ (`Frame.W_disc_le`).

### Passage to the limit

The $j$-th scheme has $h=1/(j+1)$, length $j+1$ and $\delta=h/(1+3M^2/h)$ (`Frame.sch`). Lemma 3.1, applied with $A+1$, bounds the norms uniformly in $j$ on each $[0,T]$ (`Frame.sch_bound`, `Frame.exists_approx`).

Compactness is obtained from distribution functions. If $N_{g_j}$ converges at every rational, the right limit of the resulting monotone function defines a measure $g$ with $W_{g_j}\to W_g$ (`Frame.exists_limit_of_rat`, `Frame.compactC`, `Frame.exists_limit`). For the schemes, a diagonal extraction makes $N$ converge at all rational pairs of time and radius, and the uniform Lipschitz bound in time extends convergence of $W$ to all $t\ge0$ (`Frame.Approx.extract_time`). `Frame.Approx.limit` builds the limit curve and passes to the limit in (2.4) by Lemma 2.4(ii) and dominated convergence. This proves `Frame.existC`.

## 4. The scaling laws

For $r\ge4$ put $c_r=\frac25P(0,r/4)$ (`Laws.rate`). Since $N(s,r/4)\ge P(0,r/4)$, Lemma 2.1(iii) shows that $\tilde m(s,r)=\sqrt{D(s,r)/c_r}$ (`Laws.maj`) dominates the shell mass $g_s([r,5r/4))$. It is continuous in $s$ and spends the budget $c_r\int_a^b\tilde m(s,r)^2\,ds=W(b,r)-W(a,r)$. `Laws.Evol` collects what is needed from a solution, including $P(s,R)\le2P(s,8)+\sum_j\tilde m(s,r_j)$ for the shells starting at $r_j=4(5/4)^j$ (`Laws.shl`) that cover $[4,R)$.

**Lemma 4.1.** Let $R\ge8$. If $320\,G^2R^{2\rho-1}<\kappa^2A^2t$, where $G=G(\rho)$ is a geometric constant, then $P(t,8)\ge\frac14\kappa AR^{1-\rho}$ (`Laws.concentration`).

The core is a doubling argument (`Laws.exists_le_half`). Let $F$ be nondecreasing on $[0,\tau]$ with $F(0)>0$, let $B(b)-B(a)\le SF(b)$, and suppose $X\ge c$ on $[a,b]$ implies $c^2(b-a)\le S(B(b)-B(a))$. If $16S^2<F(0)\tau$, then $X(s)\le F(s)/2$ for some $s$. Otherwise any interval on which $F$ at most doubles has length at most $8S^2/F(a)$. Each doubling halves this length, so by induction $(\tau-a)F(a)\le16S^2$. This handles a budget that grows in time, for every $\rho\in(1/2,1)$. Summing budgets over shells is adapted from [KV15, Section 3.2].

Weighted Cauchy–Schwarz combines shells with $\int_a^bm_i^2\le w_i^2(f_i(b)-f_i(a))$ and $f_i(b)-f_i(a)\le F(b)$, taking $S=\sum_iw_i$ (`Laws.exists_sum_le_half`). In `Laws.concentration`, $F=P(\cdot,R)$, $f_j=P(\cdot,r_j)$, $w_j=\sqrt{10/(\kappa A)}\,r_j^{\rho/2}$ and $\tau=t/2$, so $S=O(R^{\rho/2}/\sqrt A)$ while $F(0)\ge\kappa AR^{1-\rho}$. At the selected time $2P(s,8)\ge F(s)/2$.

*Proof of Theorem 1.3* (`Laws.scaling_laws`, `Laws.scalingC`). Choose $\eta\in(0,1]$ small and $R=\eta\Lambda$. Then (i) holds with lower constant $c_0=\frac14\kappa\eta^{1-\rho}$, and the upper bound is (1.6). For (ii), at $r=c_1\Lambda$ with $c_1$ small, $W(t,r)\ge rP(t,8)\ge2Ar^{2-\rho}\ge2W(0,r)$. Beyond a large multiple of $\Lambda$, (1.5) gives $W(t,r)-W(0,r)<\kappa Ar^{2-\rho}\le W(0,r)$.

## 5. Self-similar solutions

Along a self-similar evolution, $W(t,r)=t^{\gamma+\beta}W_\Phi(t^{-\beta}r)$ and $D(t,r)=t^{3\gamma}D_\Phi(t^{-\beta}r)$ (`Laws.ssC`). Dropping the subscript $\Phi$, the profile equation in ramp form is
$$
D(r)=\beta\bigl[(2-\rho)W(r)-rN(r)\bigr]. \tag{5.1}
$$

### 5.1 Construction

**Discrete transport.** Add to `Frame.Q` the upwind operator
$$
(\mathcal Tm)_i=-\gamma m_i-\beta i\,m_i+\beta(i+1)m_{i+1}\mathbf 1_{i<n}+\gamma\bar N\,\mathbf 1_{i=n} \tag{5.2}
$$
(`Laws.Tr`). With $W_k(m)=\sum_i(x_k-x_i)_+m_i$ and $(\mathcal Lw)_k=\beta[k(w_{k+1}-w_k)-(2-\rho)w_k]$ (`Laws.Lop`), one has $W_k(\mathcal Tm)=(\mathcal LW(m))_k$ for $k\le n$ (`Laws.wk_Tr`).

**Barriers.** Let $\ell_k=x_k^{2-\rho}$, $v_k=x_k^{3-3\rho}$, $u_k=\ell_k+Bv_k$ and $\bar N=(\ell_{n+1}-\ell_n)/h$ (`Laws.lb`, `Laws.vb`, `Laws.ub`, `Laws.Mb`), with $B=4\cdot8^3C_0$ and $r_0=\max\{1,B^\beta\}$ (`Laws.fixedC`). The mesh satisfies $16\beta h\le Br_0^{2-2\rho}$ (`Laws.Grid`). Convexity gives $(\mathcal L\ell)_k\ge0$ (`Laws.incr_ge`, `Laws.Grid.Lop_lb_nonneg`). The bound $k(x_{k+1}^p-x_k^p)\le(p+4/k)x_k^p$ (`Laws.incr_le`) and $\beta((3-3\rho)-(2-\rho))=-1$ give $(\mathcal Lu)_k+\frac B4v_k\le0$ for $x_k\ge r_0$ (`Laws.Grid.Lop_ub_le`).

**Lemma 5.2.** Let $\mathcal P$ be the set of $m\ge0$ with total mass $\bar N$, $W_k(m)\ge\ell_k$ for $k\le n$ and $W_k(m)\le u_k$ when $x_k\ge r_0$ (`Laws.InP`, `Laws.poly`). There is $m\in\mathcal P$ with $\mathcal Tm+Q(m)=0$ (`Laws.Grid.exists_stat`).

The set is compact and convex, and it contains the vector with $W(m)=\ell$ (`Laws.Grid.witness`). For $m\in\mathcal P$, $W(q)\le8q^{2-\rho}$ for $q\ge r_0$ (`Laws.Grid.growth`), so the drift at $x_k\ge r_0$ is at most $\frac B4v_k$. One Euler step of size $(3\bar N^2/h+\beta(n+2))^{-1}$ therefore maps $\mathcal P$ into itself (`Laws.srate`, `Laws.Grid.step_mem`). Brouwer's theorem, `TauCeti.brouwerFixedPoint_compactConvex_continuousOn` from the TauCeti library, gives a fixed point. The invariant-set strategy follows [EMR05, FL05, NV13, NTV16, KV16].

**Limit.** A fixed point satisfies the discrete form of (5.1), $D_k=\beta[(2-\rho)W_k-k(W_{k+1}-W_k)]$ (`Frame.FixedSol`). Along a sequence with $h\to0$ and $nh\to\infty$, `Frame.compactC` extracts a limit $\Phi$. Summing the discrete identity and passing to the limit (`Frame.Seq.tendsto_QL`, `Frame.Seq.profId`) yields
$$
vW(v)-uW(u)=\int_u^v\bigl((3-\rho)W(q)-\beta^{-1}D(q)\bigr)dq
$$
(`Frame.ProfId`). Hence $W$ is differentiable with $W'(u)=(2-\rho)W(u)/u-D(u)/(\beta u)$ (`Frame.deriv_W`, `Laws.dens`). Differentiating $W(t,r)$ along the evolution gives $D(t,r)$ (`Frame.deriv_ss`), so the evolution solves (2.4) (`Frame.rampSol_of_profId`, `Frame.profExistC`).

### 5.2 Structure of arbitrary profiles

Let $\Phi$ be a nonzero profile and $a(u)=u^{\rho-2}W(u)$ (`Laws.amp`). Differentiating (2.4) in time along the evolution gives
$$
a'(u)=-\beta^{-1}u^{\rho-3}D(u)\le0 \tag{5.4}
$$
(`Laws.hasDerivAt_amp`, `Laws.amp_anti`), and (5.1) holds at every $u>0$ (`Laws.N_eq_dens`).

**Absolute continuity.** On $[r_1,r_2]\subset(0,\infty)$, (5.1) and Lemma 2.4(i) dominate $\Phi((u,v])$ by the integral of a fixed integrable function (`Laws.ac_Ioc`). A measure dominated in this way on intervals is absolutely continuous (`Laws.ac_of_dominated`). Exhausting $(0,\infty)$ concludes (`Laws.ac_Ioi`).

**Positive amplitude.** For $q\ge r$, Lemma 2.3(ii) gives $D(q)\le C_0a(r)^3q^{3-3\rho}$, so $a(q)-C_0a(r)^3q^{1-2\rho}$ is nondecreasing. Choosing $r$ large, $a\ge a(r)/2>0$ everywhere (`Laws.exists_amp_lower`). Call this lower bound $A$.

**Condensate.** Since $rN(r)\ge W(r)$, (5.1) gives $D(r)\le\gamma W(r)$ (`Laws.D_le_gamma`). With Lemma 2.1(iii) and $N(r/4)\ge\frac A4r^{1-\rho}$, the shell mass at $r\le R$ is at most $K\sqrt{P(R)}\,r^{\rho/2}$. Summing over a geometric sequence, $\Phi((0,R))\le K'\sqrt{P(R)}\,R^{\rho/2}$ (`Laws.Ioo_le_of_shells`). If $\Phi(\{0\})=0$, then $P(R)\le\Phi((0,R))$, so $AR^{1-\rho}\le P(R)\le K'^2R^\rho$, which fails for small $R$ because $\rho>1/2$ (`Laws.atom_pos`). These arguments adapt [KV16, Section 4].

## 6. Results proved only on paper

The written proof contains the following further results. They are not formalized, and the Lean theorem does not depend on them. The arguments are sketched briefly.

**Theorem 1.3 (iii).** In the setting of Theorem 1.3, $\frac2t\int_{t/2}^tg_s([32,L))\,ds\le C\sqrt{L/t}$ for $32\le L\le\Lambda$. For $s\ge t/2$ and $r\ge32$, part (i) gives $N(s,r/4)\gtrsim A\Lambda^{1-\rho}$, and (1.6) gives $P(t,r)\lesssim A\Lambda^{1-\rho}$. Lemma 2.1(iii) then bounds $\int_{t/2}^tg_s([r,5r/4))^2\,ds$ by $Cr$, and one sums over shells.

**Theorem 1.4 (ii), finer statements.** For a nonzero profile, $a(r)=r^{\rho-2}W(r)$ is nonincreasing with limit $A_\infty>0$ at infinity. For $r\ge1$, $0\le W(r)-A_\infty r^{2-\rho}\le Cr^{3-3\rho}$ and $|N(r)-(2-\rho)A_\infty r^{1-\rho}|\le Cr^{2-3\rho}$. For $0<r\le1$, $\Phi((0,r])\le C\sqrt r$. Here $C$ depends on $\Phi$. Integrating (5.4) gives $0\le a(r)-A_\infty\le Ca(r)^3r^{1-2\rho}$. The bound near the origin uses $P(r/4)\ge\Phi(\{0\})>0$ in the shell estimate. Monotonicity of $a$ and a positive lower bound are used inside the Lean proof.

**Remark 1.6.** If $g$ is a weak solution and $\lambda,\sigma>0$, so is $\int\varphi\,d\tilde g_t=\lambda\int\varphi(x/\sigma)\,dg_{\lambda^2\sigma t}(x)$. If the bound on $W(0,r)$ holds only for $r\ge r_*$, the choice $\sigma=r_*$ reduces to $r\ge1$. For a profile $\Phi$, $\int\varphi\,d\tilde\Phi=\lambda\int\varphi(\lambda^2x)\,d\Phi(x)$ is again a profile.

**Remark 4.2.** If $\kappa Ar^{2-\rho}\le W(0,r)$ for all $r>0$, the proof of Theorem 1.3 with shells down to $\delta/2$ gives $P(t,\delta)\ge cA\Lambda^{1-\rho}$ uniformly in $\delta$, hence $g_t(\{0\})\ge cA\Lambda^{1-\rho}$ for all $t>0$. If moreover $\Lambda\ge1$, then $\frac2t\int_{t/2}^tg_s((0,L))\,ds\le C\sqrt{L/t}$ for $0<L\le\Lambda$.

**Lemma 5.1.** For $\Phi\in\mathcal X_\rho$, the self-similar evolution is a weak solution on $(0,\infty)$ if and only if
$$
\beta\int\bigl[(1-\rho)\varphi(x)+x\varphi'(x)\bigr]d\Phi(x)=\langle\Phi^{\otimes3},\mathcal K[\varphi]\rangle \tag{1.7}
$$
for all test functions. This follows by differentiating in $t$ and rescaling the kernel. Lean uses the first characterization and (5.1).

**Theorem 1.5.** Let $1<\rho<2$ and let $g$ be a vaguely continuous solution of (1.4) on $[0,\infty)$ with mass bounded on compact time intervals and initial mass $M$. Put $V(t,r)=\int\min\{x,r\}\,dg_t(x)$. Assume $P(0,r_c)\ge\mu$ and $\kappa Ar^{2-\rho}\le V(0,r)\le Ar^{2-\rho}$ for $r\ge r_*$, where $0<r_c\le r_*$, $\mu,A>0$ and $0<\kappa\le1$. With $\Lambda(t)=(\mu At)^{1/\rho}$ and constants depending only on $\rho$ and $\kappa$,
$$
V(t,r)\le4r_*M+CAr\,\Lambda(t)^{1-\rho}\ \ (r>0),\qquad V(t,r)\ge\tfrac\kappa4Ar^{2-\rho}\ \ (r\ge\max\{2r_*,C(MAt)^{1/\rho}\}). \tag{1.8}
$$
Hence the front $R_V(t)=\sup(\{r\ge r_*:V(t,r)<\frac\kappa4Ar^{2-\rho}\}\cup\{r_*\})$ satisfies $c\Lambda(t)\le R_V(t)\le C(MAt)^{1/\rho}$ for large $t$. No profiles are constructed in this range.

**Lemmas 6.1 and 6.2.** Write $\bar V(t,R)$ and $\bar D(t,R)$ for averages over $[R,2R]$. An averaged kernel bound gives $\bar D(t,R)\le180MR^{-2}V(t,R)^2$ when the mass is at most $M$. Consequently the mass is conserved, $V(t,r)-V(s,r)=-\int_s^tD(\tau,r)\,d\tau$, and
$$
\bar V(t,R)\ge\frac{\bar V(0,R)}{1+180MtR^{-2}\bar V(0,R)}. \tag{6.1}
$$
This variant of [EV15, Section 3.2] gives the lower bound in (1.8). The upper bound comes from shell budgets on $[4r_*,\Lambda)$ over $[t/2,t]$.

**Remark 6.3.** For a solution in the class of [EV15] with $M>0$ and the two-sided bound on $V(0,r)$ at large $r$, [EV15, Theorem 3.2] gives $P(t_0,r_c)\ge M/2$ for some $t_0$ and $r_c$. Theorem 1.5 applied from $t_0$ yields $R_V(t)\asymp t^{1/\rho}$.

**Remark 6.4.** If $E=\int x\,dg_0<\infty$ and $P(0,r_c)\ge\mu>0$, energy is conserved. Summing $O(\log t)$ shells gives $V(t,r)\le4r_cM+Cr(E/(\mu t))^{1/2}\log(S/r_c)$ with $S=(\mu Et)^{1/2}$. If $4r_cM<E/8$, the radius $\sup\{r:V(t,r)\le E/4\}$ is at least $c(\mu Et)^{1/2}/\log t$ for large $t$, and by (6.1) at most $C(MEt)^{1/2}$ provided $V(0,r_1)>E/2$ at some fixed $r_1$.
