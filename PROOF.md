# Proof outline

This file has two parts. The first describes the Lean proof in `SparseCorners/`, with its current declaration names. The second, under "The informal argument", gives the argument from which the Lean proof was written. Comments in the Lean code cite its numbered lemmas, propositions and equations, and its notation $\Gamma_0$ and $A_1$.

Lean proves Theorem 1 of the informal argument, including the existence of the linear limit and the passage to arbitrary probability spaces of Remark 6.1. Theorem 2, Corollaries 3 and 4, and the explicit power bound after Proposition 5.3 are argued on paper only. Bracketed keys such as [Hos09] refer to the list at the end of this file.

## The statement (`Challenge.lean`, `Defs.lean`)

`SparseCorners.multipleAverage T f a N x` is the multiple ergodic average

$$\frac1N\sum_{n=1}^N\prod_{i=1}^\ell f_i\bigl(T_i^{a(n)}x\bigr).$$

`SparseCorners.tendsto_sparse_average` states

```lean
∀ c : ℝ, 1 < c → c < 2 → ∀ l : ℕ, 1 ≤ l →
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : Fin l → X ≃ᵐ X), (∀ i, MeasurePreserving (T i) μ μ) →
    (∀ i j, Function.Commute (T i) (T j)) →
  ∀ f : Fin l → X → ℂ, (∀ i, MemLp (f i) ⊤ μ) →
  ∃ g : X → ℂ, MemLp g 2 μ ∧
    Tendsto (fun N : ℕ => eLpNorm (multipleAverage T f (fun n => ⌊(n : ℝ) ^ c⌋₊) N - g) 2 μ)
      atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => eLpNorm (multipleAverage T f id N - g) 2 μ) atTop (𝓝 0)
```

The transformations are measurable equivalences that preserve $\mu$ and commute pointwise. The functions are complex valued and essentially bounded. The iterate is the integer part of the real power $n^c$. One and the same $g\in L^2(\mu)$ is the $L^2$ limit of both averages, so the existence of the linear limit [Tao08] is part of what is proved.

## Overview

`Solution.lean` proves the theorem as `Core.main Control.sparse Core.linear Decomp.ext`. The three arguments discharge three intermediate statements defined in `Basic.lean`. Nothing is assumed from the literature.

- `Control.sparse` proves `Core.SparseC`: the averages along $\lfloor n^c\rfloor$ are small when a finite box quantity of one factor is small. This is the finite form of Proposition 5.3 and Lemma 5.2.
- `Core.linear` proves `Core.LinearC`: the same control for the linear averages. This is a finite form of Host's Proposition 1 [Hos09].
- `Decomp.ext` proves `Core.ExtC`: every bounded function splits approximately into a part with small box quantity and a part that, on an extension of the system, is a combination of products of invariant functions. This takes the place of Host's magic extension [Hos09, Theorem 2].

`Core.conv_all` combines the three by induction on the number of factors, following Host's scheme, and `Core.main` reduces an arbitrary probability space and complex functions to that setting.

The idea behind `Control.sparse` is described in Section 1 below. The average is differenced $\ell-1$ times by the van der Corput inequality, with shifts on separated scales, and the indices are grouped by the exact integer lags. At the leaves of the resulting tree one transformation remains, and the curvature of $n^c$ cancels its nonzero frequencies.

| Step | Informal counterpart | Declaration | Module |
|---|---|---|---|
| Finite box quantity | $\Gamma_0$ in Section 4 | `Core.box` | `Basic.lean` |
| Fejér identity | (2.3) | `Core.box_single` | `Basic.lean` |
| Differencing identity | (5.4) | `Core.ip_term` | `Basic.lean` |
| Control of linear averages | [Hos09, Proposition 1] | `Core.linear_affine`, `Core.linear` | `Linear.lean` |
| Second derivative test | Lemma 2.2 | `Control.second_deriv` | `ExponentialSums.lean` |
| Sums selected by integer parts | Lemma 3.1 | `Control.selected_sum` | `ExponentialSums.lean` |
| Curvature bounds on a block | (5.1) | `Control.curvOn_rpow` | `ExponentialSums.lean` |
| Transfer from characters to correlations | Lemma 2.4 | `Control.form_nonneg`, `Control.transfer` | `Tree.lean` |
| One level of the tree estimate | Lemma 4.3 | `Control.tree_aux` | `Tree.lean` |
| Van der Corput with spaced shifts | Lemma 2.1 | `Control.vdc` | `Tree.lean` |
| Estimate at the leaves | (5.6) | `Control.leaf_ctl` | `Tree.lean` |
| One differencing step | (5.5) | `Control.node_step`, `Control.step_ctl` | `Tree.lean` |
| Control of the sparse averages | Proposition 5.3, Lemma 5.2 | `Control.node_ctl`, `Control.sparse` | `Tree.lean` |
| Relatively independent joining | [Hos09, §2.2] | `Decomp.join` | `Joining.lean` |
| Host's box system | [Hos09, §2.2] | `Decomp.Cube`, `Decomp.nonempty_cube` | `Decomposition.lean` |
| Decomposition | [Hos09, Theorem 2] | `Decomp.Cube.small_of_orth`, `Decomp.ext` | `Decomposition.lean` |
| Induction on the number of factors | Section 6 | `Core.conv_all` | `Reduction.lean` |
| Reduction and assembly | Remark 6.1 | `Core.main` | `Reduction.lean` |

All names in this part are relative to the namespace `SparseCorners`.

## Shared definitions (`Basic.lean`)

- `Core.G` is the free abelian group `ℕ →₀ ℤ`. A `Core.Sys` is a measure-preserving action of `G` on a standard Borel probability space. Functions inside the proof are bounded, measurable and real (`Core.Bdd`), or bounded by one (`Core.Bdd1`).
- `Core.term` is one term of a multiple average. One factor $(t,f)$ is singled out and the others form a list `rest` of pairs $(s_i,g_i)$. `Core.avg` averages these terms along a sequence.
- `Core.dirs` lists the directions that control $f$: $t$, $t-s_1$, $t-s_2$, and so on. These are $A_1,\dots,A_\ell$ of Section 5.
- `Core.fejer M F` is the mean of $F(i-j)$ over $0\le i,j<M$, which is the weighted sum $\sum_h\tau_M(h)F(h)$ of Section 2.
- `Core.box` is the finite Fejér-weighted box quantity $\Gamma_0$. The head of its list is the outermost difference, $A_1$. For one direction it equals the squared norm of an average of $M$ shifts (`Core.box_single`), and it is nonnegative for a nonempty list (`Core.box_nonneg`).
- `Core.Small` says that for every $\delta>0$ some widths make the box quantity smaller than $\delta$.
- `Core.ControlC a` says that for each number of factors and each $\eta>0$ there is $\delta>0$ such that, for any fixed widths with box quantity below $\delta$, the squared $L^2$ norm of the average along $a$ is eventually at most $\eta$.
- `Core.ip_term` is the differencing identity (5.4): the inner product of the terms at $m$ and $m+k$ is an inner product involving a term with one factor fewer.
- `Core.InvProd` describes products of bounded functions, one invariant under each direction, and `Core.structured` their linear span.
- `Core.Free` says that each direction has a dual coordinate on `G`. It holds for the directions that arise from distinct basis vectors (`Core.free_dirs`) and puts no restriction on the given transformations.

## Control of linear averages (`Linear.lean`)

`Core.controlC_of_affine` derives `ControlC` from an eventual bound $\le\eta+B\cdot\mathrm{box}$, where $B$ depends only on the number of factors and on $\eta$. Both control proofs have this affine form.

`Core.linear_affine` proves the bound for averages over windows of length $N$ starting anywhere, by induction on the number of factors. The smoothed van der Corput inequality `Core.nsq_win_le` uses the given width $M$ as its range, so its correlations carry exactly the Fejér weights. For one factor they give the box quantity directly. Otherwise `Core.ip_term` removes one factor, the induction hypothesis applies to the rest, and Young's inequality `Core.ip_le_young` keeps the bound affine. `Core.linear` concludes.

## Exponential sums (`ExponentialSums.lean`)

- `Control.second_deriv` is Lemma 2.2 in discrete form, with the same constant. It assumes that the increments of a real sequence grow at each step by an amount in $[\lambda,\Lambda]$ and bounds the exponential sum by $20(\Lambda L+2)(\lambda^{-1/2}+1)$. The proof tracks the variation of a clamped summation-by-parts coefficient with two potentials, `Control.pot` and `Control.cnt`.
- `Control.half_le_fej` shows that the Fejér kernel $\Phi_M$ is at least $1/2$ within distance $1/(32M)$ of the integers.
- `Control.selected_sum` is Lemma 3.1. The index range is cut into pieces on which the real lags vary little. On each piece the periodic amplitude is interpolated from its values on a grid by Fejér kernels, which form a partition of unity (`Control.fej_partition`). The modulated sum of the interpolant is controlled by plain exponential sums (`Control.interp_sum_le`), and further Fejér kernels majorize the error near discontinuities (`Control.interp_err`, `Control.fej_sum_le`, `Control.piece_bound`).
- `Control.curvOn_rpow` shows that for $N\le n<3N$ the second difference of $n\mapsto n^c$ lies in $[\lambda,4\lambda]$, where $\lambda=c(c-1)N^{c-2}/4$ (`Control.lam`). This replaces (5.1). `Control.lam_small` and `Control.lam_mul_large` give $\lambda\to0$ and $N\lambda\to\infty$, and `Control.sumBound_curve` supplies the exponential sum hypothesis of `selected_sum`.

## Control of the averages along $\lfloor n^c\rfloor$ (`Tree.lean`)

**Transfer.** `Control.form_nonneg` replaces the spectral theorem in Lemma 2.4: a nonnegative trigonometric polynomial stays nonnegative when its characters are replaced by correlations of a shifted function. It is averaged against a finite nonnegative density on a grid, and the window length tends to infinity. `Control.transfer` is Lemma 2.4 for functions bounded by one, with threshold $1/(32M)$, and `Control.interval_transfer` is its case of an interval of length at least $16M/\varepsilon$.

**One level of the tree.** `Control.tree_aux` is one level of Lemma 4.3 in linearized form. The mean of the box quantity of $\Delta_E f$ over an interval of lags $E$, wherever the interval lies, is at most $v+v^{-1}(\varepsilon+2\,\Gamma)$, where $\Gamma$ is the box quantity with one more direction.

**Van der Corput.** `Control.vdc` is Lemma 2.1 for functions bounded by one, with a common upper bound on the correlations at the shifts $r\sigma$.

**Nodes.** The tree of Section 5 is treated one node at a time. A `Control.Node` consists of an interval of indices, a normalizer $P$ and a selection rule that depends on the integer lags at finitely many offsets. `Control.Valid` requires that the interval lies in $[N,2N)$ and has length at most $P$, that $\lambda P$ is bounded below, and that the real lags vary boundedly. `Control.NodeCtl c d η B` says that for all fixed widths and parameters, eventually every valid node with $d$ remaining factors satisfies $\|\sum_n z_n\|^2\le P^2(\eta+B\cdot\mathrm{box})$.

**Leaves.** `Control.leaf_ctl` proves `NodeCtl c 0 η 2`, the counterpart of (5.6), by combining `selected_sum` with `transfer`.

**One step.** `Control.exists_child` builds the child for a shift $k$ and an integer lag $E$, with normalizer $4/(k\lambda)$, and `Control.sum_ip_children` splits the correlations of a node at shift $k$ over its children. `Control.shift_bound` bounds them using the control of the children and `tree_aux`. `Control.node_step` chooses the spacing $\sigma=\lceil Q/(\lambda P)\rceil$, so that the lag at shift $\sigma$ runs through about $Q$ values inside the node, and applies `vdc`. This is the counterpart of (5.5). `Control.step_ctl` fixes the constants before the widths are known and the separation $Q$ after them. `Control.node_ctl` runs the induction over the depth.

**From blocks to averages.** `Control.psum_bound` passes from bounds on initial segments of blocks $[N,2N)$ to a bound on $[1,M]$ by repeated halving. `Control.sparse` applies `node_ctl` to the root node and concludes with `Core.controlC_of_affine`. The case of one transformation is the case $d=0$, so Lemma 5.2 needs no separate treatment.

## Decomposition (`Joining.lean`, `Decomposition.lean`)

- `Decomp.tendsto_ces` is the mean ergodic theorem for contractions of $L^2$. `Decomp.P_ae_eq_condExp` identifies the ergodic projection with conditional expectation given the invariant $\sigma$-algebra.
- `Decomp.join` is the relatively independent self-joining over that $\sigma$-algebra, built with Mathlib's `condExpKernel`. `Decomp.exists_fst` is Host's Lemma 3: a function on the joining fixed by $\mathrm{id}\times T$ depends only on the first coordinate.
- `Decomp.Cube` is Host's box system over a system, assembled recursively from the innermost direction (`Decomp.nonempty_cube`). At each doubling the dual coordinate of the new direction removes that direction from the action on the second half. The product of $f$ over all vertices except the root is a product of invariant functions. A function fixed by all complementary transformations comes from the root, and suitable widths bring the box quantity close to the integral of the product over all vertices.
- `Decomp.Cube.W` is the closed subspace of functions on the base whose pullback to the extension is an $L^2$ limit of structured functions.
- `Decomp.Cube.small_of_orth`: if $f$ is orthogonal to `W`, its box quantity can be made arbitrarily small. Averaging the product over the other vertices along the complementary transformations (`Decomp.Cube.Q`) gives an element of `W`, in the spirit of [Hos09, Lemma 3].
- `Decomp.ext` splits $f=g+f_0$, where $g$ is the orthogonal projection onto `W`. It is bounded because `W` is closed under clamping (`Decomp.exists_bdd_pr`). On the extension $g$ is approximated by a structured function.

## Induction and reduction (`Reduction.lean`)

- `Core.Joint A B` says that $\|A_N-B_{N'}\|^2$ is small for all large $N,N'$, so both sequences are Cauchy with the same limit.
- `Core.joint_of_small`: if the box quantity of $f$ can be made small, both averages tend to zero.
- `Core.conv_invProd` and `Core.conv_structured`: for a product of invariant functions, the factor invariant under $T_k$ comes out of the average and each factor invariant under $T_kT_i^{-1}$ is absorbed into $f_i$ (`Core.absorb`). This leaves one factor fewer, or a constant when none remains.
- `Core.conv_all` runs the induction on the number of factors. It decomposes $f$ through `ExtC`, treats the two parts on the extension, and carries the conclusion back to the base system.
- `Core.exists_rep` replaces each $f_i$ by a bounded measurable representative. `Core.avg_expand` expands the product of complex functions into $2^\ell$ products of real and imaginary parts.
- `Core.zact` is the action of `G` generated by the given transformations. The law of the orbit array on `Core.Model` is a standard Borel shift system (`Core.model`), as in Remark 6.1.
- `Core.Same.of_close` obtains the common limit from completeness of $L^2$, and `Core.main` assembles the theorem.

## Differences between the Lean proof and the informal argument

- Lean treats only $a(t)=t^c$.
- Lean works throughout with the finite quantity $\Gamma_0$ and never defines Host's seminorm. Equation (4.1) and Lemma 4.2 have no counterpart, and the control statements hold for any fixed widths.
- The spectral theorem is replaced by positivity of trigonometric polynomials, and the Fourier series in Lemma 3.1 by Fejér interpolation on a grid. Several constants differ.
- The tree is handled node by node, with affine bounds in place of square roots. The spacing at each node is computed from its normalizer.
- The magic extension is replaced by an approximate splitting in which the part with small box quantity lives on the base system. The induction covers one transformation as well.
- Blocks may start at any $N$, and the passage to full averages halves the range.

## Checks on the definitions (`Sanity.lean`)

These lemmas, in the namespace `SparseCorners.Sanity`, are outside the compared theorem.

- `natCast_floor`: the natural-number floor used in the statement agrees with the integer floor. `le_floor`: for $c>1$ and $n\ge1$ the iterate is at least $n$. `floor_examples`: $\lfloor2^{3/2}\rfloor=2$ and $\lfloor3^{3/2}\rfloor=5$.
- `multipleAverage_const`: for constant functions the average is their product. `multipleAverage_eq_expect` identifies it with Mathlib's finite expectation, and `multipleAverage_eq_birkhoffAverage` identifies the linear average for one transformation with Mathlib's Birkhoff average, shifted by one.
- `multipleAverage_congr_ae`: the average depends only on the classes of the $f_i$ modulo null sets. `limit_unique`: an $L^2$ limit is unique up to null sets.
- `witness`: three distinct rotations of the circle satisfy every hypothesis of the theorem.

## The informal argument

The text below is the argument from which the Lean proof was written, with its original numbering and a few added locators. Theorem 1 is proved in Lean. Theorem 2, Corollaries 3 and 4, and the bound in the paragraph after the proof of Proposition 5.3 are on paper only. The intermediate lemmas appear in Lean in the finite forms listed above.

*Inputs of the informal argument.* The spectral theorem for a unitary operator and the mean ergodic theorem; Host's box measures and seminorms, his bound for linear averages and his magic extensions [Hos09, §2.2–2.3, Proposition 1, Theorem 2]; for the corollaries only, the multiple recurrence theorem of Furstenberg and Katznelson [FK78, Theorem A], Furstenberg's correspondence principle [Fur81], and the comparison theorem of Koutsogiannis and Tsinas [KT26, Theorem 1.2]. Everything else is proved here. The Lean proof assumes none of these inputs.

### 1. Statement

A *system* $(X,\mu,T_1,\dots,T_\ell)$ consists of a standard probability space and commuting invertible measure-preserving transformations. Write $Tf=f\circ T$, $\mathbb E_{n\le N}=N^{-1}\sum_{n=1}^N$, and $\|\cdot\|$ for the norm of $L^2(\mu)$.

Frantzikinakis asked [Fra10, Problem 5], [Fra16, Problem 29] whether, for non-integer $c>1$ (in [Fra10] for every non-integer $c>0$), every system and all $f_1,\dots,f_\ell\in L^\infty(\mu)$, the averages $\mathbb E_{n\le N}\prod_{i=1}^\ell T_i^{\lfloor n^c\rfloor}f_i$ converge in $L^2$ to the limit of the linear averages $\mathbb E_{n\le N}\prod_{i=1}^\ell T_i^nf_i$, which exists by Tao [Tao08]. The case $0<c<1$ reduces easily to $c=1$ [Fra10, remark after Problem 5]. The question was restated for Hardy field functions in [Fra15, Problem 2], in weak form as [FrK25, Conjecture 1], and in [Kuc26, Problems 29–31 and 39].

**Theorem 1.** Let $1<c<2$ and $\ell\ge1$. For every system $(X,\mu,T_1,\dots,T_\ell)$ and all $f_1,\dots,f_\ell\in L^\infty(\mu)$,

$$\lim_{N\to\infty}\ \mathbb E_{n\le N}\prod_{i=1}^\ell T_i^{\lfloor n^c\rfloor}f_i=\lim_{N\to\infty}\ \mathbb E_{n\le N}\prod_{i=1}^\ell T_i^nf_i\qquad\text{in }L^2(\mu).$$

Call a real function $a$ *admissible* if it is of class $C^2$ on some half-line $[t_0,\infty)$ and, for some $C_0\ge1$,

$$a''(t)>0,\qquad a''(t)\to0,\qquad t\,a''(t)\to\infty,\qquad C_0^{-1}\le\frac{a''(s)}{a''(t)}\le C_0\quad\text{for }t_0\le t\le s\le2t.$$

**Theorem 2.** If $a$ is admissible, the conclusion of Theorem 1 holds with $\lfloor a(n)\rfloor$ in place of $\lfloor n^c\rfloor$. (Finitely many terms with $n<t_0$ may be defined arbitrarily.)

Admissible functions include $t^c(\log t)^b$ for $1<c<2$ and $b\in\mathbb R$, $t(\log t)^b$ for $b>1$, $t^2/\log t$, and $\alpha t+t^c$ for $\alpha\in\mathbb R$. A function in a Hardy field is admissible as soon as $a''>0$, $a''(t)\to0$ and $1/t=o(a''(t))$, because $ta'''/a''$ then tends to $\lim\log a''(t)/\log t\in[-1,0]$ (compare [Fra15, Lemma 3.2]). The class is a variant of the tempered functions of order one [BHK09, Definition 1.4]. Replacing $a$ by $a+\tfrac12$ covers rounding to the nearest integer.

**Corollary 3** (recurrence). Let $a$ be admissible. For every system and every measurable $A\subset X$ with $\mu(A)>0$,

$$\lim_{N\to\infty}\ \mathbb E_{n\le N}\,\mu\bigl(A\cap T_1^{-\lfloor a(n)\rfloor}A\cap\dots\cap T_\ell^{-\lfloor a(n)\rfloor}A\bigr)>0.$$

Consequently, if $E\subset\mathbb Z^d$ has positive upper density $\bar d(E)=\limsup_{N}|E\cap[-N,N]^d|/(2N)^d$ and $v_1,\dots,v_\ell\in\mathbb Z^d$, then $\liminf_{N}\mathbb E_{n\le N}\,\bar d\bigl(E\cap\bigcap_{i=1}^\ell(E-\lfloor a(n)\rfloor v_i)\bigr)>0$. In particular $E$ contains configurations $\{x,\,x+\lfloor a(n)\rfloor v_1,\dots,x+\lfloor a(n)\rfloor v_\ell\}$ for infinitely many $n$.

*Proof.* Integrate the identity of Theorem 2 for $f_i=\mathbf 1_A$ against $\mathbf 1_A$ and apply [FK78, Theorem A] to the transformations $\mathrm{Id},T_1,\dots,T_\ell$. The second claim follows from the multidimensional correspondence principle [Fur81], as in [Fra15, §2.4]. $\square$

**Corollary 4** (primes). Let $1<c<2$ and let $\mathbb P$ be the set of primes. For every system and all $f_i\in L^\infty(\mu)$, the averages over $p\in\mathbb P$, $p\le N$, of $\prod_{i=1}^\ell T_i^{\lfloor p^c\rfloor}f_i$ converge in $L^2$ to the linear limit of Theorem 1. The conclusions of Corollary 3 follow along $\lfloor p^c\rfloor$, with averages over primes.

*Proof.* Apply [KT26, Theorem 1.2] with $k=\ell$, $a_{ii}(t)=t^c$ and $a_{ij}=0$ for $i\ne j$. For positive integers $W,b$ the function $t\mapsto(Wt+b)^c$ is admissible, so by Theorem 2 the averages along $\lfloor(Wn+b)^c\rfloor$ all converge to the linear limit, which is bounded. $\square$

*Earlier work.* When $T_i=T^i$ for one transformation $T$, Theorem 1 is due to Frantzikinakis [Fra10, Theorem 2.2]. For iterates of different growth see [Fra15, Theorem 2.3]. Under joint ergodicity assumptions the case of equal iterates was settled by Donoso, Koutsogiannis and Sun [DKS25, Theorem 1.1], whose method gives control by box seminorms of nonoptimal order [DKS25, Theorem 5.1]; see also [DKKST24]. Without such assumptions only $\ell=2$ was known for these sequences: Daskalakis proved $L^2$ convergence for $1<c<23/22$ [Das25, Theorem 1.1], and Frantzikinakis and Kuca proved the identity of weak limits for all non-integer $c>0$ [FrK25, Theorem 1.1], which gives Corollary 3 in that case [FrK25, §1.3]. They explain in [FrK25, §3.4] that "formidable obstacles remain for the case of $\ell\ge3$ transformations or mean convergence analogs of Theorems 1.1 and 1.2", because their degree lowering leads to nonergodic eigenfunctions of several directions that no single change of variables makes compatible. Kuca [Kuc26, §6.1.3, §6.4] lists the extension to three transformations (Problem 31) and multiple recurrence along Hardy corners (Problem 39, with $n^{3/2}$ as the example) as open.

*The idea.* We difference the average $\ell-1$ times by the van der Corput inequality, with shifts $k_j$ taken from a fixed finite set, and group the indices $n$ according to the exact integer lags $D_j=\lfloor a(n+k_j)\rfloor-\lfloor a(n)\rfloor$. Inside a group the remaining average involves fixed functions. At the last level it is an average under a single transformation, and the curvature of $a$ cancels all its nonzero frequencies. A fixed Fejér kernel then dominates what is left, uniformly over groups. Freezing a slowly varying iterate is familiar for sublinear sequences [Fra10, proof of Proposition 5.3], [Fra15, §4.7]; here the frozen quantities are the lags produced by differencing.

The difficulty for $\ell\ge3$ is that $D_j\approx k_ja'(n)$, so all lags are proportional and the pairs $(D_1,D_2)$ lie near a line. Two observations remove it.

- *Separated scales.* If $k_{j+1}\ge Qk_j$ with $Q$ large, then while $D_j$ is frozen the lag $D_{j+1}$ typically runs through at least about $Q$ consecutive integers. To produce only such large shifts we difference along the progression $\{0,k,2k,\dots,(R-1)k\}$. The set of lag tuples is a tree in which every node has a long interval of children, whose position depends on the parent.
- *Averages over such trees.* Since the Fejér bound is nonnegative, we may fill each node up to a full interval. The resulting nested average is controlled by the box seminorm whatever the positions of the intervals, by the iterated Cauchy–Schwarz argument in the proof of Host's uniformity lemma [Hos09, Lemma 2], which was written for boxes.

All parameters $R,Q,k_j$ are fixed before $N\to\infty$. Every group is then normalized by a length comparable to $1/a''(N)$, far more than the $a''(N)^{-1/2}$ needed by the second derivative test. The outcome is control by the optimal box seminorm in one stroke, with no degree lowering and no analysis of eigenfunctions. Host's scheme [Hos09] finishes the proof.

### 2. Tools

From now on functions on $X$ are real valued; the complex case follows by multilinearity. Let $e(x)=e^{2\pi ix}$ and $\{x\}=x-\lfloor x\rfloor$. An interval is a set of consecutive integers. Write $\mathbb E_{m\in J}=|J|^{-1}\sum_{m\in J}$.

**Lemma 2.1** (van der Corput with spaced shifts). Let $(z_n)_{n\in\mathbb Z}$ be vectors in a real Hilbert space that vanish outside an interval of length at most $P$, and let $k,R\ge1$ be integers. Then

$$\Bigl\|\sum_nz_n\Bigr\|^2\le(P+Rk)\biggl(\frac1R\sum_n\|z_n\|^2+\frac2{R^2}\sum_{r=1}^{R-1}(R-r)\sum_n\langle z_n,z_{n+rk}\rangle\biggr).$$

*Proof.* Put $y_n=\mathbb E_{0\le r<R}\,z_{n+rk}$. Then $\sum_ny_n=\sum_nz_n$ and $y_n$ vanishes outside an interval of length at most $P+Rk$. Apply Cauchy–Schwarz and expand $\sum_n\|y_n\|^2$. $\square$

**Lemma 2.2** (second derivative test [KN74, Ch. 1, Theorem 2.7]). Let $A\le B$ be integers and $g\in C^2([A,B+1])$ with $0<\lambda\le|g''|\le\Lambda$. Then

$$\Bigl|\sum_{n=A}^Be(g(n))\Bigr|\le20\bigl(\Lambda(B-A)+2\bigr)\bigl(\lambda^{-1/2}+1\bigr).$$

*Proof.* Replacing $g$ by $-g$ we assume $g''>0$. The differences $\delta_n=g(n+1)-g(n)$, $A\le n\le B$, satisfy $\lambda\le\delta_{n+1}-\delta_n\le\Lambda$. Let $\rho=\min\{\tfrac12,\sqrt\lambda\}$. If $\delta_n\in[q+\rho,q+1-\rho]$ for $A'\le n\le B'$ and some integer $q$, put $c_n=(1-e(\delta_n))^{-1}=\tfrac12+\tfrac i2\cot(\pi\delta_n)$. Then $\sum_{n=A'}^{B'}e(g(n))=c_{A'}e(g(A'))+\sum_{n=A'+1}^{B'}(c_n-c_{n-1})e(g(n))-c_{B'}e(g(B'+1))$. Here $|c_n|\le(4\rho)^{-1}$ and the $c_n-c_{n-1}$ are imaginary of constant sign with total size at most $(\pi\rho)^{-1}$, so the sum is at most $\rho^{-1}$ in modulus. Group the $n$ by $q=\lfloor\delta_n+\tfrac12\rfloor$; there are at most $\Lambda(B-A)+2$ groups. In each, at most $2\rho/\lambda+1$ indices have $|\delta_n-q|<\rho$ and the rest form at most two intervals as above, for a total of at most $10(\lambda^{-1/2}+1)$. $\square$

*Fejér majorants.* For an integer $M\ge1$ put $\tau_M(h)=(M-|h|)_+/M^2$ and $\Phi_M(\theta)=\sum_h\tau_M(h)e(h\theta)=|\mathbb E_{0\le i<M}e(i\theta)|^2$. For a transformation $T$ and $g\in L^2(\mu)$,

$$\sum_h\tau_M(h)\int g\cdot T^hg\,d\mu=\Bigl\|\mathbb E_{0\le i<M}T^ig\Bigr\|^2.\tag{2.3}$$

**Lemma 2.4.** Let $M\ge1$, $0<\varepsilon\le1$, and let $(c_m)_{m\in\mathbb Z}$ be finitely supported reals such that $W(\theta)=\sum_mc_me(m\theta)$ satisfies $|W|\le1$ everywhere and $|W(\theta)|\le\varepsilon$ for $\tfrac1{4M}\le|\theta|\le\tfrac12$. Then for every invertible measure-preserving $T$ and every $g$ with $\|g\|\le1$,

$$\Bigl\|\sum_mc_mT^mg\Bigr\|^2\le\varepsilon+2\sum_h\tau_M(h)\int g\cdot T^hg\,d\mu.$$

The hypothesis holds for $c_m=|J|^{-1}\mathbf 1_J(m)$ whenever $J$ is an interval with $|J|\ge2M/\varepsilon$.

*Proof.* For $|\theta|\le\tfrac1{4M}$ we have $\Phi_M(\theta)\ge\bigl(\frac{\sin(\pi/4)}{\pi/4}\bigr)^2>\tfrac12$, by $\sin y\ge\frac{2\sqrt2}\pi y$ on $[0,\pi/4]$. So $|W|^2\le\varepsilon+2\Phi_M$ everywhere. Integrate against the spectral measure of $g$. For an interval, $|W(\theta)|\le(|J|\,|\sin\pi\theta|)^{-1}\le(2|J||\theta|)^{-1}\le2M/|J|$. $\square$

### 3. Exponential sums selected by integer parts

**Lemma 3.1.** For all integers $q\ge0$ and reals $V\ge0$, $\varepsilon>0$ there are $K\in\mathbb N$ and $C>0$ with the following property. Let $I$ be an interval, $(x_n)_{n\in I}$ real numbers, and for $1\le i\le q$ let $(b_i(n))_{n\in I}$ be nondecreasing with $b_i(\max I)-b_i(\min I)\le V$. Let $\Xi:\mathbb Z^q\to\{0,1\}$ be any function, $\chi_n=\Xi\bigl((\lfloor x_n+b_i(n)\rfloor-\lfloor x_n\rfloor)_{i=1}^q\bigr)$, and $|\theta|\le\tfrac12$. If $\bigl|\sum_{n\in J}e((\theta+r)x_n)\bigr|\le S$ for every subinterval $J\subset I$ and every integer $|r|\le K$, and likewise $\bigl|\sum_{n\in J}e(rx_n)\bigr|\le S$ for every such $J$ and every integer $1\le|r|\le K$, then

$$\Bigl|\sum_{n\in I}\chi_n\,e\bigl(\theta\lfloor x_n\rfloor\bigr)\Bigr|\le\varepsilon|I|+CS.$$

*Proof.* We may assume $\varepsilon\le1$. Put $\omega=\varepsilon/(100(q+1))$ and $b_0=0$. For $b\in\mathbb R^q$ let $\varphi_b(x)=\Xi\bigl((\lfloor x+b_i\rfloor-\lfloor x\rfloor)_i\bigr)e(-\theta\{x\})$, a $1$-periodic function; the summand is $\varphi_{b(n)}(x_n)e(\theta x_n)$.

Split $I$ greedily into consecutive subintervals on each of which every $b_i$ exceeds its value at the left end by at most $\omega$. From one left end to the next, $\sum_ib_i$ grows by more than $\omega$, so there are at most $qV/\omega+1$ pieces.

Fix a piece $J$ with left-end values $b^0$. Let $\varkappa(y)=\omega^{-1}(1-|y|/\omega)_+$, $\psi(x)=\int\varphi_{b^0}(x-y)\varkappa(y)\,dy$, let $\beta(y)=2\bigl(1-\operatorname{dist}(y,\mathbb Z)/(4\omega)\bigr)_+$, and $G(x)=2\sum_{i=0}^q\beta(x+b_i^0)$. We claim that for $n\in J$ and all $x$,

$$|\varphi_{b(n)}(x)-\psi(x)|\le\pi\omega+G(x).$$

If $\operatorname{dist}(x+b_i^0,\mathbb Z)\le2\omega$ for some $i$, then $G(x)\ge2$. Otherwise, for all $i$ and $|y|\le\omega$, the three numbers $x+b_i^0$, $x-y+b_i^0$, $x+b_i(n)$ have the same integer part. So $\Xi$ takes one value throughout, and the phases $e(-\theta\{x-y\})$ differ from $e(-\theta\{x\})$ by at most $\pi\omega$.

The Fourier coefficients are $\hat\varkappa(r)=\bigl(\frac{\sin\pi\omega r}{\pi\omega r}\bigr)^2$, with $\sum_r\hat\varkappa(r)=\omega^{-1}$ and $|\hat\psi(r)|\le\hat\varkappa(r)$, and $\hat\beta(r)=8\omega\bigl(\frac{\sin4\pi\omega r}{4\pi\omega r}\bigr)^2$, with $\sum_r\hat\beta(r)=2$. Both series converge absolutely. Choose $K$, independently of $\theta$, $b^0$ and $\Xi$, so that $t_1=\sum_{|r|>K}\hat\varkappa(r)$ and $t_2=2(q+1)\sum_{|r|>K}\hat\beta(r)$ satisfy $t_1+t_2\le\varepsilon/2$. Then

$$\Bigl|\sum_{n\in J}\psi(x_n)e(\theta x_n)\Bigr|\le\frac S\omega+t_1|J|,\qquad\sum_{n\in J}G(x_n)\le\bigl(16(q+1)\omega+t_2\bigr)|J|+4(q+1)S.$$

Summing over the pieces gives at most $\bigl((\pi+16(q+1))\omega+\tfrac\varepsilon2\bigr)|I|+(qV/\omega+1)(\omega^{-1}+4(q+1))S$. $\square$

### 4. Box seminorms and averages over trees

For a transformation $T$ and $h\in\mathbb Z$ put $\Delta_h^Tg=g\cdot T^hg$; these operators commute when the transformations do. For commuting $S_1,\dots,S_d$ let $|\!|\!|g|\!|\!|_{S_1,\dots,S_d}$ be Host's box seminorm [Hos09, §2.3]. Thus $|\!|\!|g|\!|\!|_{S_1}=\|\mathbb E(g\mid\mathcal I(S_1))\|$, where $\mathcal I(S)$ is the $\sigma$-algebra of $S$-invariant sets, and $|\!|\!|g|\!|\!|_{S_1,\dots,S_d}^{2^d}=\lim_M\mathbb E_{0\le h<M}|\!|\!|\Delta_h^{S_d}g|\!|\!|_{S_1,\dots,S_{d-1}}^{2^{d-1}}$. The same limit is obtained with Fejér weights:

$$\lim_{M\to\infty}\sum_h\tau_M(h)\,|\!|\!|\Delta_h^{S_d}g|\!|\!|_{S_1,\dots,S_{d-1}}^{2^{d-1}}=|\!|\!|g|\!|\!|_{S_1,\dots,S_d}^{2^d}.\tag{4.1}$$

Indeed, on Host's box space $(X^{2^{d-1}},\mu_{S_1,\dots,S_{d-1}})$ [Hos09, §2.2], with $\tilde g=\bigotimes g$ and $\tilde S=S_d\times\dots\times S_d$, the general term is $\int\tilde g\cdot\tilde S^h\tilde g$ and the right side is $\|\mathbb E(\tilde g\mid\mathcal I(\tilde S))\|^2$, so (4.1) follows from (2.3) and the mean ergodic theorem. For $d=1$ this is (2.3) on $X$ itself. The seminorm is unchanged if some $S_i$ is replaced by $S_i^{-1}$, since $\mathcal I(S_i)=\mathcal I(S_i^{-1})$ [Hos09, §2.4].

Now fix commuting $A_1,\dots,A_\ell$ and write $|\!|\!|f|\!|\!|=|\!|\!|f|\!|\!|_{A_\ell,A_{\ell-1},\dots,A_1}$. Given integers $M_1,\dots,M_\ell\ge1$, define for $g\in L^\infty(\mu)$

$$\Gamma_\ell(g)=\int g\,d\mu,\qquad\Gamma_{j-1}(g)=\sum_h\tau_{M_j}(h)\,\Gamma_j\bigl(\Delta_h^{A_j}g\bigr)\quad(1\le j\le\ell).$$

So $\Gamma_j(g)=\sum_{h}\tau(h)\int\Delta_hg\,d\mu$, where $h=(h_{j+1},\dots,h_\ell)$, $\tau(h)=\prod_{s>j}\tau_{M_s}(h_s)$ is a probability weight, and $\Delta_h=\prod_{s>j}\Delta_{h_s}^{A_s}$. By (2.3), $\Gamma_{\ell-1}(g)\ge0$.

**Lemma 4.2.** For every $f\in L^\infty(\mu)$, $\lim_{M_1\to\infty}\cdots\lim_{M_\ell\to\infty}\Gamma_0(f)=|\!|\!|f|\!|\!|^{2^\ell}$.

*Proof.* By downward induction on $j$, using (4.1), the iterated limit of $\Gamma_j(g)$ is $|\!|\!|g|\!|\!|_{A_\ell,\dots,A_{j+1}}^{2^{\ell-j}}$. $\square$

A *tree of widths* $\Lambda_1,\dots,\Lambda_r$ is a sequence of sets $\mathcal C_0=\{\emptyset\}$, $\mathcal C_j=\{(D,E):D\in\mathcal C_{j-1},\ E\in J_D\}\subset\mathbb Z^j$ for $1\le j\le r$, where each $J_D$ is an interval of exactly $\Lambda_j$ integers. The positions of the $J_D$ are arbitrary. For $D\in\mathbb Z^j$ put $f_D=\Delta_{D_j}^{A_j}\cdots\Delta_{D_1}^{A_1}f$.

**Lemma 4.3** (compare [Hos09, Lemma 2]). Let $\|f\|_\infty\le1$, $0<\varepsilon\le1$, and let $(\mathcal C_j)_{j\le\ell-1}$ be a tree with $\Lambda_j\ge2M_j/\varepsilon$ for all $j$. Put $Y_j=\mathbb E_{D\in\mathcal C_j}\Gamma_j(f_D)$. Then $Y_0=\Gamma_0(f)$ and $Y_j^2\le\varepsilon+2Y_{j-1}$ for $1\le j\le\ell-1$.

*Proof.* With $h,\tau(h),\Delta_h$ as above for this $j$,

$$Y_j=\mathbb E_{D\in\mathcal C_{j-1}}\sum_h\tau(h)\int\Delta_hf_D\cdot\Bigl(\mathbb E_{E\in J_D}A_j^E\Delta_hf_D\Bigr)d\mu.$$

By Cauchy–Schwarz, twice, and Lemma 2.4,

$$Y_j^2\le\mathbb E_{D\in\mathcal C_{j-1}}\sum_h\tau(h)\Bigl\|\mathbb E_{E\in J_D}A_j^E\Delta_hf_D\Bigr\|^2\le\varepsilon+2\,\mathbb E_{D\in\mathcal C_{j-1}}\sum_h\tau(h)\sum_{h'}\tau_{M_j}(h')\int\Delta_{h'}^{A_j}\Delta_hf_D\,d\mu,$$

which is $\varepsilon+2Y_{j-1}$. $\square$

### 5. Control by the box seminorm

Fix an admissible $a$ and put $m_n=\lfloor a(n)\rfloor$. For large $\iota$ let $N=2^\iota$, $B=\{N,\dots,2N-1\}$, $\alpha=a''(N)$ and $\kappa=C_0^2$. Applying the doubling bound twice,

$$\kappa^{-1}\alpha\le a''(t)\le\kappa\alpha\qquad\text{for }N\le t\le3N.\tag{5.1}$$

By admissibility $\alpha\to0$ and $N\alpha\to\infty$. If $\eta\le|\xi|\le K+1$ and $J\subset B$ is an interval, Lemma 2.2 gives $\bigl|\sum_{n\in J}e(\xi a(n))\bigr|\le20\bigl((K+1)\kappa\alpha|J|+2\bigr)\bigl((\kappa/\eta)^{1/2}\alpha^{-1/2}+1\bigr)$.

For $N'\in B$ write $B'=\{N,\dots,N'\}$. If vectors $u_n$ satisfy $\|\sum_{n\in B'}u_n\|\le Nb_\iota$ for all $N'\in B$ and large $\iota$, then $\limsup_{N'}\|\mathbb E_{n\le N'}u_n\|\le2\limsup_\iota b_\iota$.

**Lemma 5.2.** For every invertible measure-preserving $T$ and $f\in L^2(\mu)$, $\mathbb E_{n\le N}T^{m_n}f\to\mathbb E(f\mid\mathcal I(T))$ in $L^2$.

*Proof.* This is classical in the usual cases [Bos94, Theorem 1.3], [BKQW05, Theorems 3.2 and 6.3]. By the spectral theorem it suffices that $\mathbb E_{n\le N}e(\theta m_n)\to0$ for fixed $0<|\theta|\le\tfrac12$. Lemma 3.1 on $B'$ with $q=0$, $\Xi\equiv1$, $x_n=a(n)$ applies with $S=O\bigl((N\alpha+1)\alpha^{-1/2}\bigr)=o(N)$. $\square$

Now let $\ell\ge2$, fix a system and $f_1,\dots,f_\ell$ with $\|f_i\|_\infty\le1$, and put $T_0=\mathrm{Id}$ and $A_s=T_\ell T_{s-1}^{-1}$ for $1\le s\le\ell$.

**Proposition 5.3.** If $|\!|\!|f_\ell|\!|\!|_{A_\ell,\dots,A_1}=0$, then $\mathbb E_{n\le N}\prod_{i=1}^\ell T_i^{m_n}f_i\to0$ in $L^2$.

*The differenced averages.* For $0\le j<\ell$, $D\in\mathbb Z^j$ and $j<i\le\ell$ put

$$F_i^D=\Bigl(\prod_{s=1}^j\Delta_{D_s}^{T_iT_{s-1}^{-1}}\Bigr)f_i,\qquad w^D(m)=\prod_{i=j+1}^\ell\bigl(T_iT_j^{-1}\bigr)^mF_i^D.$$

Thus $w^\emptyset(m)=\prod_iT_i^mf_i$, and for $j=\ell-1$, $w^D(m)=A_\ell^mF_\ell^D$ with $F_\ell^D=f_D$ for $f=f_\ell$. For $j\le\ell-2$, applying $(T_{j+1}T_j^{-1})^{-m}$ inside the integral gives

$$\langle w^D(m),w^D(m+E)\rangle=\bigl\langle F_{j+1}^{(D,E)},\,w^{(D,E)}(m)\bigr\rangle.\tag{5.4}$$

*Parameters.* Fix an integer $R\ge2$, $0<\varepsilon\le1$, integers $M_1,\dots,M_\ell\ge1$, and an integer $Q\ge\max\{2,\,2\max_jM_j/\varepsilon\}$. A *chain* is a tuple $(k_1,\dots,k_j)$ of shifts with $k_s=r_s\sigma_s$, $1\le r_s<R$, where $\sigma_1=1$ and $\sigma_s=Qk_{s-1}$. There are finitely many chains. All estimates below hold for every chain, every large $\iota$ and every $N'\in B$. Put $C_*=(3\kappa^2+5)^\ell$.

*Groups and the tree.* Fix a chain $(k_1,\dots,k_j)$. For $s\le j$ let $d_s(t)=a(t+k_s)-a(t)$ and $\lambda_s(n)=m_{n+k_s}-m_n$, and write $\lambda^s(n)=(\lambda_1(n),\dots,\lambda_s(n))$. By (5.1), $k_s\alpha/\kappa\le d_s'\le\kappa k_s\alpha$. Since $\lambda_s(n)=\lfloor\{a(n)\}+d_s(n)\rfloor$, we have $|d_s(n)-\lambda_s(n)|<1$.

For $D\in\mathbb Z^s$ let $I_D=\{n\in B:|d_t(n)-D_t|<1\text{ for }t\le s\}$, an interval (possibly empty), with $I_\emptyset=B$. Put $P_0=N$ and $P_s=3\kappa/(k_s\alpha)$. For large $\iota$, $|I_D|\le2\kappa/(k_s\alpha)+1\le P_s$.

Build a tree by $\Lambda_1=\lceil\kappa k_1\alpha N\rceil+4$, $\Lambda_s=\lceil3\kappa^2k_s/k_{s-1}\rceil+4$ for $s\ge2$, and $J_D=\{E_0,\dots,E_0+\Lambda_s-1\}$ for $D\in\mathcal C_{s-1}$, where $E_0=\lfloor d_s(\min I_D)\rfloor$, or $E_0=0$ if $I_D$ is empty. On $I_D$ the function $d_s$ increases by at most $P_{s-1}\kappa k_s\alpha\le\Lambda_s-4$, so every $E$ with $|d_s(n)-E|<1$ for some $n\in I_D$ lies in $J_D$. Hence $\lambda^s(n)\in\mathcal C_s$ for all $n\in B$. Moreover $\Lambda_sP_s/P_{s-1}\le3\kappa^2+5$ for large $\iota$, so $|\mathcal C_s|P_s\le C_*N$, and $\Lambda_s\ge Q$ (for $s=1$ because $N\alpha\to\infty$).

*Surviving indices.* Define indicators on $\mathbb Z$ by $\chi_0=\mathbf 1_{B'}$ and

$$\chi_s(n)=\chi_{s-1}(n)\,\chi_{s-1}(n+k_s)\,\mathbf 1\bigl[\lambda^{s-1}(n+k_s)=\lambda^{s-1}(n)\bigr].$$

Put $z^D_n=\chi_j(n)\mathbf 1[\lambda^j(n)=D]\,w^D(m_n)$, a sequence supported in $I_D$, and

$$Z(k_1,\dots,k_j)=\frac1{NP_j}\sum_{D\in\mathcal C_j}\Bigl\|\sum_nz^D_n\Bigr\|^2.$$

In particular $Z()=\|N^{-1}\sum_{n\in B'}w^\emptyset(m_n)\|^2$.

*One differencing step.* Let $j\le\ell-2$ and $\iota$ so large that $R\sigma_{j+1}\le P_j$. Apply Lemma 2.1 to each $(z^D_n)$ with $P=P_j$ and $k=\sigma_{j+1}$, and add over $D$. The expression in brackets, summed over $D$, is nonnegative, so $P_j+R\sigma_{j+1}$ may be replaced by $2P_j$. For $k_{j+1}=r\sigma_{j+1}$, (5.4) gives

$$\sum_D\sum_n\langle z^D_n,z^D_{n+k_{j+1}}\rangle=\sum_n\chi_{j+1}(n)\bigl\langle F_{j+1}^{\lambda^{j+1}(n)},w^{\lambda^{j+1}(n)}(m_n)\bigr\rangle\le\sum_{D'\in\mathcal C_{j+1}}\Bigl\|\sum_nz^{D'}_n\Bigr\|\le N\bigl(C_*Z(k_1,\dots,k_{j+1})\bigr)^{1/2},$$

the last step by Cauchy–Schwarz. As $\sum_D\sum_n\|z^D_n\|^2\le N$, we conclude

$$Z(k_1,\dots,k_j)\le\frac2R+2\Bigl(C_*\max_{1\le r<R}Z(k_1,\dots,k_j,r\sigma_{j+1})\Bigr)^{1/2}.\tag{5.5}$$

*The last level.* Let $j=\ell-1$ and $f=f_\ell$. Unwinding the recursion, $\chi_j(n)\mathbf 1[\lambda^j(n)=D]=1$ if and only if $N\le n\le N'-o_*$ and $\lambda_s(n+o)=D_s$ for every $s\le j$ and every $o$ that is a sum of distinct elements of $\{k_{s+1},\dots,k_j\}$ (including $o=0$), where $o_*=k_1+\dots+k_j$. Each such condition is determined by the differences $m_{n+o'}-m_n$ over the set $\mathcal O$ of all $o$ and $o+k_s$ involved, $o'\ne0$; here $|\mathcal O|<2^\ell$ and $o'\le o_*\le2k_j$.

Fix $D\in\mathcal C_j$ and let $I=\{n\in I_D:n\le N'-o_*\}$, which we may assume nonempty. Then $P_j^{-1}\sum_nz^D_n=\sum_mc_mA_\ell^mf_D$ with $c_m\ge0$ and $\sum_mc_m\le1$, so that $|W|\le1$ in the notation of Lemma 2.4. Apply Lemma 3.1 on $I$ with $x_n=a(n)$, $b_{o'}(n)=a(n+o')-a(n)$ for $o'\in\mathcal O$, $q=2^\ell$ (unused coordinates set to $0$), $V=6\kappa^2$ and $\varepsilon/2$. Each $b_{o'}$ is increasing and varies on $I$ by at most $P_j\kappa o_*\alpha\le6\kappa^2$. For $\tfrac1{4M_\ell}\le|\theta|\le\tfrac12$ we may take $S=O(\alpha^{-1/2})$, because $\alpha|I|\le3\kappa$. Hence $|W(\theta)|\le\varepsilon/2+O(\alpha^{1/2})\le\varepsilon$, and Lemma 2.4 yields $P_j^{-2}\|\sum_nz^D_n\|^2\le\varepsilon+2\Gamma_{\ell-1}(f_D)$. As $\Gamma_{\ell-1}\ge0$,

$$Z(k_1,\dots,k_{\ell-1})\le\frac{|\mathcal C_{\ell-1}|P_{\ell-1}}N\bigl(\varepsilon+2Y_{\ell-1}\bigr)\le C_*(\varepsilon+2Y_{\ell-1}).\tag{5.6}$$

*Conclusion.* Define $y_0=\Gamma_0(f)$, $y_s=(\varepsilon+2y_{s-1})^{1/2}$, $\zeta_{\ell-1}=C_*(\varepsilon+2y_{\ell-1})$ and $\zeta_s=2/R+2(C_*\zeta_{s+1})^{1/2}$. By Lemma 4.3, (5.6) and (5.5), $Z(k_1,\dots,k_s)\le\zeta_s$ for all chains, so $\limsup_{N'}\|\mathbb E_{n\le N'}w^\emptyset(m_n)\|\le2\zeta_0^{1/2}$. The number $\zeta_0$ is a continuous function of $(1/R,\varepsilon,y_0)$, depending only on $\ell$ and $C_0$, that vanishes at $(0,0,0)$. Given a target, choose $R$ and $\varepsilon$, then $M_1,\dots,M_\ell$ in this order by Lemma 4.2 so that $y_0$ is small, then $Q$. $\square$

For general $f_\ell$ the same inequalities, with $1/R,\varepsilon\to0$ and $y_0\to|\!|\!|f_\ell|\!|\!|^{2^\ell}$, give $\limsup_{N}\|\mathbb E_{n\le N}w^\emptyset(m_n)\|\le C\,|\!|\!|f_\ell|\!|\!|^{2^{1-\ell}}$ with $C=C(\ell,C_0)$.

### 6. Conclusion

*Proof of Theorems 1 and 2.* We induct on $\ell$. The case $\ell=1$ is Lemma 5.2. Let $\ell\ge2$.

By [Hos09, Theorem 2 and §2.2] the system $(X,\mu,A_\ell,\dots,A_1)$ is a factor of a system $(X^*,\mu^*,A_\ell^*,\dots,A_1^*)$ on which every $F\in L^\infty(\mu^*)$ with $\mathbb E(F\mid\mathcal W)=0$ has $|\!|\!|F|\!|\!|_{A_\ell^*,\dots,A_1^*}=0$, where $\mathcal W=\bigvee_{s=1}^\ell\mathcal I(A_s^*)$. With $T_\ell^*=A_1^*$ and $T_s^*=A_1^*(A_{s+1}^*)^{-1}$ for $s<\ell$ this extends $(X,\mu,T_1,\dots,T_\ell)$. It suffices to prove the claim on the extension; we drop the stars.

Fix $f_1,\dots,f_{\ell-1}$ and let $\mathcal V$ be the set of $f\in L^\infty(\mu)$ for which $\mathbb E_{n\le N}\bigl(\prod_{i<\ell}T_i^{m_n}f_i\bigr)T_\ell^{m_n}f$ converges in $L^2$ to the corresponding linear limit. This is a linear space, closed in $L^\infty$ for the $L^2$ norm, since replacing $f$ by $f'$ moves either average by at most $\prod_{i<\ell}\|f_i\|_\infty\,\|f-f'\|$.

If $\mathbb E(f\mid\mathcal W)=0$, then $f\in\mathcal V$ with both limits zero, by Proposition 5.3 and, for the linear averages, [Hos09, Proposition 1] applied with $(S_1,\dots,S_\ell)=(T_\ell,T_1,\dots,T_{\ell-1})$; the seminorm there is $|\!|\!|\cdot|\!|\!|_{A_\ell^{-1},\dots,A_2^{-1},A_1}=|\!|\!|\cdot|\!|\!|_{A_\ell,\dots,A_1}$.

If $f=g_1\cdots g_\ell$ with $g_s\in L^\infty(\mathcal I(A_s))$, then $T_\ell^mg_1=g_1$ and $T_\ell^mg_{i+1}=T_i^mg_{i+1}$, so for every $m$

$$\Bigl(\prod_{i<\ell}T_i^mf_i\Bigr)T_\ell^mf=g_1\prod_{i<\ell}T_i^m(f_ig_{i+1}).$$

By the induction hypothesis $f\in\mathcal V$. Finite sums of such products form an algebra containing the indicators of $\bigcap_sE_s$, $E_s\in\mathcal I(A_s)$, hence are dense in $L^2(\mathcal W)$ by the $\pi$–$\lambda$ theorem. So $L^\infty(\mathcal W)\subset\mathcal V$, and writing $f_\ell=\mathbb E(f_\ell\mid\mathcal W)+(f_\ell-\mathbb E(f_\ell\mid\mathcal W))$ completes the proof. $\square$

**Remark 6.1.** The hypothesis that $(X,\mu)$ is standard can be dropped by passing to the law of the array $(f_i(T_1^{p_1}\cdots T_\ell^{p_\ell}x))_{i,p}$ under the shift action of $\mathbb Z^\ell$.

**Remark 6.2.** For $c>2$ one has $a''\to\infty$, consecutive indices have distinct lags, and there are no groups. That range is not covered, nor is the polynomial half of [Kuc26, Problem 31].

## References

Section, theorem, problem and equation numbers and page numbers follow the linked arXiv versions where one is given. Numbers in [BHK09] and [BKQW05] follow the authors' preprints. [Bos94] and [Fur81] are cited as described in later work.

- [BHK09] V. Bergelson and I. J. Håland Knutson. Weak mixing implies weak mixing of higher orders along tempered functions. Ergodic Theory Dynam. Systems 29 (2009), 1375–1416. [doi:10.1017/S0143385708000862](https://doi.org/10.1017/S0143385708000862).
- [BKQW05] M. Boshernitzan, G. Kolesnik, A. Quas and M. Wierdl. Ergodic averaging sequences. J. Anal. Math. 95 (2005), 63–103. [doi:10.1007/BF02791497](https://doi.org/10.1007/BF02791497).
- [Bos94] M. Boshernitzan. Uniform distribution and Hardy fields. J. Anal. Math. 62 (1994), 225–240. [doi:10.1007/BF02835955](https://doi.org/10.1007/BF02835955).
- [Das25] L. Daskalakis. Ergodic theorems for bilinear averages, Roth's theorem and corners along fractional powers. 2025. [arXiv:2504.18307v1](https://arxiv.org/abs/2504.18307v1).
- [DKKST24] S. Donoso, A. Koutsogiannis, B. Kuca, W. Sun and K. Tsinas. Seminorm estimates and joint ergodicity for pairwise independent Hardy sequences. 2024. [arXiv:2410.15130v3](https://arxiv.org/abs/2410.15130v3).
- [DKS25] S. Donoso, A. Koutsogiannis and W. Sun. Joint ergodicity for functions of polynomial growth. Israel J. Math. 268 (2025), 315–363. [doi:10.1007/s11856-025-2737-y](https://doi.org/10.1007/s11856-025-2737-y), [arXiv:2301.06911v2](https://arxiv.org/abs/2301.06911v2).
- [FK78] H. Furstenberg and Y. Katznelson. An ergodic Szemerédi theorem for commuting transformations. J. Anal. Math. 34 (1978), 275–291. [doi:10.1007/BF02790016](https://doi.org/10.1007/BF02790016).
- [Fra10] N. Frantzikinakis. Multiple recurrence and convergence for Hardy sequences of polynomial growth. J. Anal. Math. 112 (2010), 79–135. [doi:10.1007/s11854-010-0026-z](https://doi.org/10.1007/s11854-010-0026-z), [arXiv:0903.0042v6](https://arxiv.org/abs/0903.0042v6).
- [Fra15] N. Frantzikinakis. A multidimensional Szemerédi theorem for Hardy sequences of different growth. Trans. Amer. Math. Soc. 367 (2015), 5653–5692. [doi:10.1090/S0002-9947-2014-06275-2](https://doi.org/10.1090/S0002-9947-2014-06275-2), [arXiv:1202.4784v1](https://arxiv.org/abs/1202.4784v1).
- [Fra16] N. Frantzikinakis. Some open problems on multiple ergodic averages. Bull. Hellenic Math. Soc. 60 (2016), 41–90. [arXiv:1103.3808v3](https://arxiv.org/abs/1103.3808v3).
- [FrK25] N. Frantzikinakis and B. Kuca. Ergodic averages for sparse corners. 2025. [arXiv:2510.27627v4](https://arxiv.org/abs/2510.27627v4).
- [Fur81] H. Furstenberg. Recurrence in ergodic theory and combinatorial number theory. Princeton Univ. Press, 1981.
- [Hos09] B. Host. Ergodic seminorms for commuting transformations and applications. Studia Math. 195 (2009), 31–49. [doi:10.4064/sm195-1-3](https://doi.org/10.4064/sm195-1-3), [arXiv:0811.3703v1](https://arxiv.org/abs/0811.3703v1).
- [KN74] L. Kuipers and H. Niederreiter. Uniform distribution of sequences. Wiley, 1974.
- [KT26] A. Koutsogiannis and K. Tsinas. Ergodic averages for sparse sequences along primes. J. Mod. Dyn. 22 (2026), 1–71. [doi:10.3934/jmd.2026001](https://doi.org/10.3934/jmd.2026001), [arXiv:2309.04939v1](https://arxiv.org/abs/2309.04939v1).
- [Kuc26] B. Kuca. Joint ergodicity – 40 years on. 2026. [arXiv:2603.18974v1](https://arxiv.org/abs/2603.18974v1).
- [Tao08] T. Tao. Norm convergence of multiple ergodic averages for commuting transformations. Ergodic Theory Dynam. Systems 28 (2008), 657–688. [doi:10.1017/S0143385708000011](https://doi.org/10.1017/S0143385708000011), [arXiv:0707.1117v3](https://arxiv.org/abs/0707.1117v3).
