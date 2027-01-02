# Proof of the vanishing of homology growth

This document describes the Lean proof of `HomologyGrowth.vanishes_homology_growth`. The numbers of sections and statements are those used in the comments of the Lean code. Citations in square brackets refer to the references in [README.md](README.md). Every ingredient of the proof, including the classical theorems named below, is proved in Lean from Mathlib and the TauCeti library.

## 1. Statement and architecture

### 1.1 The statement

Let $\Gamma$ be a group and $\Lambda\subset\Gamma$ a subgroup of finite index. Homology is Mathlib's `groupHomology` with trivial coefficients (`Hom`). We consider
$$b_j(\Lambda;K)=\frac{\dim_KH_j(\Lambda;K)}{[\Gamma:\Lambda]},\qquad t_j(\Lambda)=\frac{\log|H_j(\Lambda;\mathbb Z)_{\mathrm{tors}}|}{[\Gamma:\Lambda]},$$
called `betti` and `tors`. A sequence of finite index subgroups is *admissible* (`Admissible`) if for each $\gamma\in\Gamma$ of infinite order the proportion `fixRatio` of cosets fixed by $\gamma$ tends to $0$. Homology growth *vanishes in degrees $j\le n$* (`Vanishes Γ n`) if along every admissible sequence and for every $j\le n$ the torsion of $H_j(\Lambda_i;\mathbb Z)$ is finite, $H_j(\Lambda_i;K)$ is finite dimensional over every field $K$, $t_j\to0$, and $b_j\to0$ uniformly in $K$.

Let $F$ be a number field and $S$ a finite set of places of $F$ containing all archimedean places. In Lean the variable `S` holds only the finite places, and `InS S v` adds the archimedean ones. A place $v$ *splits* an $F$-algebra $A$ (`Splits A v`) if $F_v\otimes_FA$ has a nonzero nonunit. The space $V$ is the right vector space $D^m$ with an $\varepsilon$-hermitian form `Form`. The group $G(F)$ (`G`) consists of the isometries of reduced norm one, computed through every splitting of $M_m(D)$ over an algebraic closure; the existence of a splitting is part of the conclusion. An $S$-arithmetic subgroup (`IsSArith`) is a subgroup of $G(F)$ commensurable with the stabilizer of $\mathcal O_{F,S}L$ for a full $\mathcal O_F$-lattice $L$.

**Theorem A** (`ThmA`). Let $E/F$ be quadratic, $D$ a central division algebra of degree $d$ over $E$ with an involution of the second kind, and $h$ a nondegenerate hermitian form in $m\ge2$ variables over $D$. If some place of $S$ splits in $E$ and either $h$ is anisotropic or $d=1$, then homology growth vanishes in degrees $j\le m-2$ for every $S$-arithmetic subgroup of $\mathrm{SU}(V,h)$.

**Theorem B** (`ThmB`, `ConclB`). Let $h$ be an anisotropic form in $\ell$ variables of one of the types below, and $v\in S$ a place with weight $w_v\ge1$. Then homology growth vanishes in degrees $j\le w_v-1$ for every $S$-arithmetic subgroup of $G(F)$. Here $\omega_s(\ell)=\lfloor(\ell+1)/(s+1)\rfloor$ (`wUnif`), and $\omega(\rho)=\max\{1,\lfloor\rho/2\rfloor\}$ for $\rho\ge1$ and $\omega(0)=0$ (`wSig`), where $\rho=\min(p,q)$ for the signature $(p,q)$ at a real place (`rho`).

| Type | Form | Weight $w_v$ | Lean |
|---|---|---|---|
| (O) | quadratic over $F$ | real $v$: $\omega(\rho)$; complex $v$: $\omega_2(\ell)$; finite $v$: $\omega_5(\ell)$ | `wO` |
| (U) | hermitian over quadratic $E/F$ | $v$ not split in $E$: $\omega(\rho)$ if real, $\omega_3(\ell)$ if finite | `wU` |
| (C) | quaternionic hermitian, canonical involution | $D_v$ split: $\omega_1(\ell)$; real $v$ with $D_v\cong\mathbb H$: $\omega(\rho)$ | `wC` |
| (D) | quaternionic skew-hermitian, canonical involution | real $v$ with $D_v\cong\mathbb H$: $\omega_2(\ell)$ | `wD` |

All other places have weight $0$, so nothing is asserted there.

### 1.2 Architecture

The proof lives in five folders under `HomologyGrowth/`, each with a namespace of the same name. In each section below, names are relative to the namespace of the folder treated there.

- `CheapRebuilding/`: finite type, Brown's criterion and cheap rebuilding (Section 2).
- `AcyclicityTheory/`: acyclicity of posets and complexes (Sections 3 and 4) and the thickening map (Section 5.2).
- `FormTheory/`: forms, elements of infinite order and the assembly of both theorems (Sections 3 and 4).
- `ReductionTheory/`: finiteness properties (Section 5).
- `Shared/`: the interface between the parts, the central torus of Theorem A and the finite places in the isotropic case.

`Shared.Theory` in `Shared/Base.lean` is the interface to Section 2. `T.FP Γ` means that $\Gamma$ is of type $FP_\infty$, and `T.Ch Γ w` means that $w=0$ or that $\Gamma$ is of type $FP_\infty$ and cheap in all degrees below $w$. Outside Section 2, complexes are sets of lists. `Shared.Acyc C k` says that every cycle on lists of length less than $k$ bounds, which is $(k-2)$-acyclicity in the usual indexing. `Shared.Sp` bundles a form, and `Shared.Sp.bgrp Γ B Z` is the subgroup of $\Gamma$ preserving each block in $B$ and fixing $Z$ pointwise.

`Shared.assemble'` supplies the concrete theory `CheapRebuilding.cheapC'` and the thickening map `AcyclicityTheory.pushC` to `Shared.assemble`, which combines the remaining parts.

## 2. Cheap rebuilding with infinitely many orbits

The method is cheap rebuilding [ABFG] in its algebraic form [CR]. The Lean development proves all of it directly.

### 2.1 Complexes, finite type and Brown's criterion

A complex `Cx G` is a based free abelian group with a degree function, a differential and an action of $G$ on the basis. Degree $0$ carries the augmentation, so augmented degree $r+1$ is homological degree $r$. A finite partial free resolution `Cx.Res X n` is exact in augmented degrees below $n$. The group $G$ is of type $FP_\infty$ (`Cx.FP`) if such resolutions exist for every $n$.

`Cx.exists_repl` builds a projective replacement of a complex of permutation modules with finitely many orbits by iterated mapping cones, in the manner of [Bro82] and [CR, Proposition 2.4], and carries an invariant along the construction. `Cx.res_succ` extends a partial resolution by one degree when its cycles die in a complex with finitely many orbits. Iterating this gives Brown's criterion [Bro87] for an essentially acyclic system of such complexes whose stabilizers are of finite type (`Cx.fp_of_system`). The forms used later are `Shared.BarFilt`, a filtration of the bar complex, and `Theory.fp_act`, an action on one acyclic poset with finitely many orbits and stabilizers of finite type. Finite type passes to finite index subgroups and overgroups.

### 2.2 Domination and cheapness

`DomD` records a domination of a complex below augmented degree $k$: maps $u$ to and $v$ from a based free abelian group $E$ with an endomorphism $\partial_E$, and a homotopy between $vu$ and the identity on chains of degree below $k$. The group $E$ carries no grading. `Dom deg d k R M` asks that $E$ have rank at most $R$ and that all four maps have $\ell^1$ norm at most $M$. This replaces the homotopy retracts of [CR, §5.1].

For a finite set $W\subset G$, a finite $G$-set $\Omega$ and an integer $T\ge1$, the cost `beta` is
$$\beta_W(\Omega,T)=\frac{|\Omega|}{T}+\sum_{\gamma\in W}\#\{\omega\in\Omega:\text{the }\langle\gamma\rangle\text{-orbit of }\omega\text{ has fewer than }T\text{ elements}\}.$$
A free complex is cheap below augmented degree $K$ (`CheapF`) if there are a finite set $W$ of elements of infinite order, $\kappa\ge0$ and $e\in\mathbb N$ such that for every integer $T\ge1$ and every finite $G$-set $\Omega$ the complex evaluated on $\Omega$ is dominated below $K$ with rank at most $\kappa\,\beta_W(\Omega,T)$ and norms at most $(T+1)^e$. A group is cheap below $K$ (`Cx.CheapAt`) if some finite partial resolution is. `Cx.ChG G w` is the concrete meaning of `T.Ch`.

### 2.3 Permanence

- *Cyclic groups.* On each orbit of an element $a$ of infinite order, `Mark` selects one point every $T$ steps, with gaps shorter than $2T$. Collapsing to these points, as in [CR, Example 5.4], gives a domination of rank at most $2\beta_{\{a\}}(\Omega,T)$ with norms at most $2T+2$ (`cheap_cyc`, `Cx.cycX_cheap`).
- *Sums and cones.* Dominations combine under direct sums (`Dom.sum`) and mapping cones (`Dom.cone`, `Cx.cheap_cone`); compare [CR, Lemma 5.5 and Proposition 5.6].
- *Induction.* A sum of induced cheap resolutions of stabilizers is cheap (`Cx.cheap_ind`).
- *Transfer.* If the identity of a finite free complex factors up to homotopy through a cheap complex in the relevant degrees, the first complex is cheap (`Cx.Cheap.transfer`); compare [CR, Lemma 5.13].
- *Restriction.* Cheapness passes to finite index subgroups by evaluating on the induced $G$-set (`Cx.ChG.sub`).

### 2.4 Combination and vanishing

**Proposition 2.6** (`Cx.cheapAt_of_cx`). Let $G$ be of type $FP_\infty$ and $X$ an augmented complex of permutation modules, exact in augmented degrees below $K-1$, with arbitrarily many orbits. If the stabilizer of each cell of augmented degree $r$ with $1\le r<K$ is cheap below $K+1-r$, then $G$ is cheap below $K$.

*Proof.* A finite partial resolution $C$ of $G$ maps to $X$ (`Cx.exists_cmp`), and the map factors through a subcomplex with finitely many orbits (`Cx.exists_fin_sub`). Its projective replacement by induced cheap resolutions is cheap. The replacement maps back to $C$, the composite is homotopic to the identity, and `Cx.Cheap.transfer` applies. $\square$

The published combination theorems [ABFG, Theorem 10.9] and [CR, Theorem 3.6] require finitely many orbits. Here that condition is dropped because $G$ is known to be of finite type. For graphs compare [Usch, Lemma 5.4], which goes back to Gaboriau.

`Theory.comb` (`comb_ch`) applies this to the order complex of a poset on which a normal subgroup $N$ acts trivially. The complex is truncated after chains of length $a$ and continued by cells with stabilizer $N$ (`Cx.exists_cont'`). A chain of length $r\le a$ needs a stabilizer of weight $w+1-r$, and $N$ needs weight $w-a$. With $a=w$ and $N=1$ this is Proposition 2.6 for posets.

**Lemma 2.7** (`vanishes_of_cheapAt`). If $G$ is cheap below augmented degree $K$ and $n+1<K$, then homology growth vanishes in degrees $j\le n$.

*Proof.* For each subgroup $\Lambda$ and each $T$, `exists_embed` injects $H_j(\Lambda;R)$ into a cokernel presented by the domination. Over a field this bounds the dimension by the rank of $E$, independently of the field. For torsion, `exists_torsion_reps` shows that if a subgroup of $\mathbb Z^\alpha$ is spanned by vectors of $\ell^1$ norm at most $M\ge1$, its saturation meets at most $M^{|\alpha|}$ cosets; the proof uses a nonsingular minor and bounds its determinant by the product of the column norms. Compare [CR, (1.1)]. Along an admissible sequence the normalized cost is eventually below $1/T+\varepsilon$ (`beta_eventually`). Since $\log(T+1)/T\to0$, both quantities tend to $0$ (`growth_zero`). $\square$

**Lemma 2.8.** Let $G$ be of type $FP_\infty$.
1. (`ch_normal`) If a normal subgroup $N$ is cheap, so is $G$. Apply Proposition 2.6 to the complex of all lists in $G/N$, whose stabilizers equal $N$. No finiteness of $G/N$ is needed, although the comment on `Theory.ch_normal` mentions Bieri's theorem.
2. (`ch_cyclic`) If $G$ has an infinite cyclic normal subgroup, $G$ is cheap in all degrees.

## 3. Groups of outer type $A$

### 3.1 Proof of Theorem A

Names in this section are in `FormTheory` unless qualified. The conventions on forms are those of [Sch, Ch. 10]. Splittings exist (`nonempty_splitting`, `splitC`).

Since some place of $S$ splits in $E$, there is a norm-one $S$-unit $z\in E$ of infinite order (`Shared.exists_sUnit`, using `ReductionTheory.exists_normOne_unit_of_infinitePlace` at archimedean places); compare [AGN, Lemma 37].

Let $\mathcal P$ (`posetA`) be the poset of proper nonzero nondegenerate subspaces. It is $(m-3)$-acyclic (`acyc_posetA`). If $h$ is anisotropic this is the homological Solomon–Tits theorem [Sol], [AB, §4.12] (`AcyclicityTheory.solomon_tits`). If $d=1$ and $h$ is isotropic it is the homological form of the theorem of Devillers, Gramlich and Mühlherr [DGM] (`AcyclicityTheory.dgm`). For a finite set of nondegenerate subspaces the latter proof chooses a generic line $L$ with $W+L$ nondegenerate for each of them (`AcyclicityTheory.exists_generic`). The subspaces with this property form a contractible poset, the hyperplanes are attached to it, and their links are treated by induction in a more general form with finitely many auxiliary complements (`AcyclicityTheory.pacyc_phan`).

The stabilizer of a flag is the block group of the associated orthogonal decomposition, which is of finite type by Section 5. For a subspace $W$ of dimension $a$, let $\varphi(y)$ act by $y^{m-a}$ on $W$ and by $y^{-a}$ on $W^\perp$ (`Form.torus`). This is an isometry of reduced norm one through every splitting (`det_split`). A power of $\varphi(z)$ lies in $\Gamma$ and is central in the stabilizer of every flag containing $W$ (`Shared.torusC`). These are the tori of [AGN, §6.2]. Each stabilizer is therefore cheap in all degrees (`ch_of_central`), Proposition 2.6 makes $\Gamma$ cheap below degree $m-1$ (`ch_A`), and Lemma 2.7 concludes.

### 3.2 The range

The interpretation of the range in terms of local ranks is outside Lean; see Section 6.

## 4. Other classical groups

Names in this section are in `FormTheory` unless qualified.

### 4.1 Groups attached to subspaces

Let $h$ be anisotropic. Every subspace has an orthogonal basis. For $U\subset V$, $\Gamma_U$ (`Shared.Sp.InU`) is the set of elements of $\Gamma$ acting trivially on $U^\perp$, and `Shared.Sp.wt v U` is the weight of $U$ at $v$.

**Lemma 4.1.**
1. An anisotropic form has no nontrivial unipotent isometry (`Form.Aniso.eq_one_of_unipotent`). The proof does not use this fact: the finiteness of the block groups is proved directly in Section 5.1.
2. (`infC`) If $w_v(U)\ge1$, then $\Gamma_U$ contains an element of infinite order.

*Proof of (2).* The element is constructed explicitly. A `Skew U c` is a skew-adjoint endomorphism with image in $U$ whose square on its image is a scalar $c\in F$, together with an invertible anticommuting endomorphism. If $c$ is a square in $F_v$ (`LocSq`), the field $F(\sqrt c)$ is embedded in the endomorphisms of the image and has a norm-one $S$-unit of infinite order (`Skew.exists_inU`). Conjugation by the anticommuting element realizes the involution, so the square of a norm-one element acts with reduced norm one. A suitable even power of the unit then lies in $\Gamma_U$ (`Emb.exists_inU`). The endomorphism is chosen as follows.
- Signature rows (`hasInf_sig`) and complex places in type (O) (`hasInf_complex`): the rotation `skewPair` in the plane of two orthogonal vectors $x,y$, where $c=-h(x,x)h(y,y)$.
- Finite places in types (O) and (U) (`hasInf_fin`): take $x$ and four vectors orthogonal to $x$ and pairwise orthogonal for the trace form. In type (U) these come from two further lines and a purely imaginary scalar. The five-dimensional quadratic form is isotropic over $F_v$ (`iso_five`, from TauCeti), and an approximation of an isotropic vector gives a second vector $y$ for which $c$ is a local square.
- Type (C) with $D_v$ split (`skewLine`): multiplication on one line by a pure quaternion whose square is a local square.
- Type (D) (`quartPair`, `Quart.exists_inU`): a skew-adjoint endomorphism on a plane generating a quartic field whose fixed field is complex at $v$. $\square$

### 4.2 Recursion over orthogonal decompositions

For a finite family $B$ of pairwise orthogonal subspaces, `grp Γ B` is the group of elements of $\Gamma$ preserving each member and fixing the complement of their sum.

**Proposition 4.2** (`Rec.ch`, with data `Rec`). Suppose each subspace $U$ has a weight $w(U)$ such that $\Gamma_U$ has an element of infinite order when $w(U)\ge1$, and when $w(U)\ge2$ there is a $(w(U)-2)$-acyclic poset $P(U)$ on which elements fixing $U$ pointwise act trivially. Suppose further that each chain of length at most $w(U)$ in $P(U)$ determines an orthogonal decomposition of $U$ into proper nonzero blocks of total weight at least $w(U)$, permuted by the stabilizer of the chain and such that preserving each block fixes the chain. Then `grp Γ B` is cheap with weight $\sum_{b\in B}w(b)$.

*Proof.* Induct on $\sum_{b\in B}(\dim b)^2$. Pick $U\in B$ of positive weight and let $B'=B\setminus\{U\}$. If $w(U)=1$, an element of infinite order in $\Gamma_U$ commutes with `grp Γ B'` and raises its weight by one (`ch_succ_of_commute`). Otherwise apply `Theory.comb` to $P(U)$ with $N=$ `grp Γ B'` and $a=w(U)$. For a chain with blocks $C$, the group `grp Γ (B'∪C)` is cheap by induction and is normal of finite index in the stabilizer, so Lemma 2.8(1) applies. $\square$

### 4.3 The uniform case

**Lemma 4.3** (`AcyclicityTheory.rank_selection`). For $A\subset B$ and a set $R$ of $r$ integers strictly between $\dim A$ and $\dim B$, the poset of subspaces between $A$ and $B$ with dimension in $R$ is $(r-2)$-acyclic.

This is the classical fact that rank selection preserves the Cohen–Macaulay property [Bac]. The proof works in a ranked modular lattice and avoids the Künneth formula by proving a stronger statement: joining the poset to any context of acyclicity $b$ raises the acyclicity by $r$ (`AcyclicityTheory.Ranked.full_stable`, `AcyclicityTheory.Ranked.sel_stable`).

**Proposition 4.4** (`recUnif`). Let $s\ge1$ and suppose $\Gamma_U$ has an element of infinite order whenever $\dim U\ge s$. Then $\Gamma$ is cheap with weight $\omega_s(\ell)$.

*Proof.* Give $U$ weight $\omega_s(\dim U)$ and take as $P(U)$ the subspaces of $U$ whose dimension is congruent to $0$ or $-1$ modulo $s+1$ (`ranks`). There are at least $\omega_s(\dim U)$ such dimensions, and for each flag the blocks of the associated decomposition have total weight at least $\omega_s(\dim U)$. $\square$

### 4.4 The indefinite case

At a real place in the signature rows, each subspace has a signature (`sigLat`, `Sign.rho`). Let $\mathcal F(U)$ be the complex of finite sets of pairwise orthogonal subspaces of $U$ of signature $(1,1)$. Its one-skeleton is related to the orthogonality graph of [AGN, §6.1]; for other frame complexes see [Vog] and [PW].

**Lemma 4.5** (`AcyclicityTheory.acyc_attach`). Let $Y$ be a full subcomplex of $X$. If $Y$ is $k$-acyclic and for each nonempty simplex $\sigma$ without vertices in $Y$ its link in $Y$ is $(k-|\sigma|)$-acyclic, then $X$ is $k$-acyclic.

**Lemma 4.6** (`AcyclicityTheory.SL.acyc_frames_aux`). If $p(U),q(U)\ge2k+3$ and $p(U)+q(U)\ge4k+7$, then $\mathcal F(U)$ is $k$-acyclic. (In Lean, `AcyclicityTheory.SL.SigOK` uses the shifted index $k+2$.)

*Proof.* Induct on $\dim U$ in an abstract lattice with signatures. Assume $p\ge q$ and choose $e=L+L'$ with $L$ a positive and $L'$ a negative line. Apply Lemma 4.5 twice: first to pass from the star of $e$ to the subcomplex spanned by $e$ and the vertices in $L^\perp$, then to all of $\mathcal F(U)$. Each link is the complex of a smaller subspace satisfying the hypothesis for a lower $k$. $\square$

`AcyclicityTheory.planesC` exports the consequence used: if $w\ge2$ and $p(U),q(U)\ge2w$, the face poset of $\mathcal F(U)$ is $(w-2)$-acyclic.

**Proposition 4.7** (`recSig`). $\Gamma$ is cheap with weight $\omega(\rho(V))$.

*Proof.* Give $U$ weight $\omega(\rho(U))$ and use the face poset of $\mathcal F(U)$. For a chain whose largest simplex has $t$ members, the blocks are these members and the complement of their span in $U$. Their total weight $t+\omega(\rho(U)-t)$ is at least $\omega(\rho(U))$. $\square$

### 4.5 Proof of Theorem B

`ch_B` selects Proposition 4.4 or 4.7 according to the row of the table, and `asmB` applies Lemma 2.7.

## 5. Finiteness properties

Classically, $S$-arithmetic groups are of type $FP_\infty$ by [BS73] and [BS76]. The Lean proof establishes this directly for the block groups it needs.

### 5.1 Anisotropic forms

Names are in `ReductionTheory`. The data `Dat` describe $V$ as $\mathbb Q^n$ with a symmetric rational form $J$ obtained from $h$, operators $c_j$ encoding the action of $D$ and the block projections, fixed vectors spanning the subspace on which the group acts trivially, and a shift $s$ supported exactly on $S$. Anisotropy means that for $x\ne0$ some $J(x,c_jx)$ is nonzero.

A point of the model space is a lattice at bounded distance from its $J$-dual together with a positive definite real form dominating the forms $Jc_j$. Such a lattice has no short vectors and hence, by Minkowski's theorem, a short spanning set (`short_span`). The data recorded in this frame take finitely many values, so the action is cobounded (`Dat.cob`). Clamping the lattice between $s^tL_0$ and $s^{-t}L_0$ (`Dat.clamp`) and clamping the eigenvalues of the form gives a coarse combing of the full unitary block group (`combed_grp`).

The combing passes to the kernel of a determinant character (`Combed.ker`, `combed_ker`): the central scalars meet the kernel in a finite group and their image is cotorsion in the image of the character. The determinant over $E$ is the $d$-th power of the reduced norm (`detE_eq`). A combing yields a filtration of the bar complex (`Comb.barFilt`), and `fpAnisoC` concludes.

### 5.2 Isotropic forms

Here $D=E$. `Shared.IDat` is a rational model with $J$ a multiple of $\operatorname{Tr}_{E/\mathbb Q}\circ h$ and operators spanning a product of copies of $E$, one for each block and one for the complement. The spectral projections of the complexified algebra give a base form whose adjoint preserves the algebra (`FormTheory.exists_base_form`).

*Thickening* (`AcyclicityTheory.pushC`). On the convex set of positive definite forms compatible with the base form, each form is replaced by its geometric mean with its $J$-dual (`AcyclicityTheory.Iso.exists_mean`). For a threshold $\theta$, let $W_k$ be the span under the algebra of the lattice vectors of squared length at most $\theta/4^k$. Then $W_0$ is totally isotropic and the $W_k$ form a decreasing, eventually zero flag. Each step multiplies squared lengths along $W_k$ by $4$ and along its image under the Cartan involution by $1/4$ (`AcyclicityTheory.Iso.exists_push`). In the result every nonzero lattice vector has squared length at least $\theta$ (`AcyclicityTheory.Iso.Par.thick`). The map is equivariant and sends nearby forms to comparable ones.

*Archimedean part* (`ReductionTheory.cobC`). Thick configurations fall into finitely many classes (`ReductionTheory.IC.classes`). Each point of the convex set is labelled by the group elements carrying a fixed form near the thickened form. Cycles in the group are realized by straight simplices, subdivided and pushed back (`AcyclicityTheory.Iso.Labeled.barFilt`). `FormTheory.instC` transports this to the block groups.

*Finite places* (`Shared.fp_sgrp`). Consider the lattices commensurable with $L$ through powers of an element $\pi$ supported exactly on $S$ (`Shared.exists_shift`), at bounded distance from their dual and nearly stable under $\mathcal O_E$ and the block projections. This family is closed under clamping and hence coarsely contractible. With finitely many orbits and stabilizers of finite type, Brown's criterion applies (`Shared.LSys.fp_of_lsys`, `Shared.CSpace.fp_group`).

*Determinant one* (`FormTheory.isoDetC`, `Shared.fpIsoC`). A torsion-free central group of scalars meets the kernel of the determinant trivially and has cotorsion image, so the kernel is a retract of a finite index subgroup and inherits finite type (`Shared.fp_ker`).

## 6. Material outside the Lean proof

The following statements belong to the original written account of the result. They are not part of the checked theorem.

**Bounds for single subgroups.** The estimates inside the proof of Lemma 2.7 give, for each finite index subgroup $\Lambda$ and $T\ge1$, bounds $\dim_KH_j(\Lambda;K)\le C_0\beta_W(\Gamma/\Lambda,T)$ and $\log|H_j(\Lambda;\mathbb Z)_{\mathrm{tors}}|\le C_0\beta_W(\Gamma/\Lambda,T)(1+\log T)$. No such statement is exported.

**Admissible sequences.** Farber sequences [ABFG, Definition 10.1] and residual chains are admissible, which is checked outside the compared theorem (Section 7). The family of principal congruence subgroups $\Gamma(N)$ is admissible as $N\to\infty$ through integers prime to the finite places of $S$.

**Corollary C.** Let $\Gamma$ and $n$ be as in Theorem A or B.
1. Suppose $S$ consists of the archimedean places, $G$ is $F$-almost simple, and the product of the adjoint groups of its noncompact factors has real rank at least $2$ and property (T). Then $b_j$ and $t_j$ tend to $0$ for $j\le n$ along every sequence of finite index subgroups with index tending to infinity. The reason is that the invariant random subgroups induced by such a sequence converge to the trivial subgroup [7s, Theorem 4.4 and Corollary 4.7], so the sequence is admissible.
2. For principal congruence subgroups $\Gamma(N)$ with $N$ prime to the finite places of $S$, one has $b_j,t_j=O(\log\log N/\log N)$, and along $N=N_0p^k$ one has $O([\Gamma:\Gamma(N)]^{-\delta})$ for some unspecified $\delta>0$. These follow from the bounds above and lower bounds on the order of the elements of $W$ modulo $N$.

**The range of Theorem A.** If $v$ splits in $E$ and $D$ remains a division algebra above $v$, the local group is $\mathrm{SL}_m(D_w)$ of rank $m-1$. When this is the only place of $S$ at which $G$ is isotropic, Theorem A covers all degrees below the rank. Examples are the cocompact lattices in $\mathrm{SL}_m(\mathbb R)$ of [AGN, §6.2] ($F=\mathbb Q(\sqrt2)$, $E=F(2^{1/4})$, the standard form), analogous lattices in $\mathrm{SL}_m(\mathbb C)$ ($F=\mathbb Q(2^{1/3})$, $E=F(\sqrt{-1})$), in $\mathrm{SL}_m(\mathbb H)$ with a suitable quaternion algebra, and in $\mathrm{SL}_m(F_v)$ for a finite place. For isotropic forms of Witt index $r$ with $d=1$, [ABFG] gives the range $j<r$, where $2r\le m$; for hermitian forms in $m\ge3$ variables over a real quadratic field, Theorem A covers all degrees below the real rank $m-1$. Combined with Corollary C(1), this gives for each $m\ge3$ cocompact lattices in $\mathrm{SL}_m(\mathbb R)$ and $\mathrm{SL}_m(\mathbb C)$ for which [CEP, Conjecture 1.15] holds along all sequences of their finite index subgroups with index tending to infinity.

**Local ranks in Theorem B.** Up to isogeny, the local groups and ranks (compare [Tit]) are $\mathrm{Sp}_{2\ell}(F_v)$ of rank $\ell$ for (C) with $D_v$ split, $\mathrm{SO}_\ell(\mathbb C)$ and $\mathrm{SO}^*(2\ell)$ of rank $\lfloor\ell/2\rfloor$ for the rows with $s=2$, rank at least $\lfloor(\ell-2)/2\rfloor$ for (U) at finite places, at least $\lceil(\ell-4)/2\rceil$ for (O) at finite places, and $\mathrm{SO}(p,q)$, $\mathrm{SU}(p,q)$, $\mathrm{Sp}(p,q)$ of rank $\rho$. For example, degree $2$ is reached for cocompact lattices in $\mathrm{Sp}_{10}$ from quaternionic hermitian forms in five variables and in $\mathrm{SO}(p,6)$, $\mathrm{SU}(p,6)$, $\mathrm{Sp}(p,6)$ with $p\ge6$.

**Limits of the method.** Theorem A does not apply to lattices coming from division algebras ($m=1$), which include all cocompact lattices arising from inner forms of type $A$. In Theorem B the loss has the following source. In a complex of permutation modules the vertices must already carry the full weight. Together with the bounds of Lemmas 4.3 and 4.6 this costs about a factor of two. For $s=1$, $(\ell-3)$-acyclicity of the complex of orthogonal frames of lines would give $j\le\ell-2$; compare [PW, §6.3].

## 7. Checks on the definitions

`HomologyGrowth/Sanity.lean` is outside the compared theorem. It checks that $b_0=1/[\Gamma:\Lambda]$ (`betti_zero`) and that $H_1$ is the abelianization (`h1`), that fixed cosets are as in [AGN, Lemma 12] (`fixed_iff`), that Farber sequences and residual chains are admissible (`Farber.admissible`, `residual_admissible`), the meaning of splitting (`splits_fin_iff`) and of $S$-integers (`suppIn_iff`), and that the hypotheses of both theorems can be met (`instanceA`, `instanceB`).

## 8. Reused code

Auxiliary chain, coboundary, prism, subdivision and homotopy operators in `ReductionTheory/Coarse.lean` and `AcyclicityTheory/Subdiv.lean` are adapted from [constantterm/gln](https://github.com/constantterm/gln) (Apache-2.0). The [TauCeti library](https://github.com/TauCetiProject/TauCeti) supplies facts on central simple algebras and integral traces, duality of lattices, local isotropy of quadratic forms, squares in local fields and places of extensions of number fields.
