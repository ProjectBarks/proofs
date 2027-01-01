# Structure of the proof

This note follows the Lean proof of `TernaryKernel.congruence_subgroup_property`. Folders are relative to `TernaryKernel/`. Lean names are given with the namespace in which they live, shortened after its first mention in a section. Bracketed numbers refer to the references in [README.md](README.md). Sections, lemmas and propositions carry the numbers used in the comments of the Lean code, which come from the written proof that was formalized. Where the Lean proof takes another route than that draft, this note describes the Lean route and says so.

The general scheme, in which each layer of the congruence kernel is excluded by counting elements that commute with an element moving that layer, comes from the proof for quaternion algebras [11]. The equidistribution estimate of Lemma 6, the construction of the finite quotient in Section 8 and the adaptation of both windows to the case where $t$ moves them come from the proof for cubic division algebras [12]. Both were produced by AI agents in the same proof search.

## 1. The statement

`TernaryKernel.congruence_subgroup_property` is proved as `CoreLib.main` in `Main.lean`, with no hypothesis.

**Theorem 1.** Let $K$ be an imaginary quadratic field, $h$ a definite hermitian form on $K^3$ and $G=SU(K^3,h)$. For every $\mathcal O_K$-lattice $L$ and every finite set $S$ of places containing the archimedean place and a prime $p$ that splits in $K$, the completion $\widehat G$ induces the S-arithmetic topology on $G(\mathbb Q)$ (`InducesArithmeticTopology`), the map $\theta:\widehat G\to G(\mathbb A_S)$ is surjective and its kernel $C^S(G)$ is trivial. For every prime $p$ splitting in $K$, every finite-index subgroup of the stabilizer of $L[1/p]$ contains a principal congruence subgroup of level prime to $p$ (`CongruenceSubgroupProperty`).

The statement also asserts that such data exist. `LayerLib.Br.exists_data` supplies $\mathbb Q(i)$.

### Overview

Let $c$ be the half-turn about a line $Ke_0$ and $H$ the stabilizer of $e_0$. For $g\in G(\mathbb Q)$ the commutator $t=[g,c]$ lies in the special unitary group of the plane $U_g=\langle e_0,ge_0\rangle$. With a single noncompact place this group has S-rank one, so the congruence kernel cannot be transferred through it. The proof uses instead the one-dimensional torus centralizing it. Its elements $s$ act by $d^{-1}$ on $U_g$ and by $d^2$ on $U_g^\perp$, where $d$ ranges over the norm-one elements of $\mathcal O_K[1/p]^\times$, a group that does not depend on $g$. Such an $s$ is integral when $d^3\equiv1$ modulo the glue modulus $\nu=1-N(\zeta)$, where $\zeta=h(ge_0,e_0)$. For arbitrary $g$ the power of a fixed $d_0$ needed for this is uncontrolled.

Two observations remove the difficulty. First, over a suitable value $\zeta=\xi/A$ with $A=p^J$ one can build a number of elements $g$ in distinct double cosets of an arithmetic subgroup of $H$ that is comparable to the numerator $M$ of $\nu$, and a measure on the lattice that equidistributes in every finite quotient gives each of these double cosets mass comparable to $A^{-4}$. The count of double cosets over $\zeta$ is a relative orbital integral, of the kind that appears on the geometric side of Jacquet's relative trace formula [38] for $H\subset G$ [39, §4; 40, §4; 42, §9]. Second, $s$ remains visible at slowly growing depth at one fixed prime $v$ as soon as no prime factor $q$ of $M$ satisfies $q\equiv\pm1\pmod{v^j}$, and an upper bound sieve shows that most $\xi$ have this property.

No nontrivial quotient of the kernel $C$ is central, and every nontrivial quotient is moved by infinitely many good primes splitting $K$. If $C$ had a nontrivial abelian or nonabelian quotient, then at one such prime $v$ the elements $g$ just built would fall into an exponentially small subset of a finite quotient of $\Gamma$ whose order has logarithm polynomial in $v^{lv}$, where $lv$ is the depth. The measure rules this out.

Rank two enters in two places. The torus has positive S-rank because $p$ splits in $K$, and the decay estimate behind Lemma 6 uses that $G(\mathbb Q_p)\cong SL_3(\mathbb Q_p)$.

### Reduction to one model

`CoreLib.target_of` in `Core/Assemble.lean` joins the parts. Each part proves one statement of `CoreLib.Contract` in `Core/Defs.lean` from the statements it needs, and `CoreLib.main` closes all of them.

The inner proof concerns one model, `CoreLib.Setup`: the form $\langle1,b_1,b_2\rangle$ over $\mathbb Q(\sqrt{-\delta})$ with positive integers $\delta,b_1,b_2$, one inverted split prime $p$, and $\Gamma$ the stabilizer of $\mathbb Z[1/p][\sqrt{-\delta}]^3$. It proves `Setup.CSP`, the congruence subgroup property of this $\Gamma$.

`LayerLib.bridge` derives the main statement. `Br.nonempty_model` identifies $K$ with $\mathbb Q(\sqrt{-\delta})$ and rescales and diagonalizes $h$. `Br.Den` compares the stabilizer of an arbitrary lattice with the standard one. `Abs.Sys.cspW_of_csp` passes to larger sets of places, using that the local groups have no proper subgroups of finite index; this plays the role of Raghunathan's surjection of kernels [31, Lemma 6.2]. `Br.Den.adelic` gives the three claims about the completion, the triviality of the kernel coming from `Br.Good.eq_one_of_openIn`, and `Br.Den.csp` gives the finite-index form.

Inside the proof, $\widehat G$ is an abstract completion `CoreLib.Completion` over $G(\mathbb A_{\{\infty,p\}})$ with kernel $C$. `LayerLib.groupApi` shows that one exists and that $C$ is trivial exactly when `Setup.CSP` holds. In this structure the factor `Z.Gv Z.p` is the trivial group, and the genuine group at $p$ is `Z.Gloc Z.p`.

## 2. Setup

Write $N$ for the norm $K\to\mathbb Q$ and $\bar x$ for conjugation. The form $h$ is linear in its first variable. Let $e_0,e_1,e_2$ be the standard basis, $P=\langle e_1,e_2\rangle$, $c=\mathrm{diag}(1,-1,-1)$ and $H=SU(P)$, the stabilizer of $e_0$.

**The quaternion algebra.** Let $D=(-\delta,-b_1b_2)_{\mathbb Q}=K+Kj$ with $j^2=-b_1b_2$, and put $\iota(x+yj)=xe_1+b_1ye_2$. Then $h(\iota(z),\iota(z))=b_1\,\mathrm{nrd}(z)$, and right multiplication by $u^{-1}$ for $u\in SL_1(D)$ identifies $SL_1(D)$ with $H$ (`PlaneLib.hHom`). The groups of the other coordinate planes and of every rational plane through $e_0$ are likewise norm-one groups of definite quaternion algebras (`Planes/`). Facts about these groups, including strong approximation, come from the library in `Quaternion/`, adapted from [11].

**Invariants.** For $g\in G$ put $\zeta(g)=h(ge_0,e_0)$, $\nu(g)=1-N(\zeta(g))$ and $t(g)=[g,c]=gcg^{-1}c^{-1}$. If $\nu(g)\ne0$, then $t(g)$ preserves $U_g$ and is the identity on $U_g^\perp$. For $d$ of norm one, $s_g(d)$ acts by $d^{-1}$ on $U_g$ and by $d^2$ on $U_g^\perp$. It lies in $G$ and commutes with $t(g)$ and $c$. The projection onto $U_g^\perp$ has denominator $\nu(g)$, so $s_g(d)$ is integral when $d^3-1$ is divisible by $\nu(g)$.

**Lattices.** For $q\ne p$ let $K_q\subset G_q=G(\mathbb Q_q)$ be the stabilizer of $\mathbb Z_q[\sqrt{-\delta}]^3$, $K_q(n)$ its principal congruence subgroup of level $q^n$, and $K(n)=\prod_{q\ne p}K_q(\mathrm{ord}_q n)$. Write $\mathbf K=K(1)$, $\Delta=\theta^{-1}(\mathbf K)$, which is the profinite completion of $\Gamma$, and $\Gamma_H=\Gamma\cap H(\mathbb Q)$. A prime is *good* if it differs from $p$ and does not divide $2\delta b_1b_2$, and *admissible* if it is good and splits $K$. At an admissible prime $G_v\cong SL_3(\mathbb Q_v)$ with $K_v=SL_3(\mathbb Z_v)$ (`CoreLib.MatModel`).

### Approximation and local structure

`PlaneLib.approx` proves strong approximation [32, Theorem 2.3]. At each place the closure of $G(\mathbb Q)$ contains the groups of the coordinate planes and of all rational planes through $e_0$, and these generate $G_v$. At a split place the three coordinate planes suffice (`eq_top_of_split`). At a nonsplit place one uses planes through $e_0$ in both norm classes (`eq_top_of_hasE`).

No local group has a proper subgroup of finite index (`LayerLib.locSimple`), and a normal subgroup of $G_v$ containing a noncentral element is all of $G_v$ (`LayerLib.locNormal`); compare [33, Theorem B]. At split places these are the corresponding facts for $SL_3(\mathbb Q_v)$. At nonsplit places (`Local/`) one chooses a Witt basis in which the stabilizer of an anisotropic vector is $SL_2(\mathbb Q_v)$. A normal subgroup containing this stabilizer contains all Eichler transformations, which are commutators with its torus, and these generate $G_v$ (`LSm.Wf.eq_top`). A subgroup of finite index has a normal core of finite index, which contains the stabilizer (`Wf.eq_top_of_fi`). For a noncentral element of a normal subgroup, the commutator of a suitable conjugate with a unitary transvection is a noncentral element of a conjugate of the stabilizer (`Wf.eq_top_of_normal`).

### Finite and abelian quotients of $G(\mathbb Q)$

For a finite set $V$ of places let $G_V(n)$ be the group of elements of $G(\mathbb Q)$ lying in $K_v(n)$ for all $v\in V$. The core is Kneser's induction step [15, Theorem 9.13]: for nonempty $V$ not containing $p$, a subgroup of $G(\mathbb Q)$ normalized by $G_V(m)$ and containing $H\cap G_V(n_0)$ contains some $G_V(n)$ (`TorusLib.Kn.core`). Fix a deep base point $g_0=k_0s_0k_0^{-1}$, where $k_0$ is a rotation in $\langle e_0,e_1\rangle$ and $s_0\in H$ (`Kn.exists_gen`). For $g$ near $g_0$, Meyer's theorem and weak approximation on a quaternary quadric by stereographic projection (`Kn.exists_quad_near`) give a rational vector $z$ of norm one, orthogonal to $e_0-ge_0$ and near $k_0e_0$ (`Kn.exists_piv`). Explicit formulas then produce $k$ near $k_0$ with $ke_0=z$ and $s\in H$ near $s_0$ such that $r=(ksk^{-1})^{-1}g$ lies in $H$ near $1$. So the subgroup contains a neighbourhood of $g_0$, and hence one of $1$.

`PlaneLib.mp_of` shows that $G(\mathbb Q)$ has no proper normal subgroup $N$ of finite index, a weak form of [15, Theorem 9.5]. By the semilocal congruence subgroup property for $SL_1(D)$ (`QLib.semiFull`; compare [15, §9.2]), $N$ contains the elements of $H$ that are deep at the places where $D$ ramifies, so by the core $N$ contains some $G_W(n)$. These places are removed one at a time (`drop_places`): by strong approximation the points of $G_v$ near the image of $N$ form an open subgroup of finite index, hence all of $G_v$. In the same way `semiAb_of` shows that a homomorphism $G_V(m)\to\mathbb F_q$ vanishes on a deeper $G_V(n)$, starting from the corresponding statement for $SL_1(D)$ (`QLib.semiAb`).

### Lemma 2: no central quotient

`CoreLib.NC.noCentral_of` proves that no nontrivial quotient $C/N$, with $N$ closed and normal in $\widehat G$, is central. This corresponds to the vanishing of the metaplectic kernel [10, Main Theorem; 5, Theorem 3].

Such a quotient yields a central extension of $G(\mathbb A_{\{\infty,p\}})$ by $\mathbb F_q$ that splits over $G(\mathbb Q)$ and over a congruence subgroup (`NC.exists_pq`). It is pulled back to the adelic group of $H$, and the argument of Prasad and Rapinchuk for $SL_1(D)$ is run on this abstract cover (`Cover/`). The local shifts attached to commuting pairs sum to zero on elements close to $1$ at a finite set of bad places (`HQm.HDec.exists_sum_sh`). The uniqueness of the product formula on a quadratic torus split at $p$ and at $v$, with $p$ as sink, kills the tame symbol at $v$ (`HDec.symZero_of_tor`). Hence the extension splits over $H_v$ at almost every place (`NC.exists_hsplit`).

At a good split place, a splitting over $\mathrm{diag}(1,SL_2)$ forces the Steinberg symbol of $SL_3(\mathbb Q_v)$ to vanish, and the canonical lifts of the transvections generate a splitting over $G_v$ (`CoreLib.G.exists_split_pl`, `NC.Cov.exists_split`). At a good inert place $v\ne q$ (`ShellLib.su3Split`, `U3.Ctx.split`) one passes to a Witt basis in which $H_v$ is $SL_2(\mathbb Q_v)$. The Heisenberg unipotent group lifts canonically, the torus is lifted by combining the splitting over $H_v$ with the splitting over $K_v$, and the Bruhat relations hold upstairs. The lifted Bruhat cells then form a splitting.

The local splittings glue to a splitting over the elements deep at the bad places. Its difference from the global splitting is an additive character, which vanishes on a deeper congruence subgroup, and this contradicts the existence of the extension (`NC.Ctx.LSec.false`).

### Lemma 2: moving places

Say that an admissible place $v$ lies in $Z(C/N)$ if every element of $G_v$ has a lift centralizing $C/N$. `TorusLib.moving` proves that if $C/N$ is noncentral, infinitely many admissible places lie outside $Z(C/N)$. The argument follows Prasad and Rapinchuk [8, Theorem B].

Otherwise let $W$ be the set of admissible places in $Z(C/N)$. For each $v\notin W$ and each $x\in C$ one finds $t'\in G(\mathbb Q)$ near $x$ and $g'\in G(\mathbb Q)$ commuting with $t'$, near a fixed noncentral element at $v$ and near $1$ at every other place outside $W$ (`Mv.pairs`). Proximity to the companion matrix of an Eisenstein cubic at an auxiliary split place makes the characteristic polynomial of $t'$ irreducible (`Mv.exists_irr`), so that $L'=K[t']$ is a sextic field. Unramified places of $L'$ of prime norm lie above primes splitting $K$ and generate every ray class group. This gives almost strong approximation in $L'^\times$ outside $W$ (`Ray.exists_approx_good`), which is carried into the torus by $y\mapsto u^3/N_{L'/K}(u)$ with $u=y/\bar y$ (`Mv.Tor.exists_approx`). The limit argument of [8, Theorem 3.1(ii)] (`Mv.exists_lift_of_approx`) and [8, Proposition 2.2] (`Mv.exists_lift_of_good`) show that $v$ lifts, and [8, Proposition 2.5] (`Mv.central_of_lifts`) makes $C/N$ central.

## 3. Local data and witnesses

A *datum* (`CoreLib.Datum`) consists of an admissible prime $v$, an integer $k_0\ge1$ and a modulus $m_{\mathrm{fix}}$ prime to $v$. An element $g\in\Gamma$ is *good at depth* $lv$ (`Datum.Good`) if $t=[g,c]$ is congruent to $1$ modulo $m_{\mathrm{fix}}$ outside $v$, some $s\in\Gamma$ commutes with $t$, and in some integral frame at $v$ the matrix of $c$ is $\begin{pmatrix}0&1&0\\1&0&0\\0&0&-1\end{pmatrix}$, that of $t$ is $\mathrm{diag}(\lambda,\lambda^{-1},1)$ with $\mathrm{ord}_v(\lambda-1)=k_0$, and that of $s$ is $\mathrm{diag}(a,a,b)$ with $1\le\mathrm{ord}_v(a/b-1)<lv$.

**Fixed scales.** The written proof prescribes local neighbourhoods at the exceptional primes. The Lean proof replaces them by fixed scales (`Orbits/Par.lean`). Let $F_1$ be the part prime to $p$ of $8\delta b_1b_2m_{\mathrm{fix}}$, let $\Lambda=v^{k_0}F_1$, write $b_1=b_pb_1'$ with $b_p$ a power of $p$ and $b_1'$ prime to $p$, and put $D_0=\Lambda^2b_1'$.

**The family.** For large $J$ put $A=p^J$. The family consists of the $\xi\in\mathbb Z[\sqrt{-\delta}]$ in one residue class with $\xi\equiv1\pmod p$ and $N(\xi)\le A^2/4$. In this class $M=(A^2-N(\xi))/D_0$ is an integer prime to $p$ and to the primes dividing $D_0$, and with $n=b_pM$ the conditions `OrbitLib.MOk` hold: $n\equiv1\pmod{F_1}$, so that $n$ is a unit square at the primes dividing $F_1$, and $-b_1n$ is a square at $v$. For $z\in D$ with $\mathrm{nrd}(z)=n$ and $\sigma=\Lambda/(Ab_p)$, the vector $(\xi/A,\sigma\,\iota(z))$ has norm one, and for $g$ with this first column $t(g)-1$ is divisible by $\sigma$ outside $p$.

A prime $q$ is *bad* if $q\equiv\pm1\pmod{v^j}$, and $\xi$ is bad if a bad prime divides $M$.

**Lemma 3** (`OrbitLib.exists_frame_v`). Let $g$ have first column $(\zeta,\sigma\,\iota(z))$ as above. Then there is an integral frame at $v$ in which $c$, $t(g)$ and a given $s_g(d)$ have the form required of a good element.

The frame is explicit. It is the basis $(e_0,\iota(z),\iota(z)^\perp)$, followed by a diagonal rescaling and the change to the basis in which $c$ swaps the first two coordinates. With $(z_1,z_2)$ the two components of $\zeta$ at $v$, $\pi$ a multiple of $\sigma$ and $z_1z_2-1=\pi^2r^2$, $\rho^2=z_1z_2$, the rescaling is $\mathrm{diag}(z_1,r\rho,(z_1r\rho)^{-1})$ and $\lambda=(\rho+\pi r)^2$.

**Lemma 4** (`OrbitLib.Wit.spec`). If $\xi$ is not bad, there is $d$ of norm one, integral outside $p$, such that $(\bar d-d^2)/\nu$ is integral outside $p$ and $1\le\mathrm{ord}_v(d^{-3}-1)<i_0+j$, where $i_0$ depends only on the datum.

The fixed unit $d_0$ is $(x+y\sqrt{-\delta})/(x-y\sqrt{-\delta})$ with $x^2+\delta y^2$ a power of $p$ (`exists_d0`). Let $d_1$ be a fixed power of $d_0$ with $d_1^3\equiv1$ modulo $D_0v$ and put $i_0=\mathrm{ord}_v(d_1^{-3}-1)$. Let $N'$ be the least common multiple of $(q^2-1)q^{i-1}$ over the exact prime power divisors $q^i$ of $M$ (`expo`). Since $v$ is odd and no $q$ is bad, $\mathrm{ord}_v N'<j$ (`not_dvd_expo`). Then $d=d_1^{N'}$ works, by lifting the exponent at $v$ (`depth_pow`).

## 4. Many elements over one value of $\zeta$

**Lemma 5** (`OrbitLib.Mem.exists_many`). For each member $\xi$ of the family that is not bad there are $M$ elements $g\in\Gamma$, good at depth $i_0+j$, with $\zeta(g)=\xi/A$, lying in distinct double cosets $\Gamma_Hg\Gamma_H$.

The written proof computes the number of double cosets as a product of local densities, using the classification of hermitian lattices. The Lean proof builds the elements directly. Every positive rational is a reduced norm from $D$ by Meyer's theorem (`exists_nd`). For each $l<M$, strong approximation for $SL_1(D)$ produces $z$ of norm $n$ that lies, at every prime dividing $M$, in the right class of $\begin{pmatrix}n&l\\0&1\end{pmatrix}$ (`exists_glue`). A second element $z'$ of the same norm is glued in the same way, so that the explicit element of $G(\mathbb Q)$ with first column $(\zeta,\sigma\,\iota(z))$ whose inverse has first column $(\bar\zeta,-\sigma\,\iota(z'))$ is integral outside $p$ (`comp`). Distinct indices $l$ give distinct double cosets. Triangular matrices of this shape index the right ideals of given norm in a split quaternion algebra [35, Lemma 26.4.1].

Since $M\ge A^2/(2D_0)$ (`exists_over`), combining this with the count of Section 6 gives, for any $\kappa>0$ and all large $J$, a depth $lv$ with $v^{lv}=O(J^\kappa)$ and $\gg A^4$ elements good at depth $lv$ in distinct double cosets (`OrbitLib.orbits`).

## 5. The measure

Identify $G(\mathbb Q_p)$ with $SL_3(\mathbb Q_p)$. The written proof averages a Hecke operator twice over $H$. The Lean proof uses a single kernel
$$\mu_J(g)\propto\int a(x)\,a\bigl(g^{-1}x\,\mathrm{diag}(p^{-J},1,p^J)\bigr)\,dx,$$
where $a$ is a fixed nonnegative bump function on $SL_3(\mathbb Q_p)$ (`ShellLib.Sh.ker`). `ShellLib.shell` provides the measure with the two properties below.

**Cocompactness.** $\Gamma$ is cocompact in $G(\mathbb Q_p)$ (`exists_cocompact`) and $\Gamma_H$ in $H(\mathbb Q_p)$ (`exists_cocompactH`); compare [15, Theorem 5.5]. This follows from finiteness of classes, using pairs of short independent vectors in moved lattices (`exists_pair`).

**Lemma 6** (`Sh.Lat.equidistributes`). There is a constant $C_3$ such that for every surjection $\pi:\Gamma\to Q$ onto a finite group, every $E\subset Q$ and every $J$,
$$\mu_J(\pi^{-1}(E))\le\frac{|E|}{|Q|}+C_3\,|Q|\,A^{-1/2}.$$

The estimate is proved in the representation induced from the mean-zero functions on $Q$ (`Sh.Lat.decay_sum`). The written proof cites Oh's uniform decay [43, Theorem 1.1]. Here it is replaced by an elementary estimate (`Sh.decayOn`, `Dc.Shears.abs_inner_le`). For a vector fixed by the integral points of a two-dimensional unipotent subgroup and by integral shears, the components between nested boxes of the plane are spread over $p^J$ orthogonal sheared copies, so each carries at most $p^{-J}$ of the mass. Summing along a staircase of boxes bounds the matrix coefficient at $\mathrm{diag}(p^{-J},1,p^J)$ by $O(p^{-J/2})$. The Mautner phenomenon (`Dc.nu_eq_zero`) and a qualitative gap (`Sh.Lat.exists_gap`) exclude an atom at the origin (`Sh.noAtomOn`).

**Lemma 7.** For $g\in\Gamma$ with $\zeta(g)=\xi/A$, where $\xi\equiv1\pmod p$ and $N(\xi)\le A^2/4$, the mass $\mu_J(\Gamma_Hg\Gamma_H)$ is $\gg A^{-4}$.

Every double coset $H_pgH_p$ with such $\zeta$ meets $SL_3(\mathbb Z_p)\,\mathrm{diag}(p^{-J},1,p^J)\,SL_3(\mathbb Z_p)$ (`Sh.exists_normal`). As $\Gamma_H$ is cocompact in $H_p$, each double coset $\Gamma_Hg\Gamma_H$ has an element at bounded distance from $\mathrm{diag}(p^{-J},1,p^J)$, and for a large enough bump the kernel there is $\gg A^{-4}$ (`Sh.exists_bump_ge`).

## 6. Counting bad members of the family

Fix a datum and write $Q_j=v^j$. Points $\xi=x+y\sqrt{-\delta}$ are counted in a square of side $R$ comparable to $A$. For $L\ge1$ let $\rho(L,b)$ be the number of solutions of $x^2+\delta y^2\equiv b\pmod L$. Counting each residue class gives
$$\bigl|\#\{\xi\text{ in the square}:N(\xi)\equiv b\ (\mathrm{mod}\ L)\}-\rho(L,b)(R/L)^2\bigr|\le\rho(L,b)(2R/L+1).$$
This is estimate (6.1), `PlaneLib.Conic.card_box_approx`.

**Lemma 8** (`Conic.card_box_le'`). For an odd prime $q$ dividing neither $\delta$ nor $b$, the number of points of a square of side $R$ with $x^2+\delta y^2\equiv b\pmod q$ is at most $200\,(R^2/q+q^{3/4})$.

The written proof uses Weil's bound [44, p. 207]. Here a fourth-moment computation and the action of similarities bound the Fourier transform $S$ of the conic over $\mathbb F_q$ by $|S|^4\le36q^3$ (`Conic.S_pow_four_le`).

**Lemma 9** (`Sv.brun_sieve`). Brun's sieve, in abstract form. There is an absolute $\kappa_0$ with the following property. Let a finite set be sifted by conditions of density $g(l)\le2/l$ for primes $5\le l<w$, and suppose the number of elements satisfying all conditions in a set $I$ of these primes is $Y\prod_{l\in I}g(l)$ up to an error $E\prod_{l\in I}l$. Then the number of survivors differs from $YV$, where $V=\prod_l(1-g(l))$, by at most $YV/2+Ew^{\kappa_0}$.

**Proposition 10** (`Conic.bad_small`, `PlaneLib.count`). For any $\kappa>0$ and all large $J$ there is $j\ge1$ with $v^j=O(J^\kappa)$ such that every usable residue class contains $\gg A^2$ members that are not bad.

The number of bad members is $o(A^2)$. Bad primes are split at a threshold near $A^{1.1}$.

For small bad primes (`Conic.small_le`), Lemma 8 gives $\ll\sum_q(A^2/q+q^{3/4})$. The Brun–Titchmarsh inequality [45, Theorem 2] used in the written proof is replaced by the bound $O((\log Q_j+\log\log X)/Q_j)$ for the reciprocal sum of the primes up to $X$ in one residue class modulo $Q_j$, deduced from Brun's sieve (`Sv.rsum_cls_le`).

For a large bad prime $q$ (`Conic.large_le`), write $M=mq$. For each cofactor $m$ and each sign, the points with $M=mn'$, $n'\equiv\pm1\pmod{Q_j}$ and $n'$ free of small prime factors are counted by switching to the cofactor and applying Lemma 9 with the estimate (6.1) (`Conic.pair_le`). Summing over $m$ gives the bound. This use of a sieve with switching to avoid prime factors in a residue class is related to [48, Theorem 4].

## 7. The criterion and the model action

**Proposition 11** (`ShellLib.supply`, `Sup.supply_abs`). Fix a datum, constants $C_1,C_2$ and an integer $e$. For all large $T$ there is a depth $lv>k_0$ with $v^{lv}\ge C_1T$ such that the elements good at depth $lv$ are not covered by the preimage of any subset $I\subset Q$ of a finite quotient $Q$ of $\Gamma$ with $\log|Q|\le C_2(v^{lv})^e$ and $|I|\le e^{-T}|Q|$.

Take $J=\lceil T\rceil^{e+2}$ and $\kappa=1/(e+2)$. By Sections 4 and 5 the good elements have mass $\gg1$ under $\mu_J$. A cover would bound this mass by $e^{-T}$ plus an error that tends to zero, since $\log|Q|=O(T^e)$.

**Model action.** From here on matrices at $v$ are read in coordinates in which the unipotent group $u(x)$, $x\in\mathbb Q_v^2$, is the first row (`Layers/Loc.lean`, `Layers/Swap.lean`). Conjugation by $\mathrm{diag}(l_0,l_1,l_2)$ multiplies the coordinates of $x$ by $(l_0/l_1,l_0/l_2)$, the element $\beta^e=\mathrm{diag}(v^{2e},v^{-e},v^{-e})$ multiplies $x$ by $v^{3e}$, and $c$ sends $x$ to $(-x_2,-x_1)$.

Let $\Xi=((\mathbb Z/v^n)^\times)^2$. After conjugation into its frame, $t$ acts on $\Xi$ by $(\lambda,\lambda^{-1})$ and $s$ by $(\varsigma,\varsigma)$, where $\varsigma=d^{-3}$.

**Lemma 12** (`LayerLib.orderOf_lam`, `exists_quadFamily_xi`, `exists_quadFamily_sub`). Every orbit of $\langle t\rangle$ on $\Xi$ has $v^{n-k_0}$ points. There are at least $v^n/32$ orbits $O$ for which the quadruples $\{O,cO,sO,csO\}$ consist of four distinct orbits each and are pairwise disjoint. Inside any subgroup of $\Xi$ that contains the ratios of diagonal elements, that is, the pairs whose product is a cube, and that is stable under these actions, there are at least $v^n/128$ such orbits.

**Invariant set.** Let $Q$ be a finite quotient of $\Delta$, an extension of a group $P_0$ by a normal subgroup $B$. For $(u,u')\in P_0^2$ let $S(u,u')$ be the set of $x\in Q$ over $u$ such that $[x,\pi(c)]$ commutes with some element over $u'$ (`commSet`). The union of the sets $S(u,u')$ of size at most $\varepsilon|B|$ has at most $|P_0|^2\varepsilon|B|$ elements (`invSet`).

A family of *windows* (`Windows`) gives, for each large $n$ and $R=v^{3n}$, such a quotient with $|P_0|$ and $\log|Q|$ polynomial in $R$, in which every element good at depth $lv\le3n$ lies in a set $S(u,u')$ of size at most $e^{-c'R}|B|$. A family of windows contradicts Proposition 11 (`false_of_windows`).

## 8. Abelian layers

**Proposition 13** (`LayerLib.abelian`). $C$ equals the closure of $[C,C]$.

Suppose not. Then $C$ has a nontrivial continuous character to some $\mathbb F_l$ (`AB.exists_char`). Let $W_l$ be the space of all such characters, on which $G(\mathbb A_{\{\infty,p\}})$ acts smoothly, and let $N_2$ be their common kernel. By Lemma 2, $C/N_2$ is noncentral and is moved by an admissible prime $v\ne l$.

**Lemma 14** (`AB.mem_extSub_of_open`). If an open subgroup $O$ fixes $y\in W_l$ and meets $C$ inside the kernel of $y$, then $y$ extends to a continuous homomorphism $\theta^{-1}(U)\to\mathbb F_l$ for every subgroup $U\subset\theta(O)$.

Choose a character $y$ that is fixed by $u((v^{b+1}\mathbb Z_v)^2)$ and whose average along each axis at depth $b$ vanishes (`AB.exists_seed`), together with a level $a$ such that $K_v(a)$ fixes $y$ and a level outside $v$ that fixes $y$ and over which $y$ extends. The datum uses this $v$, $k_0=1$ and that level as $m_{\mathrm{fix}}$. For each $e$ let $Y$ be the span of the $\mathbf K$-orbit of $\beta^ey$. Its dimension is polynomial in $v^{3e}$.

**Lemma 15** (`AB.le_qRank_aug`). Let $n=3e+b$, so that $\beta^ey$ is fixed by $u((v^{n+1}\mathbb Z_v)^2)$. For $g$ good at depth at most $n+1$, the rank of $(c-1)(s-1)$ on the $t$-invariants in the augmentation part of $Y$ under $K_v(1)$ is at least $v^{n+1}/128$.

The proof works with eigenfunctionals of the unipotent group on the subspace of vectors of $Y$ that are pure along both axes. Each orbit of $\langle t\rangle$ carries a nonzero invariant, and the quadruples of Lemma 12 give independent images.

**The quotient.** The characters in $Y$ extend to $\theta^{-1}(V)$ for a subgroup $V=V_{\mathrm{in}}V_{\mathrm{out}}$ of $\mathbf K$, all vanishing on one open subgroup normalized by $\Delta$ (`AB.Spl.exists_ext`). Across the pro-$v$ factor $V_{\mathrm{in}}=K_v(m)$, characters extend by transfer (`AB.T.exists_extend_of_coprime`). The augmentation part of the extended characters cuts out a finite quotient $Q$ of $\Delta$, an extension of a quotient of $\mathbf K$ by an elementary abelian $l$-group $B$ (`AB.Spl.exists_cq`).

**Lemma 16** (`AB.CQ.card_commSet_mul_pow_le`). If the rank in Lemma 15 is at least $k$, then $|S(u,u')|\,l^k\le|B|$.

The written proof states this for $B$. The Lean proof works in dual form with the space of characters. Together these give a family of windows (`AB.ASite.windows`), which is impossible.

## 9. Nonabelian layers: proof of Theorem 1

`LayerLib.nonabelian` shows that a topologically perfect kernel is trivial. Suppose $C\ne1$. Then $C$ has a continuous quotient $\Phi$ that is finite, simple and nonabelian (`NL.exists_open_simple_quotient`). The conjugates of its kernel are the factors of a layer, any finitely many of which are independent by Ribet's lemma (`NL.joint_surjective`); compare [23, Proposition 7.1.3]. Let $N_2$ be the intersection of these kernels and $i_0$ the base factor.

If $G_v$ fixes $i_0$, then $v\in Z(C/N_2)$ by a case of [8, Lemma 2.3] (`NL.Socle.exists_centralizing_lift`). Choose an admissible prime $v$ outside $Z(C/N_2)$ that divides neither $|\mathrm{Aut}\,\Phi|$ nor a fixed level whose congruence subgroup acts innerly at $i_0$. Then $K_v$ fixes $i_0$ and acts innerly there, while $G_v$ moves $i_0$. The datum uses this $v$, $k_0=1$ and a multiple of that level.

The stabilizer of $i_0$ in $G_v$ is a proper subgroup containing $K_v$, so it meets the unipotent group exactly in its integral points (`un_mem_iff_of_ne_top`). For each $e$ the window is the finite orbit $\mathbf K\beta^ei_0$. The map $x\mapsto u(x)\beta^ei_0$ embeds $\Xi$, for $n=3e$, into it. The group $Q$ is the image of $\Delta$ in the automorphisms of the product $B$ of the factors in the window.

**Lemma 17** (`Mono.card_commSet_le_of_quad`). Let $\rho<1$ be the probability that two independent uniform elements of $\Phi$ have equal orders. For $g$ good at depth $lv\le3e$, $|S(u,u')|\le\rho^{k}|B|$, where $k$ is the number of quadruples from Lemma 12.

Write $x=bx_0$ with $b\in B$. The holonomy of $[x,\pi(c)]$ along an orbit $O$ of $\langle t\rangle$ depends only on the coordinates of $b$ on $O\cup cO$, is inner for $b=1$ (`NL.NSite.inner_pt`), and is a bijective function of one coordinate. The holonomies along $O$ and $sO$ for the chosen orbits are therefore independent and uniform, and if $x\in S(u,u')$ the two holonomies of each pair have equal orders. The elements $s$ and $c$ may move between copies of the embedded set, so the argument compares projections.

This again gives a family of windows (`NL.NSite.windows`) and a contradiction. Hence $C=1$.

## 10. Remarks outside Lean

The following remarks of the written proof are not formalized.

1. Every indefinite ternary hermitian form over $K/\mathbb Q$ is isotropic [49], so the theorem covers all anisotropic $SU_3$ of hermitian forms over quadratic fields whenever $S$ contains a split prime.
2. The exponents relating $T$, $J$ and $j$ are arbitrary within wide ranges. With a lower bound sieve on the family one could keep $j$ bounded.
3. The same plan may apply to anisotropic $SU_3$ over a totally real field with a single noncompact place of type $SL_3$, finite or real. Section 6 would become a count of $\xi$ for which the ideal $(A^2-N(\xi))$ avoids prime factors in a thin ray class. This has not been written out.
4. The method needs the half-turn $c$ and a torus of positive S-rank, independent of $g$ up to isomorphism, in the centralizer of $[g,c]$. Neither is apparent in $SU(D',*)$ for a cubic division algebra $D'$, or for groups with a single noncompact place of type $SL_3$ over a division algebra.
