# Structure of the proof

This note follows the Lean proof of `CubicKernel.congruence_subgroup_property`. Names without that prefix live in the namespace `CubicKernel`, and folders are relative to `CubicKernel/`. Bracketed numbers refer to the references in [README.md](README.md). The sections follow the order of the written proof from which this was formalized. Section 11 lists the numbers of that draft that occur in comments.

The overall scheme, the criterion of Section 6, the orbital counting and the design of the windows come from [15], a result from the same proof search produced by AI agents. Part of the code in `Group/`, `Approx/`, `Quotients/`, `Metaplectic/`, `Moving/`, `Orbits/`, `Shell/`, `Zeta/`, `Windows/`, `Abelian/` and `Nonabelian/` is adapted from it.

## 1. The statement

`CubicKernel.congruence_subgroup_property` has no hypothesis. It is `Core.asm` in `Main.lean`, applied to the classification of unimodular ternary forms. It asserts that a nine-dimensional central division algebra over $\mathbb Q$ exists, that each such algebra $D$ has a splitting and a maximal order, that for every finite set $S$ of non-ramified finite places the map $\theta$ from the completion `Defs.Ghat` to $G(\mathbb A_S)$ is surjective with trivial kernel, and that $\Gamma=\mathcal O^1$ has the congruence subgroup property in finite-index form.

**Definitions.** `Defs.nrd` is the determinant under a splitting of $D$ over $\overline{\mathbb Q}$, and `Defs.G` is its kernel. `Defs.Adeles` is the restricted product of the $\mathbb Q_v$ for finite $v\notin S$, so the archimedean place always belongs to $S$. `Defs.Ghat` is the closure of the diagonal image of $G(\mathbb Q)$ in the product of `Defs.GA` with the permutations of the cosets of all finite-index subgroups of $\Gamma_S$.

**Reduction.** `Core.csp_of` proves the finite-index form for $S=\{\infty\}$. `Layers.bridge` carries it to every admissible $S$, using strong approximation and the absence of proper finite-index subgroups in $SL_3(\mathbb Q_v)$ (`Layers.Abs.Sys.cspW_of_csp`). This plays the role of Raghunathan's surjection of congruence kernels [2, Lemma 6.2].

### Overview

Each folder proves one statement of `Interface.lean` or `KernelCount/Interface.lean`, taking the results of other parts as hypotheses. `Core.csp_of` and `Core.asm` join them.

A *datum* (`Core.Datum`) is a set $Q$ of $m$ split primes $v\ge7$, an exponent $k_0\ge1$ and a modulus $M$ prime to $Q$. Its level is $M\prod_{v\in Q}v^{k_0}$. An element $t\in\Gamma$ is *good at* $v$ (`Core.Datum.Good`) if $t\equiv1$ modulo the level, $(t-1)/v^{k_0}$ has three distinct eigenvalues modulo $v$, and some $s\in\Gamma$ commuting with $t$ is nonscalar modulo $v$.

1. If the kernel $C$ is nontrivial, some quotient of $C$ is moved by infinitely many places. The primes of $Q$ are chosen among them.
2. For one fixed $m$, the elements good at some $v\in Q$ cannot all map into a subset of proportion $e^{-T}$ of a finite quotient of $\Gamma$ of order at most $\exp(T^{c})$.
3. An abelian or nonabelian quotient of $C$ would give, for every $v\in Q$, such a subset containing the images of the good elements.

## 2. Preliminaries

**Orders.** `Arith.existsAlg` gives an example, the cyclic algebra on $x^3+x^2-2x-1$ with parameter 2, and a splitting and a maximal order for every $D$. `Arith.orders` proves `Core.OrderApi`: finitely many ramified places, a matrix model carrying $\mathcal O\otimes\mathbb Z_v$ to $M_3(\mathbb Z_v)$ at split places, a division algebra at ramified places, and local membership in $n\mathcal O$. `Arith.diag` shows that $t$ and $s$ are simultaneously diagonal over $\mathbb Z_v$.

**Strong approximation** (`Arith.approx`). Weak approximation (`Arith.weak`) holds because local elements of norm one are products of commutators; at ramified places this is Wang's theorem [34] (`Arith.exists_comm_of_ram`). The closure of an S-arithmetic subgroup is open (`Arith.CjFam.openG`): powers of one element of infinite order, combined with conjugations spanning the endomorphisms of the traceless elements, fill a neighborhood of $1$. With finitely many double cosets (`Arith.finG`), Platonov's argument [33] gives strong approximation (`Arith.Sys.strong_of`).

**The completion.** `Layers.groupApi` builds an abstract completion `Core.Completion` over $G(\mathbb A_f)$, whose kernel $C$ vanishes exactly when $\Gamma$ has the property. A *layer* is a closed subgroup $N\subset C$ normal in the completion. A split place $v$ lies in $Z(C/N)$ (`Core.Completion.InZ`) when every element of $G_v$ has a lift centralizing $C/N$.

### Finite quotients of $G(\mathbb Q)$

`Core.MPf.mp` proves that every finite-index normal subgroup of $G(\mathbb Q)$ contains all elements close to $1$ at the ramified places. This is the case of finite quotients of the Margulis–Platonov theorem, proved in degree 3 by Rapinchuk and Potapchik [17], as described in [18, p. 180].

*Abelian case* (`Core.AM.abelian_open`, after [30, Theorem 9.3 and §9.2]). A subgroup containing the commutators and $e$-th powers of a congruence subgroup deep at the ramified places contains a smaller such subgroup. The class of a commutator $[x,y]$ is unchanged when $x$ and $y$ are multiplied by suitable elements of subfields (`Core.AM.exists_cmod`). The binorm principle for two cubic fields, with both factors close to $1$ above a fixed modulus (`Core.BN.exists_binorm`), supplies them. It is proved for cyclic extensions by class field theory and descended. An element close to $1$ is written as a commutator times a known commutator, through the quadric of $y$ for which $hy$ is conjugate to $y$ (`Core.AM.exists_section`).

*General case.* By strong approximation $G(\mathbb Q)=M\Gamma$ for every finite-index subgroup $M$ (`Core.MPf.exists_supp`), and $\Gamma$ is finitely generated. So the intersection of the $D^\times$-conjugates of $M$ has finite index (`Core.MPf.finiteIndex_core`), and induction on the index applies (`Core.MPf.opn_of_inv`). A minimal step is abelian or gives a finite centerless quotient of $D^\times$. To such a quotient the proof attaches a V-topology on $D$ through obstruction groups (`Core.MPf.QM.X`, `Core.MPf.QM.Stable.vt`, `Core.MPf.QM.opn_ker`), following [37, §2] and using Turnwald's theorem [38] (`Core.MPf.QM.exists_ua_ne`). Its restriction to $\mathbb Q$ is $p$-adic or real (`Core.MPf.dichotomy`), and compatibility with multiplication leaves only ramified places (`Core.MPf.exists_dm_of_vt`). The classification of finite simple groups is not used.

### No central quotient

`Layers.noCentral` proves that a central layer is all of $C$. This corresponds to the vanishing of the metaplectic kernel [16, Corollary, p. 350; 6, Theorem 4.1], and the proof follows [6].

A proper central layer gives a central extension of $G(\mathbb A_f)$ by $\mathbb F_q$, split over $G(\mathbb Q)$ and over some congruence subgroup (`Layers.NC.exists_pq`). Over each split $G_v\cong SL_3(\mathbb Q_v)$ it has a Steinberg symbol $c_v$, the commutator pairing on the diagonal torus is $\sum_i c_v(a_i,b_i)$, and the extension splits over $G_v$ when $c_v$ vanishes (`Layers.NC.Cov.exists_split`). For commuting elements of $G(\mathbb Q)$ close to $1$ at the ramified places, the local commutators sum to zero (`Layers.NC.PQ.sum_lc`).

To kill $c_v$ at a tame place, embed a cyclic cubic field $L$ cut out by a Shanks cubic [39], inert at the ramified places and split at $v$ (`Layers.NC.exists_cycF`), and apply the product formula to pairs $(\sigma x/x,\sigma y/y)$. Reciprocity for a Kummer extension of $L(\zeta_q)$ [6, Appendix B] (`Layers.NC.Kum.kummerPair`, `Layers.NC.descent`) supplies $y$ that pairs nontrivially at one place above $v$ and trivially at the other tame places. The second place of the reciprocity is a real place for $q=2$ and a prime $r\equiv-1$ modulo $q$ otherwise. The same product formula then kills $c_q$ (`Layers.NC.kill_all`). The local splittings glue. The elements of $G(\mathbb Q)$ on which the result agrees with the global splitting contain commutators and $q$-th powers of a subgroup deep at the ramified places, so by the abelian case above the two splittings agree near $1$, which is impossible.

### Moving places

`Core.Mv.moving` proves that a noncentral quotient $C/N$ is moved by infinitely many split places, after [7, Theorem 4.3]. If only finitely many places moved it, weak approximation would give pairs of commuting elements $(t,y^3/\operatorname{nrd}y)$ with the second close to a fixed noncentral element at one place and close to $1$ at the others (`Core.Mv.exists_pair`). By [7, Proposition 2.2] (`Core.Mv.exists_lift_of_good`) every split place would then lie in $Z(C/N)$, and the centrality criterion [7, Proposition 2.5] (`Core.Mv.central_of_inZ`), fed with the result on finite quotients, would make $C/N$ central.

## 3. A family of cubic fields

For a fixed integer $N$ and integers $P,Q'$ put $g(z)=z^3+NPz^2+(P+NQ')z+Q'$ and $f(x)=N^3g((x-1)/N)=x^3+bx^2+cx-1$. A family (`Core.Fam`) fixes residue classes of $(P,Q')$ modulo each prime dividing $N$, in which $g$ is separable. The polynomial $g$ is irreducible at the ramified places and at the primes dividing the multiplier of Section 6, has three roots at each $v\in Q$, and has exactly one root at one prime.

The coefficients lie in the region $\lvert b-4X\rvert\le X/40$, $\lvert c-3X^2\rvert\le X^2/40$ (`Core.InRegion`). There $f$ has roots in $(-3.5X,-2.5X)$, $(-1.5X,-0.5X)$ and $(0,1/X^2)$, and its discriminant is comparable to $X^6$. A *member* (`Core.Member`) defines a totally real non-Galois cubic field $L=\mathbb Q(u)$ with ring of integers $\mathbb Z[u]$. A *witness* (`Core.Witness`) is a norm-one unit of $L$ that is a nonsquare modulo some prime above some $v\in Q$.

`Arith.sieve` gives at least $c_1X^3\operatorname{vol}$ members, where $\operatorname{vol}=N^{-5}\operatorname{rad}(N)^{-2}$ measures the density of the family and $c_1$ is absolute. Dedekind's criterion (`Arith.Sv.Dv.crit`) handles the middle range of primes (`Arith.Sv.card_def_le`). For the tail, Schmidt's bound $O(Y^{5/4})$ [43] limits the number of cubic fields of discriminant at most $Y$ (`Arith.Sv.card_small_le`).

## 4. Members without a witness

`Forms.badOf` proves that at most $C_0\theta^mX^3\operatorname{vol}$ members have no witness, with absolute $C_0$ and $\theta<1$. `Arith.count` then chooses $m$ so that $\gg X^3$ members have one. The written proof derived this from the asymptotic formula [14, Theorem 4.4] for another region. The Lean proof gives its own upper bound and follows the scheme of [14, §§3–4].

**Pairs of forms** (`Forms/`, after [40; 41]). Let $\lambda$ be the coefficient of $u^2$ and $t=1+Nu$. A norm-one unit $s$ gives the Gram matrices $A,B$ of $-\lambda(szw)$ and $-\lambda(tszw)$, integral, symmetric, of determinant one, with $\det(xA-B)=f(x)$. A common zero of $A$ and $B$, or of their adjugates, forces $s$ or $s/t$ to be a square. These are the distinguished and $\Delta$-distinguished orbits of [14, Definition 2.3]. Some unit avoids both (`Forms.exists_unit_not_sq`), and for a member without a witness it is a square at every root of $g$ modulo every $v\in Q$ (`Forms.nonempty_enc`).

**Classification** (`Core.Cl.classifyOf`). Every integral unimodular ternary form is equivalent under $SL_3(\mathbb Z)$ to the identity (`Core.Cl.defn`) or to $2xz-y^2$ (`Core.Cl.indef`). An indefinite one is isotropic over $\mathbb Q$ by the Hasse–Minkowski theorem, in code adapted from [44] (`Arith.Iv.isot_rat`, `Core.HM.Rat.exists_ternary_eq_zero_of_forall_local`).

**Congruence condition** (`Arith.encode`). The pairs of members without a witness satisfy an invariant condition modulo $N\operatorname{rad}(N)$. For fixed forms $A_0,B_0$, the proportion of $x\in SL_3(\mathbb Z/q)$ for which $(A_0,x^TB_0x)$ satisfies it is at most $C\,2^{-m}\operatorname{vol}$.

**Counting.** Both forms of a pair are brought to standard form, so the pair is represented by one $\gamma\in SL_3(\mathbb Z)$. The eigenframes on both sides are reduced, modulo integral isometries, into dyadic cells of a Siegel set (`Forms.B.exists_rdc`). In shallow cells $\gamma$ lies near $\mathrm{diag}(-\sqrt X,-3\sqrt X,1/(3X))$, and `Core.BB.kerCount` bounds the number of such $\gamma$ in given residue classes by $(C\cdot\mathrm{density}+\varepsilon)X^3$, using the mixing estimate of Section 5 on $SL_3(\mathbb Z)\backslash SL_3(\mathbb R)$. The finite covolume is proved by reduction theory. In deep cells on either side, `Forms.Cusp.card_cusp_le` bounds the number of integral forms of fixed determinant in the skewed box at depth $\tau$ by $O(X^{3+\eta})$, and each member in the cell of depth $2^k$ accounts for $2^k$ distinct translates. The absence of common zeros excludes the degenerate cases.

## 5. An equidistributing measure

`Core.Sh.shell_of_orb` builds finitely supported measures $\mu_X$ on $\Gamma$. The weight of $\gamma$ is the kernel $\int a(x)a(\gamma^{-1}xd)\,dx$ for one fixed bump $a$ on $SL_3(\mathbb R)$ and $d=\mathrm{diag}(-X,-3X,1/(3X^2))$ (`Core.Sh.ker`, `Core.Sh.dX`), averaged over finitely many small shears.

**Equidistribution** (`Core.Equidistributes`). For every surjection $\pi$ of $\Gamma$ onto a finite group $F$ and every $E\subset F$, $\mu_X(\pi^{-1}E)\le\lvert E\rvert/\lvert F\rvert+C_3\lvert F\rvert^aX^{-c_3}$. This mass is a matrix coefficient in the induced representation. Decay with a power saving, classically due to Cowling [46] and Oh [47], comes here from the Bochner measures of a rank-two unipotent subgroup. Conjugation by $d$ scales the two coordinates unequally, so only a narrow cone of the dual plane contributes, and averaging over shears bounds the mass in that cone (`Core.Sh.Rep.decay`). Spectral mass at the origin is absent (`Core.Sh.Rep.sm_zero`) by the Mautner phenomenon (`Core.Sh.nu_eq_zero`) and a contraction estimate for mean-zero functions (`Core.Sh.Lat.exists_gap`).

## 6. Orbital mass and the criterion

**Embedding** (`Layers.embed`). A cubic field cut out by a polynomial irreducible modulo every ramified place embeds in $D$. The Brauer class of $D$ dies at every place of the field (`Layers.EM.loc_bc_eq_zero`), and a 3-torsion Brauer class that dies everywhere locally is zero.

**Many classes** (`Layers.orbits`). For each datum there are a multiplier $m_0$, an odd exponent $e$ and $\kappa>0$ such that every member and norm-one unit $s$ give at least $\kappa h_L$ nonconjugate $t\in\Gamma$ with characteristic polynomial $f$, each commuting with an element having the characteristic polynomial of $s^e$. The classes come from right ideals of $\mathcal O$ attached to the ideal classes of $L$ (`Layers.OR.exists_many`). In place of Eichler's theorem the proof uses the finiteness of the class set of right ideals (`Layers.OR.Ord.finite_classes`) and a fixed odd power that is congruent to an integer modulo $m_0$ (`Layers.OR.exists_odd_exponent`). An odd power of a witness remains a nonsquare at the same place.

**Class number times regulator** (`Arith.classes`). For non-Galois totally real cubic fields, $h_L\operatorname{Reg}(L)\gg\sqrt{\lvert d_L\rvert}/(\log\lvert d_L\rvert)^k$. The determinant method [49; 53] bounds the mass of inert primes (`Arith.Zeta.Clo.inert_le`), and the remaining primes give primes of degree one whose mass forces a large zeta residue (`Arith.Zeta.residue_ge`). This replaces Stark's bound [57, Theorem 1 and Lemmas 2–4, 8].

**Orbital mass.** Each conjugacy class in the region has $\gg\operatorname{Reg}(L)$ elements near $d$ (`Arith.orbCount`), obtained from points of the flat separated modulo the unit lattice (`Core.Sh.exists_sep`). Each contributes $\gg X^{-6}$ (`Core.Sh.exists_bump_ge`). Since $\sqrt{\lvert d_L\rvert}\asymp X^3$ and there are $\gg X^3$ members, the good elements carry mass $\gg(\log X)^{-k}$.

**Criterion** (`Core.NoCover`, `Arith.Sup.noCover_of_mass`). For every $c>0$ and large $T$ there is $v\in Q$ such that the elements good at $v$ do not map into any subset of proportion at most $e^{-T}$ of a finite quotient of order at most $\exp(T^c)$. `Arith.supply` assembles this for every datum of size $m$.

## 7. The model action and windows

Let $\Xi=((\mathbb Z/v^n)^\times)^2$, on which a diagonal $d$ acts through $(d_1/d_2,d_1/d_3)$. For a good pair and $n>k_0$, every orbit of $\langle t\rangle$ has $r=v^{n-k_0}$ elements, $t^r\equiv1$ modulo $v^n$, there are at least $5v^n$ orbits, and $s$ preserves none of them (`Windows/Model.lean`).

A *window* (`Layers.Window`) is a finite quotient $F$ of $\Gamma$ that extends a group $P$ by a normal subgroup $B$. For $g,h\in P$ let $S(g,h)$ be the set of elements over $g$ commuting with some element over $h$ (`Layers.commSet`). The union of the sets $S(g,h)$ of size at most $\varepsilon\lvert B\rvert$ has size at most $\lvert P\rvert^2\varepsilon\lvert B\rvert$ (`Layers.invSet`). Since $t$ itself acts on the window, the test concerns these lifts of $t$.

`Layers.Windows` provides, for each scale $R=q^n$, a window with $\lvert P\rvert$ and $\log\lvert F\rvert$ polynomial in $R$ in which every good $t$ has a commuting $s$ with $\lvert S(t,s)\rvert\le e^{-cR}\lvert B\rvert$. Having such windows at every $v\in Q$ contradicts the criterion (`Layers.false_of_windows`).

## 8. Abelian layers

`Layers.abelian` proves that $C$ is topologically perfect. Otherwise $C$ has a continuous character of some prime order $\ell$ (`Layers.AB.exists_char`), and $G(\mathbb A_f)$ acts on the space of such characters. The primes of $Q$ are chosen among the moving places other than $\ell$.

At each $v\in Q$ choose a character moved by the rank-two unipotent subgroup along both axes (`Layers.AB.exists_seed`), fixed by some $K_v(a)$ and by a congruence subgroup outside $v$, and extendable over the latter (`Layers.AB.mem_extSub_of_open`). The level of the datum is chosen deep enough for all $v\in Q$.

For scale $e$ the window uses the span of the orbit under $K$ of the translate of this character by $\mathrm{diag}(v^{2e},v^{-e},v^{-e})$. The eigenfunctionals of the unipotent subgroup are permuted by $t$ in cycles, and $s$ moves every cycle, which bounds from below the rank of $s-1$ on the invariants of $t$ (`Layers.AB.le_dispRank_aug`). Characters extend across the coprime factor at $v$ by transfer (`Layers.AB.T.exists_extend_of_coprime`), and the augmentation part of the extended characters cuts out a finite quotient of $\Gamma$ (`Layers.AB.Spl.exists_cq`). In it, $\lvert S(t,s)\rvert\,\ell^{\mathrm{rank}}\le\lvert B\rvert$ (`Layers.AB.CQ.card_commSet_mul_pow_le`).

## 9. Nonabelian layers

`Layers.nonabelian` proves that a topologically perfect kernel is trivial. Otherwise $C$ has a finite nonabelian simple quotient $\Phi$ (`Layers.NL.exists_open_simple_quotient`). The conjugates of its kernel index the factors of a layer (`Layers.NL.Socle`), which are independent by Ribet's lemma (`Layers.NL.joint_surjective`; compare [25, Proposition 7.1.3]). A split place whose local group fixes the base factor lies in $Z(C/N)$ (`Layers.NL.Socle.exists_centralizing_lift`, a case of [7, Lemma 2.3]). The primes of $Q$ are moving places at which $K_v$ fixes the base factor and which do not divide $\lvert\operatorname{Aut}\Phi\rvert$.

For scale $e$ the window is a finite set of factors, stable under $K$, containing the translate of the base factor by the same diagonal element and copies of $\Xi$. The quotient $F$ is the image of the profinite completion of $\Gamma$ in the automorphisms of the product of these factors, and $B$ is its inner part. The holonomies of lifts of $t$ around the cycles of $t$ are independent and uniform in $\Phi$, and a commuting lift of $s$ forces equal orders on paired cycles. With $\rho<1$ the probability that two uniform elements of $\Phi$ have equal order, $\lvert S(t,s)\rvert\le\rho^{n_c/3}\lvert B\rvert$ for $n_c$ cycles (`Layers.Mono.card_commSet_le_of_emb₂`).

## 10. Remarks outside Lean

The following remarks of Section 10 of the written proof are not formalized, and the Lean theorem does not depend on them.

- The constant $m$ is absolute but was not computed. Since the datum is fixed before $X$ grows, its size does not matter.
- An upper bound of the same shape as the count of [14, Theorem 4.4], with any fixed factor below $1$ per prime and any absolute constant, would suffice. The Lean proof uses such a bound, with factor $1/2$.
- The restriction of the written proof to degree 3 over $\mathbb Q$ came from [14]. The rest of its argument is insensitive to the degree, provided an analogous count of square classes of units is available in a family of fields of odd degree $n$ with unit rank $n-1\ge2$.
- For odd degree over a totally imaginary field with $S$ archimedean, the metaplectic kernel may be nontrivial, and that case would need a further idea even with such a count.

## 11. Numbered lemmas in comments

Bare numbers in comments refer to the written proof, except in `Zeta/Det/`, where they refer to [52].

| Number | Content | Lean |
|---|---|---|
| Lemma 2 | No central quotient; infinitely many moving places | `Core.NoCentral`, `Core.Moving` |
| Section 3, Lemma 3(c) | Location of roots in the region of the written proof, unused by the main theorem | `Arith.Roots`, `Arith.InBox.exists_rootsF`, `Arith.Roots.discF_bounds` |
| Lemma 9 | Equidistribution | `Core.Equidistributes`; earlier form `Layers.Equidistributes` |
| Lemma 10 | Many nonconjugate embeddings | `Core.Orbits`, `Layers.OR.exists_many` |
| Proposition 13 | The criterion | `Core.NoCover`, `Arith.Sup.noCover_of_mass`; earlier form `Layers.Criterion`, `Layers.criterion`, `Layers.eventually_bound_lt` |
| Section 7, Lemma 14 | The model action | `Layers.GoodT.orderOf_ratio`, `Layers.GoodT.pow_eq_one`, `Layers.GoodT.card_orbit`, `Layers.GoodT.le_card_cycles`, `Layers.GoodT.not_mem_zpowers` |
| Section 7 | The invariant set | `Layers.commSet`, `Layers.invSet` |
| Lemma 18 | Rank of $s-1$ on the invariants of $t$ | `Layers.exists_rank_sub_one`, `Layers.AB.le_dispRank_fixed`, `Layers.AB.le_dispRank_aug` |
| Lemma 19 | Bound on $S(g,h)$ in the abelian case | `Layers.AB.CQ.card_commSet_mul_pow_le`, `Layers.AB.Spl.exists_cq`, `Layers.card_commSet_le_ker`, `Layers.card_commSet_mul_le`, `Layers.card_commSet_mul_pow_le` |
| Lemma 20 | Bound on $S(g,h)$ in the nonabelian case | `Layers.Mono.card_commSet_le_rho`, `Layers.Mono.card_commSet_le_of_emb`, `Layers.Mono.card_commSet_le_of_emb₂` |
| Sections 8 and 9 | Common end of both arguments | `Layers.false_of_windows`, `Layers.Windows.eventually`, `Layers.Criterion.false_of_windows` |

`Sanity.lean` holds checks on the meaning of the definitions.
