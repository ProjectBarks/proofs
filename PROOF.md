# Structure of the proof

This note follows the Lean proof of `FunctionFieldKernel.congruence_subgroup_property`. Names without a prefix live in the namespace `KernelCore`, where the internal development keeps its definitions and intermediate statements. The other namespaces are named in full at least once per folder, and folders are relative to `FunctionFieldKernel/`. Bracketed numbers refer to the references in [README.md](README.md).

The argument carries over to $\mathbb F_q(T)$ the method that an earlier formalization [10], produced by AI agents in the same proof search, used over number fields. Much of the Lean code is adapted from that development. Sections, lemmas and propositions carry the numbers used there, which are also those in most comments of the Lean code. The comments in `Abelian/`, `Local/` and `Endgame/` number some steps differently:

| Here | Comments in `Abelian/`, `Local/`, `Endgame/` | Content |
|---|---|---|
| Lemma 14 | Lemma 15 | Mass of a test |
| Proposition 19 | Proposition 16 | Supply of good elements |
| Proposition 20 | Proposition 17 | Counting criterion |
| Commutators in congruence subgroups (Section 9) | Lemma 18 | Commutators of $K_v(a)$ and $K_v(b)$, and generation by commutators with one shallow element |
| Proposition 21 | Proposition 19 | The kernel is topologically perfect |
| The window (Section 9) | Lemma 20 | Extension, growth and displacement in the abelian window |

The first written proof of the theorem took a conditional route. Section 11 sketches it and gives the correspondence between its numbering and the one used here.

## 1. The statement

`FunctionFieldKernel.congruence_subgroup_property` proves `Conclusion ∧ FieldsExist`, with no hypothesis. It is `Inputs.Assembly.main`.

**Theorem 1** (the part `FunctionFieldKernel.Holds` of `FunctionFieldKernel.Conclusion`). For every odd prime $p$ there is $Q_0$ such that the following holds for every finite field with $q>Q_0$ elements, characteristic $p$ and $q\equiv1\pmod4$. Let $k=\mathbb F_q(T)$ and let $D$ be a quaternion division algebra over $k$ that splits at $\infty$. For every nonempty finite set of finite places at which $D$ splits, and every maximal $\mathbb F_q[T]$-order $\mathcal O$ of $D$, the kernel $C$ of every `Completion` for the set $S$ consisting of $\infty$ and those places is trivial, and every finite-index subgroup of the norm-one group $\Gamma$ of $\mathcal O_S$ contains $\{g\in\Gamma\mid g-1\in c\,\mathcal O_S\}$ for some nonzero $c\in\mathbb F_q[T]$ prime to $S$ (`FunctionFieldKernel.Setup.CSPPrincipal`). In the Lean code the field `S` holds only the finite places of $S$.

The proof takes $Q_0=0$ (`Bridge.conclusion`). The internal development works over a bundled rational function field (`FFld`, `RatF`), and `Defs/Bridge.lean` translates between its objects and those of the statement.

**The completion.** The fields `comp`, `incl`, `ext` and `range` of `Completion` make the group `A` the restricted product of the $G_v$, $v\notin S$, with respect to the $K_v$, and `basisA` gives it the topology in which the principal congruence subgroups form a basis of neighborhoods of $1$. This is the adelic group of [2, §3.2]. The group `E` is a Hausdorff topological group containing a dense image of $G(k)$ over its diagonal embedding in $G(\mathbb A_S)$, with a continuous open surjection $\theta$ onto $G(\mathbb A_S)$, compact preimage of $K=\prod_v K_v$ and a basis of open subgroups. The topology that `E` induces on $G(k)$ has the finite-index subgroups of $\Gamma$ as a basis of neighborhoods of $1$ (`Sanity.Meaning.induces_arithmetic`), which is the S-arithmetic topology of [2, §2.2]. Surjectivity of $\theta$ amounts to strong approximation. It is discharged inside the theorem, since `WitnessAt` provides a completion for every admissible setup and any two are isomorphic. Triviality of $C$ is equivalent to the finite-index form (`Sanity.Meaning.kernel_iff_csp`).

**Reduction 2.** Every admissible set contains a set $\{\infty,P\}$ with one finite place (`Alg.Reduced`, `Group.exists_reduced_subset`). `Group.csp_of_subset` carries the property from the smaller set to the larger, using strong approximation and the absence of proper finite-index subgroups in $SL_2(k_v)$ (`Group.Sys.cspW_of_csp`). This plays the role of Raghunathan's surjection of congruence kernels [3, Lemma 6.2]. `Inputs.Assembly.conclusion` applies the reduction and recovers $C=1$ from the finite-index form by `Group.C_eq_bot_iff`.

### Overview

The proof is divided into parts. Each proves one statement of `Inputs/`, taking the results of other parts as hypotheses. `Inputs.Assembly.parts` in `Main.lean` collects them, and `Inputs.Assembly.csp_reduced` joins them for $S=\{\infty,P\}$.

The argument is a count. Fix a finite set $Q$ of detecting places. Call $t\in\Gamma(\mathfrak m)$ *good* (`GoodSet`) if it commutes with some $s\in\Gamma$ that is *shallow* at some $v\in Q$, meaning that $\mathrm{tr}(s)^2-4$ is a unit square at $v$ (`Shallow`). In a matrix model this means that $s$ is conjugate in $K_v$ to $\mathrm{diag}(\omega,\omega^{-1})$ with $\omega^2\not\equiv1$ modulo $v$ (`LocalGroup.shal_iff_unitSq`).

1. A random walk on the product of the Bruhat–Tits trees at $\infty$ and $P$ gives weights $\mu_T$ on $\Gamma$. When $\log N(\mathfrak m)\le\varepsilon_1T$, the good elements have mass at least $\exp(-C_3(\log N(\mathfrak m)+\log T))$.
2. The same weights equidistribute in small finite quotients of finite-index subgroups, in time polynomial in the index.
3. If $C\neq1$, then by Lemma 6, together with Lemma 3 in the abelian case, the local groups at the places of some such $Q$ move a quotient of $C$. Shallow elements move it so strongly that good elements fall into rare events in small quotients. The levels, indices and number of these events have size at most $\exp(\varepsilon X)$, while their proportion is $\exp(-cX)$.

This contradiction excludes abelian quotients of $C$ and then nonabelian ones. From Section 2 to Section 10 one has $S=\{\infty,P\}$. No uniform spectral gap for $\Gamma$ is assumed. The mixing bound used here degrades polynomially with the index and comes only from the action of $\Gamma$ on the product of the two trees with finite stabilizers and finitely many orbits.

## 2. Preliminaries and central quotients

**Orders.** `Algebra.exists_presentation` writes every four-dimensional central division algebra as $(a,b)_k$, and `Algebra.existsMaxOrder` provides a maximal order. `OrderApi`, proved in `Algebra.algebra`, collects the local structure of $\mathcal O$: at split places $\mathcal O\otimes\mathcal O_v\cong M_2(\mathcal O_v)$, at ramified places it consists of the elements of integral norm, and $[\Gamma:\Gamma(\mathfrak m)]\le N(\mathfrak m)^4$.

**Strong approximation** (`StrongApprox`, `StrongApproximation.approx`; compare [29, 31]), proved for $S=\{\infty,P\}$. For a split place $v$, two short elements $x+y\sqrt\delta$ of a quadratic order split at $v$ whose norms are $P_v^{2j}c$ with the same cofactor $c$ of bounded degree, and which are congruent modulo $c$, have a quotient of norm a power of $P_v$. This gives an element $s\in G(k)$, integral outside $v$ and hyperbolic at $v$, outside the centralizer of any given element (`StrongApproximation.Ctx.exists_hyp`), where $P_v$ is the monic generator of $v$. Conjugating by powers of $s$ or $s^{-1}$ expands every element that does not commute with $s$ (`StrongApproximation.exists_unbounded`). Let $N_v$ be the group of elements of $G_v$ that global elements approximate while being arbitrarily close to $1$ at finitely many other places and integral elsewhere. It is normal by weak approximation (`Approx.Ctx.weak`). A deep power of an element hyperbolic at $P$, conjugated by powers of $s^{\pm1}$, yields a noncentral element of $N_v$, so $N_v=G_v$ at every split place (`StrongApproximation.Ctx.N_eq_top`). Weak approximation at the ramified places finishes the proof (`StrongApproximation.Sys.strong_of_N`).

**Completion.** `Group.build` constructs $\widehat G$ as the closure of $G(k)$ in $G(\mathbb A_S)$ times a permutation group on the cosets of the finite-index subgroups of $\Gamma$. `Group.unique` shows that any two completions are isomorphic, and `Group.C_eq_bot_iff` that $C=1$ exactly when the finite-index form holds.

### Class field theory and quadratic norms

The folder `ClassField/` develops the part of class field theory over global function fields that the proof needs, on top of the theory of places, divisors and the Riemann–Roch theorem in the TauCeti library. Compare [32, 41]. The Lean code for classical class field theory over function fields, including Dirichlet densities, Hasse's norm theorem for cyclic extensions and the one-place norm theorem for Kummer extensions, comes from a companion Lean development for division algebras of odd degree over function fields, written by AI agents in the same proof search.

- From the eventual exactness of Riemann–Roch and the Euler product, the prime sum $\sum_v N(v)^{-s}$ is $\log\frac1{s-1}+O(1)$ as $s\to1$ (`ClassField.abs_zall_sub_lam`). In a Galois extension of degree $n$ the completely split places have Dirichlet density $1/n$ (`ClassField.zs_split_ge`, `ClassField.zs_split_le`).
- For a cyclic extension, the Herbrand quotient of the S-ideles gives the norm index (`ClassField.exists_cycData`) and Hasse's norm theorem (`ClassField.hasse_approx`).
- The places in the kernel of a surjection from a ray class group onto a finite group have upper density at most the reciprocal of its order (`ClassField.ray_density`). This follows analytically from the equidistribution of effective divisors of large degree among ray classes.
- In a cyclic extension of prime degree, an element that is locally trivial at all places but one unramified place is locally trivial there too (`ClassField.onePlace`). The proof transfers the question to a composite with a constant field extension. For Kummer extensions this extends to ramified places: an element that is a local norm at all places but one is a local norm at the last (`ClassField.lnrm_of_forall_ne`).

`Inputs.Quadratic.embed` derives three principles for quadratic forms (`Embed.NormApi`). Hasse's norm theorem holds for $x^2-ay^2$ (`Inputs.Quadratic.hasse_nrms`). Applying it over $k(\sqrt f)$ gives the embedding criterion (`Inputs.Quadratic.rep_crit`): if no place at which $(a,b)_k$ ramifies splits in $k(\sqrt f)$, then $f$ is the square of a pure quaternion. The binorm principle (`Inputs.Quadratic.binorm`) says that $c$ is a product of a norm from $k(\sqrt a)$ and a norm from $k(\sqrt b)$ when this holds at every place, $\infty$ included. It is the embedding criterion for $f=ab$. The last two use that $-1$ is a square in $k$.

Every consistent pattern of local square classes of finitely many elements occurs at infinitely many places (`Inputs.Quadratic.infinite_pattern`, `Inputs.Quadratic.density`). The indicator of the pattern is expanded in quadratic characters, and the signed prime sums of nontrivial characters stay bounded.

### The semilocal property

Lemmas 3 and 6 both rest on the congruence subgroup property over semilocal rings, following Sury [5] and Margulis' theorem on normal subgroups of $G(k)$ [11; 12, §9.2]. For a finite set $V$ of places containing the ramified ones, `Semilocal.Env` carries a filtration $H_r$ of $D^\times$ by congruence subgroups at the places of $V$, in a rescaled presentation with integral structure constants, and $F_r=H_r\cap G(k)$.

By weak approximation, any $x\in D^\times$ can be multiplied by a power $n$ of a commutator of elements of $F_r$ so that $k(xn)$ splits at $\infty$ and at prescribed places outside $V$ (`Semilocal.Env.exists_wit`). For $T\in H_{r+1}$ this gives two such fields from which $\mathrm{nrd}(T)$ is a product of norms, and stereographic projection on the associated quadric moves the two factors close to $1$ (`Semilocal.Env.place`). Hence, modulo any subgroup containing the centralizers in $H_r$ of the elements $xn$, $T$ is congruent to an element of $F_r$ (`Semilocal.Env.core`).

Applied to commutators (`Semilocal.Env.core_comm`), this shows that a subgroup $N$ containing the commutators of $F_r$ and normalized by $H_r$ contains every commutator of elements of $H_{r+1}$. Every $g\in G(k)$ other than $-1$ has the form $w/\bar w$, and an element $c$ inverting $w$ writes $g$ as a commutator. Near a suitable element, $c$ is the product of an element $u$ that commutes with $\bar w$ modulo $N$ and a correction $T$ close to $1$, so $g$ lies in $N$. Hence the derived group of $F_r$ contains a deeper level (`Semilocal.Env.Ab.exists_le`), and every character of a $V$-adic congruence subgroup to a group of prime order vanishes on a deeper one (`Inputs.SemiAb`, `Semilocal.semiAb`).

### Lemma 3: no central quotient of the kernel

**Lemma 3** (`NoCentral`, `Metaplectic.noCentral`). No nontrivial quotient $C/N$ by a closed subgroup normal in $\widehat G$ is central in $\widehat G/N$. The proof follows Prasad and Rapinchuk [9, §§1, 3 and Appendix B].

Such a quotient yields a continuous character $C\to\mathbb F_l$, with $l$ prime, invariant under conjugation (`Metaplectic.PrimeQuot`, `Metaplectic.noCentral_of_isEmpty`). Its kernel cuts out a central extension of $G(\mathbb A_S)$ by $\mathbb F_l$ that splits over $G(k)$ and over some congruence subgroup $K(\mathfrak m)$.

**Local covers** (`Inputs.LocExt`, `Concrete.localCovers`). The local theory applies at every split place outside $S$ (`Inputs.Good`), for every prime $l$ including $l=p$. The pulled-back extension of $SL_2(k_v)$ splits over $SL_2(\mathcal O_v)$. The unipotent elements have canonical lifts, defined as commutators with a diagonal unit, and the cocycle of the lifts of diagonal elements is a tame Steinberg symbol $c_v$ (`Inputs.TameSym`), which vanishes when $l=p$ (`TameCover.Cov.c_eq_zero_of_rc`). This cocycle determines the extension, which splits when $c_v$ vanishes (`TameCover.Cov.exists_section`). Conjugation by $GL_2(k_v)$ lifts uniquely to the extension. For commuting $\alpha$ and $g$, the difference between the lifted conjugate of a lift of $g$ and that lift is a pairing. It equals $c_v(\alpha/\bar\alpha,g)$ on a split torus (`TameCover.Cov.tp_split`) and vanishes on an unramified inert torus (`TameCover.Cov.tp_nonsplit`).

**Global decomposition.** Let $B$ contain the ramified places and the support of $\mathfrak m$. For $g\in G(k)$ close to $1$ on $B$, the global splitting differs from the product of the local sections by $\delta(g)$, and $\delta(gh)=\delta(g)+\delta(h)+\sum_v\mathrm{coc}_v(g,h)$, where the $\mathrm{coc}_v$ are the local cocycles (`Metaplectic.Dec.δ_mul`). For fixed $\alpha\in D^\times$ the function $g\mapsto\delta(\alpha g\alpha^{-1})-\delta(g)-\sum_v\mathrm{shift}_v(\alpha,g)$ is additive, where $\mathrm{shift}_v$ compares the conjugated and the original local sections. By the semilocal property it vanishes near $1$ on $B$. When $\alpha$ and $g$ commute, the shifts therefore sum to zero (`Metaplectic.Dec.exists_sum_sh`). On a quadratic torus $k(\sqrt d)$ this is a product formula for the terms $c_v(x/\bar x,y)$ at the places split in $k(\sqrt d)$.

**Uniqueness of the product formula** (`Inputs.TorusRecip`, `Reciprocity.recip_of`). Such a formula forces every $c_v$ at a place split in $k(\sqrt d)$ to vanish when one place split in $k(\sqrt d)$ absorbs the defect (`Inputs.Sink`). The arithmetic input is `Inputs.Quadratic.pairAll`. Let $l\nmid\mathrm{ord}_v(a)$ and $l\nmid\mathrm{ord}_r(a)$, and let the residue field at $v$ contain the $l$-th roots of unity. Over the $l$-th cyclotomic extension one builds an idele that is a unit non-norm from the extension by $a^{1/l}$ at $v$, cancels its class in the idele class quotient at $r$ and is trivial elsewhere. It differs from a global element $b$ by local norms (`Inputs.Quadratic.Kum.pair'`). After adjusting by global norms and taking the norm down from the cyclotomic extension (`Inputs.Quadratic.Cy.pair`), $b$ is close to $1$ on a prescribed set, is a unit and no $l$-th power at $v$, and pairs trivially with $a$ under tame symbols at every other relevant place. Applied in $k(\sqrt d)$ to $a=x/\bar x$ with $y=b/\bar b$, this leaves only the term at one chosen place $v_1$ (`Reciprocity.pair_torus`).

**Conclusion** (`Metaplectic.Dec.symZero`). The absorbing place is $P$. For each $v_1$ one chooses $d$ splitting at $v_1$ and at $P$ (`Metaplectic.exists_tor`) and adds to $B$ the places where the chosen root of $d$ is not a unit of the local order. Once all symbols vanish, $\delta$ is additive and vanishes near $1$, which is impossible for a nontrivial quotient (`Metaplectic.Dec.false_of_coc`).

## 3. Detecting square classes

**Fixed data** (`Fixed`, built by `SquareClasses.exists_fixed`). Let $q_0$ be the product of the ramified places and the defect places of Lemma 15, and let $T_0$ consist of $P$ and the factors of $q_0$. $B_0$ is the finite group of square classes with even valuation outside $T_0$, given by $r$ generators (`SquareClasses.exists_reps`). $[b]$ denotes the part of $(b)$ outside $T_0$.

Every place outside $T_0$ is admissible. An admissible set $Q$ (`Fixed.AdmSet`) has $m$ such places, and every nontrivial class of $B_0$ is a nonsquare at one of them. The quadratic residue symbols at the places of $Q$, taken modulo the symbols of elements of $B_0$, define a homomorphism $\mathrm{Det}$ on ideals prime to $T_0\cup Q$ (`Fixed.Det`, `SquareClasses.detector`). Its target has at least $2^{m-r}$ elements.

**The family.** For $A$ supported on $P$, $c$ prime to $P$ and $z\in\mathbb F_q[T]$, put $h=A+c^2z$ and $F=zh$. In $L=k(\sqrt F)$ the element $t=(A+2c^2z+2c\sqrt F)/A$ has norm one and trace $2+4c^2z/A$ (`famTr`). One has $t=\tau/\bar\tau$ for $\tau=h+c\sqrt F$. A member (`Fixed.Member`) has $(z)=q_0[z]$, $(h)=[h]$ and $[F]$ squarefree and nontrivial, and $L$ splits at $\infty$ and at $P$.

**Lemma 4** (`SquareClasses.exists_fresh`). Writing norm-one $\{\infty,P\}$-units of $L$ as $s=\alpha/\bar\alpha$, the class of $N(\alpha)$ modulo squares can be chosen outside the group generated by the classes of $F$ and $N(\tau)$. This replaces Dirichlet's unit theorem by a descent on pole orders (`SquareClasses.exists_new'`). If $N(\alpha)$ lies in the class of $1$ or $F$, then up to a scalar and a power of $\sqrt F$ the element $\alpha$ is a square, which halves both pole orders (`UnitDescent.Ctx.half`). Let $u$ have least positive pole order at $\infty$ among elements without a pole at $P$, which exist by the Pell equation (`Polys.pell`), and let $a$ have least positive pole order at $P$, which exists by combining short vectors (`UnitDescent.Ctx.exists_pole`). Neither class is trivial, and the two classes differ since $au$ has the same pole order at $P$ as $a$. So one of them is the required class.

**Lemma 5** (`Fixed.ShallowUnit`, `SquareClasses.shallowUnit`). The pair $(z,h)$ is *clean* (`Fixed.Clean`) if the only divisors of $[F]$ in the kernel of $\mathrm{Det}$ are $1$, $[z]$, $[h]$ and $[F]$. Then the class from Lemma 4 is a nonsquare at some $v\in Q$ (`SquareClasses.Fam.exists_nonsq`), so $s$ is shallow there. The witness is raised to a fixed odd power, which preserves the square class and puts it in the order used by Lemma 15 (`SquareClasses.Fam.lemma5_pow`).

**Lemma 6** (`MovingSet`, `Inputs.Quadratic.movingSet`). Let $C/N$ be noncentral, and suppose every admissible place outside a set $M$ has the property that each element of $G_v$ lifts to the centralizer of $C/N$ (`Completion.InZ`). Then for every $m\ge r$ the set $M$ contains an admissible set of size $m$ avoiding any given finite set. Indeed, if some Frobenius class (`Frob`) of the extension generated by the square roots of $B_0$ met $M$ only finitely often, the rest $W$ of the class would consist of places with that property, and `Centrality.main`, described below, would make $C/N$ central. `Inputs.Quadratic.exists_detecting_set` then selects the places.

### Centrality from a Frobenius class

`Inputs.CentralOfZ`, proved as `Centrality.main`, says that $C/N$ is central whenever $W$ consists of all but finitely many places of one Frobenius class, avoids $S$ and the ramified places (`Setup.Admits`), and every element of every $G_v$, $v\in W$, lifts to the centralizer of $C/N$. The argument follows Prasad and Rapinchuk [6, §§2, 3 and 5]. Their theorem concerns infinite sets of places [6, Theorem B]; the Lean proof works inside the completion for $S$.

**Almost strong approximation in tori** (`Inputs.TorusApprox`, `Tori.torusApprox`). Choose a finite set $V_0$ of places so that any nonsquare $d$ splitting on $V_0$ is independent of the square classes defining the Frobenius class (`Tori.exists_detect`). Then, by the character expansion of Section 2, the primes of $L=k(\sqrt d)$ above that class have Dirichlet density bounded below independently of $d$ (`Tori.dense_above`). With the upper density bound for ray class quotients, the subgroup generated by the primes above $W$ has bounded index in every ray class group of $L$, and a fixed power of any global element is approximated on a finite set by an element that is a unit outside that set and $W$ (`Tori.exists_approxW`). Applying $z\mapsto z/\bar z$ gives the statement for the norm-one torus (`Tori.core`).

**Lifting** (after [6, Theorem 3.1]). As in [6, Proposition 2.5], let $H_1$ be the preimage in $\widehat G$ of the factor outside $W$, and let $H_2$ be the subgroup of elements commuting modulo $N$ with $C$ and with $H_1$. Every element of the factor over $W$ has a lift in $H_2$. Fix a split place $v$ outside $W$ and a suitable noncentral $\alpha\in K_v$. Near any element of $C$ there is a global $t$ whose torus splits on $V_0$, and a global $g$ commuting with $t$ that approximates $\alpha$ at $v$ and $1$ at the other places outside $W$ (`Centrality.exists_pair`). Passing to the limit, $\alpha$ has a lift commuting modulo $H_2$ with each given element of $C$. The elements with this property form a normal subgroup, so all of $G_v$ has it. By [6, Proposition 2.2] each element of $G_v$ then has a single lift centralizing $C$, first modulo $H_2$ (`Centrality.exists_lift_of_good`) and then modulo $N$ (`Centrality.exists_lift_of_H2`, `Centrality.inZ_of_torus`). Thus every split place has the property, and the criterion of [6, Proposition 2.5] (`Detect.prop25`) gives centrality once the kernel is known to be trivial when every split finite place is inverted.

**The full semilocal property** (`Inputs.SemiFull`, `Semilocal.Dn.semi`). When every split finite place is inverted, the group in question is all of $G(k)$. Take $V$ to be the set of ramified places. A normal finite-index subgroup $N$ of $G(k)$ is dense in some $F_r$ (`Semilocal.Dn.exists_dense`). For a fixed noncentral $n\in N$ and small pure $w$, the commutator of $(1+w)^2/\mathrm{nrd}(1+w)$ with $n$ is $1+2(wn-nw)\bar n$ up to a quadratic error. These commutators fill the plane orthogonal to $n$, commutators with one conjugate of $n$ fill the remaining direction, and iteration gives density. This replaces the $e$-th powers used in characteristic zero. By density and the abelian semilocal property of Section 2, $F_r/(N\cap F_r)$ has no character of prime order.

Margulis' endgame is then applied inside $H_r$. Let $e$ be the index of $N$ and let $P_e$ be the subgroup generated by the $e$-th powers in $G(k)$, so that $P_e\le N$. The binorm argument, carried out at a single level, writes every element of $H_r$ as a product of an element centralizing a given $x$ modulo $P_e$ and an element of $F_r$ (`Semilocal.Cr.exists_cenM`). In particular $H_r$ normalizes $N$. For $x\in H_r$ one has $x^2=(x/\bar x)\,\mathrm{nrd}(x)$, and by density every coset of $N$ in $F_r$ contains an element of the form $x/\bar x$ with $x\in H_r$ (`Semilocal.Cr.Hyp.exists_sqU`). The same coset also meets the neighborhood in which an inverter $uT$ as in Section 2 exists, with $u$ centralizing the element modulo $P_e$ and $T\in H_r$. Replacing $T$ by its component in $F_r$ shows that every element of $F_r/(N\cap F_r)$ is conjugate to its inverse (`Semilocal.Cr.Hyp.exists_inv`). Finally, for a finite quotient of $H_r$ killing $F_r$ and any $x$, one chooses a sequence of fields $k(xn)$ such that each pair of them supplies every relevant norm as a product of norms. By the pigeonhole principle two of the tori have the same image, and that image is then the whole quotient (`Semilocal.Cr.exists_supp`).

The endgame itself is group-theoretic (`Inputs.MargulisCrit`, `Margulis.margulis`, after [12, §9.2]). If $F/N$ were nontrivial, take $M$ normal in $H$ and maximal with $N\le M<F$. Then $F/M$ has no nontrivial abelian subgroup normal in $H$. Let $\Delta$ be the quotient of $H$ by the centralizer of $F/M$ and $\Delta_0$ the image of $F$. An abelian supplement of $\Delta_0$ through a given element shows that every fiber of squaring has at least $\lvert\Delta/\Delta_0\rvert$ elements. Counting gives equality, so all involutions of $\Delta$ lie in one abelian subgroup. Those in $\Delta_0$ form an abelian normal subgroup and are therefore trivial. An element of $\Delta_0$ conjugating $g$ to $g^{-1}$ then has odd order and commutes with $g$, so $g=g^{-1}$ and $g=1$ (`Margulis.eq_bot_of_squares`).

## 4. Residue classes and a sieve

A *cell* (`cell`) is a set $z_0+M\cdot\{u\in\mathbb F_q[T]\mid\deg u<n\}$, of size $X=q^n$.

- **Lemma 7** (`Polys.card_cls_approx`). The number of polynomials of degree below $n$ in a residue class modulo $B$ differs from $Y=q^{n-\deg B}$ by at most $1$.
- **Lemma 8** (`Polys.Sieve`, from `BrunSieve.brun_sieve`). Brun's sieve for primes of norm below $w$, each excluding at most two residue classes, estimates the number of survivors with an error of at most half the expected number plus $w^\kappa$.

The Mertens-type bounds behind the sieve (`Polys.mertens`) follow from the elementary Chebyshev bound that $\sum\deg(P)/N(P)\le m$ over primes of degree at most $m$ (`Polys.cheb`) and from the Euler product. The survival product for primes of norm in $[v,w)$ is at least $c\,(\log v/\log w)^{12}$.

## 5. Counting clean pairs

**Lemma 9** (`Polys.sumA_deg`, `Polys.sumB`, `Polys.sumC`). Upper bounds for $\sum 1/N(a)$ over monic polynomials with no small prime factors: overall, in a range of norms, and in a given proportion of the residue classes modulo a fixed modulus. The last two use the sieve of Lemma 8.

**Proposition 10** (`Fixed.CleanCount`, `MassSupply.clean`, from `Polys.clean_fam` and `CleanPairs.engine`). For a suitable $m>r$ and a large cell whose elements satisfy the local conditions of the family, at least $c_9X/(\log X)^{12}$ points $z$ of the cell have $[F]$ squarefree and $(z,h)$ clean. One sifts out small primes, discards points divisible by squares, and reduces every obstruction to a small pair of divisors (`CleanPairs.Det.reduce`). Lemma 9 bounds the number of points carrying such a pair. The bound is small when the target of $\mathrm{Det}$ is large, which fixes $m$.

## 6. The random walk

The group $\Gamma$ acts on the product of the Bruhat–Tits trees at $\infty$ and at $P$ (`TreeSystem.treesOf`, `Inputs.WalkSys`). Vertices are homothety classes of lattices in $k_i^2$.

**Finite stabilizers and finitely many orbits** (`Inputs.CobOn`, `LatticeAction.cob`). The coordinates of an element of $\mathcal O_S$ and its matrix entries at the two places bound each other up to constants (`LatticeAction.exists_cmp`), so only finitely many elements of $\mathcal O_S$ have bounded entries at both places, and stabilizers are finite (`LatticeAction.Pair.finite_disc`). For an integral $g\in GL_2(K)$ over a discretely valued field with residue field of size $q_K$, the index of $gM_2(\mathcal O_K)$ in $M_2(\mathcal O_K)$ is at most $q_K^{2\,\mathrm{ord}(\det g)}$ (`LatticeAction.col_int`). By the pigeonhole principle applied to quaternions $rP^{-m}z$, where $r$ is fixed and the coordinates of $z$ are polynomials of bounded degree (`LatticeAction.exists_short`), every point $x$ of the product lies within a bounded distance of $\alpha o$ for some $\alpha\in\mathcal O_S$ whose norm is a polynomial of bounded degree (`LatticeAction.Pair.exists_close`). Such $\alpha$ fall into finitely many cosets $\Gamma\alpha_0$, since two of equal norm that are congruent modulo a fixed multiple of that norm differ by an element of $\Gamma$ (`LatticeAction.reduce`). Hence $\Gamma$ moves $x$ into a fixed finite union of balls.

**The walk** (`Crit.Model`, `Inputs.modelOf`). One step is the product over the two trees of the lazy walk $(1+R)/2$, where $R$ averages over the vertices at distance $2$. The weight $\mu_T(g)$ (`Crit.Model.mu`) is the value of the $T$-step kernel between an orbit representative $b$ and $gb$, divided by the order of the stabilizer of $b$ and averaged over the representatives.

**Lemma 11** (`Trees.eventually_far`, `Crit.Walk.lemma11`). For large $T$ there are half-displacements $1\le j_i\le T$ with $q_i^{j_i}\ge\frac{11}{48}(12/11)^T$ such that the walk is at distances $2j_i$ with probability at least $c/(T+1)^2$. The kernel at such a pair is then at least $\mathrm{dens}(T)\ge c\,(T+1)^{-2}S_T^{-2}$, where $S_T=\prod_iq_i^{j_i}$ (`WalkData`). Lemma 12 of [10], which concerns hyperbolic factors, has no counterpart here.

**Lemma 13** (`Crit.Gap.gap`). A finite-dimensional unitary representation is $\eta$-displacing (`Crit.Displacing`) if every generating set moves every unit vector by at least $\eta$. For a subgroup $H$ of finite index $n$ and such a representation $\sigma$, one step of the walk contracts the representation induced from $\sigma$ by the factor $1-c\eta^2/n^3$. The loss of norm in one step controls the jumps along generators, and a comparison along Schreier generators (`Crit.Gap.core_bound`) bounds the norm in terms of these jumps.

**Lemma 14** (`Crit.Tests.tests`). A test (`Crit.Test`) is an event in a finite quotient $Q_0$ of $H$ whose indicator is at most $\theta+f$, where the constituents generated by $f$ are $\eta$-displacing. The total mass of $\mu_T$ is at most $1$, and the preimage of the event has mass at most $\theta+\sqrt{n\lvert Q_0\rvert}\exp(-c\eta^2T/n^3)$.

## 7. Orbital mass

A quadratic extension that splits at no ramified place of $D$ embeds in $D$ (`EmbedThm`), by the criterion of Section 2.

**Lemma 15** (`Defect.ManyOrbits`, `OrbitCount.orbits`). There is a fixed $m_0$, supported on finitely many places outside $S$, such that $L$ has at least $\kappa\lvert\mathrm{Cl}(\mathcal O_L)\rvert$ embeddings carrying $m_0\mathcal O_L$ into $\mathcal O$ that are inequivalent under the elements of $\Gamma$ lying in $\mathcal O$. One starts from a fixed embedding (`OrbitCount.exists_base`), twists it by ideals of $\mathcal O_L$, and uses that the right ideals of $\mathcal O$ fall into finitely many classes (`OrbitCount.Ord.finite_classes`, `OrbitCount.exists_many`). A fixed odd exponent carries norm-one units deep enough for these embeddings (`OrbitCount.exists_odd_exponent`).

**Lemma 16** (`Inputs.WalkSys.axis`, `TreeSystem.exists_axis`). For each embedding, given by a root $r$ of $F$ in $D$, take points $x_r(m)$, $m<\mathrm{Reg}_L$, spaced by $2$ on the axis of $k(r)$ in the tree at $\infty$, keeping the component at $P$ fixed at the vertex of $\mathcal O$. Here the regulator $\mathrm{Reg}_L$ (`qreg`) is the least positive degree of $x$ in a unit $x+y\sqrt F$ with $y\neq0$.

**Lemma 17** (`OrbitalMass`, `Orbital.orbital`). Let a member of the family have $(A)=P^{j_P}$ and pole order $j_i$ of $c^2z/A$ at each of the two places, with $m_0\mathfrak m\mid c$. The image $t_r$ of $t$ moves each $x_r(m)$ by $2j_i$ in both trees. The pairs $(t_r,x_r(m))$ lie in distinct $\Gamma$-orbits: an element carrying one to another fixes the vertex of $\mathcal O$ at $P$, so lies in $\mathcal O$ and preserves $r$, and then has the form $x+yr$ with $x^2-Fy^2=1$, which moves $x_r(m)$ by $0$ or by at least $2\,\mathrm{Reg}_L$. Unfolding (`Orbital.exists_of_pairs`) gives a finite set of conjugates of the $t_r$ in $\Gamma(\mathfrak m)$ of mass at least $\kappa\,\mathrm{dens}(T)\lvert\mathrm{Cl}(\mathcal O_L)\rvert\,\mathrm{Reg}_L$. Each commutes with the images of the norm-one S-units used in Lemma 5.

**Lemma 18** (`ClassBound`, `ClassNumber.classBound`). Every quadratic extension $L=k(\sqrt F)$ with $F$ squarefree and split at $\infty$ satisfies $\lvert\mathrm{Cl}(\mathcal O_L)\rvert\,\mathrm{Reg}_L\ge c\sqrt{N(F)}/(\deg F+1)$. Weil's bound for quadratic character sums [38], obtained by Stepanov's method as presented by Bombieri [39] with a constant polynomial in $\deg F$ (`ClassNumber.abs_csum_le_weil`), gives at least $q^n/(4n)$ split primes of degree $n=2(\deg F+20)$ (`ClassNumber.exists_split`). After reduction by units, a lattice count shows that at most $\mathrm{Reg}_L\,q^{n-\deg F/2+2}$ of them lie in one ideal class (`ClassNumber.Split.card_fibre_le`). Existence of a nontrivial unit is `ClassNumber.Split.exists_pell`.

## 8. Supply and criterion

**Proposition 19** (`SupplyFor`, `MassSupply.mass`). There are $\varepsilon_1>0$ and $C_3$ such that for large $T$ and every level with $\log N(\mathfrak m)\le\varepsilon_1T$, the good elements have mass at least $\exp(-C_3(\log N(\mathfrak m)+\log T))$. One takes $A=P^{j_P}$, $c$ the product of $m_0$, the places of $(T_0\cup Q)\setminus\{P\}$ and $\mathfrak m$, and a cell in which every element satisfies the local conditions and $c^2z$ has degree $j_\infty+\deg A$ (`MassSupply.Fix.exists_cell`). There are about $S_T/N(c)^2$ clean members up to logarithms, each contributes about $S_T^{-2}\cdot S_T/N(c)$ up to polynomial factors, and the product gives the bound (`MassSupply.Num.exists_C`).

**Proposition 20** (`AbelianLayer.NoCover`, `AbelianLayer.noCover`, `Layers.noCover`). Fix constants $\kappa,c_{10}>0$ and $C_9\ge0$. There is $\varepsilon>0$ such that for large $X$ and $k_X=\lceil\kappa X\rceil$ the following holds. Suppose $\log N(\mathfrak m)\le\varepsilon X$, $H$ is normal of index at most $\exp(\varepsilon X)$, and at most $\exp(\varepsilon X)$ tests on $H$ each satisfy $\theta\le e^{-c_{10}k_X}$, $\log\lvert Q_0\rvert\le C_9k_X$ and $\eta\ge(2k_X)^{-C_9}$. Then the tests do not cover the good elements. The walk length is $\lceil\exp(3\varepsilon X)X^E\rceil$ for a fixed $E$ (`AbelianLayer.exists_eps`), long enough for Lemma 14 to make the total mass of the tests smaller than the supply. The tests of `Crit/` are stated for $\lceil\sqrt X\rceil$ constraints and are used here at the auxiliary scale $k_X^2$.

## 9. The abelianized kernel

Sections 9 and 10 are carried out over an abstract adelic group (`Layers.Sys`) and applied to the completion in `Concrete.endgame`.

**Commutators in congruence subgroups.** Let $K_v(a)$ be the principal congruence subgroup of depth $a$ in $SL_2(k_v)$. An open subgroup containing all commutators of $K_v(a)$ with $K_v(b)$ contains $K_v(a+b)$ (`LocalGroup.cong_le_of_cm`). For $s$ shallow at $v$, at most $4q_v$ commutators $[s,z]$ with $z\in K_v(1)$ generate $K_v(2)$ modulo any deeper congruence subgroup (`LocalGroup.Shal.exists_gen`).

**Proposition 21** (`Layers.Sys.perfect`, core `AbelianLayer.no_sites`). $C$ is topologically perfect. Otherwise $C$ has a nontrivial continuous character to some $\mathbb F_l$ (`AbelianLayer.exists_char`), for any prime $l$ including $p$. By Lemmas 3 and 6 there is an admissible set $Q$ of places whose local groups move such characters.

- **Lemma 22** (`AbelianLayer.mem_extSub_of_open`). A character extends to the preimage of a small open subgroup of $G(\mathbb A_S)$.

**The window.** At each $v\in Q$ choose a character $y$ moved by $G_v$ (`AbelianLayer.Seed`). The window $Y(n)$ is spanned by the translates of $y$ by $K$ and by the ball $\bigcup_{i\le n}K_vb^iK_v$, where $b=\mathrm{diag}(\varpi,\varpi^{-1})$.

- **Lemma 23** (`AbelianLayer.Seed.fixes`). A congruence subgroup of depth linear in $n$ fixes $Y(n)$. Over a possibly deeper such subgroup the whole window extends (`AbelianLayer.Seed.win_le_extSub`). Since characters are extended directly over the whole level subgroup, the case $l=p$ needs no separate treatment.
- The dimension of $Y(n)$ grows superlinearly in $n$ (`AbelianLayer.Seed.growth`). Modulo the $G_v$-invariant characters, no nonzero character satisfies a linear recurrence under $b$. Any finite set of characters is fixed by a diagonal unit close to $1$ that commutes with $b$ and normally generates $G_v$, so there are arbitrarily many characters whose $b$-orbits are jointly independent (`AbelianLayer.Aperiodic.growth`).
- **Lemma 24** (`AbelianLayer.Seed.le_dispRank`). For large $n$, every element shallow at $v$ displaces a fixed proportion of $Y(n)$. If $M$ commutators $[s,z]$ generate a subgroup $N$ on $Y$ and $Y$ is spanned modulo $(N-1)Y$ by $A$ vectors, then $\dim Y\le2M\,\mathrm{rank}((s-1)|_Y)+A$ (`AbelianLayer.finrank_le_of_comm`).

For every large $X$ one common radius $n\le\delta X$ makes every shallow element displace at least $X$ dimensions (`AbelianLayer.exists_common_scale`). For each coset of $\Gamma(\mathfrak m)$ containing a suitable $s$, the differences $t\mapsto\varphi([s,t])$ of $k_X$ characters map onto $\mathbb F_l^{k_X}$. The event that all vanish is a test with $\theta=l^{-k_X}$ and $\eta=1/l$ (`CharTests.pointTest`). These tests cover the good elements (`CharTests.exists_family`), contradicting Proposition 20.

## 10. Nonabelian layers

Suppose $C\neq1$. Being topologically perfect, $C$ has a continuous quotient onto a nonabelian finite simple group $\Phi$. Its conjugates under $\widehat G$ form a layer of factors permuted by $G(\mathbb A_S)$ (`NonabelianLayer.nonempty_data`), and finitely many of them are jointly surjective by Ribet's lemma (`NonabelianLayer.joint_surjective`; compare [19, Proposition 7.1.3]). If $G_v$ fixes the base factor, every element of $G_v$ lifts to the centralizer of the layer (`NonabelianLayer.Socle.exists_centralizing_lift`, a case of [6, Lemma 2.3]). Lemma 6 therefore gives an admissible set $Q$ at whose places the stabilizer of the base factor is the product of $K_v$ with its part outside $v$.

At depth $\ell$ the window is the product of the orbits $K_vb^\ell K_v/K_v$ over $v\in Q$ with a finite factor that does not depend on $\ell$ (`LayerWindow.Frame.hasWindow`). A shallow element moves at least half of it. Elements of a level of depth linear in $\ell$ act by inner automorphisms on every factor, because a finite continuous quotient of $K_v(a)$ of order at most $n$ kills $K_v((n+1)a)$ (`LocalGroup.cong_le_of_relIndex_le`).

**Lemma 25** (`Crit.Words.within_subgroup`). In any group between $\Phi^J$ and $\mathrm{Aut}(\Phi)^J$, every element of $\Phi^J$ is a word of length polynomial in $\lvert J\rvert$ in any generating set. Commutators arranged in a balanced tree isolate one factor (`Crit.Words.exists_tree_word`), as in [35, 36; 37, Theorem 5.5]; compare the polylogarithmic diameter bound of [37, Theorem 5.8]. Hence representations without $\Phi^J$-invariant vectors are displacing with $\eta$ polynomial in $1/\lvert J\rvert$ (`Crit.Words.exists_displacement_mul`).

For each permutation of the window that moves at least half of it, choose $k_X$ disjoint pairs $(i,\sigma i)$. The test asks that the components at $i$ and $\sigma i$ have equal order for every pair, an event of probability $\rho_0^{k_X}$ with $\rho_0<1$. An element commuting with $s$ passes the test attached to $s$ (`Crit.Words.Window.exists_family`). The window grows at least geometrically in $\ell$, while the level and the permutation image grow at most geometrically, so their sizes are polynomially related and Proposition 20 gives the contradiction (`Layers.not_hasFamily`, `Layers.Sys.false_of_layer`). Hence $C=1$ (`Layers.Sys.ker_eq_bot`).

## 11. The conditional route of the written proof

The first written proof of the theorem was conditional on the abstract strong spectral gap theorem for lattices in products [23, Theorem 4.4], from an unrefereed preprint of 29 December 2026. The Lean proof does not use that theorem or the inputs listed in this section. The statements below are recorded as they stood in the written proof, which is unpublished. They are not formalized in that form.

### Outline

The written proof takes $S=\{\infty,P\}$ and passes to larger finite sets of split places by Raghunathan's surjection of congruence kernels [3, Lemma 6.2]. It cites strong approximation [29; 51, §3.2]. It deduces Lemma 3 from the Margulis–Platonov theorem for $G$ [2, §3.5; 13] and the vanishing of the metaplectic kernel [2, §3.6 and Theorem 3], and Lemma 6 from [6, Theorem B and Proposition 2.5].

- **Witnesses.** Only fields $L=k(\sqrt{F_1F_2})$ with two distinct monic irreducible polynomials $F_1,F_2$ are used. By Dirichlet's unit theorem the norm-one S-units of $L$ form a group isomorphic to $\mathbb Z^2\times\{\pm1\}$. Their square classes, sent to $k^\times/k^{\times2}$ by $s=\alpha/\bar\alpha\mapsto N(\alpha)$, meet the two-dimensional space spanned by a nonsquare constant and $P$. Two detecting places whose Frobenius classes form a basis of the dual of that space therefore suffice. Since $q\equiv1\pmod4$, both $1$ and $-1$ are squares.
- **Prime pairs.** For large $q$ the written proof counts $g$ of degree $d$ for which $F_1=f_0+Rg$ and $F_2=P^{j_1}+c^2F_1$ are both irreducible, and finds $\gg q^d/d^2$ of them when $2\deg c+\deg R\le d/20$. The argument follows the method of Sawin and Shusterman [43, Theorems 4.5 and 6.3] and uses Sawin's bound for primes in progressions [44, Theorem 1.2]. The threshold $Q_0(p)$, about $(220p)^2$, comes from these inputs. Unrefereed preprints of December 2026 extend such counts to pairs of linear forms of unequal degree, for coefficients of sublinear degree [45, Theorem 1.2] and for fixed coefficients [46].
- **Embeddings and class numbers.** With $L$ embedded in $D$ [30, Proposition 14.6.7], an adelic count gives at least $\lvert\mathrm{Pic}^0(L)\rvert$ orbits of embeddings under $\Gamma$. Weil's theorem on curves over finite fields bounds that number below by $c\,q^{g_L}/(1+\log g_L)^2$ for genus $g_L\ge2$.
- **Equidistribution.** $\Gamma$ is a cocompact lattice in $G(k_\infty)\times G(k_P)$ [51, §3.2]. The Jacquet–Langlands correspondence [47; 48, Theorem 3.2] and the Ramanujan conjecture proved by Drinfeld and Lafforgue [49, 50; 51, Theorem 4.1] show that the local components of $L^2_0(\Gamma\backslash G_S)$ are tempered. This verifies the hypothesis [23, Assumption 4.1], which the authors of [23] derive in characteristic zero; they remark that it also holds in arbitrary characteristic [23, §1.4]. The walk then equidistributes in every finite quotient after a time logarithmic in its order.
- **Criterion.** The resulting supply bound is explicit, $\mu_\tau(\mathrm{Good}(c))\ge c_1w_\tau(j)\,q^{-3\deg c-\deg R}D^{-4}$ with $D=j_\infty+j_P\deg P$. The criterion excludes a single finite quotient of $\Gamma$ of order between $\exp(\kappa X)$ and $\exp(C_5X)$ in which the good elements of a level of degree at most $\varepsilon X$ fall into a set of proportion $\exp(-\kappa X)$. Both layers are excluded by building one such quotient.

### Correspondence

| Written proof | Here | Difference |
|---|---|---|
| Theorem 1, Corollary 2 | Theorem 1, Reduction 2 | Unconditional, with $Q_0=0$ |
| Lemma 3 | Lemma 3 | Proved directly |
| Lemmas 4, 5 | Lemmas 4, 5 | Many ramified places and a larger detecting set |
| Lemma 6 | Lemma 6 | Proved directly, for admissible sets |
| Proposition 7 | Proposition 10 | Sifted clean pairs in place of prime pairs |
| Lemma 8 | Lemma 11 | Other constants, valid for every $q$ |
| Lemma 9 | Lemma 15 | Ideal classes of $\mathcal O_L$ and a fixed defect |
| Lemma 10 | Lemma 18 | Class number times regulator |
| Lemma 11 | none | Not needed |
| Lemma 12 | Lemmas 13, 14 | Polynomial decay in small quotients |
| Proposition 13 | Proposition 19 | Weaker bound, no prime pairs |
| Proposition 14 | Proposition 20 | Many tests on a subgroup of finite index |
| Lemma 15 | Commutators in congruence subgroups (Section 9) | At most $4q_v$ commutators, modulo a deeper level |
| Proposition 16 | Proposition 21 | Same conclusion |
| Lemma 17(a), (c), (d) | Lemma 23, growth of the window, Lemma 24 | Same roles |
| Lemma 17(b) | none | Not needed, since exactly $k_X$ characters are extracted (`AbelianLayer.exists_surjective_of_le_dispRank`) |
| Section 11 | Section 10 | Tests on $k_X$ pairs |

The written proof ended with four remarks. The first gave the size of $Q_0(p)$. The second observed that a change of coordinate on $\mathbb P^1$ extends the result to any two places of $S$ one of which has degree one; this is outside the formal statement. The third said that the method gives nothing for small $q$, a limit that the Lean proof removes. The fourth said that the abelian criterion holds in every characteristic and for every $l$, including $l=p$, at the price of a congruence depth $o(X)$. In Lean the window argument accepts every prime $l$, and the local lemmas are proved in odd residue characteristic.

## 12. Witnesses and checks

`WitnessProofs.witness` collects the witnesses, and `Bridge.witnessAt` translates them into `FunctionFieldKernel.WitnessAt`.

- Every four-dimensional central division algebra over $k$ has the form $(a,b)_k$ and has a maximal order, and every monic irreducible polynomial generates a place.
- A completion exists for every admissible setup (`WitnessProofs.completionsExist`). Strong approximation passes from $\{\infty,P\}$ to larger sets (`WitnessProofs.approx_of_subset`). Any two completions are isomorphic.
- Some congruence subgroup is a proper subgroup of finite index (`WitnessProofs.properSubgroup`).
- Every congruence subgroup is infinite, because it contains a power of an element of infinite order that is hyperbolic at a place of $S$ (`WitnessProofs.exists_inf_order`, `WitnessProofs.infiniteCong`).
- For a nonsquare constant $c$, the algebra $(T^2+c,\varpi_T)$, with $\varpi_T$ a generator of the place $T$, ramifies at $T$ and splits at $\infty$, where $T^2+c$ is a square (`WitnessProofs.exists_alg`). One or two split finite places give instances (`WitnessProofs.instances`).

`Bridge.fieldsExist` proves `FunctionFieldKernel.FieldsExist` with the field of $p^{2(Q_0+1)}$ elements.

`Sanity.lean` lies outside the compared theorem. It checks that the definitions agree with their literal readings (`Sanity.Meaning.not_ram_iff`, `Sanity.Meaning.inOS_iff_away`, `Sanity.Meaning.cspPrincipal_iff_literal`) and that the internal statements give the conclusion without a threshold (`Sanity.Meaning.threshold_zero`). For the algebra $(c,T(T-1))$ of Stix and Vdovina [52, §3.1] it confirms ramification exactly at $T$ and $T-1$ (`Sanity.Example.ram_iff`, `Sanity.Example.not_ramInf`) and that $S=\{\infty,T-2\}$ is admissible (`Sanity.Example.inScope`).
