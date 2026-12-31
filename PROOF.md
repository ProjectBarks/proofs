# Proof of Fried’s conjecture

This document explains the Lean proof in `Fried/`. Numbered results cited in the comments of the Lean files without a source refer to this document. The whole proof of Theorem 1 and Corollaries 2–4 is formalized in Lean 4.36 with Mathlib, assumes no theorem from the literature and uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. Remarks outside the formal proof are marked as such; the explanatory sentences after Definitions 3.2 and 3.3 and the remarks on size in Section 11 are also informal. Where this text and the Lean statements differ, the Lean statements are authoritative.

## Architecture

The proof has a geometric half and an algebraic half, joined by the eigenvalue equation (1). Each half is split into parts whose statements are collected in the namespace `Fried.Full.Contract` (`Fried/Full/Base.lean` and `Fried/Full/GeoContracts.lean`). Every such statement is proved, and `Fried/Full/Final/Main.lean` puts the parts together.

| Step | Statement | Proved by | Module |
|---|---|---|---|
| The cyclic surface | `Contract.BuildFibre` | `Full.Cover.buildFibre` | `Fried.Full.Cover.Main` |
| Shapes of the cells | `Contract.Shapes` | `Full.Homology.shapes` | `Fried.Full.Homology.Main` |
| Re-cutting | `Contract.Recut` | `Full.Twists.recut` | `Fried.Full.Twists.Main` |
| Geometric half (Theorem 4.2) | `Contract.Direct` | `Full.Final.direct` | `Fried.Full.Final.Main` |
| Roots and lattice | `Contract.BuildRoots` | `Full.Roots.buildRoots` | `Fried.Full.Roots.Build` |
| Spanning at one scale | `Contract.Span` | `Full.Span.span` | `Fried.Full.Span.Main` |
| Uniformly bounded solutions | `Contract.Uniform` | `Full.Inverse.uniform` | `Fried.Full.Inverse.Main` |
| Choice of eigenvector | `Contract.Choose` | `Full.Choose.choose` | `Fried.Full.Choose.Main` |
| Descent over scales | `Contract.Descent` | `Full.Descent.descent` | `Fried.Full.Descent.Main` |
| Integral datum | `Contract.Integral` | `Full.Assemble.integral_closed` | `Fried.Full.Assemble.Closed` |
| Algebraic half (Theorem 7.1) | `Contract.Core` | `Full.Final.core` | `Fried.Full.Final.CoreMain` |

In this table the prefix `Fried.` is omitted, and the statements in the second column lie in `Fried.Full`. Three further statements in `Fried.Contract` are proved in the supporting library: `Contract.Realize` (the surface of a gluing, `Fried.Surface.realize`), `Contract.CellFlat` (its flat structure, `Fried.Thurston.cellFlat`) and `Contract.Fields` (Lemma 10.2, `Fried.Fields.fields`).

The two types of cylinders, indexed $1,2$ below, are indexed by `Bool` in Lean. The function $\xi$ is `Roots.b`, the inversion $\iota$ is `Roots.ι`, the generators $E^q_{ij}(z)$ and $G_{ijl}$ are `Roots.gen` and `Roots.G`, the target $T_m$ is `Roots.T`, the scaling $\nu\mathcal{N}_t$ is `Roots.N`, and the limit system is `Roots.L`.

## 1. Introduction

### 1.1 The question

The stretch factor of a pseudo-Anosov homeomorphism of a surface is an algebraic integer subject to constraints on its conjugates. Following Liechti and Pankau [LP, §1], a *bi-Perron number* is a real algebraic unit $\lambda>1$ such that every Galois conjugate $\lambda'$ of $\lambda$, other than $\lambda$ itself and possibly one of $\pm\lambda^{-1}$, satisfies $\lambda^{-1}<|\lambda'|<\lambda$. Fried proved that the stretch factor of every pseudo-Anosov homeomorphism is a bi-Perron number [Fr85, Theorem 1], [LP, §3.2], and asked [Fr85, Problem 2, pp. 543–544]:

> Suppose $\beta$ is an algebraic unit, $\beta>1$, all algebraic conjugates of $\beta$ lie in the annulus $A(\beta)=\{|z|\in[\beta^{-1},\beta]\}$ and at most one lies on either boundary. Is there a power $\beta^p$, $p=1,2,\dots$ that is the expansion constant of a pseudo-Anosov homeomorphism? An affirmative answer would solve the problem of which $\lambda$’s arise as growth rates of surface homeomorphisms.

An affirmative answer became a folklore conjecture [St17b, §1]; see also [LP, §1], [DS, §1], [Ma, Question 10.3]. Lanneau and Liechti call the question “a major challenge in the theory” [LL, §1]. It is described as open in [Ra, §2.1] and [HLW, §1] and as “still a deep problem” in [RZ, §4.3].

### 1.2 Results

We say that a real number $x$ is *realized* if there are a closed connected orientable surface $S$ of genus at least $2$ and an orientation-preserving pseudo-Anosov homeomorphism $f$ of $S$ whose invariant foliations are orientable and whose stretch factor is $x$. The precise definitions are in Section 3.

**Theorem 1.** Let $\lambda$ be a bi-Perron number. Put $\mu=\lambda$ if $-\lambda^{-1}$ is not conjugate to $\lambda$, and $\mu=\lambda^2$ otherwise. Then $\mu$ is realized: it is the stretch factor of an orientation-preserving pseudo-Anosov homeomorphism, with orientable invariant foliations, of a closed connected orientable surface of genus at least $2$. (Lean: `Fried.realizes_mu`)

**Corollary 2.** For every bi-Perron number $\lambda$ there is an integer $k\ge1$ such that $\lambda^k$ is realized. (Lean: `Fried.exists_pow_realizes`)

**Corollary 3 (Answer to Fried’s Problem 2).** Let $\beta>1$ be an algebraic unit such that every conjugate $z$ of $\beta$ satisfies $\beta^{-1}\le|z|\le\beta$, at most one conjugate has $|z|=\beta$ and at most one has $|z|=\beta^{-1}$. Then there is an integer $p\ge1$ such that $\beta^p$ is realized. (Lean: `Fried.fried_problem_two`)

**Corollary 4.** For every number field $\mathbb{K}\subset\mathbb{R}$ there is a realized number $\alpha$ with $\mathbb{Q}(\alpha+\alpha^{-1})=\mathbb{K}$. (Lean: `Fried.exists_realizes_traceField`)

In all four statements the surface depends on the number. The field $\mathbb{Q}(\alpha+\alpha^{-1})$ is called the trace field [LL, §1]. For totally real fields Corollary 4 is due to Pankau [Pa, Theorem B], and for all real number fields to [Co, Corollary C].

Fried’s closing sentence rests on his reduction [Fr85, Lemma 2]: a number $\lambda>1$ is the growth rate of a homeomorphism of a compact surface if and only if some power $\lambda^p$ is the expansion constant of a pseudo-Anosov homeomorphism of a connected surface. Combined with this reduction and with [Fr85, Theorem 1], Corollary 3 determines the growth rates greater than $1$. Neither Fried’s reduction nor his necessary condition is part of the formal proof.

### 1.3 Earlier results

Pankau realized a power of every Salem number [Pa, Theorem A] and, in his thesis, of every $\lambda$ for which $\lambda+\lambda^{-1}$ is totally real [Pa18, Theorem A]. Liechti and Pankau did the same whenever all conjugates lie in $\mathbb{R}\cup S^1$ [LP, Theorem 1]. These results use Thurston’s construction [Th88], a product of two multitwists of the same sign. As Veech showed, its stretch factors have totally real trace field [Pa, §1, Theorem 2.5], [LP, Theorem 1]. Penner’s construction [Pe88], which composes twists of opposite signs, never produces a conjugate on $S^1$ [SS, Proposition 2.3]. For every bi-Perron number $\lambda$ without such a conjugate, earlier work produced in the same way as this one [Co, Theorem A] gives a pseudo-Anosov map $f$ with stretch factor $\mu$, defined as in Theorem 1, such that some power of $f$ arises from Penner’s construction. Stretch factors having both a conjugate on $S^1$ and a conjugate outside $\mathbb{R}\cup S^1$ exist [Ve, §1], [DL, Theorem 6.6]; such numbers have degree at least $8$ [Co, §7]. We know of no earlier general realization theorem covering them. Rafiqi announces further work on arithmetic structures among surface homeomorphisms [Ra, §4.5], which we have not seen.

Other realization results concern special families. Baik, Rafiqi and Wu realize leading eigenvalues of certain matrices [BRW16, Theorem 4]. Rafiqi realizes the largest roots of one family of reciprocal polynomials by specializing Teichmüller polynomials [Ra, Proposition 1]. Do and Schmidt place the minimal polynomial of every bi-Perron unit inside the characteristic polynomial on homology of a pseudo-Anosov map, without controlling the stretch factor [DS, Theorem 4, Remark 5]. For matrices alone, Thurston characterizes the expansion constants of bipositive integral matrices [Th14, Theorems 11.4, 11.9] and Ackermann realizes a power of every Perron unit by an integral symplectic matrix [Ac, Theorem 11].

### 1.4 Outline of the proof

The construction has a geometric half and an algebraic half, joined by one eigenvalue equation.

*Geometry (Sections 4–6).* Fix $x>1$ and an integer $m$. We glue a surface from parallelograms arranged in rows and columns, each row and each column closing up into a cylinder. The cylinders are indexed by a type in $\{1,2\}$ and a *deck* $q\in\mathbb{Z}/4m\mathbb{Z}$. A column of type $j$ at deck $q$ crosses a row of type $i$ at deck $q+l$ in $n_{ijl}$ parallelograms. Record these counts in the matrix $M_{ij}(x)=\sum_l n_{ijl}x^l$ and put $M^*(x)=M(x^{-1})^T$. Suppose that every shift satisfies $|l|<m$ and that some positive vector $p$ satisfies

$$
M(x)p=M^*(x)p=(x^m+x^{-m})\,p. \qquad (1)
$$

Then the sides of the parallelograms can be chosen from the right and left eigenvectors of the block matrix $\bigl(\begin{smallmatrix}0&M(x)\\M^*(x)&0\end{smallmatrix}\bigr)$ so that the following map exists. Re-cut a few columns and then a few rows of the same flat surface, each time changing the side that crosses the cylinder by plus or minus its circumference, as a Dehn twist changes homology. Afterwards the parallelogram one deck higher has the shape of the original one scaled by $\operatorname{diag}(x^{-1},x)$. Composing with a shift back by one deck gives an affine homeomorphism with derivative $\operatorname{diag}(x,x^{-1})$.

The restriction on Thurston’s construction disappears because $M(x)M^*(x)$ need not be symmetric for $x>1$ and because $M$ is evaluated at a different point for each conjugate.

*Algebra (Sections 7–9).* For fixed $p$, equation (1) is linear in the counts $n_{ijl}$. One crossing contributes the pair $(x^lp_je_i,\ x^{-l}p_ie_j)$ and nothing else. This is the decisive difference from Penner’s construction in [Co, §2], where every shifted term carries a diagonal cost. We solve the equation exactly for $x=\mu$ and a prescribed $p$ with entries in $\mathbb{Z}[\xi]$, where $\xi$ is the image of the variable in $\mathbb{Q}[X]/(\chi)$ and $\chi$ is the reciprocal closure of the minimal polynomial of $\mu$. Large shifts of both signs decouple the values at a root $\theta$ and at $\theta^{-1}$ when $|\theta|\ne1$. An eigenvector whose entries cancel at all secondary roots then admits strictly positive real coefficients. At roots on the unit circle the coefficients depend on phases, and we control them uniformly over the compact torus of all phases. Rounding to integers leaves an error, which is removed down a ladder of scales and closed in a fixed bounded piece of a lattice. This scheme follows [Co, §3]. For (1) it is changed in two ways: shifts of both signs are used, since one sign reaches only half of the coordinates, and the coefficients are controlled uniformly over the phases at roots on $S^1$.

Section 2 compares the formal statements with Fried’s wording, Section 3 gives the definitions, Section 10 assembles the proof and proves Corollary 4, and Section 11 states the limits. Appendix A maps every numbered result to the Lean development. The Lean name attached to a result in the text is representative; the appendix gives the full list.

### 1.5 Credits

Fried posed the problem and developed the theory of cross sections and entropy in a fibred cone [Fr79, Fr82]. For maps with oriented foliations he already obtained the stretch factors of other cross sections from twisted homology on an abelian cover [Fr85, Theorem 2, Propositions 2–4] and used this to produce examples [Fr85, §§5–6], in §6 from products of transvections on blown-up tori. He also showed that $(\log\lambda)^{-1}$ extends to a concave function on the cone [Fr85, Proposition 8] and described flow equivalence through quotients of an abelian cover [Fr85, pp. 561–562]. Thurston introduced the norm on the homology of 3-manifolds [Th86] (cited secondhand, through [Fr79]), the multitwist construction [Th88, Theorem 7] and the bipositive matrix analogue [Th14]. Leininger [Le, §5.1] and Pankau [Pa, §§2–3] give the flat-surface form of the construction used here. McMullen introduced Teichmüller polynomials and analyzed their dominant root [Mc00, Appendix A]. Sun [Su, §6], Hironaka [Hi12, §§3.2–3.4] and Billet and Liechti [BiL] computed stretch factors across a cone from multitwist data, Sun using Laurent polynomial intersection matrices. Hironaka’s families, which generalize an example of Penner, compose a map of bounded support with a shift on cyclic quotients of an infinite cyclic cover [Hi12, §§1.3, 1.7]. Rafiqi realized a family of stretch factors by specializing Teichmüller polynomials in a fibred cone [Ra].

The strategy of prescribing an eigenvector is Lind’s [Li]; see [Ya, Theorem 2.1, Remark 2.3], [RZ, Theorem 2.4]. Using the dominance of a large power of $\mu$ over its conjugates to obtain positivity appears in [LP, proof of Proposition 7]. Boyle and Lind express a vector shifted by a large power as a nonnegative integral combination of fixed generators and absorb a bounded remainder [BL, proofs of Theorems 5.1 and 7.2]. Thurston rounds a real combination and absorbs the remainder in a reserve [Th14, Lemma 11.6]. The model eigenvector with cancellation, the descent over scales, the lattice closure, Corollary 4 and the argument of Lemmas 10.1 and 10.2 come from [Co, §§3, 8]. The present proof reproves everything it uses from that work. The direct construction in Sections 4–6 follows the pattern of [Co, §§4–5], and most of the supporting library outside `Fried/Full/` is reused from its formalization. Theorem and section numbers of cited works refer to the versions listed under References.

## 2. Comparison with Fried’s wording

### 2.1 Clause by clause

The table compares each clause of Problem 2 and of Fried’s surrounding definitions [Fr85, pp. 542–544] with the formal statement. “Stronger” means that the formal statement asserts more than Fried asks: every witness it provides is acceptable under Fried’s wording.

| Clause | Fried’s words | Formal statement | Relation |
|---|---|---|---|
| Unit | “$\beta$ is an algebraic unit”; on p. 543, “$\lambda$ and $\lambda^{-1}$ are algebraic integers” | $\beta$ and $\beta^{-1}$ are integral over $\mathbb{Z}$. | Exact |
| Size | “$\beta>1$” | $\beta$ is real and $1<\beta$. | Exact |
| Conjugates | “all algebraic conjugates of $\beta$” | All complex roots of the minimal polynomial of $\beta$ over $\mathbb{Q}$, including $\beta$ itself. | Exact |
| Closed annulus | “lie in the annulus $A(\beta)=\{\lvert z\rvert\in[\beta^{-1},\beta]\}$” | `FriedCondition`: every conjugate satisfies $\beta^{-1}\le\lvert z\rvert\le\beta$. `IsBiPerron`: other conjugates equal $\pm\beta^{-1}$ or satisfy $\beta^{-1}<\lvert z\rvert<\beta$. | Exact for `FriedCondition`; equivalent for `IsBiPerron` |
| Boundary clause | “at most one lies on either boundary” | `FriedCondition`: at most one conjugate with $\lvert z\rvert=\beta$ and at most one with $\lvert z\rvert=\beta^{-1}$. `IsBiPerron`: only $\beta$ on the outer circle and only $\pm\beta^{-1}$ on the inner, at most one of them by Lemma 2.1. | Exact for `FriedCondition`; equivalent for `IsBiPerron` (Lemma 2.1) |
| Power | “a power $\beta^p$, $p=1,2,\dots$” | There is a natural number $p\ge1$. Theorem 1 gives $p\in\{1,2\}$. | Exact in Corollaries 2 and 3; stronger in Theorem 1 |
| Expansion constant | “the expansion constant”; the transverse measures scale by $\lambda^{\pm1}$ | The stretch factor $x>1$ in the derivative $\pm\operatorname{diag}(x,x^{-1})$, which scales the transverse measures $\lvert dx\rvert$ and $\lvert dy\rvert$ by $x^{\pm1}$. | Equivalent |
| Pseudo-Anosov map | Two transverse measured foliations preserved by $h$, with measures scaled by $\lambda^{\pm1}$ and prong singularities of order $k\ge3$ | An affine homeomorphism of a flat structure with derivative $\pm\operatorname{diag}(x,x^{-1})$, whose horizontal and vertical leaves are the two foliations. Cone points have $k\ge2$ prongs; $k=2$ is a removable marked point. | Equivalent for orientation-preserving maps (standard; see below) |
| Surface | “a compact surface $\Sigma$”, possibly with boundary; tori included | A closed connected orientable surface of genus at least $2$. | Stronger |
| Orientation | No restriction on the orientation of the map or of the foliations | The map preserves orientation and both foliations are orientable. | Stronger |
| Dependence on $\beta$ | “a pseudo-Anosov homeomorphism”, with no fixed surface | The surface is quantified existentially inside the universal quantifier over $\beta$, so it may depend on $\beta$. | Exact |

### 2.2 Equivalence of the hypotheses

**Lemma 2.1.** A real number $\lambda$ is bi-Perron if and only if it satisfies Fried’s condition: $\lambda>1$, $\lambda$ and $\lambda^{-1}$ are algebraic integers, every conjugate $z$ satisfies $\lambda^{-1}\le|z|\le\lambda$, and at most one conjugate lies on each of the circles $|z|=\lambda$ and $|z|=\lambda^{-1}$. (Lean: `Fried.isBiPerron_iff_fried`)

*Proof.* Suppose $\lambda$ satisfies Fried’s condition. Since $\lambda$ itself lies on the outer circle, every other conjugate has modulus less than $\lambda$. If a conjugate $z$ on the inner circle were non-real, its complex conjugate would be a second conjugate there. So $z$ is real, hence $z=\pm\lambda^{-1}$, and at most one of the two occurs.

Conversely, let $\lambda$ be bi-Perron. All conjugates lie in the closed annulus and only $\lambda$ lies on the outer circle. It remains to see that $\lambda^{-1}$ and $-\lambda^{-1}$ are not both conjugates. If they were, then because $-\lambda^{-1}$ is a conjugate the set of conjugates would be closed under $z\mapsto-z^{-1}$; applied to $\lambda^{-1}$ this would make $-\lambda$ a conjugate, which is impossible. ∎

### 2.3 Foliations and flat structures

Fried’s definition [Fr85, p. 542] asks for transverse measured foliations $F_1,F_2$ preserved by $h$ whose transverse measures scale by $\lambda^{\pm1}$, with singularities modelled on the pullback of horizontal lines under $z^{k/2}$ for $k\ge3$. The formal definition asks for an affine automorphism of a half-translation structure. The horizontal and vertical lines of the charts, measured by $|dy|$ and $|dx|$, are the two foliations, and the cone point model is the same map $w\mapsto w^{k/2}$, up to a fixed linear change of coordinates. A cone point with $k=2$ has angle $2\pi$ and is a regular point of both foliations. That an affine map with hyperbolic derivative is pseudo-Anosov is classical [Th88, p. 430], [Le, Theorem 3.1], and the affine definition is in current use [DLLP, §2.1]. The passage between the two definitions is not formalized. In the direction needed here, from an affine map to foliations, it is immediate.

### 2.4 Variants in later literature

Later authors state the problem in several forms.

- *The same class.* Liechti and Pankau [LP, §1] use the definition adopted here and ask for a power. Rafiqi and Zeytin [RZ, §4.3] also allow either sign of $\lambda^{-1}$; they describe the converse problem without mentioning powers.

- *Only $+\lambda^{-1}$ excepted.* Strenner [St17b, §1], Margalit [Ma, Question 10.3] and Kenyon [Ke, §1] ask for a power in this narrower class. Margalit writes “algebraic integer” but calls these numbers bi-Perron units. Farb and Margalit [FM, §14.2.1], Yazdi [Ya, §1] and Farber [Far, §1] state it without powers, as does the stronger conjecture recorded in [Ke, footnote 1] and attributed there through McMullen to Thurston. For the algebraic units in this class Theorem 1 realizes $\lambda$ itself, so it gives the form without powers (Lean: `Fried.Full.Variants.realizes_of_narrowHyp`).

- *A closed inner boundary.* Rafiqi [Ra, §2.1] and Rafiqi and Zeytin [RZ24, §1] use a closed annulus and keep Fried’s boundary clause. Do and Schmidt [DS, §1], Baik, Rafiqi and Wu [BRW16, BRW19] and Baik, Choi and Kim [BCK, §1] use a closed inner boundary without it. When $\lambda$ is required to be an algebraic unit and the other conjugates to have modulus strictly less than $\lambda$, the class coincides with ours, because a Perron number cannot have a non-real conjugate of modulus $\lambda^{-1}$. This is recorded in `Fried.Full.Variants.closed_iff`. The definitions in [BRW16] and [BCK, Definition 1.2] speak of algebraic integers without requiring a unit, and the latter also omits strict dominance. Read literally they are wider than Fried’s class and admit numbers such as $2+\sqrt2$, no power of which is a unit. The definition in [BRW19] is worded like that of [BCK], but the question there concerns units.

- *Without powers.* Many statements ask that every bi-Perron number itself be a stretch factor [DS, BRW19, BCK, Ra, RZ24, Mc14]; some give no definition [HLW, §1], [LL, §1]. Liechti and Pankau [LP, footnote 1] and Margalit [Ma] note the distinction.

The stronger form without powers stays open for the full class, precisely when $-\lambda^{-1}$ is conjugate to $\lambda$. For orientation-preserving maps squaring cannot be avoided in that case. On the cover where the foliations are orientable, $\varepsilon\lambda$ and $\varepsilon\lambda^{-1}$ are eigenvalues on homology with the same sign $\varepsilon$, and every other eigenvalue has modulus strictly between $\lambda^{-1}$ and $\lambda$ [BB, Lemma 4.3], [Mc03, Theorem 5.3], [DLLP, Remark 4 and §2.2], [St18, proof of Proposition 2.3]. The golden ratio, for instance, is the stretch factor of an orientation-reversing Anosov map of the torus [LP, Example 6]. This obstruction is not part of the formal proof.

### 2.5 Checks on the definitions

The module `Fried.Sanity`, which the proof does not use, tests the definitions. It gives a concrete bi-Perron number for each branch of the definition of $\mu$ (the golden ratio for the square and $3+2\sqrt2$ otherwise), shows that the affineness condition is never vacuous, that the stretch factor of a given map on a given flat structure is unique, and that the genus condition excludes the torus. The module `Fried.Full.Variants`, also unused by the proof, relates later variants of the definition to ours, as cited in Section 2.4.

## 3. Definitions

This section records the notions on which the main statements rest, in the form used by the formalization.

**Definition 3.1.** A complex number $z$ is a *conjugate* of a real algebraic number $\lambda$ if it is a root of the minimal polynomial of $\lambda$ over $\mathbb{Q}$. A *bi-Perron number* is a real $\lambda>1$ such that $\lambda$ and $\lambda^{-1}$ are algebraic integers and every conjugate $z\ne\lambda$ equals $\lambda^{-1}$ or $-\lambda^{-1}$ or satisfies $\lambda^{-1}<|z|<\lambda$. For such $\lambda$ put $\mu(\lambda)=\lambda^2$ if $-\lambda^{-1}$ is a conjugate and $\mu(\lambda)=\lambda$ otherwise. The *trace field* of $\lambda$ is $\mathbb{Q}(\lambda+\lambda^{-1})$. (Lean: `Fried.IsBiPerron`)

**Definition 3.2.** A *surface* is a compact, connected, Hausdorff, second countable space locally homeomorphic to the plane, together with an atlas covering all but finitely many points whose transition maps preserve orientation. A continuous injective map of plane domains *preserves orientation* at a point if it sends some small circle about the point to a loop that winds once counterclockwise about the image. A homeomorphism $f$ of a surface *preserves orientation* if, read in charts of the atlas, it preserves orientation at some point. (Lean: `Fried.Surface`)

On a connected surface one point decides, and an orientation of the complement of finitely many points extends uniquely.

**Definition 3.3.** A surface $S$ has *genus at least $2$* if there are four continuous maps $\varphi_1,\dots,\varphi_4\colon S\to\mathbb{R}/\mathbb{Z}$ and four loops $\gamma_1,\dots,\gamma_4$ in $S$ such that the $4\times4$ integer matrix of winding numbers of the loops $\varphi_a\circ\gamma_b$ has nonzero determinant. (Lean: `Fried.GenusAtLeastTwo`)

This exhibits four independent classes in $H^1(S;\mathbb{Z})$, and a closed orientable surface of genus $g$ has first Betti number $2g$.

**Definition 3.4.** A *flat structure* on a surface $S$ consists of a finite set $\Sigma\subset S$ and an atlas on $S\setminus\Sigma$ whose transition maps are locally $v\mapsto\pm v+c$ and which agrees with the orientation of $S$ at some point. Each point of $\Sigma$ is a *cone point* with $k\ge2$ prongs: in some topological chart $w$ centered at the point, the flat coordinates are locally $\pm L(w^{k/2})+c$ for a local branch of $w^{k/2}$ and a fixed linear map $L$ of positive determinant. The structure is a *translation structure* if all transition maps are translations. (Lean: `Fried.FlatStructure`)

**Definition 3.5.** A homeomorphism $f$ of $S$ is *affine* for a flat structure with derivative $A$ if at every point $s$ with $s\notin\Sigma$ and $f(s)\notin\Sigma$ the map $f$, read in flat charts, is locally $v\mapsto\pm Av+c$. It is *pseudo-Anosov with orientable foliations and stretch factor $x$* if $x>1$ and $f$ is affine with derivative $\operatorname{diag}(x,x^{-1})$ for some translation structure on $S$. (Lean: `Fried.IsPseudoAnosovOrientable`)

**Definition 3.6.** A real number $x$ is *realized* if there are a surface $S$ of genus at least $2$ and an orientation-preserving homeomorphism $f$ of $S$ that is pseudo-Anosov with orientable foliations and stretch factor $x$. (Lean: `Fried.Realizes`)

The maps we build have derivative $+\operatorname{diag}(x,x^{-1})$ in every chart, so they preserve the orientation of each foliation.

## 4. Data and the topological surface

### 4.1 Data

**Definition 4.1.** A *datum* consists of a finite set $\mathcal{D}\subset\mathbb{Z}$ of *shifts* containing $0$ and $1$, and integers $n_{ijl}\ge2$ for $i,j\in\{1,2\}$ and $l\in\mathcal{D}$. Put $n_{ijl}=0$ for $l\notin\mathcal{D}$. For $x\ne0$ define the $2\times2$ matrices

$$
M_{ij}(x)=\sum_{l\in\mathcal{D}}n_{ijl}x^l,\qquad M^*(x)=M(x^{-1})^T,\qquad H(x)=M(x)M^*(x).
$$

The datum *lies below* an integer $m$ if $|l|<m$ for all $l\in\mathcal{D}$; then $m\ge2$. Put $\kappa=x^m+x^{-m}$. A vector $p\in\mathbb{R}^2$ *solves* the datum at $(x,m)$ if $M(x)p=M^*(x)p=\kappa p$, that is,

$$
\sum_{j,l}n_{ijl}x^lp_j=\kappa p_i\quad\text{and}\quad\sum_{i,l}n_{ijl}x^{-l}p_i=\kappa p_j.
$$

(Lean: `Fried.Full.Datum`)

The geometric half of the proof establishes the following.

**Theorem 4.2.** Let a datum lie below $m$, let $x>1$, and let $p\in\mathbb{R}^2$ have positive entries and solve the datum at $(x,m)$. Then $x$ is realized. (Lean: `Fried.Full.Final.direct`)

The proof occupies the rest of this section and Sections 5 and 6. Fix such a datum, $m$, $x$ and $p$.

### 4.2 Gluings

**Definition 4.3.** A *gluing* consists of a finite nonempty set of *cells*, each assigned to a *row* and a *column*, and two permutations of the cells, $\mathrm{right}$ and $\mathrm{up}$, whose cycles are exactly the rows and exactly the columns. Every row and every column contains a cell, and the cells are connected under the two permutations. The space of the gluing is obtained from one copy of $[0,1]^2$ per cell by identifying $(1,t)$ in cell $c$ with $(0,t)$ in $\mathrm{right}(c)$ and $(s,1)$ in $c$ with $(s,0)$ in $\mathrm{up}(c)$. (Lean: `Fried.Gluing`)

**Lemma 4.4.** The space of a gluing is a surface in the sense of Definition 3.2, oriented by the coordinates in the cells. A permutation of the cells commuting with $\mathrm{right}$ and $\mathrm{up}$ induces a homeomorphism that is the identity in cell coordinates. (Lean: `Fried.Surface.surface`)

*Proof.* The space is a quotient of finitely many compact squares, hence compact, and it is connected. It is Hausdorff and second countable because it embeds continuously into a product of circles and intervals, using the cell coordinates modulo $1$ together with finitely many tent functions supported near the vertices, edge midpoints and cell centers. The oriented atlas consists of charts on cell interiors and charts straddling each edge; its transitions are translations. Around each vertex the corners of the incident cells form one finite cycle, and the union of the adjacent quarter cells is parametrized in polar coordinates by a disc. The induced homeomorphism is defined cellwise. ∎

### 4.3 The cyclic gluing

**Proposition 4.5.** There is a gluing with rows $a_{i,r}$ and columns $b_{j,q}$ for $i,j\in\{1,2\}$ and $r,q\in\mathbb{Z}/4m\mathbb{Z}$, whose cells are indexed by $(i,j,l,c,q)$ with $l\in\mathcal{D}$, $1\le c\le n_{ijl}$ and $q\in\mathbb{Z}/4m\mathbb{Z}$, the cell lying in row $a_{i,q+l}$ and column $b_{j,q}$. Its surface $S$ has genus at least $2$, and the shift $q\mapsto q+1$ induces a homeomorphism $\tau$ of $S$. (Lean: `Fried.Full.Cover.buildFibre`)

*Proof.* Along each row arrange the cells in increasing lexicographic order of $(l,j,c)$, and along each column in increasing lexicographic order of $(i,l,c)$, both read cyclically. Any other order independent of $q$ would serve. Every row and column is nonempty because $0\in\mathcal{D}$.

For connectedness, the column $b_{1,q}$ meets $a_{1,q}$ and $a_{2,q}$ through the shift $0$ and meets $a_{1,q+1}$ through the shift $1$. So all rows lie in one component, and every cell lies in a row. The shift $q\mapsto q+1$ permutes rows and columns and preserves the orders, so it commutes with both permutations and induces $\tau$ by Lemma 4.4.

For the genus, attach to each row or column its *core curve*, running once around through the midpoints of its cells, and its *dual map* $S\to\mathbb{R}/\mathbb{Z}$, which equals the transverse cell coordinate inside that row or column and $0$ outside. The dual map is continuous because $0=1$ in $\mathbb{R}/\mathbb{Z}$. The core curve of a row winds around the dual map of a column once for each shared cell, and symmetrically. The core curve of a row has winding number $0$ under the dual map of any row, since its transverse coordinate is constant; likewise for columns.

Take the rows $a_{1,0},a_{1,2m}$ and the columns $b_{1,0},b_{1,2m}$. Let $u\ge2$ be the number of cells shared by $a_{1,0}$ and $b_{1,0}$; the same number is shared by $a_{1,2m}$ and $b_{1,2m}$. The pairs $a_{1,2m},b_{1,0}$ and $a_{1,0},b_{1,2m}$ share no cell, because a shift congruent to $2m$ modulo $4m$ would have absolute value at least $2m$. With the dual maps of $b_{1,0},b_{1,2m},a_{1,0},a_{1,2m}$ and the core curves of $a_{1,0},a_{1,2m},b_{1,0},b_{1,2m}$, the winding matrix is $\operatorname{diag}(u,u,u,u)$. ∎

### 4.4 Shapes

**Definition 4.6.** A *shape* $\sigma$ on a gluing assigns a vector $e_x(b)\in\mathbb{R}^2$ to each column $b$ and a vector $e_y(a)\in\mathbb{R}^2$ to each row $a$. A cell in row $a$ and column $b$ is regarded as the parallelogram with bottom side $e_x(b)$ and left side $e_y(a)$: the point $(s,t)\in[0,1]^2$ has flat coordinates $s\,e_x(b)+t\,e_y(a)$. The shape is *valid* if $\det(e_x(b),e_y(a))>0$ for every cell. The *circumference* $V_a$ of a row is the sum of $e_x$ over its cells, and the circumference $V_b$ of a column is the sum of $e_y$ over its cells. (Lean: `Fried.Gluing.Shape`)

Here $\det(u,v)=u_1v_2-u_2v_1$. Two cells adjacent in a row share their vertical side $e_y(a)$, and two cells adjacent in a column share $e_x(b)$, so sides glued together have equal vectors.

**Lemma 4.7.** A valid shape $\sigma$ on a gluing determines a translation structure on its surface whose cone points are the vertices and whose charts restrict on each cell interior to a translate of the flat coordinates. If a homeomorphism $f$ is locally of the form $v\mapsto Av+c$ in flat coordinates wherever a point and its image lie in cell interiors, then $f$ is affine with derivative $A$. (Lean: `Fried.Thurston.cellFlat`)

*Proof.* Transport the charts of Lemma 4.4 to flat coordinates. Across an edge the two adjacent parallelograms are laid side by side along their common side. Transitions between such charts are translations. Around a vertex, develop the cycle of corners in the plane. The direction of each outgoing edge is the direction of the incoming edge of the next corner, so after one full cycle the accumulated angle $T>0$ is an integer multiple $2\pi N$ of a full turn. Parametrizing a small disc about the vertex so that the flat development is a rotated and scaled copy of $w\mapsto w^N$ exhibits a cone point with $k=2N\ge2$ prongs.

For the second claim we use the following fact: a continuous function on an open subset of the plane that is locally constant off finitely many lines is locally constant. Indeed, in a small disc meeting only lines through its center, the segment from the center to any point off the lines meets them nowhere else, so the function is constant on that segment. Some point interior to a cell has its image interior to a cell, so $A$ is invertible because $f$ is injective. We apply the fact twice.

First let $s$ be interior to a cell and let $f(s)$ lie in a flat chart. Near $f(s)$ the points of that chart come from the interior of the same cell, and off the lines carrying the edges in that chart the difference $f^{-1}(w)-A^{-1}w$ is locally constant. Hence it is constant near $f(s)$, and inverting shows that $f$ is locally $v\mapsto Av+c$ near every point interior to a cell, also when its image lies on an edge. Second, near an arbitrary point off the vertices, read in a chart about that point, the difference $f(v)-Av$ is therefore locally constant off the lines carrying the edges in that chart, hence constant. ∎

## 5. The shapes of the cells

In this section decks are integers. The shapes we define are periodic with period $4m$ and therefore descend to the gluing of Proposition 4.5. On integer decks the circumferences are

$$
V_{a_{i,r}}=\sum_{j,l}n_{ijl}\,e_x(b_{j,r-l}),\qquad V_{b_{j,q}}=\sum_{i,l}n_{ijl}\,e_y(a_{i,q+l}).
$$

**Proposition 5.1.** There are valid shapes $\sigma_0,\sigma_1,\sigma_2$, periodic in the deck with period $4m$, such that:

1.  $\sigma_1$ has the same vectors $e_y$ as $\sigma_0$, and for each column $b$ the vector $e_x(b)$ of $\sigma_1$ is that of $\sigma_0$ plus an integer multiple of the circumference $V_b$ in $\sigma_0$;

2.  $\sigma_2$ has the same vectors $e_x$ as $\sigma_1$, and for each row $a$ the vector $e_y(a)$ of $\sigma_2$ is that of $\sigma_1$ plus an integer multiple of the circumference $V_a$ in $\sigma_1$;

3.  $\operatorname{diag}(x,x^{-1})$ sends $e_x(b_{j,q+1})$ and $e_y(a_{i,r+1})$ of $\sigma_2$ to $e_x(b_{j,q})$ and $e_y(a_{i,r})$ of $\sigma_0$.

(Lean: `Fried.Full.Homology.shapes`)

The multiples used below are $0$ or $-1$ in (1) and $0$ or $+1$ in (2).

### 5.1 Eigenvectors

**Lemma 5.2.** There are vectors $\alpha,\beta,\alpha',\beta'\in\mathbb{R}^2$ with positive entries such that for all $i,j$

$$
\begin{aligned}
\sum_{j,l}n_{ijl}x^{l}\beta_j&=\kappa\alpha_i, & \sum_{i,l}n_{ijl}x^{-l}\alpha_i&=\kappa\beta_j,\\
\sum_{j,l}n_{ijl}x^{-l}\beta'_j&=\kappa\alpha'_i, & \sum_{i,l}n_{ijl}x^{l}\alpha'_i&=\kappa\beta'_j.
\end{aligned}
$$

(Lean: `Fried.Full.Homology.eig4`)

In matrix form the first line says $M(x)\beta=\kappa\alpha$ and $M^*(x)\alpha=\kappa\beta$, and the second says $M(x^{-1})\beta'=\kappa\alpha'$ and $M(x)^T\alpha'=\kappa\beta'$.

*Proof.* Take $\alpha=\beta=p$. Write $H=H(x)$; its entries are positive and $Hp=\kappa^2p$. Put $\alpha'=(H_{21}p_1,\ H_{12}p_2)$. Then

$$
(H^T\alpha')_1=H_{11}H_{21}p_1+H_{21}H_{12}p_2=H_{21}(Hp)_1=\kappa^2\alpha'_1,
$$

and similarly $(H^T\alpha')_2=\kappa^2\alpha'_2$. Put $\beta'=\kappa^{-1}M(x)^T\alpha'$. Since $H^T=M(x^{-1})M(x)^T$, we get $M(x^{-1})\beta'=\kappa\alpha'$. ∎

### 5.2 Sides and rounds

For weights $c,c'$ and integers $s,k$ put

$$
E_k(c,c';s)=(-1)^k\,(c\,x^{-s},\ c'\,x^{s}).
$$

For an integer $k$, called a *round*, define

$$
e_x^{(k)}(b_{j,q})=E_k(\beta_j,\beta'_j;\,q+2mk),\qquad e_y^{(k)}(a_{i,r})=E_k(\alpha_i,\alpha'_i;\,r+m+2mk).
$$

Given functions $A,B\colon\mathbb{Z}\to\mathbb{Z}$, the shape $\sigma_{A,B}$ uses $e_y=e_y^{(A(r))}$ on rows at deck $r$ and $e_x=e_x^{(B(q))}$ on columns at deck $q$.

**Lemma 5.3.** Let $k\in\mathbb{Z}$.

1.  If $A(q+l)=k$ for all $l\in\mathcal{D}$, then $e_x^{(k+1)}(b)=e_x^{(k)}(b)-V_b$ for $b=b_{j,q}$, with $V_b$ computed in $\sigma_{A,B}$.

2.  If $B(r-l)=k+1$ for all $l\in\mathcal{D}$, then $e_y^{(k+1)}(a)=e_y^{(k)}(a)+V_a$ for $a=a_{i,r}$, with $V_a$ computed in $\sigma_{A,B}$.

(Lean: `Fried.Full.Homology.Eig4.ex_succ`)

*Proof.* The identity $1-(X+X^{-1})X^{\mp1}=-X^{\mp2}$ with $X=x^m$ gives

$$
E_{k+1}(c,c';s+2m)=E_k(c,c';s)-\kappa\,E_k(c,c';s+m). \qquad (2)
$$

For (1) let $s=q+2mk$. By Lemma 5.2,

$$
V_b=\sum_{i,l}n_{ijl}E_k(\alpha_i,\alpha'_i;s+m+l)=E_k\Bigl(\sum_{i,l}n_{ijl}x^{-l}\alpha_i,\ \sum_{i,l}n_{ijl}x^{l}\alpha'_i;\ s+m\Bigr)=\kappa E_k(\beta_j,\beta'_j;s+m),
$$

and (2) applies. For (2) let $s=r+m+2mk$. The column $b_{j,r-l}$ in round $k+1$ has exponent $r-l+2m(k+1)=s+m-l$, so

$$
V_a=E_{k+1}\Bigl(\sum_{j,l}n_{ijl}x^{l}\beta_j,\ \sum_{j,l}n_{ijl}x^{-l}\beta'_j;\ s+m\Bigr)=-\kappa E_k(\alpha_i,\alpha'_i;s+m),
$$

and (2) applies again. ∎

**Lemma 5.4.** If $B(q)\in\{A(q+l),\,A(q+l)+1\}$ for all $l\in\mathcal{D}$ and $q\in\mathbb{Z}$, then $\sigma_{A,B}$ is valid. (Lean: `Fried.Full.Homology.Eig4.valid`)

*Proof.* Put $X=x^m>1$, so that $\kappa<2X$. Each sum in Lemma 5.2 has positive terms, and the term for a given $(i,j,l)$ has coefficient $n_{ijl}\ge2$. Consider a cell with shift $l$ and let $k=A(q+l)$.

If $B(q)=k$, the exponents differ by $m+l$ and

$$
\det(e_x,e_y)=x^{m+l}\beta_j\alpha'_i-x^{-(m+l)}\beta'_j\alpha_i.
$$

From $2x^{-l}\alpha_i\le\kappa\beta_j$ and $2x^{-l}\beta'_j\le\kappa\alpha'_i$ we get $4x^{-2l}\alpha_i\beta'_j\le\kappa^2\beta_j\alpha'_i<4X^2\beta_j\alpha'_i$, so the determinant is positive.

If $B(q)=k+1$, the exponents differ by $l-m$, the signs are opposite, and

$$
\det(e_x,e_y)=x^{m-l}\beta'_j\alpha_i-x^{l-m}\beta_j\alpha'_i.
$$

From $2x^{l}\alpha'_i\le\kappa\beta'_j$ and $2x^{l}\beta_j\le\kappa\alpha_i$ we get $4x^{2l}\alpha'_i\beta_j<4X^2\beta'_j\alpha_i$, so the determinant is positive. ∎

### 5.3 The staggered schedule

Define the counters

$$
k_a(r)=-\Bigl\lfloor\frac r{2m}\Bigr\rfloor,\qquad k_b(q)=k_a(q-m+1).
$$

Thus higher decks have undergone fewer rounds. Let $\sigma_0=\sigma_{A,B}$ with $A=k_a$, $B=k_b$; let $\sigma_1$ use $A=k_a$ and $B(q)=k_b(q-1)$; let $\sigma_2$ use $A(r)=k_a(r-1)$ and $B(q)=k_b(q-1)$.

*Proof of Proposition 5.1.* *Validity.* If $0\le t-s<2m$, then $k_a(s)-k_a(t)\in\{0,1\}$. For a cell with $|l|<m$ the difference $B(q)-A(q+l)$ is $k_a(s)-k_a(t)$ with $(s,t)=(q-m+1,\,q+l)$ in $\sigma_0$, $(q-m,\,q+l)$ in $\sigma_1$ and $(q-m,\,q+l-1)$ in $\sigma_2$. In each case $0\le t-s<2m$, and Lemma 5.4 applies.

*Periodicity.* Raising the deck by $4m$ lowers each counter by $2$, which leaves the exponent and the sign unchanged.

*Step (1).* The counter $k_b(q-1)$ equals $k_b(q)$ unless $q-m+1$ is a multiple of $2m$, in which case it equals $k_b(q)+1$. In that case all $q+l$ lie in $[q-m+1,\,q+m-1]$, inside one block of length $2m$, so $k_a(q+l)=k_b(q)$. Lemma 5.3(1) gives the multiple $-1$.

*Step (2).* The counter $k_a(r-1)$ equals $k_a(r)$ unless $r$ is a multiple of $2m$, in which case it equals $k_a(r)+1$. In that case the column at deck $r-l$ has counter $k_b(r-l-1)=k_a(r-l-m)$ in $\sigma_1$, and $r-l-m\in[r-2m+1,\,r-1]$, so this counter is $k_a(r)+1$. Lemma 5.3(2) gives the multiple $+1$.

*Step (3).* In $\sigma_2$ the column at deck $q+1$ has counter $k_b(q)$ and exponent one larger than the column at deck $q$ in $\sigma_0$. Since $\operatorname{diag}(x,x^{-1})E_k(c,c';s+1)=E_k(c,c';s)$, the claim follows, and likewise for rows. ∎

So in each period of $4m$ decks, two decks of columns and two decks of rows change.

## 6. Re-cutting and the pseudo-Anosov map

Two shapes on one gluing that differ by integer multiples of circumferences describe the same flat surface, cut differently into parallelograms. This section makes that precise. We treat rows and columns uniformly and call either a *lane*. For a lane with $N$ cells in cyclic order, let $d_0,\dots,d_{N-1}$ be the sides of its cells along the lane, $V=d_0+\dots+d_{N-1}$ its circumference, and $e$ the side crossing it. For a column, $d_a$ are the vectors $e_y$ and $e=e_x$; for a row it is the reverse. Let $\epsilon=+1$ for columns and $\epsilon=-1$ for rows, so that validity reads $\epsilon\det(e,d_a)>0$.

**Lemma 6.1.** Let $k\in\mathbb{R}$ and $e'=e-kV$, and suppose $\epsilon\det(e,d_a)>0$ and $\epsilon\det(e',d_a)>0$ for all $a$. Then there is an invertible linear change of coordinates on $\mathbb{R}^2$ in which every $d_a$ has two positive coordinates, while $e$ and $e'$ have positive first and negative second coordinate. (Lean: `Fried.Full.Twists.exists_frame`)

*Proof.* Put $u(z)=\epsilon\det(e,z)$, $w(z)=\epsilon\det(z,V)$ and $\Delta=\epsilon\det(e,V)>0$. Then $(u,w)(e)=(0,\Delta)$ and $(u,w)(e')=(-k\Delta,\Delta)$, and the hypotheses say $u(d_a)>0$ and $u(d_a)+k\,w(d_a)>0$. Let $k^+=\max(k,0)$ and $k^-=\max(-k,0)$. The functions $u+k^+w$ and $u-k^-w$ are, in some order, $u$ and $u+kw$. Choose $\eta>0$ small enough that

$$
z\mapsto\bigl(u(z)+(k^++\eta)w(z),\ u(z)-(k^-+\eta)w(z)\bigr)
$$

still has two positive coordinates on every $d_a$. On $e$ and $e'$ the first coordinate is at least $\eta\Delta$ and the second at most $-\eta\Delta$. The map is invertible because $k^++k^-+2\eta>0$ and $\Delta z=u(z)V+w(z)e$. ∎

**Lemma 6.2.** Work in coordinates as in Lemma 6.1, with $k\in\mathbb{Z}$. Let $\Lambda\colon\mathbb{R}\to\mathbb{R}^2$ be the polygonal path with $\Lambda(0)=0$ that traverses $d_{a\bmod N}$ linearly on $[a,a+1]$, so that $\Lambda(s+N)=\Lambda(s)+V$. Put $\Phi_e(s,t)=\Lambda(s)+te$. Then $\Phi_e$ and $\Phi_{e'}$ are homeomorphisms of the plane mapping the strip $\mathbb{R}\times[0,1]$ onto the same region. The map $\Psi=\Phi_{e'}^{-1}\circ\Phi_e$ preserves the strip, commutes with $(s,t)\mapsto(s+N,t)$, and satisfies $\Psi(s,0)=(s,0)$ and $\Psi(s,1)=(s+kN,1)$. (Lean: `Fried.Anosov.Chain.cut`)

*Proof.* Since $\det(e,d_a)>0$, the function $s\mapsto\det(e,\Lambda(s))$ is an increasing homeomorphism of $\mathbb{R}$. Given $z$, there is a unique $s$ with $\det(e,\Lambda(s))=\det(e,z)$, and then a unique $t$ with $z=\Lambda(s)+te$; both depend continuously on $z$. The first coordinate of $\Lambda$ is also an increasing homeomorphism, so the path is the graph of an increasing function $\Gamma$. Comparing $\det(e,\cdot)$ at $\Lambda(s)$ and at the point of the graph vertically aligned with $z=\Phi_e(s,t)$ shows that $t\ge0$ exactly when $z$ lies on or below the graph. Likewise $t\le1$ exactly when $z-e$ lies on or above it. Hence $\Phi_e(\mathbb{R}\times[0,1])$ is the region between the graph and its translate by $e$. Translating the graph by $e'=e-kV$ gives the same curve. The remaining claims follow from $\Lambda(s)+e=\Lambda(s+kN)+e'$ and from equivariance of both parametrizations. ∎

**Proposition 6.3.** Let $\sigma,\sigma'$ be valid shapes on a gluing. Suppose either that they have the same $e_y$ and $e_x$ changes on each column $b$ by an integer multiple of $V_b$, or that they have the same $e_x$ and $e_y$ changes on each row $a$ by an integer multiple of $V_a$. Then there is a homeomorphism $h$ of the surface that is a translation from the flat coordinates of $\sigma$ to those of $\sigma'$: as $z$ ranges over any one closed cell, the difference between the flat coordinates of $h(z)$ in $\sigma'$, read in some cell containing $h(z)$, and of $z$ in $\sigma$ takes finitely many values. (Lean: `Fried.Full.Twists.recut`)

*Proof.* Parametrize each lane by $\mathbb{R}\times[0,1]$, the square $[a,a+1]\times[0,1]$ going onto its $a$-th cell. Choose coordinates by Lemma 6.1 separately in each lane and take the map $\Psi$ of Lemma 6.2. It descends to the annulus $\mathbb{R}/N\mathbb{Z}\times[0,1]$ and fixes both boundary circles pointwise. The maps on all lanes therefore fit together into a continuous map $h$ of the surface, whose inverse is built in the same way with $\sigma$ and $\sigma'$ exchanged. In flat coordinates $\Phi_e$ on the $a$-th square is the flat parametrization of that cell in $\sigma$, translated by $\Lambda(a)$, and similarly for $\Phi_{e'}$ and $\sigma'$. As $\Phi_{e'}\circ\Psi=\Phi_e$ and the image of one square meets finitely many squares, the differences are among finitely many vectors $\Lambda(a)-\Lambda(a')$. ∎

The property in Proposition 6.3 is preserved under composition, since the differences of the composite are sums of differences of the two maps. Between interior points of cells the difference is continuous with finitely many values, hence locally constant.

*Proof of Theorem 4.2.* Take the surface $S$ and the shift $\tau$ of Proposition 4.5 and the shapes of Proposition 5.1. By periodicity the shapes descend to valid shapes on the gluing, with the same circumferences. Proposition 6.3 gives $h_1$ from $\sigma_0$ to $\sigma_1$ and $h_2$ from $\sigma_1$ to $\sigma_2$. Put $f=\tau^{-1}\circ h_2\circ h_1$. The map $\tau^{-1}$ carries the cell at deck $q+1$ to the cell at deck $q$ by the identity in cell coordinates, and by Proposition 5.1(3) this is $\operatorname{diag}(x,x^{-1})$ from the flat coordinates of $\sigma_2$ to those of $\sigma_0$. So $f$ is locally $v\mapsto\operatorname{diag}(x,x^{-1})v+c$ in the flat coordinates of $\sigma_0$ between cell interiors. By Lemma 4.7, $f$ is affine with derivative $\operatorname{diag}(x,x^{-1})$ for the translation structure of $\sigma_0$. This derivative has determinant $1$ and the flat coordinates are compatible with the orientation of $S$, so $f$ preserves orientation. Since $x>1$ and $S$ has genus at least $2$, the number $x$ is realized. ∎

**Remark 6.4 (Motivation, outside the formal proof).** The construction was found by thinking of $S$ as another fibre of a mapping torus. Let $\widetilde S$ be the infinite cyclic cover obtained by letting decks range over $\mathbb{Z}$ and keeping the orders chosen in the proof of Proposition 4.5, with deck generator $\tau$, and let $S_0=\widetilde S/\langle\tau\rangle$, a surface with two rows and two columns. Let $T_A$ and $T_B$ be the multitwists along its rows and columns. On the free $\mathbb{Z}[t^{\pm1}]$-module spanned by the lifted curves, one round $T_AT_B$ acts by

$$
F=\begin{pmatrix}1&M\\0&1\end{pmatrix}\begin{pmatrix}1&0\\-M^*&1\end{pmatrix},
$$

and Lemma 5.3 is the statement that the two coordinates of the vector of sides $(e_y(a_{i,0}),e_x(b_{j,0}))$ in one round are eigenvectors of $F(x)$ and $F(x^{-1})$, which have the same eigenvalues, for the eigenvalues $-x^{-2m}$ and $-x^{2m}$ respectively. In the mapping torus of $(T_AT_B)^2$, consider the class $[4m,1]$ that takes the value $4m$ on the deck transformation of $\widetilde S\times\mathbb{R}$ induced by $(T_AT_B)^2$ and $1$ on $\tau$. The generator of its kernel shifts by $4m$ decks and undoes two rounds, which is the periodicity of our shapes, and the return map advances the staggered front by one deck. The informal argument from which the proof was formalized obtained Theorem 4.2 in that setting from Fried’s theory of fibred cones [Fr79, Fr82, Fr85]. The Lean proof builds the surface and the map directly, and its names and comments still call $S$ the fibre. That $S$ is homeomorphic to this fibre and $f$ conjugate to its return map is neither formalized nor needed.

## 7. The roots and the generators

The algebraic half of the proof establishes the following.

**Theorem 7.1.** For every bi-Perron number $\lambda$ there are a datum, an integer $m$ below which it lies, and a vector in $\mathbb{R}^2$ with positive entries solving the datum at $(\mu(\lambda),m)$. (Lean: `Fried.Full.Final.core`)

### 7.1 The roots

**Lemma 7.2.** Let $\lambda$ be bi-Perron and $\mu=\mu(\lambda)$. Then $\mu$ is bi-Perron, $-\mu^{-1}$ is not conjugate to $\mu$, and every conjugate $z\ne\mu$ of $\mu$ equals $\mu^{-1}$ or satisfies $\mu^{-1}<|z|<\mu$. (Lean: `Fried.Core.IsBiPerron.mu_conj`)

*Proof.* Only the case $\mu=\lambda^2$ needs proof. The conjugates of $\lambda^2$ are the squares $z^2$ of the conjugates $z$ of $\lambda$. If $z\ne\lambda$, then $|z^2|<\lambda^2$, and either $\lambda^{-2}<|z^2|$ or $z=\pm\lambda^{-1}$ and $z^2=\lambda^{-2}$. So $\mu$ is bi-Perron and conjugate to $\mu^{-1}$. By the argument in the proof of Lemma 2.1, $-\mu^{-1}$ is not a conjugate. ∎

Fix $\lambda$ and $\mu=\mu(\lambda)$ for the rest of the algebraic part.

**Lemma 7.3.** Let $\Theta$ be the set of conjugates of $\mu$ and their inverses, and $d=|\Theta|$. Then $\Theta$ is closed under inversion and complex conjugation, and every $\theta\in\Theta\setminus\{\mu,\mu^{-1}\}$ satisfies $\mu^{-1}<|\theta|<\mu$. For every $k\in\mathbb{Z}$ there are integers $c_0,\dots,c_{d-1}$ with $\theta^k=\sum_{l<d}c_l\theta^l$ for all $\theta\in\Theta$. (Lean: `Fried.Full.Roots.exists_roots`)

*Proof.* The bounds follow from Lemma 7.2. Let $g\in\mathbb{Z}[X]$ be the minimal polynomial of $\mu$; its constant term is $\pm1$ because $\mu$ is a unit. Put $\chi=g$ if $\mu^{-1}$ is conjugate to $\mu$, and otherwise let $\chi$ be the product of $g$ with the minimal polynomial of $\mu^{-1}$, as in [LP, proof of Proposition 7]. Then $\chi$ is monic of degree $d$ (two distinct irreducible polynomials share no root) with constant term $\pm1$ and vanishes on $\Theta$. The relation $\chi(\theta)=0$ expresses $\theta^d$ through lower powers and $\theta^{-1}$ through the powers $1,\dots,\theta^{d-1}$, and induction in both directions gives the claim. ∎

### 7.2 Functions on the roots

Let $\mathbb{C}^\Theta$ be the algebra of functions $\Theta\to\mathbb{C}$ with pointwise operations. Write $\xi\in\mathbb{C}^\Theta$ for the inclusion $\xi(\theta)=\theta$, put $\iota(z)(\theta)=z(\theta^{-1})$, and let $\mathcal{O}=\mathbb{Z}[\xi,\xi^{-1}]\subset\mathbb{C}^\Theta$. A function $z$ is *symmetric* if $z(\bar\theta)=\overline{z(\theta)}$. The symmetric functions form a real algebra $\mathcal{E}_0$, which contains $\mathcal{O}$. All norms on finite products of $\mathbb{C}$ or $\mathbb{R}$ are maximum norms.

**Lemma 7.4.** Every bounded subset of $\mathcal{O}$ is finite, and $\mathbb{Q}\mathcal{O}$ is dense in $\mathcal{E}_0$: for every $z\in\mathcal{E}_0$ and $\eta>0$ there are $g\in\mathcal{O}$ and an integer $K\ge1$ with $\|g/K-z\|<\eta$. (Lean: `Fried.Full.Roots.good`)

*Proof.* The functions $1,\xi,\dots,\xi^{d-1}$ form a complex basis of $\mathbb{C}^\Theta$ by the Vandermonde determinant, and by Lemma 7.3 they span $\mathcal{O}$ over $\mathbb{Z}$. Bounded elements of $\mathcal{O}$ therefore have bounded integer coefficients. A symmetric $z$ has real coefficients in this basis, since conjugating the coefficients gives $z$ again. Approximating them by rationals with a common denominator gives $g/K$. ∎

### 7.3 Generators

Let $\mathcal{E}_\mathbb{C}=(\mathbb{C}^\Theta)^2\times(\mathbb{C}^\Theta)^2$, with elements $Z=(X,Y)$, and let $\mathcal{E}\subset\mathcal{E}_\mathbb{C}$ be the real subspace where all four components are symmetric. For $q=(q_1,q_2)\in(\mathbb{C}^\Theta)^2$, $i,j\in\{1,2\}$ and $z\in\mathbb{C}^\Theta$ put

$$
E^q_{ij}(z)=\bigl(z\,q_j\,e_i,\ \iota(z)\,q_i\,e_j\bigr)\in\mathcal{E}_\mathbb{C},
$$

and let $W(q)\subset\mathcal{E}_\mathbb{C}$ be the subspace cut out by

$$
\sum_i q_i(\theta^{-1})X_i(\theta)=\sum_j q_j(\theta)\,Y_j(\theta^{-1})\qquad\text{for all }\theta\in\Theta.
$$

Call $q$ *admissible* if $q_i(\theta)\ne0$ for all $i,\theta$.

A *term* is a triple $(i,j,l)$ with $l\in\mathbb{Z}$. For $p\in\mathcal{O}^2$ write $G_{ijl}=E^p_{ij}(\xi^l)$, let $\mathcal{L}$ be the abelian group generated by all $G_{ijl}$, and put $T_m=(\xi^m+\xi^{-m})(p,p)$.

**Lemma 7.5.**

1.  $E^q_{ij}(z)\in W(q)$. If $q$ and $z$ are symmetric, so is $E^q_{ij}(z)$.

2.  If $q$ is admissible, every $Z\in W(q)$ is a sum $E^q_{11}(z_{11})+E^q_{21}(z_{21})+E^q_{12}(z_{12})$.

3.  $\mathcal{L}\subset W(p)$ and $T_m\in\mathcal{L}$.

(Lean: `Fried.Full.Span.eq_sum_gen`)

*Proof.* (1) Both sides of the defining equation equal $z(\theta)q_i(\theta^{-1})q_j(\theta)$. Inversion commutes with conjugation.

(2) Put $z_{12}=\iota(Y_2/q_1)$, $z_{21}=X_2/q_1$ and $z_{11}=(X_1-z_{12}q_2)/q_1$. The sum agrees with $Z$ in $X_1$, $X_2$ and $Y_2$. The difference lies in $W(q)$ and is supported on $Y_1$, so its $Y_1$ vanishes because $q_1$ vanishes nowhere.

(3) $\mathcal{L}\subset W(p)$ by (1), and $T_m=\sum_i\bigl(G_{ii,m}+G_{ii,-m}\bigr)$. ∎

If $\sum n_{ijl}G_{ijl}=T_m$ for the counts of a datum lying below $m$, then evaluating at $\theta=\mu$ shows that $(p_1(\mu),p_2(\mu))$ solves the datum at $(\mu,m)$. The next two sections produce such counts.

## 8. Positive real coefficients

### 8.1 Scales and limit systems

For $\theta\in\Theta$ with $|\theta|\ne1$ let $\theta^\sharp$ be the element of $\{\theta,\theta^{-1}\}$ of larger modulus, and put $\theta^\sharp=1$ when $|\theta|=1$. Let $\xi^\sharp(\theta)=\theta^\sharp$. For an integer $t\ge0$ let $\mathcal{N}_t$ act on $\mathcal{E}_\mathbb{C}$ by multiplying every coordinate at $\theta$ by $(\theta^\sharp)^{-t}$. Since $\theta$ and $\theta^{-1}$ receive the same factor, $\mathcal{N}_t$ preserves $W(q)$ and $\mathcal{E}$, and $\mathcal{N}_tE^q_{ij}(z)=E^q_{ij}((\xi^\sharp)^{-t}z)$. Moreover

$$
\|\mathcal{N}_tZ\|\le\mu\,\|\mathcal{N}_{t+1}Z\|,\qquad\|\mathcal{N}_{t+1}Z\|\le\|\mathcal{N}_tZ\|.
$$

Let $I$ be the set of indices $\tau=(i,j,s,\epsilon)$ with $i,j\in\{1,2\}$, $0\le s<d$ and $\epsilon=\pm1$, so $|I|=8d$. At scale $t$ the index $\tau$ stands for the term $(i,j,\epsilon(t-s))$. For $q\in\mathcal{E}_0^2$ the system $L_t$ has columns $L_t(\tau)=\mathcal{N}_tE^q_{ij}(\xi^{\epsilon(t-s)})$. For a system $L$ of vectors indexed by $I$ and coefficients $c\in\mathbb{R}^I$ or $\mathbb{C}^I$ write $Lc=\sum_\tau c_\tau L(\tau)$.

A *phase* is a symmetric function $\omega\in\mathbb{C}^\Theta$ with $|\omega(\theta)|=1$ when $|\theta|=1$ and $\omega(\theta)=1$ otherwise. The set $\Omega$ of phases is compact. Let $\omega_t\in\Omega$ be given by $\omega_t(\theta)=\theta^t$ for $|\theta|=1$. For $\omega\in\Omega$ define

$$
\phi^\omega_{s,+1}(\theta)=\begin{cases}\omega(\theta)\,\theta^{-s}&|\theta|\ge1,\\0&|\theta|<1,\end{cases}\qquad
\phi^\omega_{s,-1}(\theta)=\begin{cases}\omega(\theta)^{-1}\,\theta^{s}&|\theta|\le1,\\0&|\theta|>1.\end{cases}
$$

The *limit system* $L_{q,\omega}$ has columns $E^q_{ij}(\phi^\omega_{s,\epsilon})$. They lie in $W(q)\cap\mathcal{E}$ and depend continuously on $\omega$. Note that $|\phi^\omega_{s,\epsilon}|\le1$ and $\phi^\omega_{s,\epsilon}(\theta^{-1})=\phi^\omega_{s,-\epsilon}(\theta)$.

**Lemma 8.1.** There are $C_1\ge0$ and $\gamma>1$ such that $\|L_t(\tau)-L_{q,\omega_t}(\tau)\|\le C_1\gamma^{-t}$ for $t\ge d$ and $\tau\in I$. (Lean: `Fried.Full.Span.exists_limit_bound`)

*Proof.* Take $C_1=\|q\|$ and $\gamma=\min\{|\theta|:\theta\in\Theta,\ |\theta|>1\}$. Compare $(\theta^\sharp)^{-t}\theta^{\epsilon(t-s)}$ with $\phi^{\omega_t}_{s,\epsilon}(\theta)$. They agree except where the latter vanishes. There the former has modulus $|\theta^\sharp|^{s-2t}\le\gamma^{-t}$, because $t-s\ge0$. ∎

**Lemma 8.2.** There is $C_0\ge0$ such that for every $\omega\in\Omega$ and $z\in\mathbb{C}^\Theta$ there are complex coefficients $c_{s,\epsilon}$ with $\sum_{s,\epsilon}c_{s,\epsilon}\phi^\omega_{s,\epsilon}=z$ and $|c_{s,\epsilon}|\le C_0\|z\|$. Consequently, if $q$ is admissible, the columns of $L_{q,\omega}$ span $W(q)$ over $\mathbb{C}$. (Lean: `Fried.Full.Choose.solve_ev`)

*Proof.* By invertibility of the Vandermonde matrices, choose $(c_{s,-1})_s$ with $\sum_sc_{s,-1}\theta^s$ equal to $z(\theta)$ for $|\theta|<1$ and to $0$ otherwise, and $(c_{s,+1})_s$ with $\sum_sc_{s,+1}\theta^{-s}=\omega(\theta)^{-1}z(\theta)$ for all $\theta$. These depend linearly on data of norm at most $\|z\|$, through fixed matrices. The last claim follows from Lemma 7.5(2). ∎

If the columns of a system $L$ and the vector $w=Lc$ lie in $\mathcal{E}$ for some $c\in\mathbb{C}^I$, then also $L(\operatorname{Re}c)=w$. Indeed, applying the involution $z\mapsto(\theta\mapsto\overline{z(\bar\theta)})$ to every component shows $L\bar c=w$.

### 8.2 Uniformly bounded solutions

**Lemma 8.3.** Let $L^0$ be a system of vectors in $\mathbb{C}^J$, indexed by a finite set $I$. There are $C,\eta>0$ such that every system $L$ with $\|L(\tau)-L^0(\tau)\|\le\eta$ for all $\tau$ has rank at least that of $L^0$, and if the ranks agree, every $w$ in the span of $L$ is $Lc$ for some $c\in\mathbb{C}^I$ with $\|c\|\le C\|w\|$. (Lean: `Fried.Full.Inverse.stable_span`)

*Proof.* Let $U$ be the span of $L^0$ and $R\colon U\to\mathbb{C}^I$ a linear right inverse, with $\|Ru\|\le C'\|u\|$ for some $C'>0$. For small $\eta$ the map $Au=LRu$ satisfies $\|Au-u\|\le\|u\|/2$, so $\|u\|\le2\|Au\|$ and $A$ is injective. If the ranks agree, $A(U)$ is the span of $L$, and $c=Ru$ works with $C=2C'$. ∎

**Lemma 8.4.** Let $q\in\mathcal{E}_0^2$ be admissible. There are an integer $t_0\ge2d$ and constants $\kappa_1>0$, $\varrho\ge0$ such that for all $t\ge t_0$ every column satisfies $\|L_t(\tau)\|\le\varrho$ and every $w\in W(q)\cap\mathcal{E}$ is $L_tc$ for some $c\in\mathbb{R}^I$ with $\|c\|\le\kappa_1\|w\|$. (Lean: `Fried.Full.Inverse.uniform`)

*Proof.* Apply Lemma 8.3 to each $L_{q,\omega}$. Since the columns of $L_{q,\omega}$ span $W(q)$ by Lemma 8.2, a nearby system with columns in $W(q)$ has the same rank and spans $W(q)$. By continuity in $\omega$, the same $C$ and the radius $\eta/2$ serve for all phases near $\omega$. Taking a finite subcover of the compact set $\Omega$ makes the constants $C,\eta$ uniform over $\Omega$. Also the columns of all $L_{q,\omega}$ are bounded. For large $t$, Lemma 8.1 puts $L_t$ within $\eta$ of $L_{q,\omega_t}$. Take real parts. ∎

### 8.3 Choice of the eigenvector

Let $\mathbf{1}_\mu\in\mathcal{E}_0$ be the indicator function of $\{\mu,\mu^{-1}\}$, and for $q\in\mathcal{E}_0^2$ put $y_q=\mathbf{1}_\mu\,(q,q)$.

**Lemma 8.5.** There are $p\in\mathcal{O}^2$ and real numbers $\nu,\delta>0$ such that $q=\nu p$ is admissible, $p_i(\mu)>0$ for $i=1,2$, and for every $\omega\in\Omega$ there is $c\in\mathbb{R}^I$ with $L_{q,\omega}c=y_q$ and $c_\tau\ge\delta$ for all $\tau$. (Lean: `Fried.Full.Choose.choose`)

*Proof.* We take $q=(1,v)$. For functions $z_{ij}\in\mathbb{C}^\Theta$ the vector $\sum_{i,j}E^q_{ij}(z_{ij})$ has $X_i=\sum_jz_{ij}q_j$ and $Y_j=\sum_i\iota(z_{ij})q_i$.

Let $\hat c_{s}=\mu^s/(2d)$ and $\hat z=\sum_{s,\epsilon}\hat c_s\phi^\omega_{s,\epsilon}$. Then $\iota(\hat z)=\hat z$, $\hat z(\mu)=\sum_{s<d}\frac1{2d}=\frac12$, and $\|\hat z\|\le B_0:=\sum_{s,\epsilon}\hat c_s$. Let $\hat v=2\cdot\mathbf{1}_\mu-1$. Then $\hat z\,(1+\hat v)=\mathbf{1}_\mu=\mathbf{1}_\mu\hat v$, so with $v=\hat v$ the coefficients $\hat c_s$ on every index solve the equation exactly.

For general $v$ put $r_i=\mathbf{1}_\mu q_i-\hat z\,(1+v)$, the residual in both $X_i$ and $Y_i$. Then $r_1=-\hat z\,(v-\hat v)$ and $r_2=(\mathbf{1}_\mu-\hat z)(v-\hat v)$. The residual is $\sum_{i,j}E^q_{ij}(z_{ij})$ for

$$
z_{21}=r_2,\qquad z_{12}=\iota(r_2),\qquad z_{11}=r_1-v\,\iota(r_2),\qquad z_{22}=0.
$$

Indeed $X_1$, $X_2$ and $Y_2$ come out right, and $Y_1=\iota(r_1)-\iota(v)r_2+\iota(r_2)v$, which equals $r_1$ by direct expansion using invariance of $\mathbf{1}_\mu$ and $\hat z$ under $\iota$.

Put $\delta=1/(4d)$, so $\hat c_s\ge2\delta$. Choose $\eta\in(0,\frac12]$ with $3C_0(1+B_0)\eta\le\delta$. If $\|v-\hat v\|\le\eta$, then $\|v\|\le2$, $\|r_i\|\le(1+B_0)\eta$ and $\|z_{ij}\|\le3(1+B_0)\eta$. Realize each $z_{ij}$ by Lemma 8.2 with corrections of modulus at most $\delta$, add them to $\hat c_s$, and take real parts when $v$ is symmetric.

Finally use Lemma 7.4 to find $g\in\mathcal{O}$ and $K\ge1$ with $\|g/K-\hat v\|<\eta$, and put $p=(K,g)$, $\nu=1/K$, $v=g/K$. Then $v$ vanishes nowhere and $v(\mu)\ge\frac12$. ∎

## 9. Integral coefficients

Fix $p$, $\nu$, $\delta$ and $q=\nu p$ from Lemma 8.5, and then $t_0$, $\kappa_1$, $\varrho$ from Lemma 8.4. The ladder of scales is $t_k=t_0+k$ for $k=0,1,2,\dots$. Put $\widehat{\mathcal{N}}_k=\nu\mathcal{N}_{t_k}$. It maps $\mathcal{L}$ into $W(q)\cap\mathcal{E}$, since $W(q)=W(p)$ because $q=\nu p$, and $\widehat{\mathcal{N}}_kG_{ij,\epsilon(t_k-s)}=L_{t_k}(i,j,s,\epsilon)$.

A *combination* is a finitely supported function $f$ from terms to $\mathbb{Z}$, with value $[f]=\sum f_{ijl}G_{ijl}$. For $z\in\mathbb{Z}^I$ let $f_k(z)$ be the combination that puts $z_\tau$ on the term of $\tau$ at scale $t_k$. Rounding $c\in\mathbb{R}^I$ coordinatewise to nearest integers $\tilde c$ gives $\|\widehat{\mathcal{N}}_k[f_k(\tilde c)]-L_{t_k}c\|\le\varrho_0$, where $\varrho_0=|I|\varrho$. Contributions of different scales to the same term add up.

### 9.1 The bottom

The set $F=\{Z\in\mathcal{L}:\|\widehat{\mathcal{N}}_0Z\|\le\varrho_0\}$ is finite by Lemma 7.4, since the components of elements of $\mathcal{L}$ lie in $\mathcal{O}$ and $\|Z\|\le\nu^{-1}\mu^{t_0}\|\widehat{\mathcal{N}}_0Z\|$. For each $Z\in F$ choose a combination $f_Z$ with $[f_Z]=Z$. Let $\mathcal{B}_0$ be the finite set consisting of the eight terms with shift $0$ or $1$ and all terms in the supports of the $f_Z$. Let the integer $N_0$ bound $|f_Z|$ on $\mathcal{B}_0$ for all $Z\in F$, and let $b_0$ be the combination equal to $N_0+2$ on $\mathcal{B}_0$. Then for $Z\in F$ the combination $f_Z+b_0$ is at least $2$ on $\mathcal{B}_0$ and vanishes elsewhere.

Let $\mathcal{D}_0$ be the set of shifts occurring in $\mathcal{B}_0$, let $a=1+\max_{l\in\mathcal{D}_0}|l|$, and let $b_1$ be the combination equal to $2$ on all four terms of every shift in $\mathcal{D}_0$.

### 9.2 Descent

**Lemma 9.1.** Put $N_1=\lceil\kappa_1\mu\varrho_0\rceil+3$ and $r_k=b_0+\sum_{k'\le k}f_{k'}(N_1,\dots,N_1)$. For every $k\ge0$ and $Z\in\mathcal{L}$ with $\|\widehat{\mathcal{N}}_kZ\|\le\mu\varrho_0$ there is a combination $f$ with $[f]=Z+[r_k]$ that is at least $2$ on every term of the support of $r_k$ and vanishes elsewhere. (Lean: `Fried.Full.Descent.descend`)

*Proof.* By Lemma 8.4 choose $c$ with $L_{t_k}c=\widehat{\mathcal{N}}_kZ$ and $\|c\|\le\kappa_1\mu\varrho_0$, and let $\tilde c$ be its rounding. Then $\tilde c_\tau+N_1\ge2$ for all $\tau$, and $Z'=Z-[f_k(\tilde c)]$ satisfies $\|\widehat{\mathcal{N}}_kZ'\|\le\varrho_0$. If $k=0$, take $f=f_{Z'}+b_0+f_0(\tilde c+N_1)$. If $k>0$, then $\|\widehat{\mathcal{N}}_{k-1}Z'\|\le\mu\varrho_0$; apply induction to $Z'$ and add $f_k(\tilde c+N_1)$. ∎

### 9.3 The top scale

For $k\ge0$ put $m_k=t_k+k+a$ and $T'_k=T_{m_k}-[b_1]\in\mathcal{L}$.

**Lemma 9.2.** As $k\to\infty$, $w_k=\mu^{-(k+a)}\widehat{\mathcal{N}}_kT'_k$ tends to $y_q$. For all large $k$ there is $c\in\mathbb{R}^I$ with $L_{t_k}c=w_k$ and $c_\tau\ge\delta/2$ for all $\tau$. (Lean: `Fried.Full.Assemble.eventually_pos`)

*Proof.* Write $t=t_k$ and $h=k+a$. The contribution of $[b_1]$ has norm at most $\mu^{-h}\|\widehat{\mathcal{N}}_0[b_1]\|$. At a root $\theta$ off the circle, with $b=\theta^\sharp$, the factor in front of $q$ coming from $T_{m_k}$ is

$$
\mu^{-h}b^{-t}(b^{t+h}+b^{-t-h})=(b/\mu)^h+\mu^{-h}b^{-2t-h}.
$$

The second term tends to $0$. The first equals $1$ if $\theta=\mu^{\pm1}$ and tends to $0$ otherwise, by Lemma 7.3. On the circle the factor has modulus at most $2\mu^{-h}$.

If the second claim failed, there would be $k_n\to\infty$ without such $c$. Passing to a subsequence, $\omega_{t_{k_n}}\to\omega\in\Omega$. Take $c$ from Lemma 8.5 for this $\omega$. By Lemma 8.1 and continuity, $w_{k_n}-L_{t_{k_n}}c\to0$. Correcting by a solution $e$ of this difference from Lemma 8.4, with $\|e\|\le\delta/2$ for large $n$, gives the coefficients $c+e$, a contradiction. ∎

**Proposition 9.3.** There are a datum, an integer $m$ below which it lies, and a vector in $\mathbb{R}^2$ with positive entries solving the datum at $(\mu,m)$. (Lean: `Fried.Full.Assemble.integral_closed`)

*Proof.* We show that for all large $k$ there is a datum lying below $m=m_k$ that $(p_1(\mu),p_2(\mu))$ solves at $(\mu,m_k)$. Each summand $f_{k'}(N_1,\dots,N_1)$ of $r_k$ has value of $\widehat{\mathcal{N}}_k$-norm at most $N_1\varrho_0$ (this holds at scale $t_{k'}$, and $\|\mathcal{N}_tZ\|$ is nonincreasing in $t$), so $\|\widehat{\mathcal{N}}_k[r_k]\|=O(k+1)$. Choose $c'$ by Lemma 8.4 with $L_{t_k}c'=\widehat{\mathcal{N}}_k[r_k]$ and $\|c'\|=O(k+1)$, and $c$ by Lemma 9.2. For large $k$ every coordinate of $u=\mu^{k+a}c-c'$ is at least $1$, so its rounding $\tilde u$ is nonnegative. Now $L_{t_k}u=\widehat{\mathcal{N}}_k(T'_k-[r_k])$, and $Z=T'_k-[r_k]-[f_k(\tilde u)]$ satisfies $\|\widehat{\mathcal{N}}_kZ\|\le\varrho_0$.

Let $f$ be given by Lemma 9.1 and put $n=f+f_k(\tilde u)+b_1$. Then $[n]=T_{m_k}$. Let $\mathcal{D}$ be the union of $\mathcal{D}_0$ and the shifts $\pm(t_{k'}-s)$ for $k'\le k$ and $s<d$. For $l\in\mathcal{D}_0$ all four counts are at least $2$ because of $b_1$, and for the other $l\in\mathcal{D}$ because all four pairs $(i,j)$ occur at each scale. Every $l\in\mathcal{D}$ satisfies $|l|<a\le m_k$ or $|l|\le t_k<m_k$, and $0,1\in\mathcal{D}_0$. Evaluating at $\mu$ shows that $(p_1(\mu),p_2(\mu))$ solves the datum, and its entries are positive by Lemma 8.5. ∎

The formal development carries out the choice of $\mathcal{B}_0$, Lemma 9.1 and the first paragraph of the preceding proof for an abstract family of generators (Lean: `Fried.Full.Descent.descent`).

*Proof of Theorem 7.1.* Lemmas 7.2, 7.3 and 7.4 supply $\Theta$ and $\mathcal{O}$. Choose $p$ by Lemma 8.5 and apply Proposition 9.3. ∎

## 10. Proofs of the main results

*Proof of Theorem 1.* Let $\lambda$ be bi-Perron. Theorem 7.1 gives a datum lying below some $m$ and a vector with positive entries solving it at $(\mu(\lambda),m)$. Since $\mu(\lambda)>1$ by Lemma 7.2, Theorem 4.2 realizes $\mu(\lambda)$. ∎

*Proof of Corollaries 2 and 3.* The number $\mu(\lambda)$ is $\lambda^k$ with $k=1$ or $k=2$, which gives Corollary 2. If $\beta$ satisfies Fried’s condition, it is bi-Perron by Lemma 2.1, and Corollary 2 applies. ∎

**Lemma 10.1.** Let $\gamma>2$ be a real algebraic integer whose other conjugates $\gamma'$ satisfy $2<|\gamma'|<\gamma-2$, and let $\alpha>1$ solve $\alpha+\alpha^{-1}=\gamma$. Then $\alpha$ is bi-Perron, no conjugate of $\alpha$ lies on the unit circle, and $\mu(\alpha)=\alpha$. (Lean: `Fried.Fields.good_of_trace`)

*Proof.* Both $\alpha$ and $\alpha^{-1}$ are roots of the monic polynomial $X^2-\gamma X+1$, so they are algebraic integers. Let $z$ be a conjugate of $\alpha$. Then $z+z^{-1}$ is a conjugate of $\gamma$. If it equals $\gamma$, then $z=\alpha^{\pm1}$. Otherwise let $\theta\in\{z,z^{-1}\}$ have $|\theta|\ge1$. Then $|\theta|\le|z+z^{-1}|+|\theta|^{-1}<\gamma-1<\alpha$, so $\alpha^{-1}<|z|<\alpha$. Moreover $2<|z+z^{-1}|\le|\theta|+|\theta|^{-1}$, so $|\theta|>1$ and $|z|\ne1$. In particular $-\alpha^{-1}$ is not a conjugate. ∎

**Lemma 10.2.** For every number field $\mathbb{K}\subset\mathbb{R}$ there is a bi-Perron number $\alpha$ with $\mu(\alpha)=\alpha$ and $\mathbb{Q}(\alpha+\alpha^{-1})=\mathbb{K}$. (Lean: `Fried.Fields.fields`)

*Proof.* The ring of integers of $\mathbb{K}$ is a full lattice in $\mathbb{K}\otimes\mathbb{R}$, the product of copies of $\mathbb{R}$ and $\mathbb{C}$ indexed by the archimedean places. Hence there is $C\ge0$ such that for any prescribed real numbers $u_v\ge0$, one for each place $v$, some algebraic integer $\gamma$ satisfies $\gamma\ge u_v-C$ at the inclusion $\mathbb{K}\subset\mathbb{R}$ and $\bigl||\gamma|_v-u_v\bigr|\le C$ at every other place $v$. Take $u_v=3C+9$ at the inclusion and $u_v=C+3$ at every other place. Then $\gamma\ge2C+9$, and every embedding $\varphi\colon\mathbb{K}\to\mathbb{C}$ other than the inclusion satisfies $3\le|\varphi(\gamma)|\le2C+3$, so $2<|\varphi(\gamma)|<\gamma-2$.

Only the inclusion sends $\gamma$ to $\gamma$, so $\mathbb{Q}(\gamma)=\mathbb{K}$. Every conjugate of $\gamma$ is $\varphi(\gamma)$ for some embedding $\varphi$. Let $\alpha=(\gamma+\sqrt{\gamma^2-4})/2>1$ and apply Lemma 10.1. ∎

*Proof of Corollary 4.* Take $\alpha$ from Lemma 10.2. Theorem 1 realizes $\mu(\alpha)=\alpha$. This is the argument of [Co, §8]. ∎

## 11. Limits

- *Squaring.* When $-\lambda^{-1}$ is conjugate to $\lambda$, Theorem 1 realizes only $\lambda^2$. The form of the conjecture without powers remains open in that case; see Section 2 for the known obstruction.

- *Orientation.* All maps constructed here preserve orientation. We say nothing about orientation-reversing maps.

- *Size.* In Proposition 9.3 the counts at the top scale are of order $\mu^{k+a}$, roughly $\mu^{m/2}$, and every crossing is a cell of $S$. The genus is therefore enormous, and we give no bound on it. The integer $m$ grows when some root off the unit circle has modulus close to $1$ or to $\mu$.

- *Fixed surfaces.* The surface depends on $\lambda$. The results say nothing about which stretch factors occur on a fixed surface or in fixed genus, where restrictions are known [BRW19]; see also [BCK, Theorem A] on symplectic matrices that do not come from maps with orientable foliations.

## A. Correspondence with the Lean development

Each numbered item is listed with the Lean declarations that state or prove it. The name cited inline in the text is one representative of this list. All declaration names begin with `Fried.`, which is omitted, and all files other than `Solution.lean` lie under `Fried/`. The four main theorems are proved in `Full/Final/Main.lean` as `Full.Final.realizes_mu`, `Full.Final.realizes_pow`, `Full.Final.fried_problem_two` and `Full.Final.realizes_traceField`.

| Item | Lean declaration | File |
|---|---|---|
| Theorem 1 | `realizes_mu` | `Solution.lean` |
| Corollary 2 | `exists_pow_realizes` | `Solution.lean` |
| Corollary 3 | `fried_problem_two` | `Solution.lean` |
| Corollary 4 | `exists_realizes_traceField` | `Solution.lean` |
| Lemma 2.1 | `isBiPerron_iff_fried` | `Core/FriedCondition.lean` |
|  | `Core.isBiPerron_of_friedCondition`, `Core.friedCondition_of_isBiPerron` | `Core/FriedCondition.lean` |
|  | `FriedCondition` | `Defs/Algebra.lean` |
| Definition 3.1 | `IsConj`, `IsBiPerron`, `mu`, `traceField` | `Defs/Algebra.lean` |
| Definition 3.2 | `Surface`, `OrientationPreservingAt`, `PreservesOrientation` | `Defs/Geometry.lean` |
| Definition 3.3 | `GenusAtLeastTwo` | `Defs/Geometry.lean` |
| Definition 3.4 | `FlatStructure`, `IsConePoint`, `FlatStructure.IsTranslation` | `Defs/Geometry.lean` |
| Definition 3.5 | `FlatStructure.IsAffine`, `IsPseudoAnosovOrientable` | `Defs/Geometry.lean` |
| Definition 3.6 | `Realizes` | `Defs/Statements.lean` |
| Definition 4.1 | `Full.Datum`, `Full.Datum.Below`, `Full.Datum.Solves` | `Full/Base.lean` |
| Theorem 4.2 | `Full.Final.direct` | `Full/Final/Main.lean` |
|  | `Full.Final.direct_of` | `Full/Final/Glue.lean` |
|  | `IsPseudoAnosov.preservesOrientation` | `Thurston/Preserve.lean` |
| Definition 4.3 | `Gluing` | `GeoContracts.lean` |
| Lemma 4.4 | `Surface.surface`, `Surface.realization` | `Surface/Realize.lean` |
|  | `Surface.permHomeo` | `Surface/Twist.lean` |
| Proposition 4.5 | `Full.Cover.buildFibre`, `Full.Cover.genus` | `Full/Cover/Main.lean` |
| Definition 4.6 | `Gluing.Shape`, `Gluing.Shape.Valid`, `Gluing.coord` | `GeoContracts.lean` |
| Lemma 4.7 | `Thurston.cellFlat` | `Thurston/CellFlat.lean` |
|  | `Thurston.CellAff.step`, `Thurston.CellAff.chartAff` | `Thurston/AffOn.lean` |
| Proposition 5.1 | `Full.Homology.shapes` | `Full/Homology/Main.lean` |
|  | `Full.Homology.ka`, `Full.Homology.kb` | `Full/Homology/Schedule.lean` |
| Lemma 5.2 | `Full.Homology.eig4` | `Full/Homology/Eigen.lean` |
| Lemma 5.3 | `Full.Homology.Eig4.ex_succ`, `Full.Homology.Eig4.ey_succ` | `Full/Homology/Main.lean` |
| Lemma 5.4 | `Full.Homology.Eig4.valid` | `Full/Homology/Main.lean` |
| Lemma 6.1 | `Full.Twists.exists_frame` | `Full/Twists/Frame.lean` |
| Lemma 6.2 | `Anosov.Chain.cut`, `Anosov.Chain.mem_iff`, `Anosov.Chain.cut_mem`, `Anosov.Chain.cut_add`, `Anosov.Chain.cut_bot`, `Anosov.Chain.cut_top`, `Anosov.Chain.cut_cut` | `Anosov/Band.lean` |
| Proposition 6.3 | `Full.Twists.recut` | `Full/Twists/Main.lean` |
|  | `Anosov.FinAff`, `Anosov.FinAff.comp` | `Anosov/Cells.lean` |
|  | `Anosov.isAffineOn_of_finAff` | `Anosov/Multi.lean` |
| Remark 6.4 | outside the formal proof | none |
| Theorem 7.1 | `Full.Final.core` | `Full/Final/CoreMain.lean` |
| Lemma 7.2 | `Core.IsBiPerron.mu_conj`, `Core.IsBiPerron.mu_isBiPerron`, `Core.IsBiPerron.not_isConj_neg_inv_mu` | `Core/Conjugates.lean` |
| Lemma 7.3 | `Full.Roots.exists_roots` | `Full/Roots/Build.lean` |
|  | `Full.Roots` | `Full/Base.lean` |
|  | `Full.Roots.exists_chi`, `Full.Roots.zpow_mem_powSpan` | `Full/Roots/Poly.lean` |
| Lemma 7.4 | `Full.Roots.good` | `Full/Roots/Good.lean` |
| Lemma 7.5 | `Full.Span.eq_sum_gen` | `Full/Span/Main.lean` |
|  | `Full.Span.W_gen`, `Full.Span.sym_gen` | `Full/Span/Limit.lean` |
|  | `Full.Assemble.W_val`, `Full.Assemble.lat_T` | `Full/Assemble/Main.lean` |
| Lemma 8.1 | `Full.Span.exists_limit_bound` | `Full/Span/Limit.lean` |
| Lemma 8.2 | `Full.Choose.solve_ev` | `Full/Choose/Kernel.lean` |
|  | `Full.Span.exists_cf`, `Full.Span.exists_comb`, `Full.Span.span` | `Full/Span/Main.lean` |
| Lemma 8.3 | `Full.Inverse.stable_span` | `Full/Inverse/Persist.lean` |
| Lemma 8.4 | `Full.Inverse.uniform` | `Full/Inverse/Main.lean` |
|  | `Full.Inverse.uniform_of_span` | `Full/Inverse/Uniform.lean` |
| Lemma 8.5 | `Full.Choose.choose` | `Full/Choose/Main.lean` |
| Lemma 9.1 | `Full.Descent.descend` | `Full/Descent/Main.lean` |
|  | `Full.Descent.bottom` | `Full/Descent/Basic.lean` |
|  | `Full.Assemble.finite_lat` | `Full/Assemble/Basic.lean` |
| Lemma 9.2 | `Full.Assemble.tend_T_sub`, `Full.Assemble.eventually_pos` | `Full/Assemble/Limit.lean` |
| Proposition 9.3 | `Full.Assemble.integral_closed` | `Full/Assemble/Closed.lean` |
|  | `Full.Assemble.integral_of`, `Full.Assemble.datum_of` | `Full/Assemble/Main.lean` |
|  | `Full.Descent.descent`, `Full.Descent.multiscale_on` | `Full/Descent/Main.lean` |
| Lemma 10.1 | `Fields.good_of_trace` | `Fields/Basic.lean` |
| Lemma 10.2 | `Fields.fields` | `Fields/Main.lean` |
|  | `Fields.exists_near` | `Fields/Embeddings.lean` |

## References

- [Ac] R. Ackermann, Achievable spectral radii of symplectic Perron–Frobenius matrices, New York J. Math. 17 (2011), 683–697; arXiv:1104.2642v1.

- [BB] G. Band, P. Boyland, The Burau estimate for the entropy of a braid, Algebr. Geom. Topol. 7 (2007), 1345–1378; arXiv:math/0612716v2.

- [BCK] H. Baik, I. Choi, D. M. Kim, On the surjectivity of the symplectic representation of the mapping class group, Topology Appl. 322 (2022), 108334; arXiv:2008.10142v1.

- [BiL] R. Billet, L. Liechti, Teichmüller polynomials of fibered alternating links, Osaka J. Math. 56 (2019), 787–806; arXiv:1611.05685v2.

- [BL] M. Boyle, D. Lind, Small polynomial matrix presentations of non-negative matrices, Linear Algebra Appl. 355 (2002), 49–70. Consulted in the 2001 preprint.

- [BRW16] H. Baik, A. Rafiqi, C. Wu, Constructing pseudo-Anosov maps with given dilatations, Geom. Dedicata 180 (2016), 39–48; arXiv:1411.1385v2.

- [BRW19] H. Baik, A. Rafiqi, C. Wu, Is a typical bi-Perron algebraic unit a pseudo-Anosov dilatation?, Ergodic Theory Dynam. Systems 39 (2019), 1745–1750; arXiv:1612.03084v3.

- [Co] Every bi-Perron number without unimodular conjugates is, up to a power, a stretch factor from Penner's construction, Lean formalization produced by AI agents in the same proof search, https://github.com/ProjectBarks/proofs/tree/c05634489e0ab9433d3d0b0082480a26e466ea83. Section numbers refer to its PROOF.md.

- [DL] P. Dehornoy, L. Liechti, Divide monodromies and antitwists on surfaces, arXiv:1910.00851v1.

- [DLLP] P. Dehornoy, E. Lanneau, L. Liechti, Q. Perroud, The orientation-reversing minimal stretch factor problem in small genus, arXiv:2610.19828v1.

- [DS] H. T. Do, T. A. Schmidt, New infinite families of pseudo-Anosov maps with vanishing Sah–Arnoux–Fathi invariant, J. Mod. Dyn. 10 (2016), 541–561; arXiv:1603.01665v1.

- [Far] E. Farber, Constructing pseudo-Anosovs from expanding interval maps, arXiv:2101.01721v3.

- [FM] B. Farb, D. Margalit, A Primer on Mapping Class Groups, Princeton Math. Ser. 49, Princeton Univ. Press, 2012.

- [Fr79] D. Fried, Fibrations over $S^1$ with pseudo-Anosov monodromy, Exposé 14 in Travaux de Thurston sur les surfaces, Astérisque 66–67 (1979), 251–266.

- [Fr82] D. Fried, Flow equivalence, hyperbolic systems and a new zeta function for flows, Comment. Math. Helv. 57 (1982), 237–259.

- [Fr85] D. Fried, Growth rate of surface homeomorphisms and flow equivalence, Ergodic Theory Dynam. Systems 5 (1985), 539–563.

- [Hi12] E. Hironaka, Quotient families of mapping classes, arXiv:1212.3197v4.

- [HLW] P. Hillen, M. Loving, C. Wu, Every weak Perron number is an end-periodic stretch factor, arXiv:2603.20491v2.

- [Ke] R. Kenyon, Pseudo-Anosov mappings and toral automorphisms, arXiv:1912.09385v1 (withdrawn).

- [Le] C. J. Leininger, On groups generated by two positive multi-twists: Teichmüller curves and Lehmer’s number, Geom. Topol. 8 (2004), 1301–1359.

- [Li] D. A. Lind, The entropies of topological Markov shifts and a related class of algebraic integers, Ergodic Theory Dynam. Systems 4 (1984), 283–300.

- [LL] E. Lanneau, L. Liechti, Trace field degrees of Abelian differentials, Comment. Math. Helv. 99 (2024), 81–110; arXiv:2202.05547v2.

- [LP] L. Liechti, J. Pankau, The geometry of bi-Perron numbers with real or unimodular Galois conjugates, Int. Math. Res. Not. 2022, no. 23, 18526–18540; arXiv:2009.03647v2.

- [Ma] D. Margalit, Problems, questions, and conjectures about mapping class groups, Proc. Sympos. Pure Math. 102 (2019), 157–186; arXiv:1806.08773v1.

- [Mc00] C. T. McMullen, Polynomial invariants for fibered 3-manifolds and Teichmüller geodesics for foliations, Ann. Sci. École Norm. Sup. (4) 33 (2000), 519–560.

- [Mc03] C. T. McMullen, Billiards and Teichmüller curves on Hilbert modular surfaces, J. Amer. Math. Soc. 16 (2003), 857–885. Consulted in the 2002 preprint.

- [Mc14] C. T. McMullen, Dynamics and algebraic integers: Perspectives on Thurston’s last theorem, lecture slides, Cornell University, 2014.

- [Pa] J. Pankau, Salem number stretch factors and totally real fields arising from Thurston’s construction, Geom. Topol. 24 (2020), 1695–1716; arXiv:1711.06374v1.

- [Pa18] J. Pankau, On stretch factors of pseudo-Anosov maps, Ph.D. thesis, University of California, Santa Barbara, 2018.

- [Pe88] R. C. Penner, A construction of pseudo-Anosov homeomorphisms, Trans. Amer. Math. Soc. 310 (1988), 179–197.

- [Ra] A. Rafiqi, A simple computation of Teichmüller polynomials from integer permutations, arXiv:2505.06930v1.

- [RZ] A. Rafiqi, A. Zeytin, Thurston’s legacy at the interface of surface dynamics, train tracks, and arithmetic, arXiv:2610.13347v1.

- [RZ24] A. Rafiqi, A. Zeytin, Invariant symplectic forms on number fields, Turkish J. Math. 48 (2024), 53–61.

- [SS] H. Shin, B. Strenner, Pseudo-Anosov mapping classes not arising from Penner’s construction, Geom. Topol. 19 (2015), 3645–3656; arXiv:1410.6974v3.

- [St17b] B. Strenner, Galois conjugates of pseudo-Anosov stretch factors are dense in the complex plane, arXiv:1702.05424v2.

- [St18] B. Strenner, Lifts of pseudo-Anosov homeomorphisms of nonorientable surfaces have vanishing SAF invariant, Math. Res. Lett. 25 (2018), 677–685; arXiv:1604.05614v3.

- [Su] H. Sun, A transcendental invariant of pseudo-Anosov maps, J. Topol. 8 (2015), 711–743; arXiv:1209.2613v4.

- [Th14] W. P. Thurston, Entropy in dimension one, in Frontiers in Complex Dynamics, Princeton Math. Ser. 51 (2014), 339–384; arXiv:1402.2008v1.

- [Th86] W. P. Thurston, A norm for the homology of 3-manifolds, Mem. Amer. Math. Soc. 59 (1986), no. 339, 99–130. Cited secondhand, through [Fr79].

- [Th88] W. P. Thurston, On the geometry and dynamics of diffeomorphisms of surfaces, Bull. Amer. Math. Soc. 19 (1988), 417–431.

- [Ve] Y. Verberne, A construction of pseudo-Anosov homeomorphisms using positive twists, Algebr. Geom. Topol. 23 (2023), 1601–1639; arXiv:1907.05467v1.

- [Ya] M. Yazdi, Lower bound for the Perron–Frobenius degrees of Perron numbers, Ergodic Theory Dynam. Systems 41 (2021), 1264–1280; arXiv:1711.06885v3.
