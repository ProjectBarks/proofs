# Widom factors are bounded on every plane continuum

Brandon Barker, <https://brandonbarker.me/proofs/>

## Abstract

For a compact set $K\subset\mathbb{C}$ let $t_n(K)$ be the infimum of $\sup_K|p|$ over monic complex polynomials $p$ of degree $n$, let $\mathrm{cap}(K)$ be the logarithmic capacity of $K$, and let $W_n(K)=t_n(K)/\mathrm{cap}(K)^n$ be the $n$-th Widom factor. In 1970 Pommerenke asked whether a plane continuum can have unbounded Widom factors. We prove that there is an absolute constant $C$ such that every compact connected set $K\subset\mathbb{C}$ with more than one point has $\mathrm{cap}(K)>0$ and satisfies $W_n(K)\le C$ for every integer $n\ge 1$. No regularity of the boundary is assumed. The constant is unspecified and very large. The proof encloses $K$ in a connected polynomial lemniscate and starts from Andrievskii's reduction to the error of a localized polynomial kernel on a level line of the Green function near height $1/n$. Through duality, the logarithm of the Chebyshev number of the lemniscate is bounded by an average over that level line of the logarithm of a weighted Cauchy transform, following a pattern of Widom. The average is controlled by a weight built over dyadic scales from a smoothed and discretized harmonic measure, using an area packing bound and the growth of maxima of the Green function on concentric discs. The results have been formalized in Lean.

*2020 Mathematics Subject Classification.* Primary 41A50, 30C10; Secondary 41A10, 31A15.

*Key words and phrases.* Chebyshev polynomials, Widom factors, logarithmic capacity, polynomial kernels, formal verification.

## 1. Introduction

### 1.1. The question

Let $K\subset\mathbb{C}$ be a compact set. For a complex polynomial $p$ write $\lVert p\rVert_{K}=\sup_{z\in K}\lvert p(z)\rvert$, and for an integer $n\ge 1$ let

$$t_n(K)=\inf\bigl\{\lVert p\rVert_{K}:\ p \text{ a monic complex polynomial of degree } n\bigr\}.$$

When $K$ is infinite the infimum is attained at a unique polynomial, the Chebyshev polynomial of $K$ of degree $n$ [27, Theorem 2.2]. Let $\operatorname{cap}(K)$ denote the logarithmic capacity of $K$, that is, the supremum of $\exp(-E(\mu))$ over Borel probability measures $\mu$ supported on $K$, where $E(\mu)=\iint\log(1/\lvert z-w\rvert)\,d\mu(z)\,d\mu(w)$ [27, Section 3.3]. If $\operatorname{cap}(K)>0$, the ratio

$$W_n(K)=\frac{t_n(K)}{\operatorname{cap}(K)^n}$$

is the $n$-th *Widom factor* of $K$. Classical theorems of Faber, Fekete and Szegő say that $W_n(K)\ge 1$ and $W_n(K)^{1/n}\to 1$ as $n\to\infty$ [27, Theorems 3.10 and 3.11]; see [25, Theorem 5.5.4 and Corollary 5.5.5] as cited in [3, Section 1]. The disc has $W_n=1$ and an interval has $W_n=2$ for all $n$, while for some Cantor-type sets the Widom factors are unbounded [21, Section 1.3]. This paper concerns the question whether they stay bounded when $K$ is connected.

At a meeting on function theory in Oberwolfach in February 1970, Pommerenke posed the following problem [23, Problem 4.4, p. 4]: given a plane continuum $E$ with $\operatorname{cap}(E)=1$, find an example for which the Chebyshev minima $t_n(E)$ are unbounded. He added: “The proof of the non-existence of such an example would be preferable, of course.” The problem was reprinted in 1972 [24, Problem 4.4, p. 365]. We know that reprint only through later accounts [3, Section 1], [1, pp. 392–393], [27, Section 3.4 and Section 5]. According to [3, Section 1], it reports that “D. Wrase in Karlsruhe has shown that an example constructed by J. Clunie for a different purpose has the required property”; the construction is in [16]. This claim was apparently never published. Andrievskii [3, Section 1] found no proof of it and Alpan [1, p. 392] found no concrete example, and Rubin [27, Section 3.4] writes that Andrievskii's result on quasidisks shows that the example does not provide the counterexample. Alpan conjectured that the Widom factors are unbounded for the Julia set of $z^2+1/4$ [1, Conjecture 1].

Christiansen, Simon and Zinchenko revived the question. They called it “one of the most important open questions in the theory of Chebyshev polynomials” and suggested candidate counterexamples such as Koch antennae, the cauliflower Julia set and sets whose boundaries have inaccessible points [14, Section 5]. They later extended the question to compact sets with finitely many components [15, Open Problem 3.1]. Rubin's survey opens its list of open problems with the question for connected sets [27, Problem 5.1]. In 2026 the question was still treated as open by Lahiry [21, Section 1.3] and Bayraktar [7, Section 7.4], and in a talk Christiansen also asked whether there is an absolute upper bound within the class of continua [11].

### 1.2. Main result

**Theorem 1.1.** There is an absolute constant $C$ such that for every compact connected set $K\subset\mathbb{C}$ with more than one point one has $\operatorname{cap}(K)>0$ and

$$W_n(K)\le C\qquad\text{for every integer } n\ge 1.$$

No assumption is made on the boundary of $K$. The theorem answers Pommerenke's question and [27, Problem 5.1]. It also disproves [1, Conjecture 1], which Alpan proposed as a candidate answer to Pommerenke's question for a continuum [1, p. 393]. It relates to the questions as posed in the following way.

- Pommerenke and Rubin ask whether the sequence $(W_n(K))_{n\ge 1}$ is bounded for each set. Theorem 1.1 gives one constant for all sets.
- Pommerenke normalizes $\operatorname{cap}(K)=1$ and Rubin assumes $\operatorname{cap}(K)>0$. For compact connected plane sets, having more than one point is equivalent to having positive capacity. The theorem includes one direction, and the converse holds because a compact set with one point has capacity zero (Section 2).
- Andrievskii [3, Section 1] assumes that the complement of $K$ is connected, and Christiansen, Simon and Zinchenko [14, Section 5] discuss connected simply connected sets. Theorem 1.1 also covers sets with holes. Andrievskii writes $t_n(K)$ for the quotient called $W_n(K)$ here.

Theorem 1.1 has been formalized in Lean 4 [34]; see Appendix A.

### 1.3. Earlier results

Boundedness of the Widom factors was known for several classes of sets with controlled boundaries. Widom [32, Sections 8 and 11] treated finite unions of smooth curves and arcs (see [15, (3.5) and (3.6)]), and Totik [30, Theorem 1.3] treated finite unions of disjoint $C^{1+\alpha}$ Jordan curves and arcs. For convex sets $W_n\le 2$ by a theorem of Kövari and Pommerenke [20]; see [27, Theorem 3.7]. Totik and Varga [31, Theorem 2.1] covered boundaries made of finitely many Dini-smooth arcs without external cusps. Andrievskii proved boundedness for quasismooth arcs and domains [2, Theorem 2], for quasiconformal arcs and quasidisks [3, Theorem 2], and for piecewise quasiconformal boundaries whose exteriors are John domains [3, Theorem 4]. For quasidisks Andrievskii and Nazarov [5, Section 1] obtained the bound even with all zeros of the polynomials on the set. On the real line Christiansen, Simon and Zinchenko [13, Theorem 1.4] proved $W_n(K)\le 2\exp(\mathrm{PW}(K))$ for every regular Parreau–Widom set $K$, where $\mathrm{PW}(K)$ is the sum of the values of the Green function at its critical points.

For an arbitrary finite union of continua Andrievskii proved $W_n(K)=O(\log n)$ [2, Theorem 1], [3, Theorem 1], passing from one component to several by means of polynomial cutoffs [3, (2.8)]. Faber polynomials, a classical source of upper bounds, can grow much faster: Kövari and Pommerenke [20, Theorem 1(ii)] gave an example in which they exceed $n^{0.138}$ for infinitely many $n$, and according to [3, Section 1] Gaier [18, Theorem 2] found growth like a power of $n$ along a subsequence for a quasidisk built from Clunie's example. On symmetric stars the Widom factors approach $4$ as the number of rays grows [12, Theorem 2], [27, (104)].

### 1.4. Outline of the proof

Andrievskii [3, Sections 2–3] starts from the Faber integral

$$\frac{1}{2\pi i}\int\frac{\Phi(\zeta)^n}{\zeta-z}\,d\zeta,$$

where $\Phi$ maps the exterior of $K$ conformally onto $\{\lvert w\rvert>1\}$, taken over a level line $\{\log\lvert \Phi\rvert\approx 1/n\}$. He subtracts from the Cauchy kernel a polynomial kernel of Dzyadyk type. The resulting monic polynomial is bounded at $z\in K$ by a constant times

$$\int\Bigl(\frac{d(\zeta)}{\lvert \zeta-z\rvert}\Bigr)^{k}\frac{\lvert d\zeta\rvert}{\lvert \zeta-z\rvert},\qquad d(\zeta)=\operatorname{dist}(\zeta,K), \tag{1.1}$$

the integral running over the level line [3, Lemma 1]. Andrievskii bounds this by $O(\log n)$ using an estimate of Kövari and Pommerenke recorded in [29, Chapter IX, Section 4, Lemma 3]; see the proof of [3, Theorem 1] in Section 3 of that paper.

We carry out all estimates on a connected filled lemniscate $L=\{\lvert P\rvert\le 1\}$, where $P$ is a monic polynomial. For each $n$ we enclose a rescaled copy of $K$ in such a set, defined by a polynomial whose roots are rescaled Fekete points of $K$ (Lemma 2.2). This costs at most a factor of $2$ in the final bound. The exterior map of $L$ and its Green function $G$ are obtained directly from $P$.

We then insert a positive weight and work in dual form. If every monic polynomial of degree $n$ exceeds $A>0$ somewhere on $L$, there is a finitely supported complex measure $\nu$ on $L$ of total variation at most $1$ that annihilates polynomials of degree less than $n$ and satisfies $\lvert \int z^n\,d\nu\rvert\ge A$ (Lemma 6.1). The logarithm of $A$ is then at most the average over the level line, with respect to harmonic measure, of the logarithm of a weighted Cauchy transform of $\nu$. The kernel of Lemma 3.4 enters this transform pointwise. It therefore suffices to find a positive weight $y$ on the level line with two properties: its average over the level line is bounded, and an integral of the form (1.1), with the integrand divided by $y$, is bounded uniformly in $z\in L$.

The weight (5.1) is the sum of the terms $(d(\zeta)/r)^2\,U(\zeta,r)^{1/2}$ over dyadic scales $r\ge d(\zeta)$. Here $s\approx 1/n$ is the height of the level line and $sU(\zeta,r)$ is a smoothed mass near the disc of radius $r$ about $\zeta$ of a finitely supported measure $\mu$ on $L$. This measure takes the place of the equilibrium measure of $L$ and is obtained by sampling the harmonic measure on a much lower level line. Two facts make the weight work. First, if the level line is measured in units for which one unit occupies area about $d^2$, then its part inside a disc of radius $r$ satisfies $\int d^2\lesssim r^2$ (Lemma 5.1). Second, the maximum of $G$ on concentric discs about a point of $L$ grows at least like a power of the radius (Lemma 4.1). The second fact makes the contributions of successive annuli decay geometrically, and it also ensures that the cost of $y$, charged to $\mu$, is summable over scales. Smoothing $\mu$ allows costs at nearby centers to be compared without any doubling assumption.

### 1.5. Credits and novelty

The reduction to a localized kernel on a level line is due to Andrievskii [3, Sections 2–3]. Polynomial kernels of this type go back to Dzyadyk [17, Chapter IX], as described in [3, Section 2] with reference to [4, p. 387]. Local distortion estimates of the kind used in Lemma 3.3 go back to Belyi [8], as described in [6, Section 2]; see also [4, p. 23, Lemma 2.3] as cited in [3, Sections 2–3]. To have constants independent of $K$, we construct the kernel from scratch.

Duality for Chebyshev polynomials goes back to Rivlin and Shapiro [26]; see [27, Theorem 2.4]. The use of duality, of an outer weight and of a sum of Green values at critical points goes back to Widom [32, Sections 3, 5 and 8]; see [27, Section 3.1], [15, Section 3] and [21, Sections 1.4, 6 and 7]. Widom replaced Faber polynomials by the polynomial part of $\Phi^n$ times an extremal function [32, (3.6)] and determined that function through a dual problem in which the residue at infinity of a function in $H^1$ is maximized [32, Section 5]. He removed a weight by dividing by its outer function, whose value at infinity is the geometric mean of the weight [32, (5.20)]. After [32, (5.21)] he divided the dual function by the outer function and by the derivative of the complex Green function, cancelled the poles of this quotient at the critical points by Green factors, and compared the value at infinity of the resulting subharmonic function with that of its harmonic majorant. For a finite union of smooth curves his method gives an asymptotic upper bound by the geometric mean of the weight times the exponential of the sum of the Green function over its critical points [32, Section 8], [15, (3.6)]. Inserting an outer weight into a Faber integral is thus classical, and our argument follows Widom's pattern. Andrievskii already inserted Green factors of Widom's type into the integral to which he applies his kernel [3, (2.1)–(2.2)]. Weighted Faber polynomials have also been used to obtain upper bounds on piecewise smooth curves [22, Section 2] and on arcs [10, (2.1)], [27, Section 3.2].

To our knowledge the following is new. The Widom factors of every plane continuum are bounded, by one absolute constant independent of the set and the degree. In method, only two things are new: combining the geometric mean over the level line, through duality, with the error of Andrievskii's localized kernel, and the multiscale weight together with its two estimates (Proposition 5.2).

### 1.6. Limits

- The absolute constant is unspecified and very large. The Lean proof produces a value above $10^{1700}$, while known examples reach only about $4$.
- Disconnected sets are not covered, whether they have finitely or infinitely many components. We do not address the question of Christiansen, Simon and Zinchenko whether some compact plane set with finitely many components has unbounded Widom factors [15, Open Problem 3.1]. Rubin [27, Problem 5.2] asks whether there is a constant $C\ge 4$ with $W_n(K)\le C\exp(\mathrm{PW}(K))$ for every compact regular Parreau–Widom set $K\subset\mathbb{C}$. Theorem 1.1 settles only the case of connected $K$, where $\mathrm{PW}(K)=0$ [15, Section 3]. The general case remains open.
- Nothing is said about polynomials with all zeros on $K$ or about limits of $W_n(K)$. On the latter questions, footnote 1 in Section 1.2 of [10] reports unpublished work of Kabluchko on the conjecture that the Widom factors with zeros constrained to an arc tend to $2$: a proof for analytic arcs and a counterexample when no regularity is assumed. We have not seen this work, and our result does not bear on it.

### 1.7. Organization

Section 2 encloses $K$ in a lemniscate. Section 3 gives distortion estimates and constructs the localized kernel. Section 4 relates the growth of the Green function to the mass of $\mu$, Section 5 constructs the weight, and Section 6 gives the duality argument and completes the proof of Theorem 1.1. Appendix A describes the Lean formalization. The result, the formalization and this text were produced by AI systems, as described in the statement on the use of AI before the references.

Theorem, section and equation numbers of cited papers follow the arXiv versions listed in the bibliography, and for [30, 31] the author manuscripts.

## 2. Reduction to a lemniscate

### 2.1. Capacity and transfinite diameter

Let $E\subset\mathbb{C}$ be a nonempty compact set. For $k\ge 2$ let $\Delta_k(E)$ be the maximum of $\prod_{i\ne j}\lvert w_i-w_j\rvert$ over all $k$-tuples of points of $E$, the product having $k(k-1)$ factors, and put $d_k(E)=\Delta_k(E)^{1/(k(k-1))}$. A maximizing tuple is called a set of *Fekete points*. The number $\inf_{k\ge 2}d_k(E)$ is the transfinite diameter of $E$.

**Lemma 2.1.** For every nonempty compact set $E\subset\mathbb{C}$ one has $\operatorname{cap}(E)=\inf_{k\ge 2}d_k(E)$.

This is the classical theorem of Fekete and Szegő; see [21, Section 1.2].

*Proof.* Let $\sigma$ be a Borel probability measure on $E$ with finite energy, which we denote here by $I(\sigma)$. Integrating the inequality $\sum_{i\ne j}\log\lvert w_i-w_j\rvert\le k(k-1)\log d_k(E)$ with respect to $\sigma^{\otimes k}$ gives $-I(\sigma)\le\log d_k(E)$. Hence $\operatorname{cap}(E)\le\kappa:=\inf_{k\ge 2}d_k(E)$.

For the converse we may assume $\kappa>0$. Let $\sigma_k$ be the uniform probability measure on a set of $k$ Fekete points of $E$, and let $\sigma$ be a weak limit point of $(\sigma_k)$. For $\varepsilon>0$ the truncated kernel $\log\max(\lvert z-w\rvert,\varepsilon)$ is continuous, and its integral against $\sigma_k\times\sigma_k$ is at least $k^{-1}\log\varepsilon+(1-k^{-1})\log d_k(E)$. Passing to the limit and then letting $\varepsilon\to 0$ by monotone convergence, we find that $\sigma$ has finite energy and $-I(\sigma)\ge\log\kappa$. □

If $E$ has a single point, then $d_2(E)=0$ and so $\operatorname{cap}(E)=0$.

### 2.2. Enclosure

Let $N\ge 1$, let $x_1,\dots,x_N\in\mathbb{C}$, and put $P(z)=\prod_{i=1}^N(z-x_i)$. The *filled lemniscate* of $P$ and its Green function are

$$L=\{z\in\mathbb{C}:\lvert P(z)\rvert\le 1\},\qquad G(z)=\frac1N\log\max(\lvert P(z)\rvert,1).$$

The set $L$ is compact and $G$ is continuous. There are points $a,b\in L$ with $\lvert a-b\rvert\ge\tfrac12$: if all roots satisfy $\lvert x_i-x_1\rvert<\tfrac12$, then $x_1+\tfrac12\in L$. Classically $\operatorname{cap}(L)=1$ and $G$ is the Green function of the complement of $L$ with pole at infinity [14, (3.1)–(3.2)]; we use neither identification.

**Lemma 2.2.** Let $K\subset\mathbb{C}$ be a compact connected set with more than one point and let $R>\operatorname{cap}(K)$. There are $N\ge 1$, points $x_1,\dots,x_N\in\mathbb{C}$ and a holomorphic bijection $\psi$ of $\{\lvert w\rvert>1\}$ onto $\mathbb{C}\setminus L$ such that

- (i) $z/R\in L$ for every $z\in K$;
- (ii) $L$ is connected;
- (iii) $P(\psi(w))=w^N$ for $\lvert w\rvert>1$, and $\psi(w)=w\,h(1/w)$ for a function $h$, holomorphic on $\{\lvert \xi\rvert<1\}$, with $h(0)=1$.

*Proof.* By Lemma 2.1 there is $N\ge 1$ with $d_{N+1}(K)<R$. Since $K$ is infinite, $\Delta_{N+1}(K)>0$. Take Fekete points $w_0,\dots,w_N$ of $K$. The product over $i$ of the numbers $\prod_{j\ne i}\lvert w_i-w_j\rvert$ equals $d_{N+1}(K)^{N(N+1)}$, so we may assume that $\prod_{j\ge 1}\lvert w_0-w_j\rvert\le d_{N+1}(K)^N$. Replacing $w_0$ by another point of $K$ cannot increase the product of all distances. Hence $\prod_{j\ge 1}\lvert z-w_j\rvert\le d_{N+1}(K)^N<R^N$ for $z\in K$. Put $x_j=w_j/R$ and $F=K/R$. Then $F$ is a compact connected set containing all $x_j$, and $\lvert P\rvert<1$ on $F$. This gives (i).

For (ii), suppose that $L$ is the disjoint union of two nonempty compact sets $L_1,L_2$. A point of $L_1$ at which $\lvert P\rvert$ attains its minimum on $L_1$ is a local minimum of $\lvert P\rvert$ in $\mathbb{C}$, hence a root of $P$ by the minimum modulus principle. The same holds for $L_2$. Thus $F$ meets both $L_1$ and $L_2$, which contradicts the connectedness of $F$.

For (iii), let $\Omega=\mathbb{C}\setminus L=\{\lvert P\rvert>1\}$. This set has positive distance $\delta$ from $F$. If $b,b'\in F$ and $\lvert b-b'\rvert<\delta$, the principal logarithm of $(z-b')/(z-b)=1+(b-b')/(z-b)$ is holomorphic on $\Omega$ and tends to $0$ at infinity. The relation of having such a logarithm is an equivalence relation on $F$ with relatively open classes, so by connectedness it holds for all $b,b'\in F$. Let $\ell_i$ be such a logarithm of $(z-x_i)/(z-x_1)$. Then

$$\Phi(z)=(z-x_1)\exp\Bigl(\frac1N\sum_{i=1}^N\ell_i(z)\Bigr)$$

is holomorphic on $\Omega$, satisfies $\Phi^N=P$ there, and $\Phi(z)/z\to 1$ at infinity. The image $\Phi(\Omega)$ is open. It is also relatively closed in the connected set $\{\lvert w\rvert>1\}$, because $\lvert \Phi\rvert^N=\lvert P\rvert$ and the preimage of every compact subset of $\{\lvert w\rvert>1\}$ is compact. Hence $\Phi$ maps $\Omega$ onto $\{\lvert w\rvert>1\}$. For $\lvert w\rvert>1$ choose one preimage under $\Phi$ of each of the $N$ points $we^{2\pi ij/N}$. These are $N$ distinct roots of $P-w^N$, so they exhaust its roots and are simple. Therefore $\Phi$ is injective with nonvanishing derivative, and its inverse $\psi$ is holomorphic. The function $\xi\mapsto\xi\psi(1/\xi)$ tends to $1$ as $\xi\to 0$, so the singularity at $0$ is removable. □

From now until the final proof of Theorem 1.1 at the end of Section 6, $L$ denotes a connected filled lemniscate as above, equipped with a map $\psi$ and a function $h$ as in Lemma 2.2(iii). We write $\Omega=\mathbb{C}\setminus L$ and $\Phi=\psi^{-1}$; as the inverse of an injective holomorphic map, $\Phi$ is holomorphic. Then $G(\psi(w))=\log\lvert w\rvert$ for $\lvert w\rvert>1$. For $z\in L$ the function $g_z(\xi)=h(\xi)-z\xi$ is holomorphic and free of zeros on $\{\lvert \xi\rvert<1\}$, and

$$\frac{1}{\psi(w)-z}=\frac{\xi}{g_z(\xi)}\qquad(\xi=1/w,\ \lvert w\rvert>1). \tag{2.1}$$

We write $B(x,r)=\{v\in\mathbb{C}:\lvert v-x\rvert\le r\}$, $d(\zeta)=\operatorname{dist}(\zeta,L)$ and $S(x,r)=\max_{B(x,r)}G$. The constants $c,C$ are positive, independent of $L$, $N$ and all other parameters, and may change from line to line; $a\lesssim b$ means $a\le Cb$.

## 3. Distortion and a localized polynomial kernel

### 3.1. Distortion

We use two classical theorems of Koebe on a holomorphic injective function $f$ on a disc $\{\lvert w'-a\rvert<r\}$. By the one-quarter theorem, every value $v$ omitted by $f$ satisfies $r\lvert f'(a)\rvert\le 4\lvert v-f(a)\rvert$; see [5, (2.6)]. By the distortion theorem, with $q=\lvert w'-a\rvert/r$,

$$\frac{1-q}{(1+q)^3}\le\frac{\lvert f'(w')\rvert}{\lvert f'(a)\rvert}\le\frac{1+q}{(1-q)^3};$$

see [19, (1.1)]. Both theorems are proved in the formalization [34].

For $\lvert w\rvert>1$ write $\delta_w=\lvert w\rvert-1$. The one-quarter theorem, applied to $\psi$ on the disc $\{\lvert w'-w\rvert<\delta_w\}$ and to $\Phi$ on the disc $\{\lvert \zeta'-\psi(w)\rvert<d(\psi(w))\}$, gives

$$\tfrac14\,\delta_w\lvert \psi'(w)\rvert\le d(\psi(w))\le 4\,\delta_w\lvert \psi'(w)\rvert; \tag{3.1}$$

compare [5, (2.6)].

**Lemma 3.1.** Any two points $a,c\in L$ satisfy $\lvert c-a\rvert\le 4$. Moreover $d(\psi(w))\le\lvert w\rvert$ for $\lvert w\rvert>1$. Consequently, if $0<s\le\tfrac12$, then $\lvert \psi(e^{s+i\theta})-z\rvert\le 6$ for all $\theta\in\mathbb{R}$ and $z\in L$.

*Proof.* Let $a\ne c$. By (2.1) the function $\xi\mapsto\xi/g_a(\xi)$ is holomorphic and injective on the unit disc, has derivative $1$ at $0$ and omits the value $1/(c-a)$. The one-quarter theorem gives $1\le 4/\lvert c-a\rvert$. Next, $d(\psi(w))^N\le\prod_i\lvert \psi(w)-x_i\rvert=\lvert w\rvert^N$. Finally $e^{1/2}<2$, and the last claim follows from the triangle inequality. □

We use coordinates $w=e^{u+i\varphi}$ with $u>0$. Note that

$$e^{u}\min(u,1)\le 2(e^{u}-1)\qquad(u>0), \tag{3.2}$$

since $1-e^{-u}\ge u/2$ for $0<u\le 1$ and $1-e^{-u}\ge 1/2$ for $u\ge 1$. Say that points $\zeta,\zeta'\in\Omega$ are *comparable with factor* $M\ge 1$ if $\lvert \zeta'-\zeta\rvert+d(\zeta')\le M d(\zeta)$ and $d(\zeta)\le M d(\zeta')$. Comparability is transitive with multiplied factors.

**Lemma 3.2.** Let $u>0$, $\lvert u'-u\rvert+\lvert \varphi'-\varphi\rvert\le \min(u,1)/8$, $w=e^{u+i\varphi}$ and $w'=e^{u'+i\varphi'}$. Then $\lvert w'-w\rvert\le\delta_w/2$,

$$\tfrac17\lvert \psi'(w)\rvert\le\lvert \psi'(w')\rvert\le 12\lvert \psi'(w)\rvert,\qquad \lvert \psi(w')-\psi(w)\rvert\le 8\,d(\psi(w)),$$

and $\psi(w)$ and $\psi(w')$ are comparable with factor $128$.

*Proof.* Since $\lvert e^{\eta}-1\rvert\le 2\lvert \eta\rvert$ for $\lvert \eta\rvert\le 1$, (3.2) gives $\lvert w'-w\rvert\le 2e^{u}\min(u,1)/8\le\delta_w/2$. The bounds on the derivative follow from the distortion theorem on $\{\lvert w''-w\rvert<\delta_w\}$ with $q\le 1/2$. The function $(1+q)/(1-q)^3$ is the derivative of $q/(1-q)^2$, which is at most $2$ for $q\le 1/2$. Integrating the upper distortion bound along the segment from $w$ to $w'$ therefore gives $\Delta:=\lvert \psi(w')-\psi(w)\rvert\le 2\,\delta_w\lvert \psi'(w)\rvert\le 8\,d(\psi(w))$ by (3.1). As $d$ is $1$-Lipschitz, $\Delta+d(\psi(w'))\le 17\,d(\psi(w))$. Moreover $\delta_w\le 2\delta_{w'}$, so by (3.1)

$$d(\psi(w))\le d(\psi(w'))+\Delta\le d(\psi(w'))+28\,\delta_{w'}\lvert \psi'(w')\rvert\le 113\,d(\psi(w')).$$

□

**Lemma 3.3.** There are an absolute constant $C$ and an absolute integer $b\ge 1$ with the following property. Let $0<s\le\tfrac12$, $\theta\in\mathbb{R}$, $\lvert t\rvert\le\pi$, $\zeta=\psi(e^{s+i\theta})$, $\zeta_t=\psi(e^{s+i(\theta+t)})$ and $\tau=1+\lvert t\rvert/s$. Then

$$\lvert \zeta_t-\zeta\rvert\le C\tau^{b}\,d(\zeta),\qquad d(\zeta)\le C\tau^{b}\,d(\zeta_t).$$

*Proof.* Let $k\ge 0$ be the least integer such that the height $u_k=s(9/8)^k$ satisfies $\lvert t\rvert\le 4\min(u_k,1)$. If $k\ge 1$, then $4u_{k-1}<\lvert t\rvert\le 4$. In either case $(9/8)^k\le\tau$ and $u_k\le 9/8$. Join $(s,\theta)$ to $(s,\theta+t)$ by going radially out to height $u_k$ in $k$ steps, each multiplying the height by $9/8$, then around at height $u_k$ in $32$ equal steps, and radially back in, dividing each of the $k$ radial steps into two. Every step has length at most $\min(u,1)/8$, where $u$ is the height of its starting point. By Lemma 3.2, $\zeta$ and $\zeta_t$ are comparable with factor $128^{3k+32}\le 128^{32}\tau^{b}$ for any $b$ with $128^3\le(9/8)^b$. □

### 3.2. The kernel

With $b$ from Lemma 3.3, fix the integer $\ell=3b+1$. For an integer $m\ge 2$ let

$$J_m(t)=\gamma_m\Bigl(\frac{\sin(mt/2)}{\sin(t/2)}\Bigr)^{2\ell},\qquad \frac{1}{2\pi}\int_{-\pi}^{\pi}J_m(t)\,dt=1.$$

As $\lvert \sin(mt/2)/\sin(t/2)\rvert^2=\bigl\lvert\sum_{j<m}e^{ijt}\bigr\rvert^2$, this is a trigonometric polynomial of degree $\ell(m-1)$. For $\lvert t\rvert\le\pi$ we have $\lvert \sin(mt/2)/\sin(t/2)\rvert\le\min(m,\pi/\lvert t\rvert)\le 5m/(1+m\lvert t\rvert)$, and for $\lvert t\rvert\le 1/m$ the same quantity is at least $m/2$. Hence $\gamma_m\lesssim m^{1-2\ell}$ and $J_m(t)\lesssim m(1+m\lvert t\rvert)^{-2\ell}$. As $2\ell-3b\ge 2$,

$$\frac{1}{2\pi}\int_{-\pi}^{\pi}J_m(t)\,(1+m\lvert t\rvert)^{3b}\,dt\lesssim 1. \tag{3.3}$$

**Lemma 3.4.** There is an absolute constant $C$ with the following property. Let $m\ge 2$ be an integer, $s=1/m$ and $\zeta=\psi(e^{s+i\theta})$. There is a polynomial $Q_\zeta$ of degree at most $3\ell m$ such that $Q_\zeta(\zeta)=1$ and

$$\lvert Q_\zeta(z)\rvert\le C\Bigl(\frac{d(\zeta)}{\lvert \zeta-z\rvert}\Bigr)^{3}\qquad\text{for all } z\in L.$$

*Proof.* Write $\zeta_t=\psi(e^{s+i(\theta+t)})$ and $n_0=\ell(m-1)$. For $z\in L$ let

$$p(z)=\frac{1}{2\pi}\int_{-\pi}^{\pi}\frac{J_m(t)}{\zeta_t-z}\,dt.$$

We first show that $p$ coincides on $L$ with a polynomial of degree at most $n_0$. Fix $z_0\in L$ and put $g=g_{z_0}$. For $z\in L$ and $\xi=1/w$, (2.1) and the finite geometric expansion give

$$\frac{1}{\psi(w)-z}=\frac{\xi}{g(\xi)-(z-z_0)\xi}=\sum_{k=0}^{n_0-1}(z-z_0)^k\Bigl(\frac{\xi}{g(\xi)}\Bigr)^{k+1}+\xi^{n_0+1}F_z(\xi),$$

where $F_z(\xi)=(z-z_0)^{n_0} g(\xi)^{-n_0}/g_z(\xi)$ is holomorphic in $\{\lvert \xi\rvert<1\}$. On the path $t\mapsto\zeta_t$ we have $\xi=e^{-s-i\theta}e^{-it}$. The product $J_m(t)e^{-i(n_0+1)t}$ has only negative frequencies, so its integral against $F_z(\xi)$ over $[-\pi,\pi]$ vanishes. The remaining terms form a polynomial in $z$ of degree at most $n_0-1$, which we again call $p$.

Now let $e(z)=1-(\zeta-z)p(z)$. This is a polynomial of degree at most $n_0+1\le\ell m$ with $e(\zeta)=1$, and for $z\in L$

$$e(z)=\frac{1}{2\pi}\int_{-\pi}^{\pi}J_m(t)\,\frac{\zeta_t-\zeta}{\zeta_t-z}\,dt.$$

Fix $z\in L$ and write $d=d(\zeta)$, $\rho=\lvert \zeta-z\rvert\ge d$, $\Delta=\lvert \zeta_t-\zeta\rvert$, $d_t=d(\zeta_t)$ and $M=\max(C,1)\tau^{b}$ with $C,\tau,b$ from Lemma 3.3. If $\Delta\le\rho/2$, then $\Delta/\lvert \zeta_t-z\rvert\le 2\Delta/\rho$. Otherwise $\Delta/\lvert \zeta_t-z\rvert\le\Delta/d_t\le 2\Delta^2/(\rho d_t)$. In both cases the quotient is at most $2M^3d/\rho$. By (3.3), $\lvert e(z)\rvert\lesssim d/\rho$. Take $Q_\zeta=e^3$. □

## 4. Growth of the Green function and mass

### 4.1. Growth

Any positive exponent of growth suffices below. The sharp exponent $1/2$ for the escape probability of Brownian motion from a connected set is due to Beurling; see [9, Theorem 4.2].

**Lemma 4.1.** If $x\in L$ and $0<r\le 1$, then $2S(x,r)\le S(x,2^{20}r)$.

*Proof.* For $z\in B(x,1)$ we have $\lvert z-x_i\rvert\le 5$ for all $i$ by Lemma 3.1, so $G(z)\le\log 5<2$. We may assume $S(x,r)>0$. Let $z=\psi(e^{u+i\varphi})$ be a point of $B(x,r)$ with $G(z)=S(x,r)$. Then $0<u<2$. For $u\le t\le 2u$ let $\gamma(t)=\psi(e^{t+i\varphi})$. The function $u\mapsto u/(1-e^{-u})$ is increasing and is less than $3$ at $u=2$, so $e^{t}/(e^{t}-1)\le e^{u}/(e^{u}-1)\le 3/u$. By (3.1),

$$\lvert \gamma'(t)\rvert=e^{t}\lvert \psi'(e^{t+i\varphi})\rvert\le \frac{4e^{t}}{e^{t}-1}\,d(\gamma(t))\le\frac{12}{u}\,\lvert \gamma(t)-x\rvert.$$

Gronwall's inequality gives $\lvert \gamma(2u)-x\rvert\le e^{12}\lvert z-x\rvert\le 2^{20}r$. Since $G(\gamma(2u))=2u$, the claim follows. □

### 4.2. Harmonic measure on a low level line

For $\varepsilon>0$ let $\omega_\varepsilon$ be the image of the normalized Lebesgue measure $d\theta/(2\pi)$ on $[0,2\pi]$ under $\theta\mapsto\psi(e^{\varepsilon+i\theta})$. This is a probability measure on the level line $\{G=\varepsilon\}$.

**Lemma 4.2.** For every $\varepsilon>0$ and $z\in\mathbb{C}$,

$$\int\log\lvert z-v\rvert\,d\omega_\varepsilon(v)=\max(G(z),\varepsilon). \tag{4.1}$$

*Proof.* Let $g(\xi)=h(\xi)-z\xi$ and $\rho=e^{-\varepsilon}$. Since $\lvert \psi(1/\xi)-z\rvert=\lvert g(\xi)\rvert/\lvert \xi\rvert$, the left-hand side of (4.1) equals $\varepsilon$ plus the mean of $\log\lvert g\rvert$ over the circle $\{\lvert \xi\rvert=\rho\}$. If $z\in L$, then $g$ has no zeros and this mean is $\log\lvert g(0)\rvert=0$. Otherwise $z=\psi(w)$ and $g$ has exactly one zero $\alpha=1/w$ in the unit disc. It is simple, because $g'(\alpha)=h'(\alpha)-h(\alpha)/\alpha=-\psi'(w)/\alpha\ne 0$. Write $g(\xi)=(\xi-\alpha)f(\xi)$ with $f$ free of zeros, so that $\lvert f(0)\rvert=\lvert w\rvert$. The mean of $\log\lvert g\rvert$ is then $\log\max(\rho,\lvert w\rvert^{-1})+\log\lvert w\rvert=\max(G(z)-\varepsilon,0)$. □

For $c\in\mathbb{C}$ and $r>0$ define

$$\kappa_r(c,v)=\Bigl(1+\frac{\lvert c-v\rvert}{r}\Bigr)^{-6}.$$

If $\lvert c-c'\rvert\le r$, then $1+\lvert c'-v\rvert/r\le 2(1+\lvert c-v\rvert/r)$, and therefore

$$\kappa_r(c,v)\le 2^6\,\kappa_r(c',v)\qquad(\lvert c-c'\rvert\le r). \tag{4.2}$$

**Lemma 4.3.** There is an absolute constant $C$ with the following property. If $\varepsilon>0$, $x\in L$, $0<r\le 1$ and $S(x,r)\ge 8\varepsilon$, then

$$S(x,r)\le C\int\kappa_r(x,v)\,d\omega_\varepsilon(v).$$

*Proof.* For $t>0$ let $\mathcal{A}(t)=(2\pi)^{-1}\int_0^{2\pi}\max(G(x+te^{i\varphi}),\varepsilon)\,d\varphi$. By (4.1), Fubini's theorem and the mean value formula for the logarithm, $\mathcal{A}(t)=\int\log\max(t,\lvert x-v\rvert)\,d\omega_\varepsilon(v)$.

Choose $R\in[2r,3r]$ such that no root $x_i$ lies on the circle $\{\lvert v-x\rvert=R\}$. In the product defining $P$, replace each factor $v-x_i$ with $\lvert x_i-x\rvert<R$ by $(R^2-\overline{(x_i-x)}(v-x))/R$. The resulting function $P^*$ is holomorphic and free of zeros on $B(x,R)$, and satisfies $\lvert P^*\rvert=\lvert P\rvert$ on the boundary circle and $\lvert P^*\rvert\ge\lvert P\rvert$ inside. Hence $V=N^{-1}\log\lvert P^*\rvert$ is harmonic near $B(x,R)$, satisfies $V\ge G$ at the points of $B(x,R)$ where $G>0$, and satisfies $V\le G$ on the boundary circle. At points of $B(x,r)$ the Poisson kernel of $B(x,R)$ lies between $0$ and $(R+r)/(R-r)\le 3$. Applying the Poisson formula to $V$ at a point where $S(x,r)$ is attained, we obtain $S(x,r)\le 3\mathcal{A}(R)$.

Let $t_0=2^{-60}r$. Applying Lemma 4.1 three times gives

$$\mathcal{A}(t_0)\le\max(S(x,t_0),\varepsilon)\le\tfrac18 S(x,r).$$

The difference $\log\max(R,\lvert x-v\rvert)-\log\max(t_0,\lvert x-v\rvert)$ vanishes for $\lvert x-v\rvert\ge R$ and is at most $\log(R/t_0)\le 62\log 2$ otherwise. In the latter case $\kappa_r(x,v)\ge 4^{-6}$. Consequently

$$\mathcal{A}(R)-\mathcal{A}(t_0)\lesssim\int\kappa_r(x,v)\,d\omega_\varepsilon(v),$$

and the claim follows from $\mathcal{A}(R)-\mathcal{A}(t_0)\ge(\tfrac13-\tfrac18)S(x,r)$. □

### 4.3. A discrete substitute for the equilibrium measure

For $0<s\le\tfrac12$ and $\theta\in\mathbb{R}$ put $\zeta(\theta)=\psi(e^{s+i\theta})$ and $d(\theta)=d(\zeta(\theta))$. For a finitely supported measure $\mu=\sum_i\omega_i\delta_{v_i}$ with $\omega_i\ge 0$ define

$$U(c,r)=\frac1s\int\kappa_r(c,v)\,d\mu(v)\qquad(c\in\mathbb{C},\ r>0).$$

Fix once and for all an integer $J\ge 0$ with $2^J\ge 6$. For $x\in L$ call a dyadic scale $r=2^j$, $j\in\mathbb{Z}$, *active* at $x$ if $\zeta(\theta)\in B(x,r)$ for some $\theta$.

**Lemma 4.4.** There is an absolute constant $C$ with the following property. For every $0<s\le\tfrac12$ there is a finitely supported measure $\mu$ on $L$ with $\mu(L)\le 1$ such that for every $x\in L$ there are numbers $\beta(x,2^j)\ge 0$, $j\in\mathbb{Z}$, satisfying

$$1\le\beta(x,2^j)\,U(x,2^j)^{1/2}\qquad\text{whenever } j\le J \text{ and } 2^j \text{ is active at } x,$$

and such that the sum of $\beta(x,2^j)$ over all $j\le J$ for which $2^j$ is active at $x$ is at most $C$.

*Proof.* By continuity and periodicity, $d$ has a positive minimum. Choose a dyadic scale $r_1\le 1$ below this minimum, so that every active scale is at least $r_1$. On the compact set of points at distance between $r_1/2$ and $2$ from $L$ the function $G$ has a positive minimum. By Lemma 3.1 we can therefore choose $0<\varepsilon\le s/8$ such that the level line $\{G=\varepsilon\}$ lies within distance $r_1/2$ of $L$. Divide $[0,2\pi]$ into $k$ equal intervals on each of which $\psi(e^{\varepsilon+i\theta})$ varies by less than $r_1/2$ from its value at the left endpoint, let $v_i$ be a point of $L$ nearest to that value, and put $\mu=k^{-1}\sum_{i=1}^k\delta_{v_i}$. Every point of the $i$-th arc is within distance $r_1$ of $v_i$, so by (4.2)

$$\int\kappa_r(x,v)\,d\omega_\varepsilon(v)\le 2^6\,s\,U(x,r)\qquad(x\in\mathbb{C},\ r\ge r_1).$$

Fix $x\in L$. If $r$ is active at $x$, then $S(x,r)\ge s\ge 8\varepsilon$. For $r_1\le r\le 1$ with $S(x,r)\ge s$, Lemma 4.3 gives $U(x,r)\ge c\,S(x,r)/s$ with an absolute $c\in(0,5^{-6}]$. For $r\ge 1$, Lemma 3.1 gives $\kappa_r(x,v_i)\ge 5^{-6}$ for all $i$, so $U(x,r)\ge 5^{-6}/s\ge c$. For scales $r$ with $S(x,r)\ge s$ put $\beta(x,r)=(c\,S(x,r)/s)^{-1/2}$ if $r\le 1$ and $\beta(x,r)=c^{-1/2}$ if $r>1$; for all other scales put $\beta(x,r)=0$. This gives the first claim, and $\beta(x,r)\le c^{-1/2}$ throughout.

There are $J$ scales with $1<2^j\le 2^J$. For the scales $r\le 1$ with $S(x,r)\ge s$, Lemma 4.1 gives $\beta(x,2^{40}r)\le\tfrac12\beta(x,r)$ whenever $2^{40}r\le 1$. Splitting these scales into $40$ classes according to $j$ modulo $40$, we see that each class contributes at most $2c^{-1/2}$. □

## 5. The weight

In this section $0<s\le\tfrac12$, and $\zeta(\theta)$ and $d(\theta)$ are as in Section 4. Let $d\lambda=d\theta/s$ on $[0,2\pi]$, so that $\lambda$ has total mass $2\pi/s$, and put

$$a(\theta,z)=\Bigl(\frac{d(\theta)}{\lvert \zeta(\theta)-z\rvert}\Bigr)^{4}.$$

**Lemma 5.1.** There is an absolute constant $C$ such that for every $c\in\mathbb{C}$ and $R>0$

$$\int_{\{\theta:\ \zeta(\theta)\in B(c,R),\ d(\theta)\le R\}}d(\theta)^2\,d\lambda\le CR^2.$$

*Proof.* The map $(u,\theta)\mapsto\psi(e^{u+i\theta})$ is injective on the strip $(s,s+s/8)\times(0,2\pi)$, and its Jacobian is $e^{2u}\lvert \psi'(e^{u+i\theta})\rvert^2$. Since $e^s-1\le 2s$, on this strip (3.1) and Lemma 3.2 give $d(\theta)\le 8s\lvert \psi'(e^{s+i\theta})\rvert\le 56s\,e^{u}\lvert \psi'(e^{u+i\theta})\rvert$ and $\lvert \psi(e^{u+i\theta})-\zeta(\theta)\rvert\le 8\,d(\theta)$. Restricted to the set of $\theta$ in the statement, the image of the strip therefore has area at least a constant times $\int s\,(d(\theta)/s)^2\,d\theta=\int d(\theta)^2\,d\lambda$ and lies in $B(c,9R)$. □

Let $\mu$ and $\beta$ be given by Lemma 4.4, and let $\mathcal{R}$ be the finite set of dyadic scales $2^j$, $j_0\le j\le J$, where $2^{j_0}\le\min_\theta d(\theta)$. Define the weight

$$y(\theta)=\sum_{r\in\mathcal{R},\ r\ge d(\theta)}\Bigl(\frac{d(\theta)}{r}\Bigr)^{2}U(\zeta(\theta),r)^{1/2}. \tag{5.1}$$

The function $U(c,r)$ is nondecreasing in $r$. For $t\ge r>0$ we have $1+\lvert c-v\rvert/r\le (t/r)(1+\lvert c-v\rvert/t)$. Integrating this and (4.2),

$$U(c,t)\le (t/r)^6\,U(c,r)\ \ (t\ge r),\qquad U(c,r)\le 2^6\,U(c',r)\ \ (\lvert c-c'\rvert\le r). \tag{5.2}$$

**Proposition 5.2.** There is an absolute constant $C$ such that for every $0<s\le\tfrac12$ there is a measurable function $y$ on $[0,2\pi]$, bounded above and below by positive constants, with

$$\int y\,d\lambda\le\frac Cs\qquad\text{and}\qquad \int\frac{a(\theta,z)}{y(\theta)}\,d\lambda\le C\quad\text{for all } z\in L.$$

*Proof.* Take $y$ as in (5.1). It is measurable and bounded above. By Lemma 3.1 the top scale $2^J$ is active at every $x\in L$, so $U(x,2^J)>0$, and the term with $r=2^J$ together with (5.2) bounds $y$ from below.

For $v\in L$ define the majorant

$$\Lambda(\theta,v)=\sum_{r\in\mathcal{R},\ r\ge\lvert \zeta(\theta)-v\rvert}\Bigl(\frac{d(\theta)}{r}\Bigr)^{2}\beta(v,r).$$

Every scale in this sum is active at $v$. Integrating term by term and applying Lemma 5.1 in $B(v,r)$ and then Lemma 4.4, we get

$$\int\Lambda(\theta,v)\,d\lambda\lesssim\sum_{r\in\mathcal{R},\ r\text{ active at }v}\beta(v,r)\lesssim 1. \tag{5.3}$$

Fix $\theta$ and $v\in L$, and abbreviate $\zeta=\zeta(\theta)$, $d=d(\theta)$ and $\rho=\lvert \zeta-v\rvert\ge d$. Let $t$ be the least scale in $\mathcal{R}$ with $t\ge\rho$. It exists because $\rho\le 6\le 2^J$, and $\rho\le t<2\rho$ because $2^{j_0}\le\rho$. The scale $t$ is active at $v$, so by (5.2) and Lemma 4.4

$$U(\zeta,t)^{-1/2}\le 8\,U(v,t)^{-1/2}\le 8\,\beta(v,t). \tag{5.4}$$

*The second bound.* The term of (5.1) with $r=t$ gives $y(\theta)\ge (d/t)^2U(\zeta,t)^{1/2}$. Since $a(\theta,v)\le 16(d/t)^4$, (5.4) yields

$$\frac{a(\theta,v)}{y(\theta)}\le 128\Bigl(\frac dt\Bigr)^{2}\beta(v,t)\le 128\,\Lambda(\theta,v).$$

Integrate and use (5.3).

*The first bound.* Writing $U(\zeta,r)^{1/2}=s^{-1}\int\kappa_r(\zeta,v)\,U(\zeta,r)^{-1/2}\,d\mu(v)$, we have $y(\theta)=s^{-1}\int D(\theta,v)\,d\mu(v)$, where

$$D(\theta,v)=\sum_{r\in\mathcal{R},\ r\ge d}\Bigl(\frac dr\Bigr)^{2}\frac{\kappa_r(\zeta,v)}{U(\zeta,r)^{1/2}}.$$

Consider one term. If $r\le t$, then $\kappa_r(\zeta,v)\le (r/\rho)^6\le (2r/t)^6$ and $U(\zeta,r)^{-1/2}\le (t/r)^3U(\zeta,t)^{-1/2}$ by (5.2), so the term is $\lesssim (r/t)(d/t)^2\beta(v,t)$ by (5.4). If $r>t$, then $\kappa_r\le 1$ and $U(\zeta,r)\ge U(\zeta,t)$, so the term is $\lesssim (t/r)^2(d/t)^2\beta(v,t)$. Summing these geometric series over $r$ gives

$$D(\theta,v)\lesssim\Bigl(\frac dt\Bigr)^{2}\beta(v,t)\le\Lambda(\theta,v).$$

By (5.3), $\int y\,d\lambda\lesssim s^{-1}\mu(L)\le 1/s$. □

## 6. Proof of Theorem 1.1

### 6.1. Duality

**Lemma 6.1.** Let $E\subset\mathbb{C}$ be an infinite set, $n\ge 1$ and $A\ge 0$, and suppose that for every monic polynomial $p$ of degree $n$ there is $z\in E$ with $\lvert p(z)\rvert>A$. There are finitely many points $z_i\in E$ and complex numbers $c_i$ such that the measure $\nu=\sum_i c_i\delta_{z_i}$ satisfies

$$\lvert \nu\rvert(E)=\sum_i\lvert c_i\rvert\le 1,\quad \int z^j\,d\nu(z)=0\ \ (0\le j<n),\quad \Bigl\lvert\int z^n\,d\nu(z)\Bigr\rvert\ge A. \tag{6.1}$$

This is a weak form of the criterion of Rivlin and Shapiro [27, Theorem 2.4].

*Proof.* Identify a monic polynomial $p_a(z)=z^n+\sum_{j<n}a_jz^j$ with its coefficient vector $a\in\mathbb{C}^n$. Fix $n$ distinct points of $E$. Evaluation at these points is an invertible linear map on polynomials of degree less than $n$, so the set of $a$ with $\lvert p_a\rvert\le A$ at these points is compact. The sets $\{a:\lvert p_a(z)\rvert\le A\}$, $z\in E$, are closed and have empty total intersection. Hence finitely many of them, for points $z_i\in E$, have empty intersection. In the space of complex vectors indexed by $i$ with the supremum norm, the vector $(z_i^n)_i$ is therefore at distance at least $A$ from the subspace spanned by the vectors $(z_i^j)_i$, $j<n$. The Hahn–Banach theorem in the quotient space gives a linear functional $(f_i)\mapsto\sum_i c_if_i$ of norm at most $1$ with the stated properties. □

For such a measure $\nu$ and $\zeta$ outside its support put $\mathcal{C}(\zeta)=\int(\zeta-z)^{-1}\,d\nu(z)$. If $Q$ is a polynomial of degree at most $n$ with $Q(\zeta)=1$, then $(1-Q(z))/(\zeta-z)$ is a polynomial in $z$ of degree less than $n$, and consequently

$$\mathcal{C}(\zeta)=\int\frac{Q(z)}{\zeta-z}\,d\nu(z). \tag{6.2}$$

### 6.2. The bound on the lemniscate

**Proposition 6.2.** There is an absolute constant $C$ such that for every integer $n\ge 1$ there is a monic polynomial $q$ of degree $n$ with $\lvert q(z)\rvert\le C$ for all $z\in L$.

*Proof.* If $n<6\ell$, take $q(z)=(z-z_0)^n$ for some $z_0\in L$. By Lemma 3.1, $\lvert q\rvert\le 4^n\le 4^{6\ell}$ on $L$.

Let $n\ge 6\ell$, $m=\lfloor n/(3\ell)\rfloor\ge 2$ and $s=1/m$, so that $3\ell m\le n$ and $ns\le 6\ell$. Take $y$ as in Proposition 5.2. Let $A>0$ and suppose that every monic polynomial of degree $n$ exceeds $A$ in modulus somewhere on $L$. We show that $\log A$ is bounded by an absolute constant. The set $L$ is infinite because it is connected and has more than one point. Take $\nu$ as in Lemma 6.1.

For $0<\lvert \xi\rvert<1$ put

$$H(\xi)=\bigl(h(\xi)-\xi h'(\xi)\bigr)\,\xi^{-n}\int\frac{d\nu(z)}{g_z(\xi)}.$$

Expanding $(h(\xi)^n-(z\xi)^n)/g_z(\xi)$ as a polynomial in $z$ of degree less than $n$ and using (6.1), we get

$$h(\xi)^n\int\frac{d\nu(z)}{g_z(\xi)}=\xi^n\int\frac{z^n\,d\nu(z)}{g_z(\xi)}.$$

Since $h(0)=1$, the singularity of $H$ at $0$ is removable and $H(0)=\int z^n\,d\nu$. Thus $H$ is holomorphic on the unit disc. For $w=1/\xi$ we have $\psi'(w)=h(\xi)-\xi h'(\xi)$, so by (2.1)

$$H(1/w)=w^{n+1}\psi'(w)\,\mathcal{C}(\psi(w)).$$

By Jensen's formula, applied on the disc $\{\lvert \xi\rvert\le e^{-s}\}$,

$$\log A\le\log\lvert H(0)\rvert\le\frac{1}{2\pi}\int_0^{2\pi}\log\lvert H(e^{-s-i\theta})\rvert\,d\theta.$$

Apply (6.2) with the polynomial $Q_{\zeta(\theta)}$ of Lemma 3.4. Since $s\le e^s-1$, (3.1) gives $s\lvert \psi'(e^{s+i\theta})\rvert\le 4\,d(\theta)$, and therefore

$$\lvert H(e^{-s-i\theta})\rvert\lesssim e^{(n+1)s}\,\frac{d(\theta)}{s}\int\frac{d(\theta)^3}{\lvert \zeta(\theta)-z\rvert^4}\,d\lvert \nu\rvert(z)\lesssim\frac1s\int a(\theta,z)\,d\lvert \nu\rvert(z).$$

Put $Y(\theta)=s^{-1}\int a(\theta,z)\,y(\theta)^{-1}\,d\lvert \nu\rvert(z)$. Then $\lvert H(e^{-s-i\theta})\rvert\le C_0\,y(\theta)Y(\theta)$ with an absolute $C_0\ge 1$. As $\log\tau\le\tau$ for $\tau\ge 0$,

$$\log\lvert H(e^{-s-i\theta})\rvert\le\log C_0+y(\theta)+Y(\theta).$$

Averaging over $\theta$ and using Proposition 5.2 and $\lvert \nu\rvert(L)\le 1$, we obtain

$$\log A\le\log C_0+\frac{s}{2\pi}\int y\,d\lambda+\frac{1}{2\pi}\int_L\int\frac{a(\theta,z)}{y(\theta)}\,d\lambda\,d\lvert \nu\rvert(z)\le C'$$

with an absolute constant $C'$. Choosing $A>e^{C'}$ shows that some monic polynomial of degree $n$ is bounded by $A$ on $L$. □

### 6.3. Conclusion

*Proof of Theorem 1.1.* Let $C$ be the constant of Proposition 6.2 and let $K\subset\mathbb{C}$ be compact and connected with more than one point. Take distinct points $a,b\in K$. For every $R>\operatorname{cap}(K)$, Lemmas 2.2 and 3.1 give $\lvert a-b\rvert/R\le 4$. Hence $\operatorname{cap}(K)\ge\lvert a-b\rvert/4>0$.

Now let $n\ge 1$ and put $R=2^{1/n}\operatorname{cap}(K)$. Apply Lemma 2.2 with this $R$ and take $q$ as in Proposition 6.2 for the resulting lemniscate. The polynomial $p(z)=R^nq(z/R)$ is monic of degree $n$, and for $z\in K$

$$\lvert p(z)\rvert=R^n\lvert q(z/R)\rvert\le 2C\operatorname{cap}(K)^n.$$

Hence $W_n(K)\le 2C$. □

## Appendix A. Correspondence with the Lean formalization

The Lean formalization is available at the commit cited in [34], and a copy of its Lean sources accompanies this paper as ancillary files. It uses Lean v4.37.1 and Mathlib at commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, and consists of 7,111 lines. The file `Challenge.lean` contains the definitions and the statement of Theorem 1.1 and imports only Mathlib. The proof is in `Solution.lean` and in the modules under `WidomContinuum`. The tool `lake comparator` checks that the proof establishes the stated theorem and depends on no axioms other than `propext`, `Quot.sound` and `Classical.choice`. This check was run on 31 December 2026 with the option `--paranoid`, which replays the proof through the independent kernels bundled with Lean. The module `Sanity` contains further checks on the definitions, among them Szegő's inequality $W_n\ge 1$, the convergence of the transfinite diameters to the capacity, and the forms of the theorem asked in [23, 27]. It is built with the project and lies outside the comparison.

Table 1 lists, for Theorem 1.1 and for each numbered statement and equation of Sections 2–6, the Lean declarations that express or prove it. The declaration `widom_bounded` lies in the namespace `WidomContinuum` and the others in `WidomContinuum.Proof`. All files except `Solution.lean` lie in the directory `WidomContinuum`. The ancillary file `correspondence.csv` gives the full names and line numbers and also covers the main definitions. In that file, *direct* means that the declaration states the same fact, *weakening* that the paper states less than the declaration, *composition* that the fact follows from the listed declarations by elementary steps, and *cited* that it rests on the literature.

**Table 1.** Numbered statements and equations and the corresponding Lean declarations.

| Paper | Lean declarations | Files |
|---|---|---|
| Theorem 1.1 | `widom_bounded`, `main`, `Core.main_of_parts` | Solution, Assembly |
| Lemma 2.1 | `Core.Fekete.logCapacity_eq` | Energy |
| Lemma 2.2 | `Core.exists_enclosure`, `Core.Setting` | Reduction, Setting |
| (2.1) | `Ker.inv_psi_sub` | Distortion |
| (3.1) | `Geom.ExtMap.le_dist`, `Geom.ExtMap.dist_le` | Distortion |
| Lemma 3.1 | `Ker.diam_le`, `Ker.dist_le_exp`, `Ker.pt_sub_le` | Distortion |
| (3.2) | `Geom.min_le_gap` | Distortion |
| Lemma 3.2 | `Geom.norm_pt_sub_le`, `Geom.ExtMap.near`, `Geom.ExtMap.step` | Distortion |
| Lemma 3.3 | `Geom.ExtMap.level_distortion` | Distortion |
| (3.3) | `Ker.moment_le` | Kernel |
| Lemma 3.4 | `Ker.kernel`, `Core.HasKernel` | Kernel, Setting |
| Lemma 4.1 | `Geom.two_mul_supG_le` | Green |
| Lemma 4.2 | `Geom.avg_lev` | Green |
| (4.1) | `Geom.avg_lev` | Green |
| (4.2) | `Wt.kap_shift`, `Geom.kp_le_mul` | Weight, Green |
| Lemma 4.3 | `Geom.supG_le_mass` | Green |
| Lemma 4.4 | `Geom.greenC`, `Core.MassData` | Green, Setting |
| Lemma 5.1 | `Ker.packing` | Distortion |
| (5.1) | `Wt.wt` | Weight |
| (5.2) | `Wt.kap_scale`, `Wt.sm_le_mul` | Weight |
| Proposition 5.2 | `Core.Glue.weightC'`, `Core.GoodWeight` | Weight, Setting |
| (5.3) | `Wt.Setting.lintegral_maj_le` | Weight |
| (5.4) | `Wt.Pair.scale`, `Wt.one_le_sqrt_sm` | Weight |
| Lemma 6.1 | `Core.exists_finite_witness`, `Core.exists_dual_finite` | Duality |
| (6.1) | `Core.exists_dual_finite` | Duality |
| (6.2) | `Core.cauchy_eq` | Duality |
| Proposition 6.2 | `Core.lemniscate_bound` | Assembly |

The formal statement of Theorem 1.1 has the same hypotheses and conclusions as the one in the text, and Sections 2–6 follow the route of the Lean proof, which assumes no published results. The two presentations differ in the following respects.

*Definitions.* In the definition of $\operatorname{cap}(K)$, finite energy on a compact set is expressed by requiring that the diagonal is null for $\mu\times\mu$ and that $\log\lvert z-w\rvert$ is integrable. Measures of infinite energy, which would contribute $0$, are left out, so the value is $0$ when no measure has finite energy. The formal $t_n(K)$ is an infimum and asserts nothing about the existence of a minimizing polynomial. The converse direction of the equivalence discussed in Section 1.2 is checked in the module `Sanity`.

*Setting.* The filled lemniscate and its Green function are defined through the product $\prod_i\lvert z-x_i\rvert$. The hypotheses on $L$, $\psi$ and $h$ are collected in the structure `Core.Setting`, and Lemma 2.2 combines its fields with the existence of an enclosure. The formal enclosure takes $R$ above the transfinite diameter, which equals $\operatorname{cap}(K)$ by Lemma 2.1.

*Constants.* The Lean proof gives explicit constants where the text uses unspecified absolute ones. Lemma 3.3 is obtained with $b=126$ and $C=128^{32}$, and for $\lvert t\rvert\le 4$. The degree bound $3\ell m$ of Lemma 3.4 appears as $lm$ with $l=3\ell=1137$. The constant of Lemma 5.1 is $10^8$ and that of Lemma 4.3 is $8\cdot 62\cdot 4^6$. In the final assembly the diameter of $L$ is bounded by $6$, which gives $\operatorname{cap}(K)\ge\lvert a-b\rvert/12$. With these values the constant produced by the Lean proof is at least $2\cdot 6^{2274}$. The theorem asserts only that some constant exists.

*Organization.* The Lean proof states its parts as separate propositions with explicit hypotheses and combines them at the end. Thus Lemma 3.4 is proved from the conclusion of Lemma 3.3, the index $J$ is chosen in the proof of Proposition 5.2 before Lemma 4.4 is applied, and Proposition 6.2 takes the other parts as hypotheses. The estimates of Section 3.1 up to Lemma 3.3, except Lemma 3.1, are proved for an arbitrary exterior conformal map.

*Measures and integrals.* Integrals against $\omega_\varepsilon$ are written as means over the parameter of the level line, which is traversed clockwise. The kernel $J_m$ is kept unnormalized, and its mass is divided out afterwards. Integrals over the level line are written with $d\theta=s\,d\lambda$, and $U(c,r)$ is the smoothed mass divided by $s$. Lemma 4.4 is stated for every integer $J$, with the bound on the sum of the $\beta(x,2^j)$ imposed on every finite set of active scales. The two estimates of Proposition 5.2 are proved in an abstract form for a general measure and then applied to the atomic measure.

The documentation of the repository also contains an earlier informal proof, which works directly on $K$ with its equilibrium measure and whose numbering is used in the comments of the Lean files.

*Outside code.* The modules `Capacity`, `Energy` and `ExteriorMap` are adapted from the repository `1337isnot1337/solved-conjectures` at commit `e68cb248dd59feb96c6c278a80d44930f5b14be8` (copyright 2026 Repository contributors, MIT License). The module `Koebe` is adapted from the repository `DRMacIver/topology-by-example` at commit `5380078afe051ba62315f5f731f5b65161a4b9e9` (copyright 2026 Kaarel Kurik and David R. MacIver, Apache License 2.0). The header of each adapted file lists the changes. The development relies on Mathlib.

## Statement on the use of AI

This work was produced by AI agents in a multi-agent proof search set up by the submitter, who is responsible for its publication. No human mathematical contribution is claimed. Dates below are in US Eastern time.

*Discovery and proof.* On the morning of 31 December 2026 an agent running on Grok, while exploring another topic, came upon this question, found the proof of Theorem 1.1 and wrote it informally. According to its notes, it took up the question as stated in [14, 27] and first searched numerically for a counterexample, which found nothing larger than the symmetric star. It then turned to the bound of Andrievskii [3] and observed that in dual form only the geometric mean over the level line matters. Its record of the same day also lists [7, 21] as evidence that the question was open, and mentions a screening of recent work, including two neighboring problems on Widom factors treated in the public repository `Theo7c/open-maths-results`. The notes do not record whether these were read before or after the idea was found.

*Formalization.* The same day a team of four agents running on Grok formalized Theorem 1.1 in Lean 4 with Mathlib. In doing so they moved the argument to an enclosing lemniscate, replaced the equilibrium measure by a discretized harmonic measure and replaced several classical tools by elementary substitutes. Another agent running on Grok then moved the proof from Lean v4.36.0 to v4.37.1, divided it into modules, renamed namespaces and the theorem, gathered checks written by the auditors into a separate module, and wrote the documentation of the repository.

*Literature search.* AI agents searched the literature on 31 December 2026, with two broad searches of 242 and 281 queries, a search of GitHub code and a refresh of 34 queries. The search covered arXiv, Semantic Scholar, Crossref, zbMATH, DataCite, Zenodo, Hexagon, the Palomar registry, HAL, other preprint servers, MathOverflow, collections of open problems, public repositories of proofs, homepages of authors and abstracts of talks. A further check on 1 January 2027 of arXiv, other preprint indexes, citation lists, GitHub, public repositories of proofs and homepages of authors found no new claim on this question. Recent work found nearby treats other questions, such as the Chebyshev–Faber equipotential question [33] and the norms of Faber polynomials on curves with corners [28]. The 1971 printing [23] was read in the original. Of [20, 32] only partial texts were available, several journal articles were read as preprints, and [11] was consulted through its abstract. The works [4, 8, 16, 17, 18, 24, 25, 26, 29] and the remark after Theorem 1 in the published version of [5] are known only through abstracts, reviews, tables of contents or later citations. The search cannot exclude unpublished work.

*Review.* The informal proof was read by AI reviewers and by five AI auditors, and its attribution and exposition were revised after that audit. For the formalization, separate AI reviewers checked fidelity to the sources and novelty. Five further AI agents, independent of those that wrote the proof, each examined one of fidelity, vacuity, soundness, generality and style, and all accepted the proof on 31 December 2026 in its form before the move to Lean v4.37.1. Two more AI agents checked the repository. No human expert has reviewed this work.

*Writing.* An agent running on Grok wrote this paper from the Lean proof, drawing on the earlier informal account for the exposition, and checked its statements against the formalization.

## References

1. G. Alpan, *Chebyshev polynomials on generalized Julia sets*, Comput. Methods Funct. Theory **16** (2016), 387–393.
2. V. V. Andrievskii, *Chebyshev polynomials on a system of continua*, Constr. Approx. **43** (2016), 217–229; [arXiv:1404.3340v1](https://arxiv.org/abs/1404.3340v1).
3. V. V. Andrievskii, *On Chebyshev polynomials in the complex plane*, Acta Math. Hungar. **152** (2017), 505–524; [arXiv:1701.06202v1](https://arxiv.org/abs/1701.06202v1).
4. V. V. Andrievskii and H.-P. Blatt, *Discrepancy of signed measures and polynomial approximation*, Springer Monographs in Mathematics, Springer-Verlag, New York, 2002.
5. V. Andrievskii and F. Nazarov, *On the Totik–Widom property for a quasidisk*, Constr. Approx. **50** (2019), 497–505; [arXiv:1802.06948v1](https://arxiv.org/abs/1802.06948v1).
6. V. V. Andrievskii, I. E. Pritsker, and R. S. Varga, *Simultaneous approximation and interpolation of functions on continua in the complex plane*, J. Math. Pures Appl. (9) **80** (2001), 373–388; [arXiv:math/0005032v1](https://arxiv.org/abs/math/0005032v1).
7. T. Bayraktar, *The Parreau–Widom constant and critical escape in polynomial dynamics*, preprint, 2026, [arXiv:2612.01919v1](https://arxiv.org/abs/2612.01919v1).
8. V. I. Belyi, *Conformal mappings and the approximation of analytic functions in domains with a quasiconformal boundary*, Math. USSR-Sb. **31** (1977), 289–317.
9. C. Beneš, *Some estimates for planar random walk and Brownian motion*, preprint, 2006, [arXiv:math/0611127v1](https://arxiv.org/abs/math/0611127v1).
10. B. Buchecker, B. Eichinger, O. Rubin, and A. Wennman, *Chebyshev polynomials on a Jordan arc*, preprint, 2026, [arXiv:2608.13445v2](https://arxiv.org/abs/2608.13445v2).
11. J. S. Christiansen, *Widom factors: from real sets to complex continua*, abstract of a talk at the Faculty of Mathematics and Physics, University of Ljubljana, 10 April 2026, <https://www.fmf.uni-lj.si/en/news/event/2499/jacob-christiansen-widom-factors-from-real-sets-to-complex-continua/>.
12. J. S. Christiansen, B. Eichinger, and O. Rubin, *Extremal polynomials and sets of minimal capacity*, Constr. Approx. **62** (2025), 523–563; [arXiv:2312.12992v1](https://arxiv.org/abs/2312.12992v1), under the title *Extremal polynomials and polynomial preimages*.
13. J. S. Christiansen, B. Simon, and M. Zinchenko, *Asymptotics of Chebyshev polynomials, I: subsets of $\mathbb{R}$*, Invent. Math. **208** (2017), 217–245; [arXiv:1505.02604v1](https://arxiv.org/abs/1505.02604v1).
14. J. S. Christiansen, B. Simon, and M. Zinchenko, *Asymptotics of Chebyshev polynomials, IV. Comments on the complex case*, J. Anal. Math. **141** (2020), 207–223; [arXiv:1812.10667v1](https://arxiv.org/abs/1812.10667v1).
15. J. S. Christiansen, B. Simon, and M. Zinchenko, *Widom factors and Szegő–Widom asymptotics, a review*, Toeplitz operators and random matrices, Oper. Theory Adv. Appl., vol. 289, Birkhäuser/Springer, Cham, 2022, pp. 301–319; [arXiv:2112.06450v1](https://arxiv.org/abs/2112.06450v1).
16. J. Clunie, *On schlicht functions*, Ann. of Math. (2) **69** (1959), 511–519.
17. V. K. Dzyadyk, *Introduction to the theory of uniform approximation of functions by polynomials*, Nauka, Moscow, 1977 (Russian).
18. D. Gaier, *The Faber operator and its boundedness*, J. Approx. Theory **101** (1999), 265–277.
19. H. Hedenmalm and S. Shimorin, *Weighted Bergman spaces and the integral means spectrum of conformal mappings*, Duke Math. J. **127** (2005), 341–393; [arXiv:math/0406345v1](https://arxiv.org/abs/math/0406345v1).
20. T. Kövari and Ch. Pommerenke, *On Faber polynomials and Faber expansions*, Math. Z. **99** (1967), 193–206.
21. S. Lahiry, *Extremal functions and Widom factors on compact Riemann surfaces*, preprint, 2026, [arXiv:2607.21260v2](https://arxiv.org/abs/2607.21260v2).
22. E. Miña-Díaz, O. Rubin, and A. Wennman, *Norms of Chebyshev and Faber polynomials on curves with corners and cusps*, preprint, 2025, [arXiv:2509.22588v1](https://arxiv.org/abs/2509.22588v1).
23. Ch. Pommerenke (compiler), *Probleme aus der Funktionentheorie*, Jahresber. Deutsch. Math.-Verein. **73** (1971), 2. Abt., 1–5, <https://eudml.org/doc/146607>.
24. Ch. Pommerenke, *Problems in complex function theory*, Bull. London Math. Soc. **4** (1972), 354–366.
25. T. Ransford, *Potential theory in the complex plane*, London Mathematical Society Student Texts, vol. 28, Cambridge University Press, Cambridge, 1995.
26. T. J. Rivlin and H. S. Shapiro, *A unified approach to certain problems of approximation and minimization*, J. Soc. Indust. Appl. Math. **9** (1961), 670–699.
27. O. Rubin, *Chebyshev polynomials in the complex plane and on the real line*, preprint, 2026, [arXiv:2411.14175v2](https://arxiv.org/abs/2411.14175v2).
28. E. Starovoitov, *Uniform norms of Faber polynomials on curves with corners*, preprint, 2026, [arXiv:2612.48430v1](https://arxiv.org/abs/2612.48430v1).
29. P. K. Suetin, *Series of Faber polynomials*, translated from the Russian by E. V. Pankratiev, Analytical Methods and Special Functions, vol. 1, Gordon and Breach, 1998.
30. V. Totik, *Asymptotics of Christoffel functions on arcs and curves*, Adv. Math. **252** (2014), 114–149; author manuscript at <https://publicatio.bibl.u-szeged.hu/3752/1/chonarc.pdf>.
31. V. Totik and T. Varga, *Chebyshev and fast decreasing polynomials*, Proc. Lond. Math. Soc. (3) **110** (2015), 1057–1098; author manuscript at <http://publicatio.bibl.u-szeged.hu/5034/1/widom.pdf>.
32. H. Widom, *Extremal polynomials associated with a system of curves in the complex plane*, Adv. Math. **3** (1969), 127–232.
33. Y. Xiao and Y. Zheng, *A counterexample to the Miña-Díaz–Rubin problem on equipotential Chebyshev polynomials*, preprint, 2026, [arXiv:2612.43331v1](https://arxiv.org/abs/2612.43331v1).
34. *Widom factors are bounded on every plane continuum*, Lean 4 formalization, 2026, <https://github.com/ProjectBarks/proofs/tree/a73abc41230aeddc88e5691ac235e92dc1178246>.
