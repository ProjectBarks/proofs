# Norm convergence of multiple ergodic averages along $\lfloor n^c\rfloor$ for commuting transformations, $1<c<2$

Brandon Barker, <https://brandonbarker.me/proofs/>

## Abstract

Let $T_1,\dots,T_\ell$ be commuting invertible measure-preserving transformations of a probability space $(X,\mu)$ and let $f_1,\dots,f_\ell\in L^\infty(\mu)$. We prove that for every real $c$ with $1<c<2$ and every $\ell\ge 1$ the averages $N^{-1}\sum_{n=1}^N\prod_{i=1}^\ell f_i\circ T_i^{\lfloor n^c\rfloor}$ converge in $L^2(\mu)$ as $N\to\infty$, and that their limit equals the limit of the averages $N^{-1}\sum_{n=1}^N\prod_{i=1}^\ell f_i\circ T_i^n$. No ergodicity is assumed. This answers part of a question of Frantzikinakis. For $1<c<2$ and without ergodicity assumptions, the $L^2$ identity was previously known for $\ell=1$, for powers of a single transformation, and for $\ell=2$ with $1<c<23/22$. The proof differences the average by the van der Corput inequality with fixed shifts on separated scales and groups the indices by the exact integer lags. This controls the average directly by a finite box quantity of optimal order, after which Host's scheme gives convergence. Non-integer exponents $c>2$ are not covered. All results of this paper have been formalized in Lean.

*2020 Mathematics Subject Classification.* Primary 37A46; Secondary 37A30.

*Key words and phrases.* Multiple ergodic averages, commuting transformations, fractional powers, box seminorms, formal verification.

## 1. Introduction

### 1.1. The question

Let $T_1,\dots,T_\ell$ be commuting invertible measure-preserving transformations of a probability space $(X,\mu)$ and let $f_1,\dots,f_\ell\in L^\infty(\mu)$. We write $Tf=f\circ T$ and $\mathbb{E}_{n\le N}=N^{-1}\sum_{n=1}^N$. The averages

$$\mathbb{E}_{n\le N}\,T_1^nf_1\cdots T_\ell^nf_\ell$$

converge in $L^2(\mu)$ as $N\to\infty$. This was proved for $\ell=2$ by Conze and Lesigne [6, p. 144] and in general by Tao [26, Theorem 1.1]; ergodic-theoretic proofs were given by Austin [1, Theorem 1.1] and Host [19, Section 1]. The study of commuting transformations in this context goes back to Furstenberg and Katznelson [17, Theorems A and B], who proved multiple recurrence along $n$ and deduced the multidimensional Szemerédi theorem.

In a paper first posted in February 2009, Frantzikinakis [12, Section 2.3.5, Problem 5] asked whether, for every positive real number $c$, the averages

$$\mathbb{E}_{n\le N}\,T_1^{\lfloor n^c\rfloor}f_1\cdots T_\ell^{\lfloor n^c\rfloor}f_\ell \tag{1.1}$$

also converge in $L^2(\mu)$ and whether, when $c$ is not an integer, their limit equals that of the linear averages above. He noted that the case $0<c<1$ reduces easily to $c=1$. In his survey of open problems Frantzikinakis [14, Section 6.2, Problem 29] restated the question for non-integer $c>1$, asking for convergence and the identity of limits together with multiple recurrence along $\lfloor n^c\rfloor$. He also asked it for Hardy field functions $a$ of polynomial growth such that $\lvert a(t)-cp(t)\rvert/\log t\to\infty$ for all $c\in\mathbb R$ and $p\in\mathbb{Z}[t]$ [13, Section 2.6, Problem 2]. Frantzikinakis and Kuca [15, Conjecture 1] state the identity for positive non-integer $c$ in weak form, after integrating against a further function $f_0\in L^\infty(\mu)$. Kuca [22, Definition 6.1(iii)] calls a sequence well-behaved along $\ell$-corners if the difference between the averages along it and the linear averages tends to $0$ in $L^2$ on every system. In the same survey [22, Section 6.1.3] he asks this for Hardy sequences (Problem 29), asks for the $L^2$ form of the identity for two transformations (Problem 30), and asks whether the weak identities known for two transformations, one for Hardy sequences and one for polynomials, extend to three transformations (Problem 31).

### 1.2. Main result

**Theorem 1.1.** Let $1<c<2$ and $\ell\ge 1$. Let $T_1,\dots,T_\ell$ be commuting invertible measure-preserving transformations of a probability space $(X,\mu)$ and let $f_1,\dots,f_\ell\in L^\infty(\mu)$ be complex valued. Then both limits below exist in $L^2(\mu)$ and

$$\lim_{N\to\infty}\mathbb{E}_{n\le N}\prod_{i=1}^\ell T_i^{\lfloor n^c\rfloor}f_i=\lim_{N\to\infty}\mathbb{E}_{n\le N}\prod_{i=1}^\ell T_i^nf_i.$$

This is a partial answer to the question. It gives the existence of the limit and the identity asked for in [12, Problem 5] for exponents between $1$ and $2$. In the same range it gives the convergence and the identity asked for in [14, Problem 29]; we do not treat the multiple recurrence part of that problem. No ergodicity is assumed, the functions are complex valued as in [14, Section 1.2], and the existence of the linear limit is included in the statement. Several sources work on a Lebesgue or standard probability space [14, Section 1.2], [15, Section 1]; Theorem 1.1 allows any probability space.

The other formulations compare with Theorem 1.1 as follows. The conjecture [15, Conjecture 1] asserts the same identity for weak limits, and Frantzikinakis and Kuca count the $L^2$ result of Daskalakis described below as settling it for $\ell=2$ and $1<c<23/22$ [15, p. 2]. That strong convergence implies weak convergence is a standard fact, used for instance in [10, Section 5, p. 26]. Kuca [22, Theorem 6.12] likewise records the $L^2$ result of Daskalakis as showing that $\lfloor n^c\rfloor$ is well-behaved along $2$-corners in that range. In this sense Theorem 1.1 answers, for the functions $a(t)=t^c$ with $1<c<2$, part of [13, Problem 2] and of [22, Problems 29 and 30], and part of the half of [22, Problem 31] that concerns Hardy sequences.

### 1.3. Earlier work

**One transformation.** For $\ell=1$ the identity is classical: the averages converge to $\mathbb{E}(f_1\mid\mathcal I(T_1))$, which is also the limit of the linear averages, and this follows from Boshernitzan's equidistribution theorem for Hardy field functions [3], as noted in [13, Theorem 2.3 and the remark after it]. We know [3] through [21, Theorem D] and [5, Theorem 6.2]; see also [5, Theorems 3.2 and 6.3]. Lesigne [24, Theorem 1 and Remark 1] and Boshernitzan, Jones and Wierdl [4] (known to us through [24, p. 743] and [21, footnote 8]) studied whether averaging properties pass from a real sequence to its integer parts, and Bergelson and Håland Knutson [2, Theorem 7.1] treated tempered functions. When $T_i=T^i$ for a single transformation $T$, Frantzikinakis [12, Theorem 2.2] proved the identity for all Hardy field functions of the class above. That proof uses the structure of characteristic factors, which is not available for general commuting transformations [14, Section 6.2]. Koutsogiannis and Tsinas [21, Theorem 1.2] gave a comparison theorem that passes from convergence along arithmetic progressions of indices to convergence along primes, and with this method carried the identity for powers of one transformation over to primes [21, Theorem 1.3].

**Commuting transformations.** If the iterates have different growth rates, the averages converge to the product of the conditional expectations $\mathbb{E}(f_i\mid\mathcal I(T_i))$. This is due to Frantzikinakis [13, Theorem 2.3] for Hardy field functions and to Koutsogiannis [20, Theorem 2.7] for tempered functions. For equal iterates, Donoso, Koutsogiannis and Sun [10, Theorem 1.1] showed that the averages converge in $L^2$ to $\prod_i\int f_i\,d\mu$ if and only if each difference $T_iT_j^{-1}$ and the product $T_1\times\dots\times T_\ell$ are ergodic along the sequence; see also [9, Theorem 1.5]. As they note [10, Section 5, p. 27], these conditions imply that each $T_i$ and each $T_iT_j^{-1}$ is ergodic. For the linear averages, Berend and Bergelson had shown that the same limit is obtained if and only if each $T_iT_j^{-1}$ and $T_1\times\dots\times T_\ell$ are ergodic; we know this through [10, p. 2] and [9, Theorem 1.2]. For non-integer $c>0$ a single sequence $\lfloor n^c\rfloor$ is ergodic for every ergodic transformation [22, Theorem 3.22]. For such sequences the two criteria therefore hold on the same systems, where both averages have the same limit. For general systems the known estimates control the averages by box seminorms of nonoptimal order, in which each of the directions $T_1,T_1T_2^{-1},\dots,T_1T_\ell^{-1}$ is repeated several times [10, Theorem 5.1], [8, Corollary 1.17], [15, Theorem 2.6]. An analogue of the identity for random sparse sequences and two commuting transformations was proved by Frantzikinakis, Lesigne and Wierdl [16, Theorem 1.4].

**Two transformations without ergodicity.** Daskalakis [7, Theorem 1.1] proved the $L^2$ identity for $\ell=2$ and $1<c<23/22$, and also for regularly varying functions in that range, including $n\log n$ [7, Theorem 1.5]. Frantzikinakis and Kuca [15, Theorem 1.1] proved the identity of weak limits for $\ell=2$ and all Hardy field functions of the class, hence for all non-integer $c>0$, and deduced multiple recurrence [15, Section 1.3, (7)]. Their argument lowers the order of the controlling seminorm step by step and then analyzes eigenfunctions. They explain that this leads to nonergodic eigenfunctions of several directions which no single change of variables makes compatible, and conclude that “formidable obstacles remain for the case of $\ell\ge 3$ transformations or mean convergence analogs of Theorems 1.1 and 1.2” [15, Section 3.4, p. 26]. Kuca [22, p. 59] writes that the method “very quickly breaks when applied to strong limits or longer corners”. A remark before [8, Corollary 1.17] displays the $L^2$ identity for $\lfloor n^{3/2}\rfloor$ and attributes it to [15]; that paper proves the weak identity and describes the $L^2$ form as open.

**Reduction to the Pinsker factor.** A preprint of Goel [18], dated 1 January 2027, studies pointwise convergence of multiple averages for many families of sequences. For any number of commuting transformations and iterates $\lfloor n^c\rfloor$ with any positive non-integer $c$, it shows that replacing each $f_i$ by its conditional expectation on the Pinsker $\sigma$-algebra of the joint $\mathbb{Z}^\ell$-action changes the averages by a quantity that tends to $0$ almost everywhere [18, Theorems 1.2 and 1.4(b)]. The argument uses the half-space tails of the action and the single-term maximal inequality of [5], and no differencing [18, Section 5.2]. If the Pinsker $\sigma$-algebra is trivial, that is, on $\mathbb{Z}^\ell$ K-systems [18, Section 1.1], this gives almost everywhere convergence to $\prod_i\int f_i\,d\mu$ [18, Theorem 1.4(c)]. The same statement covers the linear iterates $n$ [18, Theorem 1.4(i)]. Convergence inside general zero-entropy systems is left open there, and the joint Pinsker $\sigma$-algebra can be strictly larger than those of the individual transformations [18, Remark 1.12].

The limit $\prod_i\int f_i\,d\mu$ is the one characterized in $L^2$ by Donoso, Koutsogiannis and Sun [10, Theorem 1.1], whom [18] does not cite. Actions of $\mathbb{Z}^d$ with completely positive entropy, the property that defines these K-systems, are known to be mixing of all orders [25, Sections 1 and 2]. Combined with the ergodicity of a single sequence $\lfloor n^c\rfloor$ for ergodic transformations [22, Theorem 3.22], this places such systems within the scope of [10, Theorem 1.1] as far as the $L^2$ limit is concerned. What [18] adds for these averages is pointwise information. Compared with [18], Theorem 1.1 concerns only $L^2$ convergence and $1<c<2$, holds on every system, and identifies the limit with that of the linear averages.

### 1.4. What is new

To our knowledge, the following are new.

- The $L^2$ identity on general systems for $\ell=2$ and $23/22\le c<2$, and for every $\ell\ge 3$ throughout $1<c<2$.
- Direct control of the averages (1.1) in $L^2$ by a box quantity of optimal order, in which each relevant direction appears once as in Host's estimate for linear averages [15, Section 2.6], with no degree lowering and no analysis of eigenfunctions.
- The method for these superlinear sequences: van der Corput differencing with fixed shifts, grouping of the indices by exact integer lags, one fixed Fejér majorant for all groups, and, for $\ell\ge 3$, shifts on separated scales that decouple lags which are otherwise proportional.
- A version of the estimate in Host's uniformity lemma [19, Lemma 2] for trees of intervals, where the position of each interval depends on its parent.

The tools are classical: the van der Corput inequality, the second derivative test for exponential sums [23, Chapter 1, Theorem 2.7] and Fejér kernels. Differencing with fixed shifts and holding slowly varying iterates or rounding errors fixed is familiar for sequences of at most linear growth [12, proof of Proposition 5.3], [13, Section 4.7]. Box measures and box seminorms, the control of linear averages, the uniformity estimate over boxes in arbitrary positions, and the reduction to products of invariant functions on an extension come from Host [19].

### 1.5. Limits

Theorem 1.1 covers only the iterates $\lfloor n^c\rfloor$ with $1<c<2$. Non-integer exponents $c>2$ are not covered. The method is designed for $c<2$, where the second differences of $n^c$ tend to $0$, and it does not apply for $c>2$, where consecutive indices have distinct lags. Other Hardy field functions, among them concave functions and $t\log t$, and the polynomial half of [22, Problem 31] are not covered either. For $\ell=2$ parts of these ranges were known: $n\log n$ in $L^2$ [7, Theorem 1.5], and $c>2$ and concave Hardy field functions weakly [15, Theorem 1.1]. The result is qualitative. It gives no rate of convergence and no bound on the size of sets of lattice points without configurations of the kind studied in [15, Section 1.2]. It treats only Cesàro averages over $1\le n\le N$.

### 1.6. Outline of the proof

Write $a(t)=t^c$ and $m_n=\lfloor a(n)\rfloor$, and consider indices $n$ in a block $[N,2N)$. We bound the squared $L^2$ norm of the average by the van der Corput inequality, using shifts $k$ from a fixed finite set. The correlation between the terms at $n$ and $n+k$ involves the integer lag $E_k(n)=m_{n+k}-m_n$. This lag is about $k\,a'(n)$ and changes slowly, because $a''(N)$ is of order $N^{c-2}$. We group the indices by the exact value of $E_k(n)$. Inside a group, one of the $\ell$ factors no longer depends on $n$ and can be removed by the Cauchy–Schwarz inequality. After $\ell-1$ such steps a single transformation remains.

For a single transformation, the curvature of $a$ cancels the frequencies away from zero of the exponential sum along the indices of a group. What remains is dominated by a fixed Fejér kernel, the same for every group. Each group is normalized by a length comparable to $1/a''(N)$, which is much larger than the error $a''(N)^{-1/2}$ in the second derivative test. This comparison uses $c<2$.

The difficulty for $\ell\ge 3$ is that all lags are proportional to $a'(n)$, so that pairs of lags $(E_{k_1}(n),E_{k_2}(n))$ lie near a line. We choose the second shift much larger than the first. Then, while the first lag is frozen, the second runs through many consecutive integers. To produce only large shifts we difference along a progression $\{0,\sigma,2\sigma,\dots\}$. The resulting groups form a tree in which every node has a long interval of children whose position depends on the parent. Since the Fejér bound is nonnegative, we may fill each node up to a full interval. Averages over such intervals are controlled by the box quantity whatever their positions, by the iterated Cauchy–Schwarz argument behind Host's uniformity lemma [19, Lemma 2]. All shifts are bounded independently of $N$.

The outcome is that the averages tend to $0$ whenever one of the functions has small box quantity along the $\ell$ directions $T_1,T_1T_2^{-1},\dots,T_1T_\ell^{-1}$. We then follow Host's scheme [19]. Each function is split approximately into a part with small box quantity and a part that, on an extension of the system, is a combination of products of functions invariant under these directions. For such a product the average reduces to one with fewer factors, and induction on $\ell$ concludes.

### 1.7. Formalization and organization

Theorem 1.1, including the existence of the linear limit, and all other results of this paper have been proved in Lean 4 with Mathlib [27]. The formal proof assumes no result from the literature and uses only the standard axioms of Lean. Sections 2–6 follow the formal argument, and Appendix A matches the statements of this paper with the Lean declarations. An earlier Lean formalization, described by van Doorn, Durcik, Roos, Slavíková and Thiele [11, Theorem 1.2], proves norm-variation estimates for linear averages, which include Tao's theorem. It does not treat sparse sequences, and no code from it is used here. The results, the formalization and this text were produced by AI systems, as described in the statement on the use of AI before the references. For works listed with an arXiv version, all section, theorem, problem and page numbers refer to that version. Numbers in [2, 5] refer to the authors' preprints.

Section 2 introduces the finite box quantity and treats linear averages. Section 3 collects estimates for exponential sums and their transfer to correlations. Section 4 proves control of the averages along $\lfloor n^c\rfloor$. Section 5 constructs the decomposition, and Section 6 completes the proof of Theorem 1.1.

## 2. The finite box quantity and linear averages

### 2.1. Setting

Throughout Sections 2–6 we work with an action of the free abelian group $G=\bigoplus_{i\ge 1}\mathbb{Z} e_i$ by measure-preserving transformations $T_g$, $g\in G$, on a standard Borel probability space $(X,\mu)$. We call such an action a *system* and write $T_g^m=T_{mg}$ for $m\in\mathbb{Z}$. The transformations $T_1,\dots,T_\ell$ of Theorem 1.1 will be the images of $e_1,\dots,e_\ell$. Distinct elements of $G$ may act by the same transformation, so this puts no restriction on them. Functions are real valued, measurable and bounded everywhere, and *$1$-bounded* means bounded by $1$ in absolute value. Section 6 removes these restrictions.

We write $\langle f,g\rangle=\int fg\,d\mu$, $\lVert f\rVert=\langle f,f\rangle^{1/2}$, $\Delta_h^g f=f\cdot T_g^h f$, $e(x)=e^{2\pi ix}$, $\{x\}=x-\lfloor x\rfloor$ and $\operatorname{dist}(x)$ for the distance from $x$ to the nearest integer. An interval is a finite set of consecutive integers, and $\mathbb{E}_{m\in J}$ denotes the average over a finite set $J$. We often use Young's inequality

$$\langle f,g\rangle\le \tfrac12\bigl(u\lVert f\rVert^2+u^{-1}\lVert g\rVert^2\bigr)\qquad(u>0). \tag{2.1}$$

### 2.2. The box quantity

For an integer $M\ge 1$ and a function $F$ on $\mathbb{Z}$, the *Fejér average* is

$$\mathbb{F}_M F=\mathbb{E}_{0\le i<M}\mathbb{E}_{0\le j<M}F(i-j).$$

Only the values of $F$ at integers $\lvert h\rvert<M$ enter.

**Definition 2.1.** Let $L=((a_1,M_1),\dots,(a_r,M_r))$ be a list of elements $a_j\in G$, called *directions*, with integers $M_j\ge 1$, called *widths*. The *box quantity* of a bounded function $f$ is defined recursively by

$$\Gamma_\emptyset(f)=\int f\,d\mu,\qquad \Gamma_{((a,M),L')}(f)=\mathbb{F}_M\bigl(h\mapsto\Gamma_{L'}(\Delta_h^a f)\bigr).$$

For a list $A=(a_1,\dots,a_r)$ and widths $\mathbf M=(M_1,\dots,M_r)$ we also write $\Gamma_{A,\mathbf M}$. We say that $f$ has *small box quantity along $A$* if for every $\delta>0$ there are widths $\mathbf M$ with $\Gamma_{A,\mathbf M}(f)<\delta$.

For a single direction,

$$\Gamma_{(a,M)}(f)=\mathbb{F}_M\bigl(h\mapsto\langle f,T_a^h f\rangle\bigr)=\Bigl\|\mathbb{E}_{0\le i<M}T_a^i f\Bigr\|^2, \tag{2.2}$$

because $\langle T_a^j f,T_a^i f\rangle=\langle f,T_a^{i-j}f\rangle$. By induction on the length of the list, $\Gamma_L(f)\ge 0$ whenever $L$ is nonempty. Moreover $\Gamma_L(\alpha f)=\alpha^{2^r}\Gamma_L(f)$.

The recursion is modeled on the one satisfied by Host's box seminorm [19, Section 2.3, (11)], in which the $2^d$-th power of the seminorm for $d$ transformations is the limit of averages of the $2^{d-1}$-th powers of the seminorms of the functions $f\cdot T_d^nf$ for $d-1$ transformations. Our proof works with fixed finite widths and does not use the seminorm itself.

### 2.3. Factors and the differencing identity

A *family of factors* consists of a distinguished pair $(t,f)$ and further pairs $(s_1,g_1),\dots,(s_d,g_d)$, where $t,s_i\in G$ and $f,g_i$ are bounded functions. Its term at $m\in\mathbb{Z}$ is

$$w(m)=T_t^m f\cdot\prod_{i=1}^d T_{s_i}^m g_i,$$

and its *directions* are $A=(t,\,t-s_1,\dots,t-s_d)$. For widths $\mathbf M$ of length $d+1$ we write $\Gamma_{\mathbf M}(f)=\Gamma_{A,\mathbf M}(f)$.

**Lemma 2.2.** Let $d\ge 1$ and $k\in\mathbb{Z}$. Let $w_k$ be the terms of the family with distinguished pair $(t-s_1,\Delta_k^t f)$ and further pairs $(s_i-s_1,\Delta_k^{s_i}g_i)$ for $2\le i\le d$. Then

$$\langle w(m),w(m+k)\rangle=\langle \Delta_k^{s_1}g_1,\,w_k(m)\rangle\qquad\text{for all }m\in\mathbb{Z},$$

and the directions of the new family are those of the old one without the first. In particular, if $\mathbf M=(M,\mathbf M')$, then $\Gamma_{\mathbf M}(f)=\mathbb{F}_M\bigl(k\mapsto\Gamma_{\mathbf M'}(\Delta_k^t f)\bigr)$, where $\Gamma_{\mathbf M'}$ is taken along the new directions.

*Proof.* For each pair $(a,g)$ we have $T_a^m g\cdot T_a^{m+k}g=T_{s_1}^m\bigl(T_{a-s_1}^m\Delta_k^a g\bigr)$. Multiply over all pairs and remove $T_{s_1}^m$ inside the integral. The new directions are $t-s_1$ and $(t-s_1)-(s_i-s_1)=t-s_i$. □

### 2.4. Control statements

We say that a sequence $b:\mathbb N\to\mathbb{Z}$ *admits box control* if for every $d\ge 0$ and $\eta>0$ there is $\delta>0$ such that for every system, every family of $1$-bounded factors with $d$ further pairs and all widths $\mathbf M$ with $\Gamma_{\mathbf M}(f)<\delta$,

$$\Bigl\|\mathbb{E}_{n\le N}w(b(n))\Bigr\|^2\le \eta\qquad\text{for all large }N. \tag{2.3}$$

The constant $\delta$ is independent of the system, the functions and the widths. We will always verify this through a bound of the following form: for every $d\ge 0$ and $\eta>0$ there is $B\ge 0$ such that for every system, every family of $1$-bounded factors with $d$ further pairs and all widths $\mathbf M$,

$$\Bigl\|\mathbb{E}_{n\le N}w(b(n))\Bigr\|^2\le \eta+B\,\Gamma_{\mathbf M}(f)\qquad\text{for all large }N. \tag{2.4}$$

Indeed, given $d$ and $\eta>0$, take the constant $B$ for $\eta/2$ and put $\delta=(\eta/2)/(B+1)$. If $\Gamma_{\mathbf M}(f)<\delta$, then $B\,\Gamma_{\mathbf M}(f)\le\eta/2$ because $\Gamma_{\mathbf M}(f)\ge 0$.

If $b$ admits box control, the functions are merely bounded and $f$ has small box quantity along the directions of the family, then $\mathbb{E}_{n\le N}w(b(n))\to 0$ in $L^2$: divide all functions by a common bound and choose widths making the box quantity small.

### 2.5. Linear averages

The next proposition is a finite form of Host's estimate [19, Proposition 1].

**Proposition 2.3.** For every $d\ge 0$ and $\eta>0$ there is $B\ge 0$ such that for every system, every family of $1$-bounded factors with $d$ further pairs and all widths $\mathbf M$, we have for all large $N$

$$\Bigl\|\mathbb{E}_{0\le i<N}w(m+i)\Bigr\|^2\le \eta+B\,\Gamma_{\mathbf M}(f)\qquad\text{for all }m\in\mathbb{Z}.$$

Consequently the sequence $b(n)=n$ admits box control.

*Proof.* Let $M$ be the first width. Replacing each $w(m+i)$ by $\mathbb{E}_{0\le r<M}w(m+i+r)$ moves the average by at most $2M/N$ pointwise. By $\lVert x+y\rVert^2\le 2\lVert x\rVert^2+2\lVert y\rVert^2$ and convexity,

$$\begin{gathered}\Bigl\|\mathbb{E}_{i<N}w(m+i)\Bigr\|^2\le 2\Bigl(\frac{2M}N\Bigr)^2\\ +2\,\mathbb{E}_{r<M}\mathbb{E}_{r'<M}\mathbb{E}_{i<N}\langle w(m+r+i),w(m+r+i+(r'-r))\rangle.\end{gathered}$$

We induct on $d$. If $d=0$, the inner product is $\langle f,T_t^{r'-r}f\rangle$, so the triple average equals $\Gamma_{(t,M)}(f)$ and we take $B=2$.

Let $d\ge 1$ and $\mathbf M=(M,\mathbf M')$. Put $u=\eta/4$ and let $B'$ be given by the induction hypothesis for $\eta'=\eta^2/16$. For fixed $r,r'$ and $k=r'-r$, Lemma 2.2 and (2.1) bound the average over $i$ by

$$\Bigl\langle \Delta_k^{s_1}g_1,\mathbb{E}_{i<N}w_k(m+r+i)\Bigr\rangle\le \frac u2+\frac1{2u}\bigl(\eta'+B'\,\Gamma_{\mathbf M'}(\Delta_k^t f)\bigr)=\frac\eta4+\frac{B'}{2u}\,\Gamma_{\mathbf M'}(\Delta_k^t f)$$

for all large $N$, uniformly in $m$ and in the finitely many $k$. Averaging over $r,r'$ and taking $N$ so large that $2(2M/N)^2\le\eta/2$ gives the claim with $B=B'/u$. Taking $m=1$ gives (2.4) for $b(n)=n$, and hence box control. □

## 3. Exponential sums and transfer to correlations

### 3.1. Fejér kernels

For $M\ge 1$ put

$$\Phi_M(y)=\lvert \mathbb{E}_{0\le i<M}e(iy)\rvert^2=\mathbb{E}_{0\le i<M}\mathbb{E}_{0\le j<M}e((i-j)y).$$

This is a $1$-periodic function with values in $[0,1]$. Summing the geometric series and using $\lvert 1-e(y)\rvert=2\lvert \sin\pi y\rvert\ge 4\operatorname{dist}(y)$, we get

$$4\operatorname{dist}(y)\,\Bigl|\sum_{i=0}^{L-1}e(iy)\Bigr|\le 2\qquad\text{for every integer }L\ge 0. \tag{3.1}$$

Two consequences will be used. First, $\Phi_M(y)\le (4\omega^2M^2)^{-1}$ if $\operatorname{dist}(y)\ge\omega>0$. Second, $\Phi_M(y)\ge 1/2$ if $\operatorname{dist}(y)\le 1/(32M)$: taking $\lvert y\rvert\le 1/2$, we have for $i<M$ that $\operatorname{Re}e(iy)\ge 1-\lvert e(iy)-1\rvert\ge 1-2\pi i\lvert y\rvert\ge 3/4$, so $\Phi_M(y)\ge 9/16$.

### 3.2. The second derivative test

**Lemma 3.1** (compare [23, Chapter 1, Theorem 2.7]). Let $L\ge 0$ and let $g(0),\dots,g(L+1)$ be real numbers whose increments $\delta_n=g(n+1)-g(n)$ satisfy $\lambda\le\delta_{n+1}-\delta_n\le\Lambda$ for $0\le n<L$, where $0<\lambda$ and $0\le\Lambda$. Then

$$\Bigl|\sum_{n=0}^{L-1}e(g(n))\Bigr|\le 20(\Lambda L+2)(\lambda^{-1/2}+1).$$

*Proof.* If $\sqrt\lambda>1/4$ and $L\ge 1$, then $\Lambda\ge\lambda>1/16$ and the trivial bound $L\le 16\Lambda L$ suffices. The case $L=0$ is trivial. So let $\sqrt\lambda\le 1/4$ and put $\rho=\sqrt\lambda$. Suppose first that $\delta_n\in[q+\rho,q+1-\rho]$ for $A\le n\le A'$ and some integer $q$. Let $c_n=(1-e(\delta_n))^{-1}=\tfrac12+\tfrac i2\cot(\pi\delta_n)$. Then

$$\sum_{n=A}^{A'}e(g(n))=c_Ae(g(A))+\sum_{n=A+1}^{A'}(c_n-c_{n-1})e(g(n))-c_{A'}e(g(A'+1)).$$

Here $\lvert c_n\rvert=(2\lvert \sin\pi\delta_n\rvert)^{-1}\le(4\rho)^{-1}$. Since $\delta_n$ increases, the differences $c_n-c_{n-1}$ are purely imaginary with nonpositive imaginary part, and their total size is at most $(2\rho)^{-1}$, because the imaginary part of each $c_n$ is at most $(4\rho)^{-1}$ in absolute value. So the sum has modulus at most $\rho^{-1}$.

Now group the indices $0\le n<L$ by the integer $q=\lfloor \delta_n+1/2\rfloor$. Since $\delta_{L-1}-\delta_0\le\Lambda L$, there are at most $\Lambda L+2$ groups, each an interval. Within a group, at most $2\rho/\lambda+1$ indices satisfy $\lvert \delta_n-q\rvert<\rho$, and the remaining indices form at most two intervals of the kind just treated. Each group therefore contributes at most $2\rho/\lambda+1+2/\rho$. This is $4\lambda^{-1/2}+1$. □

### 3.3. Sums selected by integer parts

The next lemma controls an exponential sum along integer parts over a set of indices that is selected by differences of integer parts. The passage from a real sequence to its integer parts in ergodic averages was studied by Lesigne [24, Theorem 1] and by Boshernitzan, Jones and Wierdl [4], the latter known to us through [24, p. 743] and [21, footnote 8]. For a device that removes bounded rounding errors in multiple averages see [13, Lemma 4.13].

**Lemma 3.2.** For every integer $q\ge 0$ and all reals $V\ge 0$, $\varepsilon>0$ there are an integer $K\ge 0$ and a real $C\ge 0$ with the following property. Let $L\ge 0$ be an integer and $I=\{0,\dots,L-1\}$, let $(x_n)_{n\in I}$ be real numbers, let $\mathcal O$ be a set of at most $q$ nonnegative integers, and for each $i\in\mathcal O$ let $(b_i(n))_{n\in I}$ be reals with $0\le b_i(n)-b_i(m)\le V$ whenever $m\le n$ in $I$. Let $\Xi$ be any $\{0,1\}$-valued function of the tuple of integers $(\lfloor x_n+b_i(n)\rfloor-\lfloor x_n\rfloor)_{i\in\mathcal O}$, let $\chi_n$ be its value at $n$, and let $\lvert \theta\rvert\le 1/2$ and $S\ge 0$. If for every subinterval $J\subset I$ and every integer $\lvert r\rvert<K$ we have

$$\Bigl|\sum_{n\in J}e((\theta+r)x_n)\Bigr|\le S\qquad\text{and, when }r\ne 0,\qquad \Bigl|\sum_{n\in J}e(rx_n)\Bigr|\le S,$$

then $\lvert \sum_{n\in I}\chi_n\,e(\theta\lfloor x_n\rfloor)\rvert\le\varepsilon L+CS$.

*Proof.* Choose an integer $M>10(q+1)/\varepsilon$ and put $\omega=1/(64M)$ and $K=4\cdot 64^2M^3$. For a tuple $b=(b_i)$ of reals define the $1$-periodic function

$$\varphi_b(x)=\Xi\bigl((\lfloor x+b_i\rfloor-\lfloor x\rfloor)_i\bigr)\,e(-\theta\{x\}),$$

so that the summand is $\varphi_{b(n)}(x_n)\,e(\theta x_n)$.

*Pieces.* Let $U(n)=\sum_i(b_i(n)-b_i(0))$ and split $I$ according to the value of $\lfloor U(n)/\omega\rfloor$. As $U$ is nondecreasing and at most $qV$, this gives at most $qV/\omega+1$ subintervals, and on each of them every $b_i$ exceeds its value at the left endpoint by at most $\omega$.

*Interpolation.* Fix such a piece $J$, let $b^0$ be the tuple at its left endpoint and $\varphi=\varphi_{b^0}$. The kernels $\Phi_K(x-j/K)$, $0\le j<K$, sum to $1$, since $\sum_{j<K}e(-hj/K)=0$ for $0<\lvert h\rvert<K$. Put $\psi(x)=\sum_{j<K}\varphi(j/K)\Phi_K(x-j/K)$. Expanding the kernels,

$$\psi(x)=\mathbb{E}_{i<K}\mathbb{E}_{i'<K}\Bigl(\sum_{j<K}\varphi(j/K)e(-(i-i')j/K)\Bigr)e((i-i')x),$$

where each coefficient in parentheses has modulus at most $K$. Hence

$$\Bigl|\sum_{n\in J}\psi(x_n)e(\theta x_n)\Bigr|\le KS.$$

*Error.* Let $H(x)=4\Phi_M(x)+4\sum_{i\in\mathcal O}\Phi_M(x+b_i^0)$, and write $\beta$ for any of the numbers $0$ and $b_i^0$, $i\in\mathcal O$. We claim that for $n\in J$ and $x=x_n$,

$$\lvert \varphi_{b(n)}(x)-\psi(x)\rvert\le 4\omega+H(x)+\frac1{2\omega^2K}.$$

If $\operatorname{dist}(x+\beta)\le 2\omega$ for some $\beta$, then $H(x)\ge 2$, because $2\omega=1/(32M)$. Otherwise, for every $\beta$ and every $\lvert y\rvert\le\omega$, the numbers $x+\beta$ and $x-y+\beta$ have the same integer part, and so do $x+b_i^0$ and $x+b_i(n)$. Thus $\Xi$ takes the same value at these points and $\lvert \varphi_{b(n)}(x)-\varphi(x-y)\rvert\le 2\pi\lvert \theta\rvert\lvert y\rvert\le 4\omega$. In both cases write $\varphi_{b(n)}(x)-\psi(x)=\sum_j(\varphi_{b(n)}(x)-\varphi(j/K))\Phi_K(x-j/K)$. In the second case the grid points within distance $\omega$ of $x$ contribute at most $4\omega$, and the others contribute at most $K\cdot 2\cdot(4\omega^2K^2)^{-1}$.

*Summation.* Expanding $\Phi_M$ as an average over $i,i'<M$, the $M$ pairs with $i=i'$ contribute $\lvert J\rvert/M$ and every other pair contributes at most $S/M^2$. Hence $\sum_{n\in J}\Phi_M(x_n+\beta)\le\lvert J\rvert/M+S$, and the sum over $J$ is at most

$$\Bigl(4\omega+\frac{4(q+1)}M+\frac1{2\omega^2K}\Bigr)\lvert J\rvert+(K+4(q+1))S.$$

The coefficient of $\lvert J\rvert$ is $(1/16+4(q+1)+1/8)/M<\varepsilon$. Summing over the pieces proves the lemma with $C=(\lfloor qV/\omega\rfloor+1)(K+4(q+1))$. □

### 3.4. From characters to correlations

**Lemma 3.3.** Let $a\in G$, let $f$ be $1$-bounded, and let $(c_i,h_i)$ be a finite list of pairs of a real number and an integer such that $p(\theta)=\sum_i c_i\cos(2\pi h_i\theta)\ge 0$ for all $\theta$. Then $\sum_i c_i\langle f,T_a^{h_i}f\rangle\ge 0$.

*Proof.* Write $\gamma(h)=\langle f,T_a^h f\rangle$, an even function of $h$ with $\lvert \gamma\rvert\le 1$. For an integer $L\ge 0$ the function

$$\begin{gathered}\rho_L(\theta)=\sum_{0\le k,l<L}\gamma(k-l)\cos(2\pi(k-l)\theta)\\ =\Bigl\|\sum_{k<L}\cos(2\pi k\theta)T_a^kf\Bigr\|^2+\Bigl\|\sum_{k<L}\sin(2\pi k\theta)T_a^kf\Bigr\|^2\end{gathered}$$

is nonnegative. Let $N_L(h)$ be the number of pairs $(k,l)$ with $k-l=h$, so that $L-\lvert h\rvert\le N_L(h)\le L$ and $N_L(-h)=N_L(h)$. Choose an integer $D>\sum_i\lvert h_i\rvert+L$. By orthogonality of characters on the grid $\{t/D:0\le t<D\}$,

$$0\le\frac1D\sum_{t<D}p(t/D)\rho_L(t/D)=\sum_ic_iN_L(h_i)\gamma(h_i)\le L\sum_ic_i\gamma(h_i)+\sum_i\lvert c_i\rvert\lvert h_i\rvert.$$

If $\sum_ic_i\gamma(h_i)$ were negative, a sufficiently large $L$ would give a contradiction. □

**Lemma 3.4.** Let $a\in G$, let $f$ be $1$-bounded, $M\ge 1$ and $0\le\varepsilon\le 1$. Let $s$ be a finite set, and for $i\in s$ let $c_i$ be real and $m_i\in\mathbb{Z}$, such that $W(\theta)=\sum_{i\in s}c_ie(m_i\theta)$ satisfies $\lvert W\rvert\le 1$ everywhere and $\lvert W(\theta)\rvert\le\varepsilon$ whenever $\operatorname{dist}(\theta)\ge 1/(32M)$. Then

$$\Bigl\|\sum_{i\in s}c_iT_a^{m_i}f\Bigr\|^2\le\varepsilon+2\,\Gamma_{(a,M)}(f).$$

In particular, if $\varepsilon>0$ and $J$ is an interval with $\lvert J\rvert\ge 16M/\varepsilon$, then $\lVert \mathbb{E}_{m\in J}T_a^mf\rVert^2\le\varepsilon+2\,\Gamma_{(a,M)}(f)$.

*Proof.* The trigonometric polynomial $\varepsilon+2\Phi_M-\lvert W\rvert^2$ is nonnegative: near the integers because $\Phi_M\ge 1/2$, and elsewhere because $\lvert W\rvert^2\le\varepsilon^2\le\varepsilon$. Apply Lemma 3.3 to its expansion into cosines and use (2.2), noting that $\lVert f\rVert\le 1$. For an interval take $s=J$, $c_i=\lvert J\rvert^{-1}$ and $m_i=i$; then (3.1) gives $\lvert W(\theta)\rvert\le 16M/\lvert J\rvert$ when $\operatorname{dist}(\theta)\ge 1/(32M)$. □

The following estimate is one level of the argument behind Host's uniformity lemma [19, Lemma 2]. What matters is that the position of the interval is arbitrary.

**Lemma 3.5.** Let $L$ be a list of directions with widths, $a\in G$, $M\ge 1$, $f$ $1$-bounded, $0<\varepsilon\le 1$, $v>0$, and let $J$ be an interval with $\lvert J\rvert\ge 16M/\varepsilon$. Then

$$\mathbb{E}_{E\in J}\,\Gamma_L(\Delta_E^a f)\le v+v^{-1}\bigl(\varepsilon+2\,\Gamma_{((a,M),L)}(f)\bigr).$$

*Proof.* We induct on the length of $L$. If $L$ is empty, the left side is $\langle f,\mathbb{E}_{E\in J}T_a^Ef\rangle$. By (2.1) with $u=2v$ and Lemma 3.4, this is at most $v+(4v)^{-1}(\varepsilon+2\Gamma_{(a,M)}(f))$, and we may drop the factor $1/4$.

If $L=((b,M'),L')$, then $\Gamma_L(\Delta_k^af)=\mathbb{F}_{M'}\bigl(h\mapsto\Gamma_{L'}(\Delta_k^a\Delta_h^bf)\bigr)$ for every $k$, because the operators $\Delta$ commute. Both sides of the claim are therefore Fejér averages over $h$ of the corresponding sides for the list $L'$ and the function $\Delta_h^bf$, and the induction hypothesis applies. □

### 3.5. Differencing with spaced shifts

**Lemma 3.6.** Let $\ell_0\ge 0$, $R\ge 1$ and $\sigma\ge 0$ be integers, let $(z_n)_{n\ge 0}$ be $1$-bounded functions that vanish for $n\ge\ell_0$, and let $\beta\ge 0$. If $\sum_{n<\ell_0}\langle z_n,z_{n+r\sigma}\rangle\le\beta$ for $1\le r<R$, then

$$\Bigl\|\sum_{n<\ell_0}z_n\Bigr\|^2\le(\ell_0+R\sigma)\Bigl(\frac{\ell_0}R+\beta\Bigr).$$

*Proof.* Put $z_n=0$ for $n<0$. The functions $y_n=\mathbb{E}_{0\le r<R}z_{n+r\sigma}$, for $-R\sigma\le n<\ell_0$, have the same sum as the $z_n$. By the Cauchy–Schwarz inequality $\lVert \sum_ny_n\rVert^2\le(\ell_0+R\sigma)\sum_n\lVert y_n\rVert^2$. Expanding $\sum_n\lVert y_n\rVert^2$ over pairs $(r,r')$, each of the $R$ diagonal pairs contributes at most $\ell_0/R^2$ and each of the other $R(R-1)$ pairs at most $\beta/R^2$. So $\sum_n\lVert y_n\rVert^2\le\ell_0/R+\beta$. □

## 4. Control of the averages along $\lfloor n^c\rfloor$

Fix $1<c<2$ and write $a(n)=n^c$ and $m_n=\lfloor a(n)\rfloor$. For integers $o,n\ge 0$ let

$$D_o(n)=a(n+o)-a(n),\qquad E_o(n)=m_{n+o}-m_n$$

be the real and the integer *lag* at shift $o$. By the definition of the integer part, $\lvert D_o(n)-E_o(n)\rvert<1$.

### 4.1. Curvature on a block

Let $\kappa(n)=a(n+2)-2a(n+1)+a(n)$ and, for an integer $N\ge 2$, $\lambda=\lambda_N=\tfrac14c(c-1)N^{c-2}$.

**Lemma 4.1.** For $N\ge 2$ and $N\le n<3N$ we have $\lambda\le\kappa(n)\le 4\lambda$. Consequently, if $N\le n\le n+j$ and $n+j+o\le 3N$, then

$$o\lambda j\le D_o(n+j)-D_o(n)\le 4o\lambda j. \tag{4.1}$$

Moreover $\lambda_N\to 0$ and $N\lambda_N\to\infty$ as $N\to\infty$. Finally, let $N\ge 2$, let $K,\ell_0\ge 0$ be integers, let $0<\theta_0\le\lvert \xi\rvert\le K$, and let $J\subset[N,3N)$ be an interval of length at most $\ell_0$. Then

$$\Bigl|\sum_{n\in J}e(\xi a(n))\Bigr|\le S(\theta_0,K,\ell_0):=20(4K\lambda\ell_0+2)\bigl((\theta_0\lambda)^{-1/2}+1\bigr). \tag{4.2}$$

*Proof.* The mean value theorem, applied first to $t\mapsto a(t+1)-a(t)$ on $[n,n+1]$ and then to $t\mapsto t^{c-1}$, gives $\kappa(n)=c(c-1)t^{c-2}$ for some $t\in(n,n+2)\subset[N,4N]$. As $-1<c-2<0$, we have $\tfrac14N^{c-2}\le t^{c-2}\le N^{c-2}$. The difference in (4.1) is the sum of $\kappa(n+i+i')$ over $i<o$ and $i'<j$. The limits follow from $c-2<0<c-1$. For $\xi>0$, (4.2) is Lemma 3.1 with thresholds $\theta_0\lambda$ and $4K\lambda$; for $\xi<0$ apply this to $-\xi$ and take complex conjugates. □

### 4.2. Nodes

**Definition 4.2.** A *node* $\nu=(I,P,\mathcal O,\chi)$ consists of an interval $I=[n_0,n_0+\lvert I\rvert)$ of indices, with integers $n_0,\lvert I\rvert\ge 0$, a real number $P$ called the *normalizer*, a finite set $\mathcal O$ of nonnegative integers called *offsets*, and a $\{0,1\}$-valued function $\chi$ of tuples $(E_o)_{o\in\mathcal O}\in\mathbb{Z}^{\mathcal O}$. We write $\chi_\nu(n)=\chi((E_o(n))_{o\in\mathcal O})$ for $n\in I$ and $\chi_\nu(n)=0$ otherwise. For a family of factors with terms $w(m)$ put $z_n=\chi_\nu(n)w(m_n)$ and $Z_\nu=\sum_nz_n$.

Given an integer $q\ge 0$ and reals $\mu_0,V$, the node is *$(q,\mu_0,V)$-admissible in block $N$* if $N\le n_0$ and $n_0+\lvert I\rvert\le 2N$, $\lvert I\rvert\le P$, $\lvert \mathcal O\rvert\le q$, $\lambda_NP\ge\mu_0$ and $o\lambda_NP\le V$ for all $o\in\mathcal O$.

If $\mu_0>0$ and $N\ge 1$, admissibility forces $P>0$.

We say that nodes with $d$ further factors are *controlled with constants $(\eta,B)$* if for all fixed widths $\mathbf M$ and fixed integer $q\ge 0$ and reals $\mu_0>0$, $V\ge 0$, the following holds for all large $N$: for every system, every family of $1$-bounded factors with $d$ further pairs and every $(q,\mu_0,V)$-admissible node $\nu$ in block $N$,

$$\lVert Z_\nu\rVert^2\le P^2\bigl(\eta+B\,\Gamma_{\mathbf M}(f)\bigr).$$

The lower bound on $\lambda_NP$ keeps the normalizer comparable to $1/\lambda_N$ or larger, and the bound on $o\lambda_NP$ limits how much the real lags vary inside the node. Both also bound the offsets themselves, since $o\le V/\mu_0$.

**Proposition 4.3.** For every $d\ge 0$ and $\eta>0$ there is $B\ge 0$ such that nodes with $d$ further factors are controlled with constants $(\eta,B)$.

The proof is by induction on $d$ and occupies the next two subsections.

### 4.3. Leaves

**Lemma 4.4.** For every $\eta>0$, nodes with no further factors are controlled with constants $(\eta,2)$.

*Proof.* Fix the width $M$ and $q,\mu_0,V$. Put $\varepsilon=\min\{\eta,1\}$ and let $K,C$ be given by Lemma 3.2 for $q$, $4V$ and $\varepsilon/2$. Let $\nu$ be admissible in a large block $N$, so that all offsets are at most $N$. Then $P^{-1}Z_\nu=\sum_{n\in I}c_nT_t^{m_n}f$ with $c_n=P^{-1}\chi_\nu(n)$. These coefficients are nonnegative with sum at most $1$, so $\lvert W\rvert\le 1$ in Lemma 3.4.

Let $\theta_0=1/(32M)$ and $\theta_0\le\lvert \theta\rvert\le 1/2$. Apply Lemma 3.2 with $L=\lvert I\rvert$, $x_i=a(n_0+i)$, $b_o(i)=D_o(n_0+i)$ for $o\in\mathcal O$ and $\Xi=\chi$. By (4.1) each $D_o$ is nondecreasing and varies on $I$ by at most $4o\lambda P\le 4V$. For $\lvert r\rvert<K$ the frequencies $\theta+r$, and $r$ when $r\ne 0$, have modulus in $[\theta_0,K]$, so by (4.2) we may take $S=S(\theta_0,K,\lvert I\rvert)$. Thus $\lvert W(\theta)\rvert\le\varepsilon/2+CS/P$. Since $\lvert I\rvert\le P$ and $P\ge\mu_0/\lambda$,

$$\frac SP\le 20\Bigl(4K\lambda+\frac{2\lambda}{\mu_0}\Bigr)\bigl((\theta_0\lambda)^{-1/2}+1\bigr)\to 0$$

uniformly in $\nu$. For large $N$ we get $\lvert W(\theta)\rvert\le\varepsilon$, and Lemma 3.4 concludes. □

### 4.4. One differencing step

Let $d\ge 1$ and fix a family of $1$-bounded factors with further pairs $(s_1,g_1),\dots,(s_d,g_d)$ and widths $\mathbf M=(M,\mathbf M')$. Let $N\ge 2$ and $V\ge 0$, let $\nu=(I,P,\mathcal O,\chi)$ with $P>0$ be $(q,\mu_0,V)$-admissible in block $N$, and let $k\ge 1$ be a shift with $k\lambda\le 1$ and $Q_k:=k\lambda P\ge 1$.

*Children.* For $E\in\mathbb{Z}$ the *child* $\nu_E=(I_E,P',\mathcal O',\chi_E)$ is defined as follows. The interval $I_E$ consists of those $n$ with $n,n+k\in I$ and $\lvert D_k(n)-E\rvert<1$; it is an interval because $D_k$ is increasing. The normalizer is $P'=4/(k\lambda)$. If $I_E$ is nonempty, then by (4.1) $k\lambda(\lvert I_E\rvert-1)<2$, so $\lvert I_E\rvert\le 2/(k\lambda)+1\le P'$. The offsets are $\mathcal O'=\{k\}\cup\mathcal O\cup(\mathcal O+k)$, and $\chi_E$ requires that $\chi$ holds at $n$, that $\chi$ holds at $n+k$, and that $E_k(n)=E$. This is a function of the lags at the offsets in $\mathcal O'$, because $E_o(n+k)=E_{o+k}(n)-E_k(n)$. Every $n$ with $E_k(n)=E$ and $n,n+k\in I$ lies in $I_E$.

The child is $(2q+1,\mu_0',4(V+1))$-admissible whenever $\mu_0'\le 4/k$. Indeed $\lambda P'=4/k$, and each $o'\in\mathcal O'$ is at most $o+k$ for some $o\in\mathcal O\cup\{0\}$, where $o\le V/(\lambda P)\le Vk$, so that $o'\lambda P'\le 4(V+1)$.

*Correlations at one shift.* Let $E^0=\lfloor D_k(n_0)\rfloor$, $\Lambda=\lceil 4Q_k\rceil+4$ and $J=\{E^0,\dots,E^0+\Lambda-1\}$. From $n_0$ to any $n$ with $n,n+k\in I$ the lag $D_k$ increases by at most $4Q_k$, so $E_k(n)\in J$ whenever $n,n+k\in I$. Also $4Q_k\le\Lambda\le 9Q_k$. Grouping by the value of $E_k(n)$ and applying Lemma 2.2,

$$\sum_n\langle z_n,z_{n+k}\rangle=\sum_{E\in J}\langle\Delta_E^{s_1}g_1,\,Z_{\nu_E}\rangle,$$

where $Z_{\nu_E}$ is formed with the family of Lemma 2.2 for the lag $E$.

**Lemma 4.5.** In this situation, suppose that nodes with $d-1$ further factors satisfy the bound in the definition of control, for all systems and all families of $1$-bounded factors, with constants $\eta',B'\ge 0$, widths $\mathbf M'$ and parameters $(2q+1,\mu_0',4(V+1))$ in block $N$, where $\mu_0'\le 4/k$. Let $u,v>0$, $0<\varepsilon\le 1$ and $Q_k\ge 16M/\varepsilon$. Then

$$\sum_n\langle z_n,z_{n+k}\rangle\le 18P\gamma,\qquad \gamma=u+\frac{\eta'}u+\frac{B'}u\Bigl(v+v^{-1}\bigl(\varepsilon+2\,\Gamma_{\mathbf M}(f)\bigr)\Bigr).$$

*Proof.* By (2.1) with parameter $uP'$, the term for $E$ is at most $\tfrac12P'(u+(\eta'+B'Y_E)/u)$, where $Y_E=\Gamma_{\mathbf M'}(\Delta_E^tf)$. By Lemma 3.5, $\mathbb{E}_{E\in J}Y_E\le v+v^{-1}(\varepsilon+2\Gamma_{\mathbf M}(f))$. Summing over $E$ gives at most $\tfrac12\Lambda P'\gamma\le\tfrac92Q_kP'\gamma=18P\gamma$. □

*Proof of Proposition 4.3.* Lemma 4.4 is the case $d=0$. Let $d\ge 1$ and $\eta>0$, and put $\tau=\eta/4$. Put $R=\lceil 2/\tau\rceil+1$, so that $2/R\le\tau$. Put $u=\tau/36$ and $\eta'=u^2$, and let $B'$ be given by the induction hypothesis for $\eta'$. Put $\varpi=36B'/u$, $v=\tau/(2(\varpi+1))$ and $\varepsilon=\min\{1,v^2\}$. With $\gamma$ as in Lemma 4.5,

$$\frac2R+36\gamma=\frac2R+2\tau+\varpi v+\varpi\frac\varepsilon v+\frac{2\varpi}v\,\Gamma_{\mathbf M}(f)\le\eta+\frac{2\varpi}v\,\Gamma_{\mathbf M}(f).$$

We take $B=2\varpi/v$. These choices precede the widths.

Now fix $\mathbf M=(M,\mathbf M')$ and $q,\mu_0,V$. Put $Q=\max\{1,16M/\varepsilon\}$ and $k_{\max}=R(Q/\mu_0+1)$. Take $N$ so large that the induction hypothesis applies with parameters $(2q+1,4/k_{\max},4(V+1))$ and that $k_{\max}\lambda\le\min\{1,\mu_0\}$. For an admissible node $\nu$ let $\sigma=\lceil Q/(\lambda P)\rceil$. Then $R\sigma\le k_{\max}\le P$, and each shift $k=r\sigma$, $1\le r<R$, satisfies $k\lambda\le 1$, $Q_k\ge Q$ and $4/k\ge 4/k_{\max}$. Lemma 3.6, applied to the sequence $(z_{n_0+i})_{i\ge 0}$, and Lemma 4.5 give

$$\lVert Z_\nu\rVert^2\le(\lvert I\rvert+R\sigma)\Bigl(\frac{\lvert I\rvert}R+18P\gamma\Bigr)\le P^2\Bigl(\frac2R+36\gamma\Bigr).$$

□

The choice of $\sigma$ separates the scales. At a child obtained with shift $k$, we have $\lambda P'=4/k$, so the spacing chosen there by the same rule, with its own value $Q'$ of $Q$, is $\lceil Q'k/4\rceil$.

### 4.5. From blocks to averages

**Proposition 4.6.** For $1<c<2$ the sequence $n\mapsto\lfloor n^c\rfloor$ admits box control.

*Proof.* We verify (2.4). Given $d$ and $\eta>0$, let $B$ be given by Proposition 4.3 for $\eta/16$, and fix a family and widths. Let $\alpha^2=\eta/16+B\,\Gamma_{\mathbf M}(f)$. For all $N\ge N_0$, where $N_0\ge 2$ is large, and all $\ell_0\le N$, the node $([N,N+\ell_0),N,\emptyset,1)$ is $(0,1,0)$-admissible in block $N$, so $\lVert \sum_{N\le n<N+\ell_0}w(m_n)\rVert\le\alpha N$.

We claim that $\lVert \sum_{n=1}^{N'}w(m_n)\rVert\le 2\alpha N'+2N_0$ for all $N'$. This is clear for $N'<2N_0$. Otherwise split at $N''=\lfloor N'/2\rfloor$, apply induction to $[1,N'']$ and the block bound with $N=N''+1$ to the remaining $N'-N''$ terms, and use $N''+1\le 2(N'-N'')$. Hence

$$\Bigl\|\mathbb{E}_{n\le N'}w(m_n)\Bigr\|^2\le\Bigl(2\alpha+\frac{2N_0}{N'}\Bigr)^2\le 8\alpha^2+2\Bigl(\frac{2N_0}{N'}\Bigr)^2\le\eta+8B\,\Gamma_{\mathbf M}(f)$$

for large $N'$. This is (2.4) with constant $8B$. □

## 5. Decomposition through Host's box system

This section adapts the construction of Host [19, Sections 2.2, 2.6 and 3]. Instead of building an extension on which every function with vanishing seminorm is orthogonal to the invariant $\sigma$-algebras [19, Theorem 2], we split a single function approximately and leave the part with small box quantity on the original system.

For a list $A=(a_1,\dots,a_r)$ of directions, a *product of invariant functions* is a function $u_1\cdots u_r$ in which each $u_j$ is bounded and $T_{a_j}u_j=u_j$ almost everywhere. Finite linear combinations of such products are called *structured functions*; they form an algebra containing the constants. A *factor map* $\pi:Y\to X$ between systems is a measure-preserving map that intertwines the actions of $G$. The list $A$ is *free* if its entries are distinct and for each $j$ there is a homomorphism $\phi_j:G\to\mathbb{Z}$ with $\phi_j(a_j)=1$ and $\phi_j(a_i)=0$ for $i\ne j$.

**Proposition 5.1.** Let $A$ be a nonempty free list of directions, $f$ a bounded function on a system $(X,\mu)$ and $\varepsilon>0$. There are a system $(Y,\mu_Y)$, a factor map $\pi:Y\to X$, a bounded function $f_0$ on $X$ with small box quantity along $A$, and a structured function $h$ on $Y$ for $A$, such that $\lVert (f-f_0)\circ\pi-h\rVert^2<\varepsilon$.

### 5.1. Joinings

For a measure-preserving transformation $T$ of a standard Borel probability space $(X,\mu)$, let $\mathcal I(T)$ be the $\sigma$-algebra of $T$-invariant sets and $\Pi_T$ the orthogonal projection of $L^2(\mu)$ onto the functions fixed by $T$, which for bounded functions is conditional expectation given $\mathcal I(T)$. By the mean ergodic theorem $\mathbb{E}_{0\le n<M}T^nu\to\Pi_Tu$ in $L^2$. If $T=T_a$ for an element $a$ of an action of $G$, the computation behind (2.2) gives $\mathbb{F}_M(h\mapsto\langle u,T_a^hu\rangle)=\lVert \mathbb{E}_{n<M}T_a^nu\rVert^2$, which therefore tends to $\lVert \Pi_Tu\rVert^2=\langle u,\Pi_Tu\rangle$. A bounded operator that intertwines two such transformations intertwines their projections.

The *relatively independent joining* $\mu_T=\mu\times_{\mathcal I(T)}\mu$ is the probability measure on $X\times X$ with

$$\int u(x)v(x')\,d\mu_T(x,x')=\langle u,\Pi_Tv\rangle$$

for bounded $u,v$. It exists because $X$ is standard Borel, and both marginals equal $\mu$. A product $T'\times T''$ of measure-preserving maps preserves $\mu_T$ as soon as $\langle T'u,\Pi_TT''v\rangle=\langle u,\Pi_Tv\rangle$ for all $u,v\in L^2(\mu)$. This applies to $S\times S$ when $S$ commutes with $T$, and more generally to $T'\times T''$ when $T'$ commutes with $T$ and $\Pi_TT''=\Pi_TT'$, in particular to $\mathrm{id}\times T$. If $v$ is fixed by $T$, then $v(x)=v(x')$ for $\mu_T$-almost every $(x,x')$, since $\int\lvert v(x)-v(x')\rvert^2d\mu_T=2\lVert v\rVert^2-2\langle v,\Pi_Tv\rangle=0$.

**Lemma 5.2** (compare [19, Lemma 3]). Suppose that $\mathrm{id}\times T$ preserves $\mu_T$. Then every $F\in L^2(\mu_T)$ fixed by $\mathrm{id}\times T$ has the form $(x,x')\mapsto w(x)$ for some $w\in L^2(\mu)$.

*Proof.* Subtracting the projection of $F$ onto the functions of the first coordinate, we may assume that $F$ is orthogonal to them, and we must show $F=0$. It suffices that $F$ be orthogonal to $u\otimes v$ for indicators $u,v$ of measurable subsets of $X$. The bounded operator $v\mapsto u\otimes v$ intertwines $T$ with $\mathrm{id}\times T$. Hence $\langle F,u\otimes v\rangle=\langle F,u\otimes\Pi_Tv\rangle=\langle F,(u\,\Pi_Tv)\otimes 1\rangle=0$. □

### 5.2. The box system

**Lemma 5.3** (compare [19, Section 2.2 and Corollary 1]). Let $(X,\mu)$ be a system and let $A=(a_1,\dots,a_r)$ and $O$ be lists of directions whose concatenation is free. There exist a system $(Y,\mu_Y)$, a factor map $\pi:Y\to X$, a map $f\mapsto\mathcal R f$ from functions on $X$ to functions on $Y$, and measure-preserving transformations $C_j$ of $Y$, $1\le j\le r$, with the following properties. Write $\mathcal T f=(f\circ\pi)\cdot\mathcal R f$.

- (i) For bounded $f$, $\mathcal R f$ is a product of invariant functions for $A$.
- (ii) $\mathcal R(\Delta_k^bf)=\Delta_k^b(\mathcal R f)$ for $b\in O$ and $k\in\mathbb{Z}$. Consequently $\int\mathcal T(\Delta_k^bf)\,d\mu_Y=\langle\mathcal T f,T_b^k\mathcal T f\rangle$ for bounded $f$.
- (iii) The $C_j$ commute with each other and with the action of $G$, and $\pi\circ C_j=\pi$.
- (iv) Every function in $L^2(\mu_Y)$ fixed by all $C_j$ has the form $w\circ\pi$ for some $w\in L^2(\mu)$.
- (v) For finitely many bounded functions $f_i$ on $X$ and $\delta>0$ there are widths $\mathbf M$ with $\lvert \Gamma_{A,\mathbf M}(f_i)-\int\mathcal T f_i\,d\mu_Y\rvert<\delta$ for all $i$.

*Proof.* We induct on $r$. For $r=0$ take $Y=X$, $\pi=\mathrm{id}$ and $\mathcal R f=1$.

Let $A=(a,A')$ and let $(Y',\mu')$, $\pi'$, $\mathcal R'$, $\mathcal T'$ and $C'_j$ be given for the list $A'$ and the further list $(a,O)$. Let $\phi:G\to\mathbb{Z}$ satisfy $\phi(a)=1$ and vanish on $A'$ and $O$. Put $Y=Y'\times Y'$ with the joining $\mu_Y=\mu'_{T_a}$, let $g\in G$ act on $Y$ by $T_g\times T_{g-\phi(g)a}$, and put $\pi(y,y')=\pi'(y)$. This action preserves $\mu_Y$ because $T_g$ commutes with $T_a$ and $\Pi_{T_a}T_a=\Pi_{T_a}$.

Set $\mathcal R f(y,y')=\mathcal T'f(y')\cdot\mathcal R'f(y)$. The first factor is fixed by $T_a$, which acts trivially on the second coordinate, and the second factor is a product of invariant functions for $A'$. This gives (i). Elements of $O$ act diagonally, which gives (ii).

Let $C_1=\mathrm{id}\times T_a$ and $C_{j+1}=C'_j\times C'_j$. Property (iii) is immediate, and $C_{j+1}$ preserves $\mu_Y$ because $C'_j$ commutes with $T_a$. For (iv), a function fixed by $C_1$ has the form $w'(y)$ by Lemma 5.2, and if it is fixed by the other $C_j$, then $w'$ is fixed by all $C'_j$.

For (v), note that $\int\mathcal T f\,d\mu_Y=\langle\mathcal T'f,\Pi_{T_a}\mathcal T'f\rangle$. By (ii) for $A'$, this is the limit as $M\to\infty$ of $\mathbb{F}_M\bigl(k\mapsto\int\mathcal T'(\Delta_k^af)\,d\mu'\bigr)$. Choose one $M$ that works up to $\delta/2$ for all $f_i$, and then widths $\mathbf M'$ for $A'$ that work up to $\delta/2$ for the finitely many functions $\Delta_k^af_i$, $\lvert k\rvert<M$. □

### 5.3. The decomposition

Fix the objects of Lemma 5.3 for $A$ and empty $O$. Let $\mathcal A\subset L^2(\mu_Y)$ be the closure of the structured functions and $\mathcal W=\{w\in L^2(\mu):w\circ\pi\in\mathcal A\}$, a closed subspace.

**Lemma 5.4** (compare [19, Lemma 4]). If $f$ is bounded and orthogonal to $\mathcal W$, then $f$ has small box quantity along $A$.

*Proof.* Each $C_j$ preserves the structured functions, since it commutes with the action, and hence preserves $\mathcal A$. Let $F=\Pi_{C_1}\cdots\Pi_{C_r}(\mathcal R f)$. Then $F\in\mathcal A$, and $F$ is fixed by every $C_j$ because each $C_j$ commutes with each projection. By (iv), $F=w\circ\pi$ with $w\in\mathcal W$. As $f\circ\pi$ is fixed by every $C_j$,

$$\int\mathcal T f\,d\mu_Y=\langle f\circ\pi,\mathcal R f\rangle=\langle f\circ\pi,F\rangle=\langle f,w\rangle=0.$$

Now apply (v). □

*Proof of Proposition 5.1.* Suppose $\lvert f\rvert\le C$ and let $\zeta$ be the function $\zeta(x)=\max\{-C,\min\{C,x\}\}$. The space $\mathcal A$ is stable under composition with $\zeta$: for a structured function $h$, the continuous function $\zeta$ is a uniform limit of polynomials on the range of $h$, and $\zeta$ is $1$-Lipschitz. So $\mathcal W$ is stable under $\zeta$ as well. Let $g$ be the orthogonal projection of $f$ onto $\mathcal W$. Pointwise $(f-\zeta\circ g)^2+(g-\zeta\circ g)^2\le(f-g)^2$. Integrating and using $\lVert f-g\rVert\le\lVert f-\zeta\circ g\rVert$, we get $g=\zeta\circ g$, so $g$ is bounded. Take $f_0=f-g$, which has small box quantity by Lemma 5.4, and choose a structured $h$ close to $g\circ\pi$. □

## 6. Proof of Theorem 1.1

We say that two sequences $(U_N)$ and $(U'_N)$ of bounded functions on a system *have a common limit* if $\lVert U_N-U'_{N'}\rVert\to 0$ as $N,N'\to\infty$. By completeness of $L^2$, both sequences then converge in $L^2$ to the same limit. The property is preserved under sums, under multiplication by a fixed bounded function and under approximation: it holds if for every $\varepsilon>0$ there are sequences with a common limit that are eventually within $\varepsilon$ of $U_N$ and of $U'_N$ respectively.

**Proposition 6.1.** Let $b,b':\mathbb N\to\mathbb{Z}$ admit box control. For every system and every family of bounded factors in which $t,s_1,\dots,s_d$ are distinct basis vectors of $G$, the sequences $\mathbb{E}_{n\le N}w(b(n))$ and $\mathbb{E}_{n\le N}w(b'(n))$ have a common limit.

*Proof.* This is Host's scheme [19]. We induct on $d$, for all systems simultaneously. The directions $A=(t,t-s_1,\dots,t-s_d)$ are free: the homomorphism dual to $t$ is the sum of the coordinates at $t,s_1,\dots,s_d$, and that dual to $t-s_i$ is minus the coordinate at $s_i$.

Fix the further factors. The set of bounded $f$ for which the conclusion holds is closed under sums and scalar multiples. Replacing $f$ by $f'$ changes either average by at most $C^d\lVert f-f'\rVert$ in $L^2$, where $C$ bounds the $g_i$, so it suffices to approximate $f$ in $L^2$ by elements of this set.

Given $\varepsilon>0$, apply Proposition 5.1. Pulling back along $\pi$ preserves $L^2$ norms and commutes with forming the averages, so we may work on $Y$. For $f_0\circ\pi$ the two averages have a common limit, because on $X$ both tend to $0$ by box control. It remains to treat a product $h=u_0u_1\cdots u_d$ on $Y$, where $u_0$ is invariant under $T_t$ and $u_i$ under $T_{t-s_i}$. Writing $g_i$ also for $g_i\circ\pi$, we have $T_t^mu_0=u_0$ and $T_t^mu_i=T_{s_i}^mu_i$, so

$$T_t^mh\cdot\prod_{i=1}^dT_{s_i}^mg_i=u_0\prod_{i=1}^dT_{s_i}^m(g_iu_i)\qquad\text{almost everywhere}.$$

If $d=0$ this is constant. If $d\ge 1$, the product on the right is the term of a family with $d-1$ further factors, to which the induction hypothesis applies, and multiplication by $u_0$ is bounded on $L^2$. □

*Proof of Theorem 1.1.* Replace each $f_i$ by a bounded measurable representative; this changes the averages only on a null set. Writing each $f_i$ in terms of its real and imaginary parts expands both averages into the same combination of $2^\ell$ averages of real functions, so we may assume that the $f_i$ are real and bounded by some $C$.

Let $G$ act on $X$ by sending $e_i$ to $T_i$ for $i\le\ell$ and to the identity otherwise. Consider the space $\Omega=(\mathbb R^\ell)^G$ with the shift action $(T_gy)(g')=y(g+g')$, and the map $\Psi:X\to\Omega$ given by $\Psi(x)(g)=(f_i(T_gx))_{i\le\ell}$. Then $\Omega$ with the image measure $\Psi_*\mu$ is a standard Borel system and $\Psi$ intertwines the actions. Let $\tilde f_i(y)$ be the $i$-th coordinate of $y(0)$, truncated to $[-C,C]$. The averages formed from the $\tilde f_i$ along $e_1,\dots,e_\ell$ pull back under $\Psi$ to the averages on $X$.

By Propositions 2.3, 4.6 and 6.1, the two sequences of averages on $\Omega$ have a common limit. Hence they converge in $L^2$ to the same limit. Pulling back along $\Psi$ and passing to complex values is continuous on $L^2$, so the same holds on $X$. □

## Appendix A. Correspondence with the Lean formalization

The Lean formalization is available at the commit cited in [27], and a copy of its Lean sources accompanies this paper as ancillary files under `anc/lean`. It uses Lean v4.37.1 and Mathlib at commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, and consists of 6,184 lines. Mathlib is the only library it uses. The file `Challenge.lean` contains the definition of the average (1.1) and the statement of Theorem 1.1, and imports only Mathlib. The proof is in `Solution.lean` and in the modules under `SparseCorners`. The tool `lake comparator` checks that the proof establishes the stated theorem and depends on no axioms other than `propext`, `Quot.sound` and `Classical.choice`. This check was run on 31 December 2026 with the option `--paranoid`, which replays the proof through the independent kernels bundled with Lean. The module `Sanity` contains further checks on the definitions, for instance that the natural-number floor agrees with the integer floor and that the average depends only on the classes of the functions modulo null sets. It is built with the project and lies outside the comparison.

Table 1 lists, for each numbered statement and equation of Sections 2–6 and for the main theorem, the Lean declarations that express or prove it. The declarations `multipleAverage` and `tendsto_sparse_average` lie in the namespace `SparseCorners`. The others lie in `SparseCorners.Core` for the files Basic, Linear and Reduction, in `SparseCorners.Control` for ExponentialSums and Tree, and in `SparseCorners.Decomp` for Joining and Decomposition. All files except `Solution.lean` lie in the directory `SparseCorners`. The ancillary file `anc/correspondence.csv` gives the full names and line numbers and also covers unnumbered definitions and steps. In that file, *direct* means that the declaration states the same fact, *weakening* that the paper states less than the declaration, *composition* that the fact follows from the listed declarations by elementary steps and *cited* that it is a comparison with the literature.

The formal statements and proofs differ from those in the text in the following respects.

*The main statement.* In Lean the transformations are measurable equivalences that preserve $\mu$ and commute at every point. The exponent is the natural-number floor of the real power $n^c$, which agrees with $\lfloor n^c\rfloor$ for $n\ge 0$. The conclusion asserts the existence of one function in $L^2(\mu)$ to which both averages converge.

*Encoding.* The group $G$ is the group of finitely supported maps from the natural numbers to $\mathbb{Z}$, indexed from $0$. Families of factors, directions and widths are lists, and the distinguished factor is the one attached to the first transformation. Lean works throughout with the square of the $L^2$ norm. Inequalities such as $\lvert J\rvert\ge 16M/\varepsilon$ are often written there in multiplied form, $16M\le\varepsilon\lvert J\rvert$.

*Box control.* Box control is the property `ControlC`, and (2.4) is the hypothesis of `controlC_of_affine`, which both control proofs use. The two parts of Proposition 2.3 are `linear_affine` and `linear`.

*Second derivative test.* The statement of Lemma 3.1 is that of `second_deriv`. The proof given here groups the indices. The formal proof instead performs one summation by parts over the whole range, with the coefficient evaluated at the fractional part of $\delta_n$ clamped to $[\rho,1-\rho]$. Two potential functions, `pot` and `cnt`, bound the variation of this coefficient and the number of indices near the integers.

*Selected sums and curvature.* In `selected_sum` and in the structure `Node` the selection rule is defined on all maps from the natural numbers to $\mathbb{Z}$, with the coordinates outside the given index set fixed at $0$. The bound (4.2) is proved in `exp_sum` for any real sequence whose second differences lie in $[\lambda,4\lambda]$.

*Transfer and differencing.* In `form_nonneg` the length $L$ is chosen explicitly. In `transfer`, `interval_transfer` and `tree_aux` the box quantity appears in its unfolded form. The proof of `vdc` shifts all indices by $R\sigma$, where the text uses negative indices.

*Nodes.* Inside a node Lean counts indices from the left endpoint. The child in `exists_child` is specified by an identity between sums, and `node_step` allows any $R\ge 1$.

*Decomposition.* The mean ergodic theorem is taken from Mathlib for contractions of $L^2$, and the joining is built with Mathlib's conditional expectation kernel. In the structure `Cube` the complementary transformations are indexed by all elements of $G$, and property (iv) uses those indexed by the entries of $A$. The routine verifications concerning $L^2$ classes, the algebra of structured functions and clamping are in the files Joining and Decomposition.

*Induction.* The declaration `conv_all` takes the statement of Proposition 5.1 as a hypothesis, which `ext` supplies, and the approximation step is carried out for one fixed $\varepsilon$ at a time. The formal proof of Theorem 1.1 handles the passage between pointwise functions and $L^2$ classes explicitly.

The discussion of other work in the introduction and the comparison with Host's box seminorm after Definition 2.1 rest on the cited literature and are not used in the proof of Theorem 1.1.

**Table 1.** Numbered statements and equations and the corresponding Lean declarations.

| Paper | Lean declarations | Files |
|---|---|---|
| (1.1) | `multipleAverage` | Defs |
| Theorem 1.1 | `tendsto_sparse_average`, `main` | Solution, Reduction |
| (2.1) | `ip_le_young` | Basic |
| Definition 2.1 | `box`, `Small`, `Widths` | Basic |
| (2.2) | `box_single` | Basic |
| Lemma 2.2 | `ip_term`, `dirs_cons`, `next` | Basic |
| (2.3) | `ControlC` | Basic |
| (2.4) | `controlC_of_affine` | Linear |
| Proposition 2.3 | `linear_affine`, `linear` | Linear |
| (3.1) | `norm_geom_le` | ExponentialSums |
| Lemma 3.1 | `second_deriv` | ExponentialSums |
| Lemma 3.2 | `selected_sum`, `SumBound` | ExponentialSums |
| Lemma 3.3 | `form_nonneg` | Tree |
| Lemma 3.4 | `transfer`, `interval_transfer` | Tree |
| Lemma 3.5 | `tree_aux` | Tree |
| Lemma 3.6 | `vdc` | Tree |
| Lemma 4.1 | `curvOn_rpow`, `lam_small`, `lam_mul_large` | ExponentialSums |
| (4.1) | `rl_growth` | Tree |
| (4.2) | `sbound`, `exp_sum` | ExponentialSums |
| Definition 4.2 | `Node`, `Valid` | Tree |
| Proposition 4.3 | `node_ctl`, `node_step`, `step_ctl` | Tree |
| Lemma 4.4 | `leaf_ctl`, `sumBound_curve` | Tree, ExponentialSums |
| Lemma 4.5 | `shift_bound`, `CtlAt` | Tree |
| Proposition 4.6 | `sparse`, `psum_bound` | Tree |
| Proposition 5.1 | `ExtC`, `ext` | Basic, Decomposition |
| Lemma 5.2 | `exists_fst` | Joining |
| Lemma 5.3 | `Cube`, `nonempty_cube`, `Cube.integral_T_dif` | Decomposition |
| Lemma 5.4 | `Cube.small_of_orth`, `Cube.Q` | Decomposition |
| Proposition 6.1 | `conv_all`, `ext` | Reduction, Decomposition |

## Statement on the use of AI

This work was produced by AI agents in a multi-agent proof search set up by the submitter, who is responsible for its publication. No human mathematical contribution is claimed. Dates below are in US Eastern time.

*Discovery and proof.* On the morning of 31 December 2026 an agent running on Grok, while exploring another topic, came upon this question. It first found a proof for two transformations, based on grouping by exact integer lags and one fixed Fejér majorant, and then extended it to any number of transformations. Both informal proofs were written that morning. The agent's notes cite the preprints [7, 8, 15, 22], discuss the obstruction described in [15, Section 3.4], and record that these works were used only for context. No log of the agent's commands was kept, so the record does not show exactly when each work was read. The notes also mention that the agent saw a conditional reduction of the problem in Lean posted on 30 December 2026 to the public project Left to Solve, whose only proved step passes to an orbit model, and an issue in the public repository We-Solve reporting the question as open. A second agent running on Grok, which coordinated the team, commented on an earlier plan of the first agent and, after reading the proof for two transformations, proposed trying three transformations by summing over a long range of shifts. The first agent set that proposal aside and used fixed shifts on separated scales. The coordinating agent also made two small corrections to the informal draft. The preprint [18] is dated 1 January 2027, after the proof and its formalization were complete.

*Formalization.* On 31 December 2026 a team of three agents running on Grok formalized Theorem 1.1 in Lean 4 with Mathlib. One wrote the control of the linear averages, the induction, the reduction and the assembly, one the decomposition, and one the control of the averages along $\lfloor n^c\rfloor$. They adapted the argument to a finite box quantity, replacing the spectral theorem by a positivity argument and Host's magic extension by an approximate decomposition. On the same day another agent running on Grok moved the proof from Lean v4.36.0 to v4.37.1, replaced one step that relied on the TauCeti library by a direct argument, arranged the proof in modules, and wrote the documentation of the repository.

*Literature search.* AI agents searched the literature on 31 December 2026 in two broad searches with 279 and 258 queries and a final refresh with 27 queries. The search covered arXiv, Semantic Scholar, zbMATH, Crossref, DataCite, Zenodo, Hexagon, the Palomar registry, HAL, other preprint servers, MathOverflow, collections of open problems, public repositories of proofs, GitHub and homepages of authors working on the subject. It included other names for the subject, such as Hardy corners, Piatetski–Shapiro sequences and tempered functions. A further refresh on the afternoon of 1 January 2027 covered arXiv, GitHub, Hexagon, Zenodo, Diderot, HAL, other preprint servers, citation indexes and author homepages. Its only relevant new item was [18], whose proofs were not verified step by step. Google Scholar was unavailable, and some citation lists were replaced by other indexes. The slides accompanying [22] could not be read. Works with an arXiv version were read in that version, [2, 5] in the authors' preprints, and [3, 4] are known to us only through later accounts. The search cannot exclude unpublished work.

*Review.* The coordinating agent and two further AI reviewers read the informal proof, and five AI auditors examined it. For the formalization, separate AI reviewers checked fidelity to the sources and novelty. Five further AI agents, independent of those that wrote the proof, each examined one of fidelity, vacuity, soundness, generality and style, and all accepted the proof in its form before the move to Lean v4.37.1. Two more AI agents checked the repository. No human expert has reviewed this work.

*Writing.* An agent running on Grok wrote this paper from the Lean proof and the earlier informal account, and checked the statements against the formalization.

## References

1. T. Austin, *On the norm convergence of non-conventional ergodic averages*, Ergodic Theory Dynam. Systems **30** (2010), 321–338; [arXiv:0805.0320v3](https://arxiv.org/abs/0805.0320v3).
2. V. Bergelson and I. J. Håland Knutson, *Weak mixing implies weak mixing of higher orders along tempered functions*, Ergodic Theory Dynam. Systems **29** (2009), 1375–1416; [doi:10.1017/S0143385708000862](https://doi.org/10.1017/S0143385708000862).
3. M. Boshernitzan, *Uniform distribution and Hardy fields*, J. Anal. Math. **62** (1994), 225–240; [doi:10.1007/BF02835955](https://doi.org/10.1007/BF02835955).
4. M. Boshernitzan, R. L. Jones, and M. Wierdl, *Integer and fractional parts of good averaging sequences in ergodic theory*, Convergence in ergodic theory and probability (V. Bergelson, P. March, and J. Rosenblatt, eds.), Ohio State Univ. Math. Res. Inst. Publ., vol. 5, de Gruyter, Berlin, 1996, pp. 117–132; [doi:10.1515/9783110889383.117](https://doi.org/10.1515/9783110889383.117).
5. M. Boshernitzan, G. Kolesnik, A. Quas, and M. Wierdl, *Ergodic averaging sequences*, J. Anal. Math. **95** (2005), 63–103; [doi:10.1007/BF02791497](https://doi.org/10.1007/BF02791497).
6. J.-P. Conze and E. Lesigne, *Théorèmes ergodiques pour des mesures diagonales*, Bull. Soc. Math. France **112** (1984), 143–175; [doi:10.24033/bsmf.2003](https://doi.org/10.24033/bsmf.2003).
7. L. Daskalakis, *Ergodic theorems for bilinear averages, Roth's theorem and corners along fractional powers*, preprint, 2025, [arXiv:2504.18307v1](https://arxiv.org/abs/2504.18307v1).
8. S. Donoso, A. Koutsogiannis, B. Kuca, W. Sun, and K. Tsinas, *Seminorm estimates and joint ergodicity for pairwise independent Hardy sequences*, preprint, 2024, [arXiv:2410.15130v3](https://arxiv.org/abs/2410.15130v3).
9. S. Donoso, A. Koutsogiannis, B. Kuca, W. Sun, and K. Tsinas, *Resolving the joint ergodicity problem for Hardy sequences*, preprint, 2025, [arXiv:2506.20459v2](https://arxiv.org/abs/2506.20459v2).
10. S. Donoso, A. Koutsogiannis, and W. Sun, *Joint ergodicity for functions of polynomial growth*, Israel J. Math. **268** (2025), 315–363; [arXiv:2301.06911v2](https://arxiv.org/abs/2301.06911v2).
11. F. van Doorn, P. Durcik, J. Roos, L. Slavíková, and C. Thiele, *A blueprint for the formalization of norm-variation of multiple ergodic averages for commuting transformations*, preprint, 2026, [arXiv:2608.27321v1](https://arxiv.org/abs/2608.27321v1).
12. N. Frantzikinakis, *Multiple recurrence and convergence for Hardy sequences of polynomial growth*, J. Anal. Math. **112** (2010), 79–135; [arXiv:0903.0042v6](https://arxiv.org/abs/0903.0042v6).
13. N. Frantzikinakis, *A multidimensional Szemerédi theorem for Hardy sequences of different growth*, Trans. Amer. Math. Soc. **367** (2015), 5653–5692; [arXiv:1202.4784v1](https://arxiv.org/abs/1202.4784v1).
14. N. Frantzikinakis, *Some open problems on multiple ergodic averages*, Bull. Hellenic Math. Soc. **60** (2016), 41–90; [arXiv:1103.3808v3](https://arxiv.org/abs/1103.3808v3).
15. N. Frantzikinakis and B. Kuca, *Ergodic averages for sparse corners*, preprint, 2025, [arXiv:2510.27627v4](https://arxiv.org/abs/2510.27627v4).
16. N. Frantzikinakis, E. Lesigne, and M. Wierdl, *Random sequences and pointwise convergence of multiple ergodic averages*, Indiana Univ. Math. J. **61** (2012), 585–617; [arXiv:1012.1130v3](https://arxiv.org/abs/1012.1130v3).
17. H. Furstenberg and Y. Katznelson, *An ergodic Szemerédi theorem for commuting transformations*, J. Anal. Math. **34** (1978), 275–291; [doi:10.1007/BF02790016](https://doi.org/10.1007/BF02790016).
18. D. Goel, *Martingale peeling reduces non-algebraic and indicable amenable multiple ergodic averages pointwise to the Pinsker factor*, preprint, version 1, 1 January 2027, [doi:10.5281/zenodo.25861468](https://doi.org/10.5281/zenodo.25861468).
19. B. Host, *Ergodic seminorms for commuting transformations and applications*, Studia Math. **195** (2009), 31–49; [arXiv:0811.3703v1](https://arxiv.org/abs/0811.3703v1).
20. A. Koutsogiannis, *Multiple ergodic averages for tempered functions*, Discrete Contin. Dyn. Syst. **41** (2021), 1177–1205; [arXiv:2005.04294v2](https://arxiv.org/abs/2005.04294v2).
21. A. Koutsogiannis and K. Tsinas, *Ergodic averages for sparse sequences along primes*, J. Mod. Dyn. **22** (2026), 1–71; [arXiv:2309.04939v1](https://arxiv.org/abs/2309.04939v1).
22. B. Kuca, *Joint ergodicity – 40 years on*, preprint, 2026, [arXiv:2603.18974v1](https://arxiv.org/abs/2603.18974v1).
23. L. Kuipers and H. Niederreiter, *Uniform distribution of sequences*, Wiley-Interscience, New York, 1974.
24. E. Lesigne, *On the sequence of integer parts of a good sequence for the ergodic theorem*, Comment. Math. Univ. Carolin. **36** (1995), 737–743; <https://dml.cz/handle/10338.dmlcz/118801>.
25. D. J. Rudolph and B. Weiss, *Entropy and mixing for amenable group actions*, Ann. of Math. (2) **151** (2000), 1119–1150; [arXiv:math/0005304v1](https://arxiv.org/abs/math/0005304v1).
26. T. Tao, *Norm convergence of multiple ergodic averages for commuting transformations*, Ergodic Theory Dynam. Systems **28** (2008), 657–688; [arXiv:0707.1117v3](https://arxiv.org/abs/0707.1117v3).
27. *Norm convergence of multiple ergodic averages along $\lfloor n^c\rfloor$ for commuting transformations, $1<c<2$*, Lean 4 formalization, 2026, <https://github.com/ProjectBarks/proofs/tree/284e8b7eb0dce0f0231e5b528902b42fb3d2939f>.
