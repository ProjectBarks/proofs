# A logarithmic upper bound for critical first-passage percolation in dimensions two and higher

Brandon Barker, <https://brandonbarker.me/proofs/>

## Abstract

Consider a finite directed or undirected multigraph whose edges carry independent weights, either all Bernoulli, with value $0$ of positive probability and value $1$ otherwise, or all Poisson. Let $T$ be the passage time between two sets of vertices joined by some walk and let $g=\mathbb{P}(T=0)>0$. We prove that $\mathbb{E} T\le -\log g$, and that $\mathbb{E} z^T\ge g^{1-z}$ for $0<z<1$ and $\mathbb{E} z^T\le g^{1-z}$ for $z>1$. The proof explores the graph in layers of equal passage time and controls the generating function with a potential depending on two connection probabilities. We apply this to critical Bernoulli first-passage percolation on $\mathbb{Z}^d$, where each edge has passage time $0$ with probability $p_c$ and $1$ otherwise. Let $T_n$ be the passage time from the origin to the boundary of $[-n,n]^d$ and let $\pi(n)=\mathbb{P}(T_n=0)$. For every $d\ge 2$ there is a constant $C$ such that $\mathbb{E} T_n\le -\log\pi(n)\le \frac{d-1}{2}\log n+C$ for all $n\ge 2$. We also obtain a logarithmic upper bound on the expected passage time from the origin to a given vertex, and almost sure versions of both bounds. Both theorems have been formalized in Lean. For $d=3$, Auffinger, Damron and Hanson asked whether $\mathbb{E} T_n$ is of order $\log n$. A conditional argument of Damböck, combined with percolation estimates in a preprint of Guo, Li and Zeng that appeared after our proof was found, gives matching upper and lower bounds there, and a logarithmic upper bound for the passage time to a given vertex also follows from these works.

*2020 Mathematics Subject Classification.* Primary 60K35; Secondary 82B43.

*Key words and phrases.* First-passage percolation, critical percolation, one-arm probability, shortest paths, formal verification.

## 1. Introduction

### 1.1. Background

In first-passage percolation, introduced by Hammersley and Welsh [26], the nearest-neighbor edges of $\mathbb{Z}^d$ carry independent and identically distributed nonnegative weights $t_e$. The passage time $T(x,y)$ between two vertices is the infimum, over all paths from $x$ to $y$, of the sum of the weights along the path, and $T(x,A)$ for a set $A$ of vertices is defined in the same way. Let $p_c=p_c(d)$ be the critical probability of bond percolation on $\mathbb{Z}^d$. Kesten [30, Theorem 6.1] showed that the time constant $\lim_{n\to\infty}T(0,ne_1)/n$, where $e_1$ is the first coordinate vector, vanishes if and only if $\mathbb{P}(t_e=0)\ge p_c$ (see [2, Theorem 2.5]). Thus $T(0,x)$ grows linearly in the length of $x$ when $\mathbb{P}(t_e=0)<p_c$ and sublinearly otherwise.

The critical case $\mathbb{P}(t_e=0)=p_c$ is well understood in two dimensions. For the Bernoulli law $\mathbb{P}(t_e=0)=p_c=1-\mathbb{P}(t_e=1)$, Chayes, Chayes and Durrett [11, Theorem 3.3] proved that the expected passage time to distance $n$ is of order $\log n$ (see [2, p. 70]). Kesten and Zhang [34] proved a central limit theorem for critical laws whose positive weights are bounded away from zero (see [2, Theorem 3.45]), and Damron, Lam and Wang [15, Theorems 1.2 and 1.5] determined the order of the mean and the variance for general critical laws under mild moment assumptions. Recent work on planar lattices includes [38, 37].

Much less is known in higher dimensions. Chayes [12, Theorem B] proved, by an argument valid for every $d\ge 2$, that in the critical Bernoulli case $T(0,ne_1)/n^{\varepsilon}\to 0$ almost surely for every $\varepsilon>0$. His main result [12, Theorem A] bounds the time constant just below $p_c$ by a constant times $\xi(p)^{-(1-\varepsilon)}$, where $\xi(p)$ is the correlation length. Kesten [32, Remark 3] noted that the argument can be sharpened. According to [15, Section 1.3], this gives $T(0,ne_1)\le \exp(C\sqrt{\log n})$ for large $n$ almost surely. In 2002 Kesten [33, Open problem 6] asked for an improved bound on the least number of closed vertices on a path from the origin to a given vertex, and for a limit theorem for this number, in dimension $d\ge 3$. He discussed the same quantity for bond percolation. Auffinger, Damron and Hanson [2, p. 69] described the bounds of Chayes and Kesten as the extent of knowledge on the critical case in general. For $d=3$ and $\mathbb{P}(t_e=0)=p_c=1-\mathbb{P}(t_e=1)$, they asked whether $\mathbb{E} T(0,\partial B(n))\asymp\log n$ [2, Question 19], where $B(n)$ is the box of radius $n$ around the origin. Bhamidi, Durrett and Huang [7, Section 1] describe such questions in $d>2$ as difficult open problems.

Our main result is an inequality on arbitrary finite graphs with independent Bernoulli or Poisson edge weights: the expected passage time is at most $-\log g$, where $g$ is the probability that the passage time vanishes, and the generating function and the tail obey bounds of Poisson type (Theorem 1.2). On $\mathbb{Z}^d$ this yields $\mathbb{E} T(0,\partial B(n))=O(\log n)$ in every dimension $d\ge 2$, with coefficient $(d-1)/2$, and a logarithmic upper bound on $T(0,x)$ (Theorem 1.1). The latter improves the bound in Kesten's problem for bond percolation. Our method gives no lower bound and no limit theorem.

For $d=3$, other recent work answers the question of Auffinger, Damron and Hanson by a separate route. In December 2026 Damböck [13] derived $\mathbb{E} T(0,\partial B(n))\asymp\log n$ from hypotheses on critical percolation. A preprint of Guo, Li and Zeng [23, Theorem 1.1], submitted after our proof was found, establishes these hypotheses, using an estimate proved in their companion manuscript [24, Theorem 0.2]. Together these works give logarithmic upper and lower bounds in mean and almost surely, with an exponential upper tail, and a short deduction from the same ingredients gives a logarithmic upper bound on $T(0,x)$. Section 1.5 gives the details. Compared with that route, our argument applies in every $d\ge 2$, including $d\ge 4$, and rests on an inequality for general graphs. For $d=3$ it adds the comparison with $-\log\pi(n)$, the explicit coefficient $1$ and the Poisson tail. It needs only the connection probability at the scale in question, and the proof is self-contained.

### 1.2. The lattice result

Let $d\ge 2$. Two vertices of $\mathbb{Z}^d$ are neighbors if their $\ell^1$ distance is one. For $p\in[0,1]$, let $\mathbb{P}_p$ be the law under which each nearest-neighbor edge is independently open with probability $p$ and closed otherwise. Open edges have weight $0$ and closed edges have weight $1$. For a nonempty set $A\subseteq\mathbb{Z}^d$, the passage time $T(0,A)$ is the least number of closed edges on a finite nearest-neighbor walk from the origin to $A$. We write $x\longleftrightarrow y$ if an open path joins $x$ and $y$, and $\theta(p)$ for the probability under $\mathbb{P}_p$ that infinitely many vertices are joined to the origin by open paths. The critical probability is

$$p_c=\inf\{p\in[0,1]:\theta(p)>0\}\,.$$

From now on, unless stated otherwise, $\mathbb{P}=\mathbb{P}_{p_c}$ and $\mathbb{E}$ is the corresponding expectation.

Write $\lVert x\rVert_\infty=\max_i\lvert x_i\rvert$, $B(n)=\{x\in\mathbb{Z}^d:\lVert x\rVert_\infty\le n\}$ and $\partial B(n)=\{x\in\mathbb{Z}^d:\lVert x\rVert_\infty=n\}$. Put $T_n=T(0,\partial B(n))$ and $T(0,x)=T(0,\{x\})$, and let

$$\pi(n)=\mathbb{P}(T_n=0),\qquad \tau(x)=\mathbb{P}(T(0,x)=0)$$

be the one-arm probability and the two-point function at criticality. All logarithms are natural. For $\mu\ge 0$ and a real number $k>\mu$, put

$$\Phi_\mu(k)=e^{-\mu}\Bigl(\frac{e\mu}{k}\Bigr)^k\,, \tag{1.1}$$

with the convention $\Phi_0(k)=0$. This is the expression in the usual Chernoff bound for the probability that a Poisson variable of mean $\mu$ is at least $k$.

**Theorem 1.1.** Let $d\ge 2$. Then $0<p_c<1$, and there are constants $C$ and $C'$, depending only on $d$, with the following properties.

- (a) For every integer $n\ge 2$, $\pi(n)>0$ and

  $$\mathbb{E} T_n\le -\log\pi(n)\le \frac{d-1}{2}\log n+C\,.$$

- (b) For every integer $n\ge 2$ and every real $k>\mu_n$, where $\mu_n=-\log\pi(n)$, one has $\mathbb{P}(T_n\ge k)\le\Phi_{\mu_n}(k)$.

- (c) The quantity

  $$\Lambda=\limsup_{n\to\infty}\frac{-\log\pi(n)}{\log n}$$

  is finite and satisfies $\Lambda\le (d-1)/2$. For each real $L\ge\Lambda$ and each $\varepsilon>0$, almost surely $T_n\le (L+\varepsilon)\log n$ for all sufficiently large $n$.

- (d) For every integer $n\ge 2$ and every $x\in\partial B(n)$, $\tau(x)>0$ and

  $$\mathbb{E} T(0,x)\le -\log\tau(x)\le C\log n\,.$$

  Moreover, $\mathbb{P}(T(0,x)\ge k)\le\Phi_\mu(k)$ for every real $k>\mu$, where $\mu=-\log\tau(x)$.

- (e) Almost surely, $T(0,x)\le C'\log\lVert x\rVert_\infty$ for all but finitely many $x\in\mathbb{Z}^d$.

All expectations above are finite.

For $d=3$, part (a) reads $\mathbb{E} T_n\le\log n+C$, and for each $\varepsilon>0$ part (c) with $L=1$ shows that almost surely $T_n\le(1+\varepsilon)\log n$ eventually. Part (e) implies the theorem of Chayes recalled above. For $d=2$ the order $\log n$ was known from [11, Theorem 3.3]. For $d=3$, logarithmic upper bounds in mean and almost surely, with unspecified constants and exponential tails, also follow from [13, 23]; see Section 1.5.

The inequality $-\log\pi(n)\le((d-1)/2)\log n+C$ is the classical lower bound $\pi(n)\ge c\,n^{-(d-1)/2}$. Grimmett, Holroyd and Kozma [20, after (4.5)] note that an argument of the kind used by Kesten [31, Section 5] on $\mathbb{Z}^2$ extends to give this bound for $d\ge 2$. As Feng [17, Section 5] shows, it also follows from an observation of Hammersley [25, Theorems 1 and 2]. The contribution of Theorem 1.1 is the comparison of passage times with $-\log\pi(n)$ and $-\log\tau(x)$. Any stronger lower bound on $\pi(n)$ improves the coefficient. For instance, the bound $\pi(n)\ge c\,n^{-d/3}$ claimed in the preprint [22, Theorem 0.1] would give $\mathbb{E} T_n\le (d/3)\log n+C$ and $\Lambda\le d/3$, which is smaller than $(d-1)/2$ when $d\ge 4$. For $d=3$, the bound $\pi(n)\ge c\,n^{-1+\varepsilon_0}$ with some $\varepsilon_0>0$ from [24, Theorem 0.1] gives $\mathbb{E} T_n\le (1-\varepsilon_0)\log n+C$. The proof assumes nothing about the value of $\theta(p_c)$.

### 1.3. An inequality on finite graphs

Let $G=(V,E)$ be a finite multigraph, which may have loops and parallel edges. Either every edge is directed, or every edge is undirected. A weighting assigns an integer $w(e)\ge 0$ to each edge $e$. For $S,A\subseteq V$, the passage time $T=T_w(S,A)$ is the least total weight of a finite walk from a vertex of $S$ to a vertex of $A$, respecting directions if $G$ is directed. Walks of length zero are allowed, so $T=0$ if $S\cap A\neq\emptyset$.

We consider two models of independent random weights. In the *Bernoulli model*, $w(e)=0$ with probability $p_e\in(0,1]$ and $w(e)=1$ otherwise. In the *Poisson model*, $w(e)$ is a Poisson random variable with mean $\lambda_e\ge 0$. In both models the parameters may depend on the edge.

**Theorem 1.2.** Let $G$ be a finite directed or undirected multigraph, let $S,A\subseteq V$ be such that some walk joins $S$ to $A$, and let the weights follow the Bernoulli model or the Poisson model. Put $T=T_w(S,A)$, $g=\mathbb{P}(T=0)$ and $\mu=-\log g$, and suppose $g>0$. Then the following hold.

- (i) $\mathbb{E} T\le\mu$.
- (ii) $\mathbb{E} z^T\ge g^{1-z}$ for $0<z<1$, and $\mathbb{E} z^T\le g^{1-z}$ for $z>1$.
- (iii) $\mathbb{P}(T\ge k)\le\Phi_\mu(k)$ for every real $k>\mu$.

All expectations above are finite.

The hypothesis $g>0$ is taken from the formal statement. Under the other hypotheses it always holds, because every edge has weight zero with positive probability.

Since $g^{1-z}=e^{(z-1)\mu}$, the right side of (ii) is the generating function of a Poisson variable of mean $\mu$, which vanishes with the same probability as $T$. Parts (i) and (iii) follow from (ii).

**Example 1.3.** Consider the Bernoulli model with $p_e=1/2$ for every edge. If $G$ consists of a single edge joining $S$ to $A$, then $g=1/2$ and $\mathbb{E} T=1/2< \log 2\approx 0.693$. If $G$ consists of two parallel edges, then $g=3/4$ and $\mathbb{E} T=1/4< \log(4/3)\approx 0.288$.

### 1.4. Outline of the proof

We first work with weights in $\{0,1\}$, calling edges of weight $0$ open and the others closed, and explore the graph in layers. Starting from a set $K$, reveal the set $R$ of vertices reachable from $K$ along open edges. If $R$ misses $A$, every edge leaving $R$ is closed, and the passage time from $K$ exceeds by one the passage time from $R$ together with its outer boundary. The edges beyond this boundary have not been examined.

The set from which the next layer starts is random and is determined by the edges that stopped the current layer. A bound on the next layer must therefore be compatible with the way the current layer failed. To achieve this we reveal the edges one at a time and keep track of two probabilities: the probability $a$ that the current layer still reaches $A$, given the edges already found closed, and the probability $b$ that a fresh start from the explored set $K$ reaches $A$ at cost zero. For fixed $z>0$ with $z\neq 1$ we compare the generating function with the potential

$$\Psi_z(a,b)=z\,b^{1-z}+(1-z)\,a\,b^{-z}\,.$$

This function equals $b^{1-z}$ when $a=b$ and $z\,b^{1-z}$ when $a=0$, so it interpolates linearly in $a$ between the desired bound at the start of a layer and the same bound multiplied by $z$, which accounts for one closed edge. Because the dependence on $a$ is linear, the change in $a$ caused by revealing an edge averages out. The only remaining change comes from the increase of $b$ when the edge is open. The derivative of $\Psi_z$ in $b$ vanishes at $b=a$, and if the edge is closed with probability $q$, this change moves the potential in the unfavorable direction by a relative amount of at most order $q^2$.

To remove this error we replace each edge by a chain of $N$ edges, each closed with probability at most of order $1/N$. The total error is then at most of order $1/N$. The number of closed edges in a chain is binomial, which gives the Poisson model in the limit $N\to\infty$, and replacing each positive count by $1$ gives the Bernoulli model.

On the lattice we apply the inequality inside large boxes and pass to the limit. We then combine it with lower bounds on $\pi(n)$ and $\tau(x)$, which we prove from Hammersley's observation that at $p_c$ the cluster of the origin inside a box has, on average, at least one open edge leaving the box. The almost sure bounds follow from the exponential moment bound and the Borel–Cantelli lemma.

### 1.5. Related work

**Lower bounds and conditional results.** For sufficiently large $d$, Zhang [40] proved a lower bound of order $\log\log n$ on the expected passage time, which [36, Section 4] reports as $\mathbb{E} T_n\ge C\log\log n$. Auffinger, Damron and Hanson [2, p. 71] noted that for large $d$ it is conceivable that $T_n\ll\log n$. In a seminar talk in 2020, joint with Addario-Berry [1], Hanson [27] announced results for $d>6$ under the assumption that $\tau(x)$ is of order $\lVert x\rVert_\infty^{2-d}$. For critical laws whose positive weights have infimum $\delta>0$, he stated that almost surely $T_n/\log_2\log_2 n$ converges to $\delta$ for $d\ge 8$ and to $3\delta/2$ for $d=7$. We are not aware of a written account. Zhang's lower bound and this announcement suggest that in high dimensions the bound of Theorem 1.1 is far from the true order. Two partial results for $d=3$ were posted in December 2026 in the collection Physics Commons. Kuang [35] derived an almost sure lower bound on $T_n$ of order $\log\log n$ from the polynomial upper bound on $\pi(n)$ obtained by Feng in the preprint [17, Theorem 1]. Damböck [13] derived a logarithmic upper bound on $T_n$ under the hypothesis that $\pi(s)/\pi(r)\le C(r/s)^{\alpha}$ for some $\alpha<1$ and all $1\le s\le r$. Under the additional hypothesis $\sum_{x\in B(r)}\tau(x)\ge c\,r^3\pi(r)^2$, he obtained $\mathbb{E} T_n\asymp\log n$ and almost sure bounds in both directions. His lower bound needs only that $\mathbb{P}(B(r)\longleftrightarrow\partial B(Mr))$ is bounded away from $1$ for some fixed $M$ [13, Section 2 of `passage.md`].

**Recent estimates in three dimensions.** In a preprint submitted on 31 December 2026, Guo, Li and Zeng [23, Theorem 1.1] show that for $d=3$ there are $0<\kappa\le\alpha<1$ such that for $1\le r\le R$ the ratio $\pi(R)/\pi(r)$ and the probability $\mathbb{P}(B(r)\longleftrightarrow\partial B(R))$ are comparable and lie between $c(r/R)^\alpha$ and $C(r/R)^\kappa$, and that $\tau(x)\asymp\pi(n)^2$ for $x\in\partial B(n)$ and $\sum_{x\in B(n)}\tau(x)\asymp n^3\pi(n)^2$. These estimates supply both hypotheses of [13] and the condition used for its lower bound. Combining the two works gives, for $d=3$, $\mathbb{E} T_n\asymp\log n$, the tail bound $\mathbb{P}(T_n>C\log n+u)\le Ce^{-cu}$ and almost sure bounds $c\log n\le T_n\le C\log n$ for large $n$ [13, (6) of `paths.md` and Section 2 of `passage.md`]. This answers the question of Auffinger, Damron and Hanson affirmatively. Neither work states the combination, and [23, 24] do not discuss passage times.

The proof of [23, Theorem 1.1] first treats certain record radii and passes to all radii with an estimate on $\mathbb{P}(B(r)\longleftrightarrow\partial B(R))$, quoted as [23, Theorem A] from the companion manuscript [24, Theorem 0.2]. That manuscript, a preliminary version that [23] cites under another title, proves the estimate by contradiction, so the exponent $\alpha$ has no explicit value. All logarithmic bounds obtained from the combination depend on this estimate. The argument of [13] needs a relative bound on $\pi(s)/\pi(r)$ with exponent less than $1$. We know of no such bound for $d\ge 4$, and the estimates for $4\le d\le 6$ in [24, Remark 6.1] do not provide one.

**Point-to-point times in three dimensions.** Neither [13] nor [23] treats $T(0,x)$, but for $d=3$ a logarithmic upper bound follows readily from their estimates. We sketch the deduction. Let $A_j$ be the set of vertices $y$ with $T(0,y)\le j$, let $\lVert x\rVert_\infty=n$ be large, and reveal $A_j$ for increasing $j$ until it meets $\partial B(\lfloor n/4\rfloor)$. Suppose that $A_j$ meets $x+B(r)$ at a vertex $v$ and misses $Y=x+B(\lfloor r/2\rfloor)$, starting with $r=n$. Choose a path $\sigma$ in $A_j$ from $v$ to $v+\partial B(\lfloor r/4\rfloor)$ and mark its first vertex at each distance from $v$. Every $y\in Y$ is within distance $2r$ of every mark, so [23, (2.4) and (4.10)] and $\sum_{i\le r}\pi(i)\le Cr\pi(r)$ give $\mathbb{P}(y\longleftrightarrow\sigma)\ge c\,\pi(r)$. Let $X$ be the number of $y\in Y$ joined to $\sigma$. Then $\mathbb{E} X\ge c\,r^3\pi(r)$ and, as in the lower tail estimate of [23, Section 5], $\mathbb{E} X^2\le(\mathbb{E} X)^2+C\,r^3\pi(r)\,\mathbb{E} X$. Hence in a fresh configuration $\sigma$ is joined to $Y$ with probability bounded below; compare the estimate for two paths in [23, Section 6]. By the comparison of [13, Section 2 of `paths.md`], each halving of $r$ costs a number of steps that is conditionally dominated by a fixed geometric variable, and below a fixed radius the remaining cost is bounded. The exponential moment argument of [13] now gives $\mathbb{P}(T(0,x)>C\log n+u)\le Ce^{-cu}$. Consequently $\mathbb{E} T(0,x)=O(\log n)$, and a union bound with the Borel–Cantelli lemma gives the conclusion of Theorem 1.1(e) for $d=3$.

**Comparison for $d=3$.** The constants in the bounds just described are unspecified. Theorem 1.1 adds there the comparisons $\mathbb{E} T_n\le-\log\pi(n)$ and $\mathbb{E} T(0,x)\le-\log\tau(x)$, the coefficient $1$, the tail bound $\Phi_\mu(k)$ for every $k>\mu$, and the almost sure coefficient $\Lambda$. These works contain no counterpart of Theorem 1.2. Combined with [23, (1.1) and (1.3)], parts (a) and (d) of Theorem 1.1 give $\mathbb{E} T_n\le\alpha\log n+C$ and $\mathbb{E} T(0,x)\le 2\alpha\log\lVert x\rVert_\infty+C$ for $d=3$.

**Layered exploration and disjoint occurrence.** Chayes [12, Proposition 2] considers a box that is crossed at cost zero with probability at least $c$, and bounds the probability that the crossing time exceeds $n$ by $(1-c)^n$. He obtains this by conditioning on successive disjoint separating surfaces, or alternatively from the van den Berg–Kesten inequality [5]. Cerf [10, Section 14] studies the same kind of quantity for site percolation on $\mathbb{Z}^d$ when $\theta(p)>0$, under the name travel time. When the travel time from a vertex to the boundary of a finite domain is at least $t$, there are $t$ disjoint sets of closed sites separating the vertex from the boundary, and the van den Berg–Kesten inequality bounds the probability of this event by $(1-\theta(p))^t$ [10, Lemma 14.1]. Exploring shell by shell, Cerf improves this to a product of factors, one for each layer, each equal to the probability that an $\ell^1$ ball around the starting vertex is not joined to infinity [10, Proposition 14.4]. Hanson [27] describes the growth of the set of vertices reachable at cost at most $k$ as the attachment of open clusters in a refreshed environment outside the previous set. Damböck [13, Section 2 of `paths.md`] also reveals successive layers of equal passage time, outside which the edges remain unexamined. He chooses one path in the explored set and considers a fresh configuration in which the examined edges are sampled again. If the path is joined to twice the distance in this configuration, then the next layer reaches that distance. A second moment estimate bounds the probability of this event from below, which bounds the increment over each dyadic scale by a geometric random variable. Our proof shares with these works the exploration in layers, and with [13] the use of the connection probability in a fresh configuration. It differs in comparing the passage time with the connection probability on an arbitrary finite graph, by an induction over single edges that uses the whole explored set. The agent that found our proof had read [13] beforehand; see the statement on the use of AI. Between (2.7) and (2.8) of [14], a geometric bound obtained from the van den Berg–Kesten inequality is applied to the number of disjoint open crossings. Verges [39] studies the tail of the distance to infinity above $p_c$. Arguments along the exploration of a cluster also appear in recent proofs of the Kozma–Nitzan inequality, such as [29].

**Reliability.** Birnbaum, Esary and Marshall [8, Theorem 4.2] proved that the class of life distributions with increasing failure rate average is closed under the formation of coherent systems. In the Poisson model this implies that multiplying all rates by $\theta\in(0,1)$ gives a connection probability of at least $g^\theta$.

**Hamming distance.** In the Bernoulli model, $T$ counts the edges that must be opened to connect $S$ to $A$, which is the Hamming distance to the connection event. For a common parameter $p$, the differential inequality $(d/dp)\mathbb{P}_p(\mathcal A)\ge 4\mathbb{P}_p(\mathcal A)\mathbb{E}_p H_{\mathcal A}$ holds for every increasing event $\mathcal A$ on a finite graph and its Hamming distance $H_{\mathcal A}$; see [4, Proposition 10], which refers to [21] and, for the main step of its proof, to the formula for the derivative in [6, Proposition 4]. Integrating between $p_1<p_2$ gives $\mathbb{P}_{p_1}(\mathcal A)\le\mathbb{P}_{p_2}(\mathcal A)\exp(-4(p_2-p_1)\mathbb{E}_{p_2}H_{\mathcal A})$ [4, (3.2)]. An upper bound on $\mathbb{E}_{p_2}H_{\mathcal A}$ derived from this inequality requires a lower bound on $\mathbb{P}_{p_1}(\mathcal A)$. In the proof of [11, Theorem 3.1], Chayes, Chayes and Durrett observe that for $0<z<1$ the generating function $\mathbb{E}_p z^T$ is at most $\mathbb{P}_{p+(1-p)z}(T=0)$, since opening each closed edge independently with probability $z$ raises the parameter to $p+(1-p)z$. With Jensen's inequality this gives a lower bound on $\mathbb{E}_p T$ in terms of the connection probability at a larger parameter. Theorem 1.2 uses the connection probability at a single parameter.

**Disjoint paths.** Gladkov [18, Conjecture 10.2] conjectured a comparison with the Poisson law for the number of edge-disjoint open paths between two vertices of a graph. Cao and Xiao [9, Theorem 1] claim a proof of his weaker conjecture [18, Conjecture 1.4] that the tail of this number is log-concave, as a case of a statement on maximum flows with independent capacities [9, Theorem 2]. They leave the comparison with the Poisson law open and observe that its proof would require more than the polynomial property they use [9, Section 5.2].

### 1.6. Formalization and organization

Theorems 1.1 and 1.2 have been proved in Lean 4 with Mathlib [3], including the classical estimates on connection probabilities and the fact that $0<p_c<1$. The formal proof assumes no result from the literature and uses only the standard axioms of Lean. The proofs in Sections 2–6 follow the formal argument, and Appendix A matches the statements of this paper with the Lean declarations. The results, the formalization and this text were produced by AI systems, as described in the statement on the use of AI before the references. For works listed with an arXiv version, all section, theorem, question and page numbers refer to that version.

Section 2 sets up the exploration and the induction over its states. Section 3 introduces the potential and proves an approximate form of the generating function bound. Section 4 removes the error and completes the proof of Theorem 1.2. Section 5 collects the lower bounds on connection probabilities, and Section 6 proves Theorem 1.1.

## 2. Layered exploration

We decompose the passage time into successive layers and record how the generating function changes when one edge is revealed or one layer is exhausted. In this section and the next, $G=(V,E)$ is a finite directed or undirected multigraph and $A\subseteq V$ is a fixed target. Each edge $e$ is independently open, with weight $0$, with probability $r_e\in(0,1]$ and closed, with weight $1$, with probability $q_e=1-r_e$. We say that $e$ may be traversed from $x$ to $y$ if $e$ is directed from $x$ to $y$, or if $G$ is undirected and $x,y$ are the endpoints of $e$.

### 2.1. Definitions

Let $K\subseteq V$ be the set from which a layer starts. An edge $e$ *leaves* $K$ with *exit* $v$ if $e$ may be traversed from some $x\in K$ to $v\notin K$. Call an edge *live* for $K$ if it may be traversed from some vertex into a vertex outside $K$, and let $E(K)$ be the set of live edges. In the undirected case these are the edges with at least one endpoint outside $K$, and in the directed case the edges whose head lies outside $K$. If $K\subseteq K'$, then $E(K')\subseteq E(K)$. If $e$ leaves $K$ with exit $v$ and $K\cup\{v\}\subseteq K'$, then $e\notin E(K')$.

Let $K^+$ be the union of $K$ and the exits of all edges leaving $K$. For $F\subseteq E$, let $R(K,F)$ be the set of vertices that can be reached from a vertex of $K$ along a walk of open edges in $E\setminus F$; in particular $K\subseteq R(K,F)$.

We consider only sets $K$ from which some walk leads to $A$ and for which $\mathbb{P}(R(K,\emptyset)\cap A\neq\emptyset)>0$. Write $T(K)$ for the least number of closed edges on such a walk. A walk starting in $K$ may be shortened to begin at its last visit to $K$. Every step of the shortened walk enters a vertex outside $K$, so $T(K)$ depends only on the states of the edges in $E(K)$. For the same reason $R(K,F)$ depends only on the states of the edges in $E(K)\setminus F$.

### 2.2. The recursion

**Lemma 2.1.** Let $R=R(K,\emptyset)$. Then $T(K)=0$ if and only if $R\cap A\neq\emptyset$. If $R\cap A=\emptyset$, then $T(K)=T(R^+)+1$.

*Proof.* The first claim follows from the definitions. Suppose $R\cap A=\emptyset$, and take a walk from $K$ to $A$ with $T(K)$ closed edges. Its first step leaving $R$ uses a closed edge, since otherwise the exit would lie in $R$, and the remainder of the walk starts in $R^+$. Hence $T(K)\ge T(R^+)+1$. Conversely, every vertex of $R^+$ can be reached from $K$ using at most one closed edge, so $T(K)\le T(R^+)+1$. □

Fix $z>0$. For $K\subseteq V$ and $F\subseteq E$, define the random variable

$$D(K,F)=\begin{cases} 0 & \text{if } R(K,F)\cap A\neq\emptyset,\\ T\bigl(R(K,F)^+\bigr)+1 & \text{otherwise,}\end{cases}$$

and put

$$Q(K,F)=\mathbb{E} z^{D(K,F)},\quad a(K,F)=\mathbb{P}\bigl(R(K,F)\cap A\neq\emptyset\bigr),\quad b(K)=a(K,\emptyset)\,.$$

By Lemma 2.1, $D(K,\emptyset)=T(K)$, so $Q(K,\emptyset)=\mathbb{E} z^{T(K)}$ and $b(K)=\mathbb{P}(T(K)=0)$. The quantity $a(K,F)$ is nondecreasing in $K$ and nonincreasing in $F$. In particular $0\le a(K,F)\le b(K)\le 1$, and $b(K)>0$ by our restriction on $K$.

One may think of $K$ as the set of vertices explored so far in the current layer and of $F$ as the set of edges already found closed. In this reading $a(K,F)$ measures the chance that the current layer still reaches $A$, and $b(K)$ measures the chance of reaching $A$ at no cost if the edges in $F$ were sampled afresh. All expectations are taken under the unconditional law.

**Definition 2.2.** A *state* is a pair $(K,F)$ with $K\subseteq V$ and $F\subseteq E$ such that some walk leads from $K$ to $A$, $b(K)>0$, and every edge of $F\cap E(K)$ leaves $K$.

**Lemma 2.3.** Let $(K,F)$ be a state.

- (a) If $K\cap A\neq\emptyset$, then $Q(K,F)=a(K,F)=b(K)=1$.

- (b) Suppose $K\cap A=\emptyset$ and every edge leaving $K$ lies in $F$. Then $(K^+,\emptyset)$ is a state, $a(K,F)=0$, $Q(K,F)=z\,Q(K^+,\emptyset)$, $E(K^+)\subseteq E(K)\setminus F$ and $\lvert E(K^+)\rvert<\lvert E(K)\rvert$.

- (c) Suppose $K\cap A=\emptyset$ and $e\notin F$ leaves $K$ with exit $v$, and write $K_1=K\cup\{v\}$ and $F_0=F\cup\{e\}$. Then $(K_1,F)$ and $(K,F_0)$ are states, both $E(K_1)\setminus F$ and $E(K)\setminus F_0$ are contained in $(E(K)\setminus F)\setminus\{e\}$, and

  $$\begin{aligned}Q(K,F)&=r_e\,Q(K_1,F)+q_e\,Q(K,F_0)\,,\\ a(K,F)&=r_e\,a(K_1,F)+q_e\,a(K,F_0)\,,\\ b(K)&=r_e\,b(K_1)+q_e\,a(K,\{e\})\,.\end{aligned}$$

*Proof.* Part (a) holds because $K\subseteq R(K,F)$.

For (b), we have $R(K,F)=K$, so $a(K,F)=0$ and $D(K,F)=T(K^+)+1=D(K^+,\emptyset)+1$. An edge of $F\cap E(K)$ leaves $K$, so its exit lies in $K^+$ and the edge does not belong to $E(K^+)$. Since $A$ is reachable from $K$ and disjoint from $K$, at least one edge leaves $K$, and this edge lies in $E(K)\setminus E(K^+)$.

For (c), an edge of $F\cap E(K_1)$ leaves $K$ and still has its exit outside $K_1$, so $(K_1,F)$ is a state. The inclusions follow from $e\notin E(K_1)$. If $e$ is open, then $R(K,F)=R(K_1,F)$, and if $e$ is closed, then $R(K,F)=R(K,F_0)$. The same holds with $\emptyset$ in place of $F$. The variables $D(K_1,F)$ and $D(K,F_0)$ do not depend on the state of $e$: the sets $R(K_1,F)$ and $R(K,F_0)$ do not depend on $e$, and $R(K_1,F)^+$ and $R(K,F_0)^+$ both contain $K_1$, so that $e$ is not live for them. Conditioning on the state of $e$ gives the three identities. □

Every state falls under exactly one of the three cases. Each transition in cases (b) and (c) strictly decreases the integer

$$m(K,F)=\lvert E(K)\rvert+\lvert E(K)\setminus F\rvert\,. \tag{2.1}$$

This allows us to prove statements about all states by induction on $m(K,F)$.

## 3. The potential

We now compare $Q(K,F)$ in every state with an explicit function of $a(K,F)$ and $b(K)$. The comparison loses a small factor at each revealed edge.

### 3.1. Definition and basic properties

Fix $z>0$ with $z\neq 1$. For $a\ge 0$ and $b>0$ define

$$\Psi_z(a,b)=z\,b^{1-z}+(1-z)\,a\,b^{-z}=b^{1-z}\Bigl(z+(1-z)\frac{a}{b}\Bigr)\,. \tag{3.1}$$

The function $\Psi_z$ is affine in $a$, and

$$\Psi_z(b,b)=b^{1-z},\qquad \Psi_z(0,b)=z\,b^{1-z}\,. \tag{3.2}$$

By affinity,

$$\Psi_z(a,b)\ge \min(1,z)\,b^{1-z}\qquad\text{for }0\le a\le b\,. \tag{3.3}$$

Differentiating in the second variable gives, for $y>0$,

$$\frac{\partial}{\partial y}\Psi_z(a,y)=z(1-z)\,y^{-z-1}(y-a)\,. \tag{3.4}$$

This derivative vanishes at $y=a$. In the proof of Lemma 3.1 below, the factor $y-a$ is small when the edge under consideration is unlikely to be closed, and this makes the error quadratic.

To treat the cases $z>1$ and $z<1$ together, let $s=1$ if $z>1$ and $s=-1$ if $z<1$, so that $s(z-1)=\lvert z-1\rvert$. We will bound $s\,Q(K,F)$ from above. The function $b\mapsto s\,b^{1-z}$ is nonincreasing on $(0,\infty)$.

### 3.2. The drift in one step

When an edge is revealed, the potential moves from $(a,b)$ to $(a_1,b_1)$ if the edge is open and to $(a_0,b)$ if it is closed. The following lemma bounds the expected increase of the signed potential. For $r\in(0,1]$ put

$$\delta(r)=(1+z)^2\,\frac{(1-r)^2}{r}\,. \tag{3.5}$$

**Lemma 3.1.** Let $z>0$, $z\neq 1$, $0<r\le 1$, $q=1-r$, $a_0\ge 0$, $a_1\ge 0$ and $0<b\le b_1$. Put $a=r a_1+q a_0$ and suppose that $a\le b$ and $r b_1\le b$. Then

$$s\bigl(r\Psi_z(a_1,b_1)+q\Psi_z(a_0,b)-\Psi_z(a,b)\bigr)\le \delta(r)\,\Psi_z(a,b)\,.$$

*Proof.* By (3.3) the right side is nonnegative. Since $\Psi_z$ is affine in its first argument, $\Psi_z(a,b)=r\Psi_z(a_1,b)+q\Psi_z(a_0,b)$, and the left side equals $s\,r\,(\Psi_z(a_1,b_1)-\Psi_z(a_1,b))$. We may assume $b<b_1$. By the mean value theorem and (3.4) there is $y\in(b,b_1)$ such that the left side equals

$$\lvert z-1\rvert\,z\,y^{-z-1}\,(a_1-y)\,r\,(b_1-b)\,.$$

We bound the two factors that vanish with $q$. From $r a_1\le a\le b$ we get $a_1-y\le a_1-b\le (q/r)b$, and from $r b_1\le b$ we get $r(b_1-b)\le q b$. As $y>b$, we also have $y^{-z-1}\le b^{-z-1}=b^{1-z}/b^2$. Therefore

$$y^{-z-1}\,(a_1-y)\,r\,(b_1-b)\le y^{-z-1}\,\frac{q^2}{r}\,b^2\le \frac{q^2}{r}\,b^{1-z}\,.$$

Finally $\lvert z-1\rvert\,z\le (1+z)^2\min(1,z)$, and the claim follows from (3.3). □

### 3.3. An approximate bound

Summing the drift over all edges gives the following approximate form of Theorem 1.2(ii).

**Proposition 3.2.** Let $z>0$, $z\neq 1$, and suppose $\delta_e=\delta(r_e)\le 1/2$ for every edge $e$. Put $\Sigma=2\sum_{e\in E}\delta_e$. Let $S\subseteq V$ be such that some walk leads from $S$ to $A$ and $g=\mathbb{P}(T(S)=0)>0$. Then

$$\mathbb{E} z^{T(S)}\le e^{\Sigma}g^{1-z}\quad\text{if }z>1,\qquad \mathbb{E} z^{T(S)}\ge e^{-\Sigma}g^{1-z}\quad\text{if }z<1\,.$$

*Proof.* We reserve a slack $2\delta_e$ for each edge that may still be revealed. For a state $(K,F)$ let $\sigma(K,F)=2\sum_{e\in E(K)\setminus F}\delta_e$. We claim that for every state

$$s\,Q(K,F)\le s\,e^{s\sigma(K,F)}\,\Psi_z\bigl(a(K,F),b(K)\bigr)\,. \tag{3.6}$$

The right side of (3.6) is nondecreasing as a function of $\sigma$, because $\Psi_z\ge 0$ on the range $0\le a\le b$. Taking $(K,F)=(S,\emptyset)$ and using $\sigma(S,\emptyset)\le\Sigma$ and (3.2) then gives the proposition.

We prove (3.6) by induction on the quantity $m(K,F)$ of (2.1). Write $Q=Q(K,F)$, $a=a(K,F)$, $b=b(K)$ and $\sigma=\sigma(K,F)$.

*Step 1: The target is reached.* If $K\cap A\neq\emptyset$, then $Q=a=b=1$ by Lemma 2.3(a), and (3.6) reads $s\le s\,e^{s\sigma}$, which holds since $\sigma\ge 0$.

*Step 2: The layer is exhausted.* Suppose $K\cap A=\emptyset$ and every edge leaving $K$ lies in $F$. By Lemma 2.3(b), $a=0$, $Q=z\,Q(K^+,\emptyset)$ and the slack $\sigma'=\sigma(K^+,\emptyset)$ of the next layer satisfies $\sigma'\le\sigma$. The induction hypothesis, the monotonicity of $y\mapsto s\,y^{1-z}$ and $b(K^+)\ge b$ give

$$s\,Q\le z\,s\,e^{s\sigma'}b(K^+)^{1-z}\le z\,s\,e^{s\sigma'}b^{1-z}\le z\,s\,e^{s\sigma}b^{1-z}=s\,e^{s\sigma}\Psi_z(0,b)\,.$$

*Step 3: An edge is revealed.* Suppose that $K\cap A=\emptyset$ and that some $e\notin F$ leaves $K$ with exit $v$. Use the notation of Lemma 2.3(c) and put $r=r_e$, $q=q_e$, $\delta=\delta_e$, $a_1=a(K_1,F)$, $b_1=b(K_1)$, $a_0=a(K,F_0)$ and $\sigma'=\sigma-2\delta$. Both successor states have slack at most $\sigma'$. The hypotheses of Lemma 3.1 hold, since $b\le b_1$, $a\le b$ and $r b_1=b-q\,a(K,\{e\})\le b$. By the induction hypothesis and Lemma 3.1,

$$\begin{aligned}s\,Q&=r\,s\,Q(K_1,F)+q\,s\,Q(K,F_0)\\ &\le e^{s\sigma'}\,s\bigl(r\Psi_z(a_1,b_1)+q\Psi_z(a_0,b)\bigr)\\ &\le e^{s\sigma'}\,(s+\delta)\,\Psi_z(a,b)\,.\end{aligned}$$

The reserved slack absorbs the factor $1\pm\delta$, that is, $e^{s\sigma'}(s+\delta)\le s\,e^{s\sigma}$. For $s=1$ this is $1+\delta\le e^{2\delta}$. For $s=-1$ it is $1-\delta\ge e^{-2\delta}$, which follows from $e^{2\delta}\ge 1+2\delta$ and $(1-\delta)(1+2\delta)=1+\delta(1-2\delta)\ge 1$ for $0\le\delta\le 1/2$. □

## 4. Proof of the graph inequality

The error in Proposition 3.2 is quadratic in the probability that an edge is closed. Splitting each edge into many pieces therefore reduces the total error. Throughout this section $G=(V,E)$ is a finite multigraph and $S,A\subseteq V$ are joined by some walk. The passage time $T_w=T_w(S,A)$ is nondecreasing in the weighting $w$ and satisfies $T_w\le\sum_{e\in E}w(e)$, since a walk of least weight may be chosen to use each edge at most once. Whether $T_w=0$ depends only on the set of edges of weight zero.

### 4.1. Subdivision

Let $\lambda_e\ge 0$ for each $e\in E$ and let $N\ge 1$ be an integer. Form a multigraph $G_N$ by replacing each edge $e$ of $G$, with endpoints $x_e$ and $y_e$, by a chain of $N$ edges through new vertices $v_{e,1},\dots,v_{e,N-1}$. Put $v_{e,0}=x_e$ and $v_{e,N}=y_e$. If $G$ is directed, we take $x_e$ to be the tail of $e$ and direct the chain from $x_e$ to $y_e$. Each edge of the chain replacing $e$ is independently open with probability $r_{e,N}=\exp(-\lambda_e/N)$.

Let $X_N(e)$ be the number of closed edges in the chain replacing $e$. The variables $X_N(e)$ are independent, $X_N(e)$ is binomial with parameters $N$ and $1-r_{e,N}$, and $\mathbb{P}(X_N(e)=0)=\exp(-\lambda_e)$.

**Lemma 4.1.** The passage time from $S$ to $A$ in $G_N$ equals $T_{X_N}$.

*Proof.* Every walk in $G$ lifts to a walk in $G_N$ of the same weight, so the passage time in $G_N$ is at most $T_{X_N}$. For the reverse inequality, we extend the distances in $G$ to a function $h$ on the vertices of $G_N$ that increases along each edge by at most the weight of that edge. Let $\ell(x)\in[0,\infty]$ be the passage time from $S$ to $x\in V$ in $G$ under the weighting $X_N$, and let $X_{N,e}(i,j)$ be the number of closed edges between $v_{e,i}$ and $v_{e,j}$ on the chain. Put $h(x)=\ell(x)$ for $x\in V$. For $0<j<N$ put $h(v_{e,j})=\ell(x_e)+X_{N,e}(0,j)$ if $G$ is directed and

$$h(v_{e,j})=\min\bigl(\ell(x_e)+X_{N,e}(0,j),\,\ell(y_e)+X_{N,e}(j,N)\bigr)$$

if $G$ is undirected. We have $\ell(y_e)\le\ell(x_e)+X_N(e)$. In the directed case the formula for $h(v_{e,j})$ also holds for $j=0$, and for $j=N$ its right side is at least $h(y_e)$. In the undirected case we also have $\ell(x_e)\le\ell(y_e)+X_N(e)$, so the formula holds for both $j=0$ and $j=N$. Each expression appearing in these formulas changes by $X_{N,e}(j,j+1)$ between $j$ and $j+1$. Hence $h(v)\le h(u)+c$ whenever an edge of $G_N$ of weight $c$ may be traversed from $u$ to $v$. As $h$ vanishes on $S$, summing along a walk in $G_N$ from $S$ to $y\in A$ shows that its weight is at least $\ell(y)\ge T_{X_N}$. □

Let $g_\lambda$ be the probability that $S$ is connected to $A$ when each edge $e$ of $G$ is independently open with probability $\exp(-\lambda_e)$. Then $\mathbb{P}(T_{X_N}=0)=g_\lambda$ for every $N$.

**Lemma 4.2.** Let $z>0$, $z\neq 1$, suppose $g_\lambda>0$, and put $\Gamma=2(1+z)^2\sum_{e\in E}\lambda_e^2e^{\lambda_e}$. For all sufficiently large $N$,

$$\mathbb{E} z^{T_{X_N}}\le e^{\Gamma/N}g_\lambda^{1-z}\quad\text{if }z>1,\qquad \mathbb{E} z^{T_{X_N}}\ge e^{-\Gamma/N}g_\lambda^{1-z}\quad\text{if }z<1\,.$$

*Proof.* We have $1-r_{e,N}\le\lambda_e/N$ and $1/r_{e,N}=e^{\lambda_e/N}\le e^{\lambda_e}$, so by (3.5)

$$\delta(r_{e,N})\le (1+z)^2\lambda_e^2e^{\lambda_e}/N^2\,.$$

For large $N$ this is at most $1/2$ for every $e$. Summing over the $N$ edges of each chain shows that the total slack $\Sigma$ of Proposition 3.2 for $G_N$ is at most $\Gamma/N$. The claim follows from that proposition and Lemma 4.1. □

### 4.2. The generating function in both models

We pass to the limit $N\to\infty$ in Lemma 4.2.

**Proposition 4.3.** In the setting of Theorem 1.2, part (ii) of that theorem holds, and $z^T$ is integrable for every $z>0$ with $z\neq 1$.

*Proof.* *Step 1: Bernoulli weights.* Take $\lambda_e=-\log p_e$. The weights $w_N(e)=\min(X_N(e),1)$ are independent and vanish with probability $p_e$, so $T_{w_N}$ has the law of $T$. Since $w_N\le X_N$ and the two weightings vanish on the same edges, we have $T_{w_N}\le T_{X_N}$ and $g=g_\lambda$. Hence $\mathbb{E} z^T\le\mathbb{E} z^{T_{X_N}}$ for $z>1$ and $\mathbb{E} z^T\ge\mathbb{E} z^{T_{X_N}}$ for $z<1$. Letting $N\to\infty$ in Lemma 4.2 gives the claim.

*Step 2: Poisson weights.* Take the given parameters $\lambda_e$. Each weight vanishes independently with probability $\exp(-\lambda_e)$, so again $g=g_\lambda$. Since $N(1-r_{e,N})\to\lambda_e$, the binomial probabilities $\mathbb{P}(X_N(e)=k)$ converge to $e^{-\lambda_e}\lambda_e^k/k!$. They are also bounded by $\binom Nk(\lambda_e/N)^k\le\lambda_e^k/k!$. For every weighting $w$ we have $z^{T_w}\le\prod_{e}\max(1,z)^{w(e)}$. This shows that $z^T$ is integrable, and that the terms of the sum

$$\mathbb{E} z^{T_{X_N}}=\sum_{w}\Bigl(\prod_{e\in E}\mathbb{P}(X_N(e)=w(e))\Bigr)z^{T_w}$$

are dominated by the summable function $w\mapsto\prod_e(\max(1,z)\lambda_e)^{w(e)}/w(e)!$. By dominated convergence $\mathbb{E} z^{T_{X_N}}\to\mathbb{E} z^T$, and Lemma 4.2 again gives the claim. □

### 4.3. Mean and tail

The remaining parts of Theorem 1.2 are consequences of the generating function bound alone. We record this for later use on the lattice.

**Lemma 4.4.** Let $T$ be a random variable with values in $\{0,1,2,\dots\}$ such that $g=\mathbb{P}(T=0)>0$, and put $\mu=-\log g$. Suppose that part (ii) of Theorem 1.2 holds for $T$ and that $z^T$ is integrable for every $z>0$ with $z\neq 1$. Then $T$ is integrable, $\mathbb{E} T\le\mu$, and $\mathbb{P}(T\ge k)\le\Phi_\mu(k)$ for every real $k>\mu$.

*Proof.* We use only the bound for $z>1$, whose right side is $g^{1-z}=e^{(z-1)\mu}$. Since $T\le 2^T$, the variable $T$ is integrable. For $t>0$, Bernoulli's inequality gives $tT\le(1+t)^T-1$, and taking expectations we obtain $t\,\mathbb{E} T\le e^{t\mu}-1$. Dividing by $t$ and letting $t\to 0$ yields $\mathbb{E} T\le\mu$.

For $z>1$, Markov's inequality gives $\mathbb{P}(T\ge k)\le z^{-k}e^{(z-1)\mu}$. If $\mu>0$, the choice $z=k/\mu$ makes the right side equal to $e^{k-\mu}(\mu/k)^k=\Phi_\mu(k)$. If $\mu=0$, the right side is $z^{-k}$, which tends to $0$ as $z\to\infty$. □

*Proof of Theorem 1.2.* Proposition 4.3 gives (ii), and Lemma 4.4 deduces (i) and (iii) from it. □

## 5. Connection probabilities on the lattice

To turn $-\log\pi(n)$ and $-\log\tau(x)$ into logarithmic bounds we need polynomial lower bounds on these probabilities. Both come from the fact that at $p_c$ the cluster of the origin inside a box has, on average, at least one open edge leaving the box. The main estimates are classical, and we include short proofs that follow the formalization. Throughout, $d\ge 2$.

Write $B(x,n)=x+B(n)$ and $\partial B(x,n)=x+\partial B(n)$. For $U\subseteq\mathbb{Z}^d$, the event $\{x\longleftrightarrow y\text{ in }U\}$ means that an open path with all its vertices in $U$ joins $x$ and $y$. Let $u_p(n)=\mathbb{P}_p(0\longleftrightarrow\partial B(n))$. An open path from $x$ to a vertex at distance at least $n$ from $x$ meets $\partial B(x,n)$ before leaving $B(x,n)$, so the event $\{x\longleftrightarrow\partial B(x,n)\}$ depends only on the edges inside $B(x,n)$ and has probability $u_p(n)$. The function $u_p$ is nonincreasing and $u_p(n)\to\theta(p)$ as $n\to\infty$. We use the Harris inequality [28]: $\mathbb{P}_p(\mathcal A\cap\mathcal B)\ge\mathbb{P}_p(\mathcal A)\mathbb{P}_p(\mathcal B)$ for increasing events $\mathcal A,\mathcal B$ depending on finitely many edges.

### 5.1. Hammersley's lemma

If the cluster of the origin inside $B(n)$ has on average fewer than one open edge leaving $B(n)$, then the chance of reaching distance $m$ decays geometrically in $m$. Let $\Delta_n$ be the set of ordered pairs $(x,y)$ of neighbors with $x\in B(n)$ and $y\notin B(n)$. For each of the $2d$ coordinate directions there are at most $(2n+1)^{d-1}$ such pairs, so $\lvert \Delta_n\rvert\le 2d(2n+1)^{d-1}$. Following Hammersley [25, Theorems 1 and 2], and in the notation of Duminil-Copin and Tassion [16, Section 1.2], put

$$\varphi_p(n)=p\sum_{(x,y)\in\Delta_n}\mathbb{P}_p(0\longleftrightarrow x\text{ in }B(n))\,,$$

the expected number of open edges leaving $B(n)$ from the cluster of the origin inside $B(n)$.

**Lemma 5.1.** For all $p\in[0,1]$ and all integers $n,m\ge 0$, $u_p(n+1+m)\le\varphi_p(n)\,u_p(m)$. Consequently, if $\varphi_p(n)<1$ for some $n$, then $\theta(p)=0$.

*Proof.* Let $\mathcal C$ be the set of vertices joined to the origin inside $B(n)$. For fixed $K\subseteq B(n)$, the event $\{\mathcal C=K\}$ depends only on the edges inside $B(n)$ that have an endpoint in $K$. Suppose $\mathcal C=K$ and $0\longleftrightarrow\partial B(n+1+m)$, and consider the last vertex $x$ of $K$ on an open path realizing this connection. The next vertex $y$ lies outside $B(n)$, since every edge from $K$ to $B(n)\setminus K$ is closed. Thus $(x,y)\in\Delta_n$, the edge $\{x,y\}$ is open, and the rest of the path avoids $K$. Its endpoint is at distance at least $m$ from $y$, so $y\longleftrightarrow\partial B(y,m)$ in $B(y,m)\setminus K$. This last event, the state of $\{x,y\}$ and the event $\{\mathcal C=K\}$ depend on disjoint sets of edges. A union bound over $(x,y)$ gives

$$u_p(n+1+m)\le\sum_{K\subseteq B(n)}\mathbb{P}_p(\mathcal C=K)\sum_{\substack{(x,y)\in\Delta_n\\ x\in K}}p\,u_p(m)=\varphi_p(n)\,u_p(m)\,.$$

Iterating, $u_p(k(n+1))\le\varphi_p(n)^k$ for all $k\ge 0$, which proves the second claim. □

A similar inequality is derived from the van den Berg–Kesten inequality in [16, Lemma 1.5].

### 5.2. Nontriviality of the critical probability

It is classical that $0<p_c<1$ for $d\ge 2$; see [19, Theorem (1.10)]. For the upper bound we show that percolation occurs when $p$ is close to $1$, using only edges in a coordinate half plane.

**Lemma 5.2.** We have $\theta(31/32)>0$.

*Proof.* We use a Peierls argument in the half plane $\mathcal H=\{(i,j,0,\dots,0):i\in\mathbb{Z},\ j\ge 0\}$, which we identify with $\mathbb{Z}\times\{0,1,2,\dots\}$. Let $\mathcal C_{\mathcal H}$ be the set of vertices joined to the origin inside $\mathcal H$, and suppose that the origin is not joined to $\partial B(n)$, so that $\mathcal C_{\mathcal H}$ is finite.

Consider the dual edges that cross an edge of $\mathcal H$ with exactly one endpoint in $\mathcal C_{\mathcal H}$. Around each dual vertex above the bottom row of $\mathcal H$, the number of such dual edges is even. Below this row, a dual edge hangs down between $(i,0)$ and $(i+1,0)$ exactly when one of these two vertices lies in $\mathcal C_{\mathcal H}$. Since the origin lies in $\mathcal C_{\mathcal H}$ and vertices far to the left do not, an odd number of dual edges hang down to the left of the origin. Every connected component of a finite graph has an even number of vertices of odd degree, so some component joins a hanging end on the left of the origin to one on the right. A shortest dual walk between them visits no dual vertex twice. It consists of $k\ge 1$ distinct dual edges, each crossing a closed edge of $\mathcal H$. Since this path crosses from the left of the origin to its right, it starts at most $k$ steps to the left of the origin.

There are at most $k\cdot 4^k\le 8^k$ candidate paths of length $k$, and each has all its crossed edges closed with probability $32^{-k}$ at $p=31/32$. Hence $1-u_{31/32}(n)\le\sum_{k\ge 1}4^{-k}=1/3$, so that $u_{31/32}(n)\ge 1/2$ for all $n$. Letting $n\to\infty$ gives $\theta(31/32)\ge 1/2$. □

**Lemma 5.3.** We have $0<p_c<1$, and $\varphi_{p_c}(n)\ge 1$ for every $n\ge 0$.

*Proof.* By Lemma 5.1, every $p\in[0,1]$ with $\theta(p)>0$ satisfies $\varphi_p(n)\ge 1$ for all $n$. As $\varphi_p(0)\le 2dp$, such $p$ are at least $1/(2d)$, and Lemma 5.2 shows that $31/32$ is one of them. Hence $1/(2d)\le p_c\le 31/32$. The function $p\mapsto\varphi_p(n)$ is continuous on $[0,1]$, so the set where it is at least $1$ is closed and contains the infimum $p_c$. □

### 5.3. Lower bounds at criticality

From here on $p=p_c$, so that $u_{p_c}(n)=\pi(n)$.

**Lemma 5.4.** For every integer $m\ge 0$, $1\le 2d(4m+3)^{d-1}\pi(m)^2$. Consequently, for every integer $n\ge 2$, $-\log\pi(n)\le\frac{d-1}{2}\log n+C_1$, where $C_1=\log(2d\cdot 6^d)$.

*Proof.* We follow the proof in [17, Section 5] of the lower bound in [17, Theorem 1]. Let $(x,y)\in\Delta_{2m+1}$, so that $\lVert x\rVert_\infty=2m+1$. The boxes $B(m)$ and $B(x,m)$ are disjoint, and a connection from $0$ to $x$ forces both $0\longleftrightarrow\partial B(m)$ and $x\longleftrightarrow\partial B(x,m)$. Hence $\mathbb{P}(0\longleftrightarrow x\text{ in }B(2m+1))\le\pi(m)^2$, and Lemma 5.3 gives $1\le\varphi_{p_c}(2m+1)\le\lvert \Delta_{2m+1}\rvert\,\pi(m)^2$. For $n\ge 2$ we have $2d(4n+3)^{d-1}\le 2d\cdot 6^d\,n^{d-1}$. Taking logarithms gives $2(-\log\pi(n))\le(d-1)\log n+C_1$, and $C_1\ge 0$. □

For the two-point function any polynomial lower bound suffices. We build a connection to an arbitrary vertex by chaining connections along the coordinate axes. Say that $x$ is *reachable with probability $\rho$* if $\mathbb{P}(0\longleftrightarrow x\text{ in }U)\ge\rho$ for some finite $U$. By translation invariance and the Harris inequality, if $x$ and $y$ are reachable with probabilities $\rho\ge 0$ and $\rho'\ge 0$, then $x+y$ is reachable with probability $\rho\rho'$. The property is preserved by permutations and sign changes of the coordinates.

**Lemma 5.5.** Let $n\ge 2$ be an integer and $\lVert x\rVert_\infty\le n$. Then $\tau(x)\ge\bigl(p_c/(2d(3n)^d)^2\bigr)^d$ and $-\log\tau(x)\le C_2\log n$, where $C_2=2d\bigl(-\log p_c+2\log(2d\cdot 3^d)\bigr)+2d^2$.

*Proof.* Fix $m\ge 0$ and put $\kappa_m=1/(2d(2m+1)^{d-1})$. By Lemma 5.3 some $(x,y)\in\Delta_m$ satisfies $\mathbb{P}(0\longleftrightarrow x\text{ in }B(m))\ge\kappa_m$. Let $v=y-x$, a signed unit vector. Reflection in the hyperplane through $x$ orthogonal to $v$ fixes $x$ and sends $0$ to $2mv$. Chaining the two connections with the Harris inequality, $2mv$ is reachable with probability $\kappa_m^2$, and by symmetry the same holds for every signed unit vector in place of $v$.

Now put $W_n=2d(3n)^d$, so that $\kappa_m\ge 1/W_n$ for $m\le n$. Given $0\le j\le n$, take $m=\lfloor j/2\rfloor$ and, if $j$ is odd, add one more edge in the same direction. Thus $jv$ is reachable with probability $p_c/W_n^2$. Writing $x$ as the sum of its $d$ components along the coordinate axes and chaining, we obtain the lower bound on $\tau(x)$. Taking logarithms,

$$-\log\tau(x)\le d\bigl(-\log p_c+2\log(2d\cdot 3^d)\bigr)+2d^2\log n\,,$$

and the first term is at most twice itself times $\log n$, because $\log n\ge 1/2$. □

## 6. Proof of Theorem 1.1

We extend the graph inequality to the lattice and combine it with the lower bounds of Section 5.

### 6.1. Passage to the infinite lattice

An optimal path between two vertices may leave any prescribed box. We apply the graph inequality in growing boxes and use that the restricted passage time decreases to the unrestricted one.

**Lemma 6.1.** Let $d\ge 2$, $p\in(0,1]$ and let $A\subseteq\mathbb{Z}^d$ be nonempty. Put $T=T(0,A)$ and $g=\mathbb{P}_p(T=0)$. Then $g>0$, and conclusions (i), (ii) and (iii) of Theorem 1.2 hold for $T$ under $\mathbb{P}_p$.

*Proof.* For $M$ large enough that $B(M)$ meets $A$, let $T^{(M)}$ be the passage time from $0$ to $A$ in the finite graph induced on $B(M)$, and let $g_M=\mathbb{P}_p(T^{(M)}=0)>0$. As $M$ grows, $T^{(M)}$ decreases, and it equals $T$ for all large $M$ because $T$ is attained by a finite walk. In particular $T$ is measurable and $g_M\uparrow g$. By Proposition 4.3 applied to $T^{(M)}$,

$$\begin{aligned}\mathbb{E}_p z^T&\le\mathbb{E}_p z^{T^{(M)}}\le g_M^{1-z}\quad\text{for }z>1\,,\\ \mathbb{E}_p z^T&\ge\mathbb{E}_p z^{T^{(M)}}\ge g_M^{1-z}\quad\text{for }0<z<1\,.\end{aligned}$$

Letting $M\to\infty$ gives (ii), and Lemma 4.4 gives (i) and (iii). □

We apply this at $p=p_c$. For the almost sure bounds we use the following consequence of Lemma 6.1 and Markov's inequality. If $T=T(0,A)$ and $-\log\mathbb{P}(T=0)\le\mu$, then for every $z>1$ and real $k$

$$\mathbb{P}(T\ge k)\le\exp\bigl((z-1)\mu-k\log z\bigr)\,. \tag{6.1}$$

### 6.2. Conclusion

We choose the constants and deduce each part of the theorem from the estimates above.

*Proof of Theorem 1.1.* Lemma 5.3 gives $0<p_c<1$. Take $C=C_1+C_2$, with the nonnegative constants of Lemmas 5.4 and 5.5, and $C'=2C+d+2$.

*Step 1: Parts (a), (b) and (d).* Lemma 6.1 with $A=\partial B(n)$ or $A=\{x\}$ gives the positivity of $\pi(n)$ and $\tau(x)$, the bounds on the means and the tail bounds. Lemmas 5.4 and 5.5 bound $-\log\pi(n)$ and $-\log\tau(x)$.

*Step 2: Part (c).* The ratio $\mu_n/\log n$, where $\mu_n=-\log\pi(n)$, lies between $0$ and $(d-1)/2+C_1/\log n$ for $n\ge 2$. Hence $0\le\Lambda\le(d-1)/2$. Fix $L\ge\Lambda$ and $\varepsilon>0$, and put $\alpha=L+\varepsilon/3$ and $\beta=L+2\varepsilon/3$, so that $\mu_n\le\alpha\log n$ for all large $n$. Choose $z=1+t$ with $t=(\beta-\alpha)/(2(\alpha+1))$. Since $\log(1+t)\ge t/(1+t)$ and $\alpha t\le(\beta-\alpha)/2$, the exponent $\gamma=\beta\log z-(z-1)\alpha$ satisfies

$$\gamma\ge\frac{t}{1+t}\bigl(\beta-(1+t)\alpha\bigr)>0\,.$$

By (6.1), $\mathbb{P}(T_n\ge\beta\log n)\le n^{-\gamma}$ for large $n$. These probabilities are summable over $n=2^j$, so by the Borel–Cantelli lemma almost surely $T_{2^j}<\beta\log 2^j$ for all large $j$. The sequence $T_n$ is nondecreasing in $n$. For $2^j\le n<2^{j+1}$ and $j\varepsilon\ge 3\beta$ we therefore have

$$T_n\le T_{2^{j+1}}<\beta(j+1)\log 2\le(L+\varepsilon)\,j\log 2\le(L+\varepsilon)\log n\,.$$

*Step 3: Part (e).* Let $n\ge 2$ and $x\in\partial B(n)$. Taking $z=e$ in (6.1) and using $e-1\le 2$,

$$\mathbb{P}\bigl(T(0,x)\ge C'\log n\bigr)\le\exp\bigl(((e-1)C-C')\log n\bigr)\le n^{-d-2}\,.$$

There are at most $(3n)^d$ vertices in $\partial B(n)$, so the probability that some $x\in\partial B(n)$ violates the bound is at most $3^d n^{-2}$. The Borel–Cantelli lemma completes the proof. □

## Appendix A. Correspondence with the Lean formalization

The Lean formalization is available at the commit cited in [3], and a copy of its Lean sources accompanies this paper as ancillary files. It uses Lean v4.37.1 and Mathlib at commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, and consists of 5,698 lines. The file `Challenge.lean` contains the definitions and the statements of Theorems 1.1 and 1.2 and imports only Mathlib. The proofs are in `Solution.lean` and in the modules under `CriticalFPP`. The tool `lake comparator` checks that the proofs establish the stated theorems and depend on no axioms other than `propext`, `Quot.sound` and `Classical.choice`. This check was run on 31 December 2026 with the option `--paranoid`, which replays the proofs through the independent kernels bundled with Lean. The module `Sanity` contains further checks, among them Example 1.3 and two of the remarks after Theorem 1.1. It is built with the project and lies outside the comparison.

Table 1 lists, for each numbered statement and equation, the Lean declarations that express or prove it. The declarations `critical_passage_time_le_log`, `graph_passage_time_bounds`, `GraphBounds` and `tailBound` lie in the namespace `CriticalFPP`, and the others in `CriticalFPP.Proof` unless a prefix is shown. All files except `Solution.lean` lie in the directory `CriticalFPP`. The ancillary file `correspondence.csv` gives the full names and line numbers, and also covers the unnumbered displays outside numbered statements. In that file, *direct* means that the declaration states the same fact, *weakening* that the paper states less than the declaration, *composition* that the fact follows from the listed declarations by elementary steps, *cited* that it rests on the literature, and *none* that it has no formal counterpart.

**Table 1.** Numbered statements and equations and the corresponding Lean declarations.

| Paper | Lean declarations | Files |
|---|---|---|
| (1.1) | `tailBound` | Defs |
| Theorem 1.1 | `critical_passage_time_le_log`, `lattice` | Solution, Main |
| Theorem 1.2 | `graph_passage_time_bounds`, `GraphBounds`, `finite_graph` | Solution, Defs, Graph |
| Example 1.3 | `Sanity.parallel_edges_examples` | Sanity |
| Lemma 2.1 | `T_zero_iff`, `T_succ` | Exploration |
| Definition 2.2 | `Conn`, `Inv`, `core_ind` | Exploration |
| Lemma 2.3 | `core_ind` | Exploration |
| (2.1) | `meas` | Exploration |
| (3.1) | `psi`, `pw_eq` | Potential |
| (3.2) | `psi_self`, `psi_zero` | Potential |
| (3.3) | `psi_ge` | Potential |
| (3.4) | `psi_deriv` | Potential |
| (3.5) | `dlt` | Potential |
| Lemma 3.1 | `drift` | Potential |
| Proposition 3.2 | `gen_bound`, `tot`, `pa_eq` | Potential, Limit |
| (3.6) | `genPot`, `fac`, `core_ind` | Potential, Exploration |
| Lemma 4.1 | `T_sub` | Subdivision |
| Lemma 4.2 | `lim_bound` | Limit |
| Proposition 4.3 | `bern_bound`, `bern_graph`, `pois_graph`, `int_pois` | Limit, Graph |
| Lemma 4.4 | `bounds_of_gen`, `mean_of_gen`, `tail_of_gen` | Generating |
| Lemma 5.1 | `ham_step`, `theta_zero` | Hammersley |
| Lemma 5.2 | `theta_pos` | Peierls |
| Lemma 5.3 | `pc_spec`, `pc_props` | Peierls, Hammersley |
| Lemma 5.4 | `one_arm`, `arm_log`, `C1` | Arms, Main |
| Lemma 5.5 | `good_all`, `site_log`, `C2` | Arms, Main |
| Lemma 6.1 | `lt_gen`, `bounds_of_gen` | Passage, Generating |
| (6.1) | `markov` | Main |

The formal statements differ from those in the text in the following respects.

*Unreachable targets.* Theorem 1.2 assumes that some walk joins $S$ to $A$. The formal statement omits this hypothesis. When no such walk exists, the formal passage time is $0$ for every weighting, so that $g=1$ and the conclusions hold trivially.

*Signed form.* The induction over states in `core_ind` is stated for a general function of the passage time and a general comparison criterion. For the generating function, `genPot` takes this function to be $k\mapsto s\,z^k$, so that the formal counterpart of $Q(K,F)$ is $s\,Q(K,F)$. Each of Proposition 3.2 and Lemma 4.2 appears in Lean as one inequality for the signed quantity. The cases of Lemma 2.3 are proved inside `core_ind`, and Lemma 4.2 is an intermediate step of `lim_bound`.

*Generality.* Several formal lemmas have weaker hypotheses than their counterparts here. For instance, `drift` allows $z=1$, and `one_arm` and `good_all` hold at every parameter $p$ for which the relevant values of $\varphi_p$ are at least $1$. In Lemma 6.1, positivity of $g$ and part (ii) are proved in `lt_gen` for every nonempty $A$. The deduction of parts (i) and (iii) by `bounds_of_gen` is carried out in Lean for the targets $A=\partial B(n)$ and $A=\{x\}$ at $p=p_c$.

*Decimal values.* The formal version of Example 1.3 proves the exact values of $\mathbb{E} T$ and $g$. The decimal approximations of the logarithms are not part of it.

The remarks in Section 1.5 on other work, including the deduction for $T(0,x)$, and the improved coefficients mentioned in the introduction that follow from other preprints, are not formalized and are not used in the proofs.

## Statement on the use of AI

This work was produced by AI agents in a multi-agent proof search set up by Brandon Barker, who is responsible for its publication. No human mathematical contribution is claimed. Dates below are in US Eastern time.

*Discovery and proof.* On 30 December 2026 an agent running on Grok, while exploring the area around the critical exponents of three-dimensional percolation, found the main conclusions of Theorems 1.1 and 1.2 and wrote an informal proof. The agent read [35, 13] before it found the proof. According to the log of its commands, it came across the question in Physics Commons and read all the notes of Damböck [13]. It then chose to look for an unconditional logarithmic or polylogarithmic upper bound in every dimension $d\ge 3$, read those notes again, and read the account of Kuang [35]. Only after this did it begin numerical experiments comparing $\mathbb{E} T$ with $-\log g$. It reread both works during these experiments, before the first experiment on exploration in layers. The log records the commands of the agent and not its reasoning, so it does not show how much [13] influenced the proof. Section 1.5 compares the two arguments. The preprint [23] was submitted on 31 December 2026, after the proof had been written, and the available version of [24] is dated the same day.

*Formalization.* On 31 December 2026 a second agent running on Grok wrote the Lean proof. Another agent running on Grok then moved it from Lean v4.36.0 to v4.37.1, divided it into modules, split the single combined statement into the two theorems, and wrote the documentation of the repository.

*Literature search.* AI agents searched the literature from 30 December 2026 to 1 January 2027. The search covered arXiv, zbMATH, OpenAlex, Crossref, Semantic Scholar, Zenodo, Hexagon, the Palomar registry, collections of open problems, public repositories of proofs and homepages of authors working on the subject. It also looked for the graph inequality under other names, such as travel time, disjoint cutsets, Hamming distance and stochastic shortest paths. The preprint [23] and its companion manuscript [24] were found in the last search, on 1 January 2027. Another AI agent then compared them with this work, checked the arguments of [13] used in the combination, and deduced the bound on $T(0,x)$ sketched in Section 1.5. The proofs in [23, 24] were not verified step by step. Only parts of [32, 40] were read, [2] was read in its arXiv version, and [27] was consulted through its abstract and a transcript of the recording. Several older works are cited through later accounts, as indicated in the text. The search cannot exclude unpublished work.

*Review.* Separate reviewers running on Grok checked fidelity to the sources and novelty. Five further agents running on Grok, independent of those that wrote the proof, each examined one of fidelity, vacuity, soundness, generality and style, and all accepted the proof in its form before the move to Lean v4.37.1. Two more AI agents checked the citations and documentation of the repository. No human expert has reviewed this work.

*Writing.* An agent running on Grok wrote this paper from the Lean proof and the earlier informal account, and checked its statements against the formalization.

## References

1. L. Addario-Berry, *Critical first passage percolation. Part 1: background and behaviour on regular trees*, slides of a talk at the One World Probability Seminar, 14 May 2020, joint work with J. Hanson, <https://www.problab.ca/louigi/talks/2020-05-OWPS-crit-perc.pdf>.
2. A. Auffinger, M. Damron, and J. Hanson, *50 years of first passage percolation*, University Lecture Series, vol. 68, American Mathematical Society, Providence, RI, 2017; [arXiv:1511.03262v2](https://arxiv.org/abs/1511.03262v2).
3. B. Barker, *A logarithmic upper bound for critical first-passage percolation in every dimension*, Lean 4 formalization, 2027, <https://github.com/ProjectBarks/proofs/tree/b5d0d7ccd5724fa343832f5c12aba9823d5fb1e6>.
4. V. Beffara and H. Duminil-Copin, *The self-dual point of the two-dimensional random-cluster model is critical for $q\ge 1$*, Probab. Theory Related Fields **153** (2012), 511–542; [arXiv:1006.5073v2](https://arxiv.org/abs/1006.5073v2).
5. J. van den Berg and H. Kesten, *Inequalities with applications to percolation and reliability*, J. Appl. Probab. **22** (1985), 556–569.
6. C. E. Bezuidenhout, G. R. Grimmett, and H. Kesten, *Strict inequality for critical values of Potts models and random-cluster processes*, Comm. Math. Phys. **158** (1993), 1–16.
7. S. Bhamidi, R. Durrett, and X. Huang, *Critical first passage percolation on random graphs*, Ann. Appl. Probab. **36** (2026), 4362–4392; [arXiv:2412.03415v1](https://arxiv.org/abs/2412.03415v1).
8. Z. W. Birnbaum, J. D. Esary, and A. W. Marshall, *A stochastic characterization of wear-out for components and systems*, Ann. Math. Statist. **37** (1966), 816–825.
9. X. Cao and W. Xiao, *Disjoint paths and log-concavity in random networks*, Zenodo, 2026, <https://zenodo.org/records/25720964>.
10. R. Cerf, *$\theta(p_c,\mathbb{Z}^d)=0$?*, preprint, 2026, [arXiv:2608.23661v1](https://arxiv.org/abs/2608.23661v1).
11. J. T. Chayes, L. Chayes, and R. Durrett, *Critical behavior of the two-dimensional first passage time*, J. Statist. Phys. **45** (1986), 933–951.
12. L. Chayes, *On the critical behavior of the first passage time in $d\ge 3$*, Helv. Phys. Acta **64** (1991), 1055–1071.
13. J. Damböck, *A conditional logarithmic upper bound and a volume criterion for critical passage in three dimensions*, Physics Commons, problem PC-8770, 2026, <https://github.com/OpenRSI-Foundation/physics-commons/issues/10500>; notes at <https://github.com/JD-AI-Research-Labs/physics-commons-pc8770/tree/6667b1473b53f32c64dca1ee6cf2987496d80d88>.
14. M. Damron and W.-K. Lam, *Asymptotics for first passage percolation on logarithmic subgraphs of $\mathbb{Z}^2$*, preprint, 2025, [arXiv:2502.18235v2](https://arxiv.org/abs/2502.18235v2).
15. M. Damron, W.-K. Lam, and X. Wang, *Asymptotics for 2D critical first passage percolation*, Ann. Probab. **45** (2017), 2941–2970; [arXiv:1505.07544v2](https://arxiv.org/abs/1505.07544v2).
16. H. Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli percolation and the Ising model*, Comm. Math. Phys. **343** (2016), 725–745; [arXiv:1502.03050v3](https://arxiv.org/abs/1502.03050v3).
17. Y. Feng, *Polynomial decay of the one-arm probability for critical percolation in dimensions three and higher*, preprint, 2026, [arXiv:2612.24674v2](https://arxiv.org/abs/2612.24674v2).
18. N. Gladkov, *Percolation inequalities and decision trees*, preprint, 2024, [arXiv:2408.08457v2](https://arxiv.org/abs/2408.08457v2).
19. G. Grimmett, *Percolation*, 2nd ed., Grundlehren der mathematischen Wissenschaften, vol. 321, Springer-Verlag, Berlin, 1999.
20. G. R. Grimmett, A. E. Holroyd, and G. Kozma, *Percolation of finite clusters and infinite surfaces*, Math. Proc. Cambridge Philos. Soc. **156** (2014), 263–279; [arXiv:1303.1657v2](https://arxiv.org/abs/1303.1657v2).
21. G. R. Grimmett and M. S. T. Piza, *Decay of correlations in subcritical Potts and random-cluster models*, Comm. Math. Phys. **189** (1997), 465–480.
22. H. Guo, X. Li, and Y. Zeng, *A pointwise lower bound for one-arm probabilities in critical Bernoulli percolation*, preprint, 2026, [arXiv:2612.44905v1](https://arxiv.org/abs/2612.44905v1).
23. H. Guo, X. Li, and Y. Zeng, *Quasi-multiplicativity and scaling relations in three-dimensional critical percolation*, preprint, 2026, [arXiv:2612.50439v1](https://arxiv.org/abs/2612.50439v1).
24. H. Guo, X. Li, and Y. Zeng, *An improved one-arm lower bound for three-dimensional critical percolation*, preliminary version, 31 December 2026, <https://faculty.bicmr.pku.edu.cn/~xinyili/3D_LB.pdf>.
25. J. M. Hammersley, *Percolation processes: lower bounds for the critical probability*, Ann. Math. Statist. **28** (1957), 790–795.
26. J. M. Hammersley and D. J. A. Welsh, *First-passage percolation, subadditive processes, stochastic networks, and generalized renewal theory*, Proc. Internat. Res. Semin., Statist. Lab., Univ. California, Berkeley, Calif., Springer-Verlag, New York, 1965, pp. 61–110.
27. J. Hanson, *Critical first-passage percolation (part 2)*, recording of a talk at the One World Probability Seminar, 14 May 2020, joint work with L. Addario-Berry, <https://www.youtube.com/watch?v=-DKVRLLExIs>.
28. T. E. Harris, *A lower bound for the critical probability in a certain percolation process*, Proc. Cambridge Philos. Soc. **56** (1960), 13–20.
29. J. Jorritsma, *Exploration-based proof of the Kozma–Nitzan inequality*, preprint, 2026, [arXiv:2612.12949v1](https://arxiv.org/abs/2612.12949v1).
30. H. Kesten, *Aspects of first passage percolation*, École d'été de probabilités de Saint-Flour XIV–1984, Lecture Notes in Math., vol. 1180, Springer, Berlin, 1986, pp. 125–264.
31. H. Kesten, *Scaling relations for 2D-percolation*, Comm. Math. Phys. **109** (1987), 109–156.
32. H. Kesten, *On the speed of convergence in first-passage percolation*, Ann. Appl. Probab. **3** (1993), 296–338.
33. H. Kesten, *Some highlights of percolation*, Proceedings of the International Congress of Mathematicians, Vol. I (Beijing, 2002), Higher Ed. Press, Beijing, 2002, pp. 345–362; [arXiv:math/0212398v1](https://arxiv.org/abs/math/0212398v1).
34. H. Kesten and Y. Zhang, *A central limit theorem for “critical” first-passage percolation in two dimensions*, Probab. Theory Related Fields **107** (1997), 137–160.
35. F.-Y. Kuang, *A lower tail bound from disjoint open arms*, Physics Commons, problem PC-8770, 2026, <https://github.com/OpenRSI-Foundation/physics-commons/issues/9231>.
36. N. Kubota and M. Takei, *Comparison of limit shapes for Bernoulli first-passage percolation*, Int. J. Math. Ind. **14** (2022), Paper No. 2250005; [arXiv:2205.14355v1](https://arxiv.org/abs/2205.14355v1).
37. R.-J. Li, K. Wu, and C.-L. Yao, *Sharp asymptotics for critical first-passage percolation in a half-plane*, preprint, 2026, [hexagon:2612.07822](https://hexagonmath.org/2612.07822).
38. Y. R. Pei, *The time constant of critical first-passage percolation on the square lattice*, preprint, 2026, [hexagon:2612.07450](https://hexagonmath.org/2612.07450).
39. J. Verges, *Distribution tail of the distance to infinity in supercritical bond percolation*, preprint, 2026, [arXiv:2610.18033v1](https://arxiv.org/abs/2610.18033v1).
40. Y. Zhang, *Double behavior of critical first-passage percolation*, Perplexing problems in probability, Progr. Probab., vol. 44, Birkhäuser Boston, Boston, MA, 1999, pp. 143–158.
