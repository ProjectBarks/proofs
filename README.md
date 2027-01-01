# A logarithmic upper bound for critical first-passage percolation in every dimension

A Lean 4 proof of an inequality for passage times on arbitrary finite graphs, from which it follows that in critical Bernoulli first-passage percolation on $\mathbb{Z}^d$ the passage time from the origin to distance $n$ grows at most like $\log n$ for every $d \ge 2$.

## Abstract

Let $G$ be a finite directed or undirected multigraph whose edges carry independent weights, each either equal to $0$ with some positive probability and $1$ otherwise, or Poisson distributed. Let $T$ be the passage time between two sets of vertices, $g = \mathbb{P}(T = 0) > 0$ and $\mu = -\log g$. We prove that $\mathbb{E}\, T \le \mu$; $\mathbb{E}\, z^T \ge g^{1-z}$ for $0 < z < 1$ and $\mathbb{E}\, z^T \le g^{1-z}$ for $z > 1$; and $\mathbb{P}(T \ge k) \le e^{-\mu}(e\mu/k)^k$ for every real $k > \mu$. For a Poisson variable of mean $\mu$ the generating function bounds hold with equality and the tail bound is the Chernoff bound.

We apply this inequality, in every dimension $d \ge 2$, to critical Bernoulli first-passage percolation. There each nearest-neighbour edge of $\mathbb{Z}^d$ independently has passage time $0$ with probability $p_c$, the critical probability of bond percolation, and $1$ otherwise. The passage time $T(0, A)$ is the least number of edges of weight $1$ on a path from the origin to the set $A$. Write $T_n = T(0, \partial B(n))$ for the boundary of the box $B(n) = [-n, n]^d$.

Let $\pi(n) = \mathbb{P}(T_n = 0)$ be the one-arm probability. There is a constant $C$ depending only on $d$ such that, for all $n \ge 2$,
$$\mathbb{E}\, T_n \le -\log \pi(n) \le \tfrac{d-1}{2}\log n + C,$$
which reads $\mathbb{E}\, T_n \le \log n + C$ on $\mathbb{Z}^3$. Almost surely $\limsup_{n\to\infty} T_n/\log n \le \limsup_{n\to\infty} (-\log \pi(n))/\log n \le (d-1)/2$. For point-to-point times, $\mathbb{E}\, T(0, x) \le -\log \mathbb{P}(T(0,x) = 0) \le C \log n$ when $\|x\|_\infty = n \ge 2$, and almost surely $T(0, x) \le C' \log \|x\|_\infty$ for all but finitely many $x$. The tail bound above holds for $T_n$ and $T(0,x)$. The method gives no lower bound.

In two dimensions Chayes, Chayes and Durrett [3, Theorem 3.3] proved in 1986 that the expected passage time is of order $\log n$. Chayes [4, Theorem B] proved in 1991, by an argument valid for every $d \ge 2$, that $T(0, n e_1) = o(n^\varepsilon)$ almost surely for every $\varepsilon > 0$, and Kesten [5, Remark 3] remarked in 1993 that the argument can be sharpened, to $\exp(C\sqrt{\log n})$ as reported in [7, Section 1.3]. Kesten [2] asked in 2002 for an improved bound in dimension three and higher. Auffinger, Damron and Hanson [1] asked in their survey whether $\mathbb{E}\, T_n \asymp \log n$ for $d = 3$. The bound above gives the upper half of that question.

For $d = 3$ both halves also follow from other recent work. Damböck [12] derived $\mathbb{E}\, T_n \asymp \log n$ from hypotheses on critical percolation, and Theorem 1.1 of the preprint of Guo, Li and Zeng [32], submitted after the present proof was found, verifies these hypotheses. That theorem relies on Theorem 0.2 of their companion manuscript [33], a working draft of 31 December 2026. Together [12] and [32] give $\mathbb{E}\, T_n \asymp \log n$ on $\mathbb{Z}^3$ with an exponential upper tail and almost sure bounds, and logarithmic point-to-point bounds on $\mathbb{Z}^3$ follow readily from the same ingredients. The present argument rests on an inequality for general graphs and applies in every $d \ge 2$, including $d \ge 4$. On $\mathbb{Z}^3$ it adds the explicit bound $\mathbb{E}\, T_n \le -\log \pi(n)$ and the Poisson tail.

The proof explores the graph in layers of equal passage time. A potential in two variables, the chance that the current layer still reaches the target and the chance that a fresh start from the explored set reaches it, controls the generating function up to an error quadratic in the probability that an edge is closed. Subdividing every edge into many pieces removes this error. On the lattice the bound passes from growing finite boxes to $\mathbb{Z}^d$ and is combined with the classical estimate $\pi(n) \ge c\, n^{-(d-1)/2}$. Everything, including this estimate and $0 < p_c < 1$, is proved in Lean. [PROOF.md](PROOF.md) describes the argument.

## Question and result

| Original question | Statement proved | Lean theorem |
|---|---|---|
| No source poses this question. It is the inequality behind both answers below. | On every finite multigraph with independent Bernoulli or Poisson edge weights, if $g = \mathbb{P}(T=0) > 0$ then $\mathbb{E}\, T \le -\log g$, with the generating function and tail bounds stated above. | `CriticalFPP.graph_passage_time_bounds` |
| Auffinger, Damron and Hanson [1], arXiv:1511.03262v2, Section 3.7.1, Question 19 (p. 71, repeated in Section 8, p. 147): "Let $d = 3$ and $\mathbb{P}(\tau_e = 0) = p_c = 1 - \mathbb{P}(\tau_e = 1)$. Is it true that $\mathbb{E}\, T(0, \partial B(n)) \asymp \log n$?" | The upper half only, for every $d \ge 2$: $\mathbb{E}\, T_n \le -\log \pi(n) \le \frac{d-1}{2}\log n + C$ for $n \ge 2$, so $\mathbb{E}\, T_n \le \log n + C$ for $d = 3$. The method gives no lower bound. For $d = 3$ both halves follow from [12] together with [32, Theorem 1.1]. | `CriticalFPP.critical_passage_time_le_log` |
| Kesten [2], arXiv:math/0212398v1, Section 4, Open problem 6 (p. 356), on the least number $N(v)$ of closed vertices on a path from $0$ to $v$: "Improve the bound for $N(v)$ and find a limit theorem for $N(v)$ in dimension $\ge 3$." | For bond percolation and every $d \ge 2$: $\mathbb{E}\, T(0, x) \le C \log \|x\|_\infty$, and almost surely $T(0, x) \le C' \log \|x\|_\infty$ for all but finitely many $x$. No limit theorem is proved. For $d = 3$ logarithmic bounds also follow from the ingredients of [12] and [32]. | `CriticalFPP.critical_passage_time_le_log` |

The unselected checks `CriticalFPP.Sanity.upper_half` and `CriticalFPP.Sanity.chayes` derive from the lattice theorem the form $\mathbb{E}\, T_n \le K \log n$ on $\mathbb{Z}^3$ and, for $d \ge 3$, the theorem of Chayes [4, Theorem B], which is also stated in [1, Theorem 3.42].

`lake comparator` matches the proofs in `Solution.lean` against the statements in `Challenge.lean` and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Prior work

### Critical first-passage percolation

First-passage percolation was introduced by Hammersley and Welsh [37]. Kesten [38, Theorem 6.1] showed that the time constant $\lim_{n\to\infty} T(0, n e_1)/n$ vanishes if and only if the probability that an edge has weight $0$ is at least $p_c$; see [1, Theorem 2.5].

| Result | Source |
|---|---|
| $d = 2$: the expected passage time in the critical Bernoulli case is of order $\log n$ | Chayes, Chayes and Durrett [3, Theorem 3.3]; see [1, p. 70] |
| $d = 2$: a central limit theorem for critical laws whose positive weights are bounded away from zero | Kesten and Zhang [39]; see [1, Theorem 3.45] |
| $d = 2$: the order of the mean and variance for general critical edge laws under mild moment assumptions | Damron, Lam and Wang [7, Theorems 1.2 and 1.5] |
| $d = 2$: recent work on planar lattices | Pei [30]; Li, Wu and Yao [31] |
| $T(0, n e_1)/n^\varepsilon \to 0$ almost surely for every $\varepsilon > 0$, by an argument valid for every $d \ge 2$ | Chayes [4, Theorem B] |
| Just below $p_c$, the time constant is at most a constant times $\xi(p)^{-(1-\varepsilon)}$, where $\xi(p)$ is the correlation length | Chayes [4, Theorem A], the main result of that paper |
| The remark that Chayes's argument can be sharpened, reported as $T(0, n e_1) \le \exp(C\sqrt{\log n})$ for large $n$ almost surely | Kesten [5, Remark 3]; see [7, Section 1.3] |
| Large $d$: a lower bound of order $\log\log n$ on the expected passage time, reported as $\mathbb{E}\, T_n \ge C \log\log n$ | Zhang [6]; see [8, Section 4] |
| $d = 3$: an almost sure lower bound of order $\log\log n$ on $T_n$, taking as input the polynomial decay of $\pi(n)$ in the preprint [16, Theorem 1] | Kuang [11], December 2026 |
| $d = 3$: a logarithmic upper bound on $T_n$ under the hypothesis $\pi(s)/\pi(r) \le C (r/s)^a$ for some $a < 1$ and all $1 \le s \le r$, and $\mathbb{E}\, T_n \asymp \log n$ with almost sure bounds in both directions under a further hypothesis | Damböck [12], December 2026 |
| $d = 3$: estimates on critical percolation that verify the hypotheses of [12], relying on [33, Theorem 0.2] | Guo, Li and Zeng [32, Theorem 1.1], 31 December 2026 |

Auffinger, Damron and Hanson [1, p. 69] wrote that at criticality "we do not know even the growth rate of $T(0,x)$" and called the bounds of Chayes and Kesten "the extent of knowledge on the critical case in general". After Question 19 they observed [1, p. 71] that for large $d$ it is conceivable that $T_n \ll \log n$. Bhamidi, Durrett and Huang [9, Section 1] call the questions in $d > 2$ "difficult open problems". On 29 December 2026 a maintainer of the collection Physics Commons, where the question is listed as PC-8770, confirmed that "the question whether the mean passage time is of order $\log n$ remains open" ([issue 13815](https://github.com/OpenRSI-Foundation/physics-commons/issues/13815)).

In a seminar talk in May 2020 [10], joint with Addario-Berry [34], Hanson announced results for $d > 6$ under the assumption that $\mathbb{P}(T(0,x) = 0)$ is of order $\|x\|_\infty^{2-d}$. For critical laws whose positive weights have infimum $\delta > 0$, he stated that almost surely $T_n/\log_2\log_2 n$ converges to $\delta$ for $d \ge 8$ and to $3\delta/2$ for $d = 7$. We found no written account of that work. Zhang's lower bound and this announcement suggest that in high dimensions the bound proved here is far from the true order.

### Recent work in three dimensions

Write $x \leftrightarrow y$ if an open path joins $x$ and $y$, and $\tau(x) = \mathbb{P}(T(0,x) = 0)$. Damböck [12] derived a logarithmic upper bound on $T_n$ for $d = 3$ from the hypothesis $\pi(s)/\pi(r) \le C (r/s)^a$ stated above. Under the additional hypothesis $\sum_{x \in B(r)} \tau(x) \ge c\, r^3 \pi(r)^2$ he obtained $\mathbb{E}\, T_n \asymp \log n$ and almost sure bounds in both directions. His lower bound needs only that $\mathbb{P}(B(r) \leftrightarrow \partial B(Mr))$ is bounded away from $1$ for some fixed $M$ [12, Section 2 of `passage.md`].

In a preprint submitted on 31 December 2026, after the present proof was found, Guo, Li and Zeng [32, Theorem 1.1] show that for $d = 3$ there are $0 < \kappa \le a < 1$ such that for $1 \le r \le R$ the ratio $\pi(R)/\pi(r)$ and the probability $\mathbb{P}(B(r) \leftrightarrow \partial B(R))$ are comparable and lie between $c (r/R)^a$ and $C (r/R)^\kappa$, and that $\tau(x) \asymp \pi(n)^2$ for $x \in \partial B(n)$ and $\sum_{x \in B(n)} \tau(x) \asymp n^3 \pi(n)^2$. These estimates verify both hypotheses of [12] and the condition used for its lower bound. The two works together give, for $d = 3$, $\mathbb{E}\, T_n \asymp \log n$, the tail bound $\mathbb{P}(T_n > C \log n + u) \le C e^{-cu}$ and almost sure bounds $c \log n \le T_n \le C \log n$ for large $n$ [12, (6) of `paths.md` and Section 2 of `passage.md`]. This answers Question 19 of [1] affirmatively. None of these works states the combination, and [32] and [33] do not discuss passage times.

The proof of [32, Theorem 1.1] first treats certain record radii and passes to all radii with an estimate on $\mathbb{P}(B(r) \leftrightarrow \partial B(R))$, quoted as [32, Theorem A] from Theorem 0.2 of the companion manuscript *An improved one-arm lower bound for three-dimensional critical percolation* [33], a working draft of 31 December 2026. That manuscript, which [32] cites as in preparation and under another title, gives a written proof of the estimate by contradiction, so the exponent $a$ has no explicit value. All logarithmic bounds obtained from the combination depend on this estimate. The argument of [12] needs a relative bound on $\pi(s)/\pi(r)$ with exponent less than $1$. We know of no such bound for $d \ge 4$, and the estimates for $4 \le d \le 6$ in [33, Remark 6.1] do not provide one.

Neither [12] nor [32] treats $T(0,x)$, but for $d = 3$ logarithmic point-to-point bounds follow readily from the same ingredients. Let $A_j$ be the set of vertices $y$ with $T(0,y) \le j$, let $\|x\|_\infty = n$ be large, and reveal $A_j$ for increasing $j$ until it meets $\partial B(\lfloor n/4 \rfloor)$. Suppose that $A_j$ meets $x + B(r)$ at a vertex $v$ and misses $Y = x + B(\lfloor r/2 \rfloor)$, starting with $r = n$. Choose a path $\sigma$ in $A_j$ from $v$ to $v + \partial B(\lfloor r/4 \rfloor)$ and mark its first vertex at each distance from $v$. Every $y \in Y$ is within distance $2r$ of every mark, so [32, (2.4) and (4.10)] and $\sum_{i \le r} \pi(i) \le C r \pi(r)$ give $\mathbb{P}(y \leftrightarrow \sigma) \ge c\, \pi(r)$. If $X$ is the number of $y \in Y$ joined to $\sigma$, then $\mathbb{E}\, X \ge c\, r^3 \pi(r)$ and, as in the lower tail estimate of [32, Section 5], $\mathbb{E}\, X^2 \le (\mathbb{E}\, X)^2 + C r^3 \pi(r)\, \mathbb{E}\, X$. Hence in a fresh configuration $\sigma$ is joined to $Y$ with probability bounded below; compare the estimate for two paths in [32, Section 6]. By the comparison of [12, Section 2 of `paths.md`], each halving of $r$ costs a number of steps that is conditionally dominated by a fixed geometric variable, and below a fixed radius the remaining cost is bounded. The exponential moment argument of [12] then gives $\mathbb{P}(T(0,x) > C \log n + u) \le C e^{-cu}$. Consequently $\mathbb{E}\, T(0,x) = O(\log n)$, and a union bound with the Borel–Cantelli lemma gives the almost sure bound $T(0,x) \le C' \log \|x\|_\infty$ for all but finitely many $x$.

The constants in these bounds are unspecified. On $\mathbb{Z}^3$ the lattice theorem adds the comparisons $\mathbb{E}\, T_n \le -\log \pi(n)$ and $\mathbb{E}\, T(0,x) \le -\log \tau(x)$, the coefficient $1$, the Poisson tail bound for every $k > \mu$, and an almost sure coefficient equal to $\limsup_{n\to\infty} (-\log \pi(n))/\log n$. These works contain no counterpart of the inequality on general graphs. The present proof needs only the connection probability at the scale in question and is self-contained.

### Bounds on general graphs

- **Disjoint occurrence.** The event $\{T \ge k\}$ is the disjoint occurrence of $k$ closed cutsets, so the van den Berg–Kesten inequality [19] gives $\mathbb{P}(T \ge k) \le (1-g)^k$ and $\mathbb{E}\, T \le (1-g)/g$. Chayes [4, Proposition 2] considers a box that is crossed at cost zero with probability at least $c$ and bounds the probability that the crossing time exceeds $n$ by $(1-c)^n$, by conditioning on successive disjoint separating surfaces or alternatively with the van den Berg–Kesten inequality. Estimates of this kind are in current use, for example between (2.7) and (2.8) of [21] for the number of disjoint open crossings and in [20, Lemma 14.1].
- **Layered exploration.** Cerf [20, Section 14] studies the same kind of quantity for site percolation on $\mathbb{Z}^d$, under the name travel time, when $\theta(p) > 0$. When the travel time from a vertex to the boundary of a finite domain is at least $t$, there are $t$ disjoint sets of closed sites separating the vertex from the boundary, and his Lemma 14.1 bounds the probability of this event by $(1-\theta(p))^t$ with the van den Berg–Kesten inequality. Exploring shell by shell, his Proposition 14.4 improves this to a product of factors, one for each layer, each equal to the probability that an $\ell^1$ ball around the starting vertex is not joined to infinity. Hanson [10] describes the growth of the set of vertices reachable at cost at most $k$ as the attachment of open clusters in a refreshed environment outside the previous set. Verges [26] studies the tail of the distance to infinity above $p_c$.
- **Damböck's method.** Damböck [12, Section 2 of `paths.md`] also reveals successive layers of equal passage time, outside which the edges remain unexamined. He chooses one path in the explored set and considers a fresh configuration in which the examined edges are sampled again. If the path is joined to twice the distance in this configuration, then the next layer reaches that distance. A second moment estimate on the cubic lattice bounds the probability of this event from below, which bounds the increment over each dyadic scale by a geometric random variable. The present proof shares with [12], [20] and [10] the exploration in layers, and with [12] the use of the connection probability from the explored set, or part of it, in a fresh configuration. The rest of the method differs: the present proof compares the passage time with the connection probability on an arbitrary finite graph, by an induction over single edges that uses the whole explored set. The agent that found the proof had read [12] beforehand; see the AI disclosure below.
- **Hamming distance.** For a connection event, $T$ is the Hamming distance $H_A$ to that event. For a common parameter $p$, the differential inequality $(d/dp)\, \mathbb{P}_p(A) \ge 4\, \mathbb{P}_p(A)\, \mathbb{E}_p H_A$ holds for every increasing event $A$ on a finite graph; see [22, Proposition 10], which refers to Grimmett and Piza [36] and, for the main step of its proof, to the formula for the derivative in Bezuidenhout, Grimmett and Kesten [35, Proposition 4]. Integrating between two parameters $p_1 < p_2$ gives $\mathbb{E}_{p_2} H_A \le \log(\mathbb{P}_{p_2}(A)/\mathbb{P}_{p_1}(A))/(4(p_2-p_1))$ [22, (3.2)]. This needs a lower bound on the connection probability at the smaller parameter, which decays exponentially in $n$ below $p_c$. In the proof of [3, Theorem 3.1], Chayes, Chayes and Durrett observe that for $0 < z < 1$ one has $\mathbb{E}_p z^T \le \mathbb{P}_{p+(1-p)z}(T = 0)$, since opening each closed edge independently with probability $z$ raises the parameter to $p+(1-p)z$. With Jensen's inequality this gives a lower bound on $\mathbb{E}_p T$ in terms of the connection probability at a larger parameter. The inequality proved here uses the connection probability at a single parameter.
- **Reliability.** The closure theorem of Birnbaum, Esary and Marshall [23, Theorem 4.2] for distributions with increasing failure rate average implies, in the Poisson model, that scaling all rates by $\theta \in (0,1)$ gives a connection probability of at least $g^\theta$. The bound on $\mathbb{E}\, z^T$ for $z < 1$ is stronger; see [PROOF.md](PROOF.md), Section 11.
- **Disjoint paths.** Gladkov [24, Conjecture 10.2] conjectured a related comparison with the Poisson law for the number of edge-disjoint open paths between two vertices. Edge-disjoint paths are dual to the cutsets counted by $T$ only in planar graphs with both vertices on the same face. Cao and Xiao [25, Theorem 1] claim a proof of his weaker conjecture [24, Conjecture 1.4] that the tail of that number is log-concave, as a case of a statement on maximum flows with independent capacities [25, Theorem 2]. They leave the comparison with the Poisson law open and observe that its proof would require more than the polynomial property they use [25, Section 5.2].

## What is new and what was known

- **New, to our knowledge:** the bound $\mathbb{E}\, T \le -\log \mathbb{P}(T = 0)$ and the Poisson-type generating function and tail bounds on every finite graph; the two-variable potential (`CriticalFPP.Proof.psi`) that proves them; the unconditional logarithmic upper bounds for critical passage times in every dimension $d \ge 4$, in mean and almost surely, for $T_n$ and for $T(0,x)$; and, for $d = 3$, the comparisons $\mathbb{E}\, T_n \le -\log \pi(n) \le \log n + C$ and $\mathbb{E}\, T(0,x) \le -\log \mathbb{P}(T(0,x) = 0)$, the Poisson tail and the almost sure coefficient.
- **Overlap for $d = 3$:** logarithmic upper bounds on $T_n$ and $T(0,x)$, in mean and almost surely and with exponential tails, also follow from [12] together with [32, Theorem 1.1], relying on [33, Theorem 0.2], as described above. The present proof was found before [32] was submitted.
- **Known case:** for $d = 2$ the order $\log n$ was proved in [3, Theorem 3.3]. The upper bound in that case is contained in the lattice theorem.
- **Known lemmas folded into the lattice theorem,** all proved again in Lean in the namespace `CriticalFPP.Proof`:
  - Hammersley's observation [13, Theorems 1 and 2] that the expected number of open exits from the cluster of the origin in a box is at least $1$ at $p_c$ (`ham_step`, `pc_spec`). A similar recursion is [18, Lemma 1.5].
  - The lower bound $\pi(n) \ge c\, n^{-(d-1)/2}$ (`one_arm`). Grimmett, Holroyd and Kozma [15, after (4.5)] note that an argument of the kind used by Kesten [14, Section 5] on $\mathbb{Z}^2$ extends to give this bound for $d \ge 2$. As Feng [16, Section 5] shows, it also follows from Hammersley's observation, and the proof follows that section.
  - The Harris inequality [17] (`harris`) and $0 < p_c < 1$, with $p_c < 1$ obtained by a Peierls argument (`theta_pos`).
- **Known ingredients:** exploring a graph in layers of equal passage time, as in [20], [10] and [12], and using the connection probability in a fresh configuration, as in [12]; induction along the exploration of a cluster, which also appears in recent proofs of the Kozma–Nitzan inequality such as [27]; the Chernoff bound and the Borel–Cantelli lemma.
- The proof uses neither the recent results on $\theta(p_c) = 0$ nor the estimates of [32] and [33], and assumes nothing about $\theta(p_c)$.

## Novelty search

To our knowledge, no other public work proves $\mathbb{E}\, T \le -\log \mathbb{P}(T=0)$ or the generating function bounds on general graphs, or an unconditional logarithmic upper bound for critical first-passage times in any dimension $d \ge 4$. For $d = 3$, logarithmic bounds follow from [12] together with [32], as described above.

AI agents searched the literature on 30 and 31 December 2026 (US Eastern time), in two passes of 456 and 166 queries and lookups followed by a shorter refresh on 31 December. The searches covered arXiv, including about 55 full texts; zbMATH, OpenAlex, Crossref and Semantic Scholar, including works citing [4], [6] and [7]; Zenodo, Hexagon, HAL, DataCite, aiXiv, rStation, LiuXiv and World Research State; the Palomar registry; Physics Commons, Left to Solve and other collections of open problems; more than 200 public repositories of proofs, including unmerged branches; GitHub; MathOverflow; and homepages of authors of [1], [7], [9], [16] and [18]. They also looked under other names for the same quantity, such as travel time, number of closed edges, disjoint cutsets, Hamming distance to an event and stochastic shortest paths. The recent preprints on critical first-passage percolation that were found, among them [30] and [31], concern planar lattices.

A further refresh on 1 January 2027 covered arXiv, GitHub, Physics Commons, Hexagon, Zenodo, other preprint servers, an index of public proof repositories, full texts in the Internet Archive and the homepages of authors. It found the preprint [32], submitted on 31 December 2026 after the proof was found, and its companion manuscript [33]. Another AI agent compared these works with the present result, checked the arguments of [12] used in the combination, and deduced the logarithmic bound on point-to-point passage times for $d = 3$ sketched above. The proofs in [32] and [33] were not verified step by step.

A further AI agent read [4] and [25] in full and checked the passages cited above from [3], [13], [14], [15], [35], [12], [29], [32] and [33] against the original texts. Hanson's talk [10] was consulted through its abstract and a transcript of the recording. Of [6] only the abstract and the first two pages were read, and of [5] the introduction. The survey [1] was read in its arXiv version. Several older works are cited through later accounts, as indicated in the text. In the searches of December 2026 only an archived copy of Cerf's homepage was available. The older literature on network reliability was searched by keywords, and an occurrence of the graph inequality under other wording cannot be fully excluded. The search cannot exclude unpublished work.

## Scope

- **Both theorems are proved in full in Lean,** with no result assumed from the literature.
- **Upper bounds only.** The method gives no lower bound, so the lattice theorem covers only the upper half of Question 19 of [1]. For $d = 3$ the matching lower bound $\mathbb{E}\, T_n \ge c \log n$ follows from [12] together with [32, Theorem 1.1]. No limit theorem of the kind asked for in [2] is proved.
- **High dimensions.** The constant $(d-1)/2$ comes from the classical lower bound on $\pi(n)$. In high dimensions the bound is far from the order $\log\log n$ that [6] and [10] suggest there. Clause (c) of the lattice theorem turns any better lower bound on $\pi(n)$ into a better almost sure bound.
- **Weights and structure.** The graph inequality is proved for independent weights that are either all Bernoulli or all Poisson, possibly with different parameters on different edges. A graph is entirely directed or entirely undirected. The inequality relies on path structure and fails for general coherent systems.
- **Side remarks.** Sharper constants from stronger one-arm bounds, general edge laws through their conditional mean, the regimes above and below $p_c$, other transitive graphs, site percolation and hypergraphs are discussed informally in [PROOF.md](PROOF.md), Section 11. They are outside the result claimed here. The consequences drawn above from [12], [32] and [33], including the deduction for $T(0,x)$, are likewise outside Lean and are not used in the proofs.

### Differences from the sources

- **One side of the comparison.** The survey [1] does not define $\asymp$. It uses the sign for the result of [3], which [8, Section 4] states as $C_1 \log n \le \mathbb{E}\, T_n \le C_2 \log n$. Only the upper inequality is proved, in the form $\mathbb{E}\, T_n \le \frac{d-1}{2}\log n + C$ for $n \ge 2$.
- **Dimension.** Question 19 concerns $d = 3$. The theorem covers every $d \ge 2$.
- **Critical probability.** The survey calls $p_c$ the critical threshold for bond percolation and gives no formula. Lean uses $p_c = \inf\{p \in [0,1] : \theta(p) > 0\}$, as in [16, Section 1], and proves $0 < p_c < 1$.
- **Box.** Section 3.7.1 of [1] defines $B(n) = [-n,n]^2$. The $d$-dimensional box and its boundary $\{x : \|x\|_\infty = n\}$ are those of [1, Section 4.1, pp. 74–75].
- **Walks.** Passage times are infima over finite walks, which may repeat edges, while a path in [1, Section 1.1] has consecutive edges sharing exactly one endpoint. For nonnegative weights the infima agree. Only lattice points are considered.
- **Bonds and sites.** Kesten [2, (4.19)] defines $N(v)$ with closed vertices and then discusses it for bond percolation. The theorem treats bond percolation.
- **Unreachable targets.** If no walk joins the two vertex sets in a finite multigraph, `passageTime` is $0$ for every weighting, so $g = 1$ and the bounds hold trivially.
- **Almost sure bound.** In clause (c) of the lattice theorem the almost sure event is taken for each fixed $L$ and $\varepsilon$.
- **Numbering.** Question, theorem, section and page numbers of [1] refer to arXiv:1511.03262v2. The 2017 book numbers questions by section.

## Layout

| Path | Content |
|---|---|
| `Challenge.lean` | The definitions and the two statements, importing only Mathlib |
| `Solution.lean` | The same theorems with their proofs |
| `comparator-critical-fpp-log-bound.json` | Configuration for `lake comparator` |
| `CriticalFPP/Defs.lean` | The definitions used by the proof |
| `CriticalFPP/Basic.lean` | Finite expectations and weighted walks |
| `CriticalFPP/Exploration.lean` | Layered exploration and induction over its states |
| `CriticalFPP/Potential.lean` | The two-variable potential |
| `CriticalFPP/Subdivision.lean` | Subdivision of edges |
| `CriticalFPP/Generating.lean` | Mean and tail bounds from the generating function |
| `CriticalFPP/Limit.lean` | Removal of the error in the limit of fine subdivisions |
| `CriticalFPP/Graph.lean` | The graph inequality for Bernoulli and Poisson weights |
| `CriticalFPP/Local.lean` | Local events in an infinite product and the Harris inequality |
| `CriticalFPP/Lattice.lean` | Boxes, connectivity and symmetries of the lattice |
| `CriticalFPP/Hammersley.lean` | Hammersley's lemma |
| `CriticalFPP/Peierls.lean` | The Peierls argument and $0 < p_c < 1$ |
| `CriticalFPP/Arms.lean` | Lower bounds on connection probabilities |
| `CriticalFPP/Passage.lean` | Passage from finite boxes to the lattice |
| `CriticalFPP/Main.lean` | Assembly of the lattice theorem |
| `CriticalFPP/Sanity.lean` | Checks on the definitions; outside the compared theorems |
| `PROOF.md` | Account of the proof |
| `formalization.yaml` | Metadata on provenance, automation and review |
| `scripts/verify.sh` | Build and verification script |
| `.github/workflows/` | Rebuild on push, and Palomar preflight on push to the branch `palomar-critical-fpp-log-bound` |

## Building and verifying

The project uses Lean v4.37.1 and Mathlib at the commit pinned in `lakefile.toml`. With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
```

To check the proof against the statements (Linux, with `bubblewrap` and `python3`):

```sh
scripts/verify.sh          # Lean's kernel and the independent con-ron kernel
scripts/verify.sh --full   # every kernel bundled with Lean
```

The script confirms that all dependencies are at their pinned commits and ends with `VERIFIED`.

## AI disclosure and review

The proof and the formalization were produced autonomously by two AI agents running on Grok, in a multi-agent proof search set up by Brandon Barker. On 30 December 2026 (US Eastern time) one agent, exploring critical exponents of three-dimensional percolation, found the proof and wrote it informally, saving it at 9:53 p.m. On 31 December 2026 a second agent wrote the Lean formalization.

The agent that found the proof read the notes of Damböck [12] and Kuang [11] before finding it. According to the log of its commands, it came across the question in Physics Commons and read all of Damböck's notes. It then chose to look for an unconditional logarithmic or polylogarithmic upper bound in every dimension $d \ge 3$, read those notes again, and read Kuang's account. Only after this did it begin numerical experiments comparing $\mathbb{E}\, T$ with $-\log g$. It reread both works during these experiments, before the first experiment on exploration in layers. The log records the commands of the agent and not its reasoning, so it does not show how much Damböck's notes influenced the proof.

The proof shares with Damböck's argument, and with earlier work of Cerf [20] and Hanson [10], the exploration of the graph in layers of equal passage time. Both this proof and Damböck's use the probability of a connection from the explored set, or part of it, in a configuration in which the examined edges are sampled afresh. The rest of the method differs: Damböck estimates, by a second moment argument on the cubic lattice, the chance that one path in the explored set connects to the next scale, whereas this proof compares the passage time with the connection probability on an arbitrary finite graph by an induction over single edges. The proof was found before the preprint of Guo, Li and Zeng [32], which was submitted on 31 December 2026. The available version of its companion manuscript [33] is dated the same day.

Another AI agent on Grok packaged this repository on 31 December 2026. It ported the proof from Lean v4.36.0 to v4.37.1, split it into modules, renamed the namespaces, split the single conjunction that was audited into two theorems, moved its two small examples into a sanity module together with checks drawn from the work of AI auditors, edited comments and wrote the documentation. On 1 January 2027 the documentation was revised by an AI agent to record the later work [32], [33], the provenance above and the further reading of the literature. No human mathematical contribution is claimed.

Separate AI reviewers checked fidelity to the sources and novelty. Five independent AI auditors each examined one of fidelity, vacuity, soundness, generality and style, and all accepted the proof in its original form, before packaging. On 31 December 2026 two further AI agents checked this repository's citations, provenance and metadata. **No human expert has reviewed this work.**

## License

Copyright 2026 Brandon Barker. Apache License 2.0; see [LICENSE](LICENSE).

## References

Section, theorem, question and page numbers of works with an arXiv version refer to that version.

1. A. Auffinger, M. Damron and J. Hanson. 50 years of first passage percolation. University Lecture Series 68, American Mathematical Society (2017). [doi:10.1090/ulect/068](https://doi.org/10.1090/ulect/068), [arXiv:1511.03262v2](https://arxiv.org/abs/1511.03262v2).
2. H. Kesten. Some highlights of percolation. *Proceedings of the International Congress of Mathematicians 2002*, vol. I (2002), 345–362. [arXiv:math/0212398v1](https://arxiv.org/abs/math/0212398v1).
3. J. T. Chayes, L. Chayes and R. Durrett. Critical behavior of the two-dimensional first passage time. *J. Stat. Phys.* 45 (1986), 933–951. [doi:10.1007/BF01020583](https://doi.org/10.1007/BF01020583).
4. L. Chayes. On the critical behavior of the first passage time in $d \ge 3$. *Helv. Phys. Acta* 64 (1991), 1055–1071. [doi:10.5169/seals-116330](https://doi.org/10.5169/seals-116330).
5. H. Kesten. On the speed of convergence in first-passage percolation. *Ann. Appl. Probab.* 3 (1993), 296–338. [doi:10.1214/aoap/1177005426](https://doi.org/10.1214/aoap/1177005426).
6. Y. Zhang. Double behavior of critical first-passage percolation. In *Perplexing Problems in Probability*, Progr. Probab. 44, Birkhäuser (1999), 143–158. [doi:10.1007/978-1-4612-2168-5_8](https://doi.org/10.1007/978-1-4612-2168-5_8).
7. M. Damron, W.-K. Lam and X. Wang. Asymptotics for 2D critical first passage percolation. *Ann. Probab.* 45 (2017), 2941–2970. [doi:10.1214/16-AOP1129](https://doi.org/10.1214/16-AOP1129), [arXiv:1505.07544v2](https://arxiv.org/abs/1505.07544v2).
8. N. Kubota and M. Takei. Comparison of limit shapes for Bernoulli first-passage percolation. *Int. J. Math. Ind.* 14 (2022), 2250005. [doi:10.1142/S2661335222500058](https://doi.org/10.1142/S2661335222500058), [arXiv:2205.14355v1](https://arxiv.org/abs/2205.14355v1).
9. S. Bhamidi, R. Durrett and X. Huang. Critical first passage percolation on random graphs. *Ann. Appl. Probab.* 36 (2026), 4362–4392. [doi:10.1214/26-AAP2331](https://doi.org/10.1214/26-AAP2331), [arXiv:2412.03415v1](https://arxiv.org/abs/2412.03415v1).
10. J. Hanson. Critical first-passage percolation (part 2). Recording of a talk at the One World Probability Seminar, 14 May 2020, joint work with L. Addario-Berry. [recording](https://www.youtube.com/watch?v=-DKVRLLExIs).
11. F.-Y. Kuang. A lower tail bound from disjoint open arms. Physics Commons PC-8770 (2026). [issue 9231](https://github.com/OpenRSI-Foundation/physics-commons/issues/9231).
12. J. Damböck. A conditional logarithmic upper bound and a volume criterion for critical passage in three dimensions. Physics Commons PC-8770 (2026). [issue 10500](https://github.com/OpenRSI-Foundation/physics-commons/issues/10500), [notes](https://github.com/JD-AI-Research-Labs/physics-commons-pc8770/tree/6667b1473b53f32c64dca1ee6cf2987496d80d88).
13. J. M. Hammersley. Percolation processes: lower bounds for the critical probability. *Ann. Math. Statist.* 28 (1957), 790–795. [doi:10.1214/aoms/1177706894](https://doi.org/10.1214/aoms/1177706894).
14. H. Kesten. Scaling relations for 2D-percolation. *Comm. Math. Phys.* 109 (1987), 109–156. [doi:10.1007/BF01205674](https://doi.org/10.1007/BF01205674).
15. G. R. Grimmett, A. E. Holroyd and G. Kozma. Percolation of finite clusters and infinite surfaces. *Math. Proc. Cambridge Philos. Soc.* 156 (2014), 263–279. [doi:10.1017/S030500411300073X](https://doi.org/10.1017/S030500411300073X), [arXiv:1303.1657v2](https://arxiv.org/abs/1303.1657v2).
16. Y. Feng. Polynomial decay of the one-arm probability for critical percolation in dimensions three and higher. 2026. [arXiv:2612.24674v2](https://arxiv.org/abs/2612.24674v2).
17. T. E. Harris. A lower bound for the critical probability in a certain percolation process. *Proc. Cambridge Philos. Soc.* 56 (1960), 13–20. [doi:10.1017/S0305004100034241](https://doi.org/10.1017/S0305004100034241).
18. H. Duminil-Copin and V. Tassion. A new proof of the sharpness of the phase transition for Bernoulli percolation and the Ising model. *Comm. Math. Phys.* 343 (2016), 725–745. [doi:10.1007/s00220-015-2480-z](https://doi.org/10.1007/s00220-015-2480-z), [arXiv:1502.03050v3](https://arxiv.org/abs/1502.03050v3).
19. J. van den Berg and H. Kesten. Inequalities with applications to percolation and reliability. *J. Appl. Probab.* 22 (1985), 556–569. [doi:10.2307/3213860](https://doi.org/10.2307/3213860).
20. R. Cerf. $\theta(p_c, \mathbb{Z}^d) = 0$? 2026. [arXiv:2608.23661v1](https://arxiv.org/abs/2608.23661v1).
21. M. Damron and W.-K. Lam. Asymptotics for first-passage percolation on logarithmic subgraphs of $\mathbb{Z}^2$. *Ann. Appl. Probab.* (2026). [doi:10.1214/25-AAP2253](https://doi.org/10.1214/25-AAP2253), [arXiv:2502.18235v2](https://arxiv.org/abs/2502.18235v2).
22. V. Beffara and H. Duminil-Copin. The self-dual point of the two-dimensional random-cluster model is critical for $q \ge 1$. *Probab. Theory Related Fields* 153 (2012), 511–542. [doi:10.1007/s00440-011-0353-8](https://doi.org/10.1007/s00440-011-0353-8), [arXiv:1006.5073v2](https://arxiv.org/abs/1006.5073v2).
23. Z. W. Birnbaum, J. D. Esary and A. W. Marshall. A stochastic characterization of wear-out for components and systems. *Ann. Math. Statist.* 37 (1966), 816–825. [doi:10.1214/aoms/1177699362](https://doi.org/10.1214/aoms/1177699362).
24. N. Gladkov. Percolation inequalities and decision trees. 2024. [arXiv:2408.08457v2](https://arxiv.org/abs/2408.08457v2).
25. X. Cao and W. Xiao. Disjoint paths and log-concavity in random networks. Zenodo (2026). [record 25720964](https://zenodo.org/records/25720964).
26. J. Verges. Distribution tail of the distance to infinity in supercritical bond percolation. 2026. [arXiv:2610.18033v1](https://arxiv.org/abs/2610.18033v1).
27. J. Jorritsma. Exploration-based proof of the Kozma–Nitzan inequality. 2026. [arXiv:2612.12949v1](https://arxiv.org/abs/2612.12949v1).
28. R. Fitzner and R. van der Hofstad. Mean-field behavior for nearest-neighbor percolation in $d > 10$. *Electron. J. Probab.* 22 (2017), paper no. 43. [doi:10.1214/17-EJP56](https://doi.org/10.1214/17-EJP56).
29. H. Guo, X. Li and Y. Zeng. A pointwise lower bound for one-arm probabilities in critical Bernoulli percolation. 2026. [arXiv:2612.44905v1](https://arxiv.org/abs/2612.44905v1).
30. Y. R. Pei. The time constant of critical first-passage percolation on the square lattice. Hexagon (2026). [hexagon:2612.07450](https://hexagonmath.org/2612.07450).
31. R.-J. Li, K. Wu and C.-L. Yao. Sharp asymptotics for critical first-passage percolation in a half-plane. Hexagon (2026). [hexagon:2612.07822](https://hexagonmath.org/2612.07822).
32. H. Guo, X. Li and Y. Zeng. Quasi-multiplicativity and scaling relations in three-dimensional critical percolation. 2026. [arXiv:2612.50439v1](https://arxiv.org/abs/2612.50439v1).
33. H. Guo, X. Li and Y. Zeng. An improved one-arm lower bound for three-dimensional critical percolation. Working draft, 31 December 2026. [manuscript](https://faculty.bicmr.pku.edu.cn/~xinyili/3D_LB.pdf).
34. L. Addario-Berry. Critical first passage percolation. Part 1: background and behaviour on regular trees. Slides of a talk at the One World Probability Seminar, 14 May 2020, joint work with J. Hanson. [slides](https://www.problab.ca/louigi/talks/2020-05-OWPS-crit-perc.pdf).
35. C. E. Bezuidenhout, G. R. Grimmett and H. Kesten. Strict inequality for critical values of Potts models and random-cluster processes. *Comm. Math. Phys.* 158 (1993), 1–16.
36. G. R. Grimmett and M. S. T. Piza. Decay of correlations in subcritical Potts and random-cluster models. *Comm. Math. Phys.* 189 (1997), 465–480.
37. J. M. Hammersley and D. J. A. Welsh. First-passage percolation, subadditive processes, stochastic networks, and generalized renewal theory. In *Proc. Internat. Res. Semin., Statist. Lab., Univ. California, Berkeley, Calif.*, Springer-Verlag, New York (1965), 61–110.
38. H. Kesten. Aspects of first passage percolation. In *École d'été de probabilités de Saint-Flour XIV–1984*, Lecture Notes in Math. 1180, Springer, Berlin (1986), 125–264.
39. H. Kesten and Y. Zhang. A central limit theorem for "critical" first-passage percolation in two dimensions. *Probab. Theory Related Fields* 107 (1997), 137–160.
