# Structure of the proof

This note describes the Lean proof in `CriticalFPP/` and `Solution.lean`. Names in code font are Lean declarations. The definitions and the two main theorems live in the namespace `CriticalFPP`, the checks of Section 10 in `CriticalFPP.Sanity`, and all other names in `CriticalFPP.Proof`. Reference numbers refer to [README.md](README.md). All logarithms are natural. Sections 1–9 describe what is proved in Lean; nothing there is assumed from the literature. Section 11 collects side remarks that lie outside Lean and outside the claim of this repository.

## 1. Statements

**Theorem 1** (`graph_passage_time_bounds`, proved as `finite_graph`). Let G be a finite multigraph, either directed or undirected, in which loops and parallel edges are allowed (`Multigraph`). Let S and A be sets of vertices and let T be the least total weight of a finite walk from S to A (`passageTime`). The edge weights are independent and follow one of two models:

- Bernoulli: weight 0 with probability p_e ∈ (0, 1] and weight 1 otherwise (`bernoulliWeights`);
- Poisson: a Poisson variable of mean λ_e ≥ 0 (`poissonWeights`).

Put g = P(T = 0) and μ = −log g. If g > 0, then (`GraphBounds`)

1. E T ≤ μ;
2. E z^T ≥ g^(1−z) for 0 < z < 1, and E z^T ≤ g^(1−z) for z > 1;
3. P(T ≥ k) ≤ e^(−μ) (eμ/k)^k for every real k > μ (`TailControl`, `tailBound`).

All these expectations are finite. For a Poisson variable of mean μ, item 2 holds with equality, and item 3 is its Chernoff bound. If no walk joins S to A, `passageTime` is 0 for every weighting, so g = 1 and the bounds hold trivially (`genB_zero`).

**Theorem 2** (`critical_passage_time_le_log`, proved as `lattice`). Let d ≥ 2. Each nearest-neighbour edge of ℤ^d (`Edge`) is independently open, with weight 0, with probability p and closed, with weight 1, otherwise (`perc`). Let θ(p) be the probability that infinitely many vertices are joined to the origin by open paths (`theta`) and p_c = inf {p ∈ [0, 1] : θ(p) > 0} (`pc`). Write T(0, A) for the least number of closed edges on a finite walk from 0 to A (`latticeTime`), B(n) = {x : ‖x‖_∞ ≤ n}, ∂B(n) = {x : ‖x‖_∞ = n}, T_n = T(0, ∂B(n)), π(n) = P(T_n = 0) and τ(x) = P(T(0, x) = 0) (`box`, `boundary`, `boxTime`, `siteTime`, `oneArm`, `twoPoint`).

Then 0 < p_c < 1, and at p = p_c there are constants C and C′ such that:

- (a) for n ≥ 2, π(n) > 0 and E T_n ≤ −log π(n) ≤ ((d−1)/2) log n + C;
- (b) for n ≥ 2 the tail bound of Theorem 1 holds for T_n with μ = −log π(n);
- (c) the ratio (−log π(n))/log n is bounded above and below and its limsup is at most (d−1)/2 (`limsupRatio`); for every L at least this limsup and every ε > 0, almost surely T_n ≤ (L + ε) log n for all large n;
- (d) for x ∈ ∂B(n) with n ≥ 2, τ(x) > 0, E T(0, x) ≤ −log τ(x) ≤ C log n, and the tail bound holds for T(0, x) with μ = −log τ(x);
- (e) almost surely T(0, x) ≤ C′ log ‖x‖_∞ for all but finitely many x.

Theorem 2 holds in every dimension d ≥ 2. For d = 3, logarithmic upper bounds on T_n and T(0, x), in mean and almost surely and with exponential tails, also follow from the conditional argument of Damböck [12] together with Theorem 1.1 of Guo, Li and Zeng [32], which verifies its hypotheses and relies on Theorem 0.2 of their companion manuscript [33]; see [README.md](README.md). The proof below was found before [32] and uses none of these results.

## 2. Plan

1. Explore a graph with 0/1 weights layer by layer and set up an induction over exploration states (Section 3).
2. Control the generating function with a two-variable potential, up to an error quadratic in the probability that an edge is closed (Section 4).
3. Remove the error by subdividing every edge into many pieces (Section 5).
4. Deduce the mean and tail bounds from the generating function bounds (Section 6).
5. On the lattice, prove the classical lower bounds on connection probabilities (Section 7), pass the graph inequality to the infinite lattice (Section 8) and assemble Theorem 2 (Section 9).

## 3. Layered exploration

`Basic.lean` treats expectations under finitely many independent coins as finite sums (`wt`, `ex`) and provides conditioning on one coin (`ex_split`). Walks and least costs are `Path` and `dist`.

In `Exploration.lean` each edge e is open with probability r_e ∈ (0, 1]; put q_e = 1 − r_e. The target A is fixed and reachable from the starting set (`Conn`). For a set K of vertices:

- an edge leaves K with exit v if it may be traversed from a vertex of K to v ∉ K (`Leaves`);
- the live edges are those that may be traversed into some vertex outside K (`live`);
- T(K) is the least number of closed edges on a walk from K to A (`T`); it depends only on the live edges (`T_congr`);
- R(K, F) is the set of vertices reachable from K along open edges outside a set F of forbidden edges (`rch`);
- K⁺ is K together with the exits of the edges leaving K (`plus`).

Let R = R(K, ∅). If R misses A, every edge leaving R is closed, so T(K) = T(R⁺) + 1 (`T_succ`).

For a function φ with φ(k+1) = z φ(k), the value of the state (K, F) is the expectation of φ(0) when R(K, F) meets A and of z φ(T(R(K, F)⁺)) otherwise (`qv`, `Q`). Thus Q(K, ∅) = E φ(T(K)) (`Q_empty`). Write a(K, F) for the probability that R(K, F) meets A and b(K) = a(K, ∅) (`pa`). So a is the chance that the current layer still reaches A, and b is the chance of a fresh start from K.

The structure `Pot` is an abstract criterion: it says when a value is acceptable for given a ≤ b and a slack σ, and it asks that acceptability be preserved in three cases.

- K meets A: the value is φ(0) and a = b = 1.
- The layer is exhausted, that is, no live edge outside F leaves K: then a = 0 and Q(K, F) = z Q(K⁺, ∅).
- A live edge e outside F leaves K with exit v: Q and a are the averages, with weights r_e and q_e, of their values at (K ∪ {v}, F) and at (K, F ∪ {e}). Moreover b(K) ≥ r_e b(K ∪ {v}).

`core_ind` proves acceptability in every state by induction on the number of live edges plus the number of live edges outside F (`meas`). The slack of a state is the sum of per-edge slacks η_e over the live edges outside F (`slack`). Forbidden live edges always leave K (`Inv`), so the live edges of K⁺ avoid F. `core` applies this at the initial state.

Exploration in layers of equal passage time also appears in [20, Section 14], [10] and [12, Section 2 of `paths.md`]. Damböck [12] likewise uses the probability of a connection in a configuration in which the examined edges are sampled afresh. He estimates, by a second moment argument on the cubic lattice, the chance that one path in the explored set connects to the next scale. The proof here compares the passage time with the connection probability on an arbitrary finite graph by the induction over single edges just described, using the whole explored set. The agent that found this proof had read [12] and [11] beforehand, as the AI disclosure in [README.md](README.md) records.

## 4. The potential

Fix z > 0. In `Potential.lean`,

Ψ_z(a, b) = z b^(1−z) + (1−z) a b^(−z) (`psi`).

It equals b^(1−z) at a = b (`psi_self`) and z b^(1−z) at a = 0 (`psi_zero`), it is affine in a (`psi_aff`), it is at least min(1, z) b^(1−z) for 0 ≤ a ≤ b (`psi_ge`), and its derivative in b at y is z(1−z) y^(−z−1) (y − a) (`psi_deriv`). A sign s = +1 for z > 1 and s = −1 otherwise (`sgn`) lets one argument cover both directions. The signed power s b^(1−z) is nonincreasing in b (`sgn_pw`).

**Drift** (`drift`). When an edge is revealed, write a₁, b₁ for the values at (K ∪ {v}, F) and a₀ for the value of a at (K, F ∪ {e}). By affinity the difference r Ψ_z(a₁, b₁) + q Ψ_z(a₀, b) − Ψ_z(a, b) equals r (Ψ_z(a₁, b₁) − Ψ_z(a₁, b)). The mean value theorem gives y ∈ (b, b₁) for which the signed difference is |z−1| z y^(−z−1) (a₁ − y) r (b₁ − b). Since r a₁ ≤ a ≤ b and r b₁ ≤ b, both a₁ − y and b₁ − b are at most (q/r) b. With y^(−z−1) ≤ b^(1−z)/b² this bounds the signed difference by δ Ψ_z(a, b), where δ = (1+z)² q²/r (`dlt`).

**Criterion** (`genPot`). Assume δ_e ≤ 1/2 for all e. Take φ(k) = s z^k, η_e = 2δ_e, and accept a value when it is at most s e^(sσ) Ψ_z(a, b) (`fac`). At an exhausted state this follows from monotonicity of the signed power. At a revealed edge the factor 1 ± δ_e is absorbed by the slack 2δ_e, using 1 − δ ≥ e^(−2δ) for δ ≤ 1/2 (`fac_step`).

**Result** (`gen_bound`). With σ the total slack (`tot`), E z^T ≤ e^σ g^(1−z) for z > 1 and E z^T ≥ e^(−σ) g^(1−z) for z < 1.

## 5. Removing the error

Replace each edge e by a chain of N edges (`subdiv`), each open with probability e^(−λ_e/N) (`rb`). The number of closed pieces is binomial (`cnt`, `binom`). The passage time in the subdivided graph equals the passage time in G with these counts as weights (`T_sub`). One direction simulates walks (`sub_upper`); the other uses a dual certificate on the vertices of the chains (`D1`, `Path.dual`, `sub_lower`). The probability that T vanishes is the same for every N (`g0`, `bex_thr`, `dist_zero_iff`).

Each piece has δ ≤ (1+z)² λ_e² e^(λ_e)/N² (`tot_le`), so the total slack is O(1/N) and the error disappears as N → ∞ (`lim_bound`).

- **Bernoulli weights** (`bern_bound`, `bern_graph`). Take λ_e = −log p_e. Replacing each count by 1 if it is positive and 0 otherwise gives the Bernoulli weights (`thr`, `bex_thr`) and can only decrease T (`dist_mono`). The bound therefore passes to the Bernoulli passage time for every N.
- **Poisson weights** (`pois_graph`). The binomial counts converge to Poisson variables (`tendsto_binom`), and the generating functions converge by dominated convergence, using that T is at most the sum of all weights (`dist_le_sum`, `tendsto_bex`). The probability that T vanishes is g0 (`g_pois`).

## 6. Mean and tail

`GenB` records the generating function bounds for a random variable on any probability space, and `bounds_of_gen` derives all of `GraphBounds` from it.

- **Mean** (`mean_of_gen`). Bernoulli's inequality tT ≤ (1+t)^T − 1 (`bern`) and the bound at z = 1 + t give t E T ≤ e^(tμ) − 1 for every t > 0. Letting t → 0 gives E T ≤ μ. Integrability of T follows from that of 2^T.
- **Tail** (`tail_of_gen`). Markov's inequality gives P(T ≥ k) ≤ e^((z−1)μ)/z^k for z > 1. For μ > 0 take z = k/μ (`chernoff_eq`). For μ = 0 a large z shows that the probability is 0.

## 7. Connection probabilities on the lattice

`Local.lean` computes expectations of functions of finitely many coordinates of an infinite product (`avg`, `Dep`), with independence for disjoint supports (`Ex_mul`) and the Harris inequality [17] (`harris`). `Lattice.lean` adds boxes, open connections inside finite sets (`Cn`), the event that a vertex is joined to distance n (`Arm`), lattice automorphisms (`Iso`), and the same two facts for probabilities of events (`Pb_indep`, `Pb_harris`).

**Hammersley's lemma** [13, Theorems 1 and 2] (`Hammersley.lean`). Let the exits of B(n) be the edges from B(n) to its complement; there are at most 2d(2n+1)^(d−1) of them (`exits`, `card_exits`). Let φ_p(n) be p times the sum over exits (x, y) of P_p(0 ↔ x in B(n)) (`phi`), and u(m) = P_p(0 ↔ ∂B(m)) (`u`). Then u(n+1+m) ≤ φ_p(n) u(m) (`ham_step`). To see this, condition on the open cluster K of the origin inside B(n) (`cl`, `IsCl`). An open path from 0 to ∂B(n+1+m) leaves K for the last time (`rch_last`) through an open exit (x, y), and from y it reaches distance m outside K. The cluster event, the exit edge and this continuation use disjoint sets of edges. A similar recursion appears in [18, Lemma 1.5]. If φ_p(n) < 1, iteration gives u(k(n+1)) ≤ φ_p(n)^k and θ(p) = 0 (`theta_zero`).

**Nontriviality of p_c** (`Peierls.lean`). Restrict to a coordinate half plane and consider the open cluster of the origin there (`hcl`). The dual edges separating it from the rest (`cut`) have even degree at every dual vertex above the bottom row (`deg_even`), so by a parity count some dual path joins a point on the bottom row left of the origin to one on its right (`cross`). If the origin is not joined to distance n, some such path of distinct closed edges exists (`exists_cand`). There are at most 8^k candidates of length k, so at p = 31/32 the probability of one is at most 4^(−k) (`cand_bound`), and θ(31/32) ≥ 1/2 (`theta_pos`).

Consequently p_c ≤ 31/32. Since φ_p(0) ≤ 2dp (`phi_zero_le`), also p_c ≥ 1/(2d). Every p with θ(p) > 0 has φ_p(n) ≥ 1, and by continuity φ at p_c is at least 1 for every n (`pc_props`, `pc_spec`).

**One-arm bound** (`one_arm`). This is the classical bound. Grimmett, Holroyd and Kozma [15, after (4.5)] note that an argument of the kind used by Kesten [14, Section 5] on ℤ² extends to give it for d ≥ 2. As Feng [16, Section 5] shows, it also follows from Hammersley's observation, and the proof follows that section. For an exit (x, y) of B(2m+1), a connection from 0 to x forces the independent events that 0 and x are each joined to distance m. Summing over exits gives 1 ≤ φ(2m+1) ≤ 2d(4m+3)^(d−1) u(m)².

**Two-point bound.** `Good` says that 0 is joined to x inside some finite set with at least a given probability. Connections are chained with the Harris inequality (`chain`). Since φ(m) ≥ 1, some exit of B(m) has its inner vertex x joined to 0 inside B(m) with probability at least 1/(2d(2m+1)^(d−1)). Reflecting in the face through x and chaining gives a connection from 0 to the point at distance 2m on the corresponding axis with at least the square of that probability (`good_even`). A symmetry moves this to any axis direction, and at most one extra edge handles odd distances (`good_ax`). Chaining one step per coordinate gives, for ‖x‖_∞ ≤ n and K_n = 2d(3n)^d (`KK`), a lower bound (p/K_n²)^d (`good_all`).

## 8. From finite boxes to the lattice

In `Passage.lean`, `bG` is the graph induced on B(M) and `bT` the passage time inside it. `bern_bound` gives the generating function bounds for `bT` (`bT_gen`). As M grows, `bT` decreases to the unrestricted passage time (`bT_anti`, `bT_ev`), which is therefore measurable (`meas_lt`), and the probability g_M that `bT` vanishes increases to g. For each M the unrestricted generating function is controlled by that of `bT` in the right direction, so letting M → ∞ gives `GenB` for the unrestricted passage time relative to g (`lt_gen`). This holds for every p ∈ (0, 1] and every nonempty target.

## 9. Assembly

In `Main.lean`, π(n) is identified with u(n) at p_c (`oneArm_eq`).

- (a) and (b): `bounds_of_gen` gives the mean and tail bounds, and `one_arm` gives −log π(n) ≤ ((d−1)/2) log n + C₁ with C₁ = log(2d · 6^d) (`arm_log`, `C1`).
- (c): given L and ε, eventually −log π(n) ≤ (L + ε/3) log n. Choose a fixed z > 1 and c > 0 with (z−1)(L + ε/3) − (L + 2ε/3) log z ≤ −c (`chern`). By the exponential Markov bound (`markov`), P(T_n ≥ (L + 2ε/3) log n) ≤ n^(−c) for large n. This is summable along n = 2^j, so by the Borel–Cantelli lemma (`bc`) the event occurs finitely often there, and monotonicity of T_n (`boxTime_mono`) extends the bound to all n (`as_box`).
- (d): `good_all` gives −log τ(x) ≤ C₂ log n (`site_log`, `C2`). The single constant C of the statement is C₁ + C₂.
- (e): with C′ = 2C + d + 2 and z = e, the probability that T(0, x) ≥ C′ log n is at most n^(−d−2). A union bound over ∂B(n) is summable, and Borel–Cantelli applies (`as_site`).

## 10. Checks on the definitions

`Sanity.lean` is not part of the compared theorems. It checks that an edge is open with probability p (`open_prob`), that `box` and `boundary` are the intended sets (`mem_box`, `mem_boundary`), and that T_n = n on ℤ³ when every edge is closed (`closed_boxTime`). With each edge open with probability 1/2, a single edge has E T = 1/2 and g = 1/2, and two parallel edges have E T = 1/4 and g = 3/4 (`parallel_edges_examples`). An unreachable target gives `passageTime` equal to 0 (`passageTime_of_no_walk`).

From Theorem 2 it derives the upper half of Question 19 of [1] on ℤ³ in the form E T_n ≤ K log n (`upper_half`), the almost sure bound T_n ≤ (1 + ε) log n on ℤ³ (`ae_upper`), and, for d ≥ 3, Chayes's theorem [4, Theorem B] that T(0, n e₁)/n^ε → 0 almost surely (`chayes`).

## 11. Side remarks outside Lean

The following observations are informal. They are not proved in Lean and are not part of the result claimed here.

**Comparison with known inequalities.** Since {T ≥ k} is the disjoint occurrence of k closed cutsets, the van den Berg–Kesten inequality [19] gives P(T ≥ k) ≤ (1−g)^k and E T ≤ (1−g)/g. Chayes [4, Proposition 2] obtains a bound of this form for the crossing time of a box. In the Poisson case, let g(θ) be the probability of connection when all rates are multiplied by θ. The closure theorem for distributions with increasing failure rate average [23, Theorem 4.2] gives g(θ) ≥ g(1)^θ for θ ∈ (0, 1) in every coherent system. Thinning shows E (1−θ)^T ≤ g(θ), because g(θ) is the chance that some path survives an independent thinning with retention θ, while (1−θ)^T is the conditional chance that one fixed optimal path survives. So item 2 of Theorem 1 for z < 1 strengthens that inequality for path systems. It fails for general systems: give five elements independent weights equal to 1 with probability 0.2 and 0 otherwise, and let T be the least total weight of a 3-element subset. Then E T = 0.06496 exceeds −log P(T = 0) ≈ 0.05967.

**Sharpness.** Equality holds in items 1 and 2 for a single path with Poisson weights. No bound E T ≤ c(−log g) with a universal c < 1 holds even for identically distributed Bernoulli weights, by a long path with p → 1. For many parallel paths the minimum can be far below −log g, so a logarithmic lower bound on ℤ³ needs lattice geometry. Such a lower bound follows from [12, Section 2 of `passage.md`] together with [32, Theorem 1.1].

**Sharper constants.** Any better lower bound on π(n) improves the constant in (a). For d ≥ 11, where π(n) is of order n^(−2) [28, Theorem 1.6, as reported in 16], this gives E T_n ≤ 2 log n + C. For 4 ≤ d ≤ 10 the bound π(n) ≥ c n^(−d/3) claimed in the preprint [29, Theorem 0.1] would give (d/3) log n + C. For d = 3, the estimates π(n) ≥ c n^(−a) and τ(x) ≍ π(n)² with a < 1 from [32, (1.1) and (1.3)], which rely on [33, Theorem 0.2], would give E T_n ≤ a log n + C and E T(0, x) ≤ 2a log n + C.

**General edge laws.** Let the weights be i.i.d. and nonnegative with P(τ_e = 0) = p and finite mean, and let m₁ = E[τ_e | τ_e > 0]. Choose, using only which weights vanish, a path attaining the Bernoulli passage time. Its positive weights have conditional mean m₁, so E T ≤ m₁ (−log g). This coupling is used in the same way in [21, (3.1)].

**Off criticality.** For p > p_c and ρ = lim T_n, monotone convergence gives E ρ ≤ −log θ(p), and the mean-field bound θ(p) ≥ (β − β_c)/β of [18, Theorem 1.1], with β = −log(1−p), gives E ρ ≤ log(β/(β − β_c)). For 0 < p < p_c, dividing E T(0, n e₁) ≤ −log P_p(0 ↔ n e₁) by n shows that the time constant is at most the inverse correlation length. This is one direction of the comparison that [3] proved in two dimensions. For every d ≥ 2, Chayes [4, Theorem A] bounds the time constant just below p_c by a constant times ξ(p)^(−(1−ε)), where ξ(p) is the correlation length.

**Other settings.** On an infinite, connected, locally finite, vertex-transitive graph with p_c < 1, the same argument bounds E T(o, ∂B(n)) by the logarithm of the number of edges leaving the ball B(n). Site percolation and hypergraphs reduce to the directed case of Theorem 1 by splitting each weighted vertex or hyperedge into an entrance and an exit joined by an arc that carries its weight.
