# A logarithmic upper bound for critical first-passage percolation in dimensions two and higher

Lean proof · Statement proved · Probability · [Open in the gallery](https://brandonbarker.me/proofs/critical-passage-time/) · [All proofs](../../../README.md)

## Question

Much less is known in higher dimensions. Chayes [12, Theorem B] proved, by an argument valid for every $d\ge 2$, that in the critical Bernoulli case $T(0,ne_1)/n^{\varepsilon}\to 0$ almost surely for every $\varepsilon>0$. In 2002 Kesten [33, Open problem 6] asked for an improved bound on the least number of closed vertices on a path from the origin to a given vertex, and for a limit theorem for this number, in dimension $d\ge 3$. Auffinger, Damron and Hanson [2, p. 69] described the bounds of Chayes and Kesten as the extent of knowledge on the critical case in general. For $d=3$ and $\mathbb{P}(t_e=0)=p_c=1-\mathbb{P}(t_e=1)$, they asked whether $\mathbb{E} T(0,\partial B(n))\asymp\log n$ [2, Question 19], where $B(n)$ is the box of radius $n$ around the origin. Bhamidi, Durrett and Huang [7, Section 1] describe such questions in $d>2$ as difficult open problems.

## Result

Consider a finite directed or undirected multigraph whose edges carry independent weights, either all Bernoulli, with value $0$ of positive probability and value $1$ otherwise, or all Poisson. Let $T$ be the passage time between two sets of vertices joined by some walk and let $g=\mathbb{P}(T=0)>0$. We prove that $\mathbb{E} T\le -\log g$, and that $\mathbb{E} z^T\ge g^{1-z}$ for $0<z<1$ and $\mathbb{E} z^T\le g^{1-z}$ for $z>1$. The proof explores the graph in layers of equal passage time and controls the generating function with a potential depending on two connection probabilities. We apply this to critical Bernoulli first-passage percolation on $\mathbb{Z}^d$, where each edge has passage time $0$ with probability $p_c$ and $1$ otherwise. Let $T_n$ be the passage time from the origin to the boundary of $[-n,n]^d$ and let $\pi(n)=\mathbb{P}(T_n=0)$. For every $d\ge 2$ there is a constant $C$ such that $\mathbb{E} T_n\le -\log\pi(n)\le \frac{d-1}{2}\log n+C$ for all $n\ge 2$. We also obtain a logarithmic upper bound on the expected passage time from the origin to a given vertex, and almost sure versions of both bounds. Both theorems have been formalized in Lean. For $d=3$, Auffinger, Damron and Hanson asked whether $\mathbb{E} T_n$ is of order $\log n$. A conditional argument of Damböck, combined with percolation estimates in a preprint of Guo, Li and Zeng that appeared after our proof was found, gives matching upper and lower bounds there, and a logarithmic upper bound for the passage time to a given vertex also follows from these works.

## How it was checked

Theorems 1.1 and 1.2 have been proved in Lean 4 with Mathlib [3], including the classical estimates on connection probabilities and the fact that $0<p_c<1$. The formal proof assumes no result from the literature and uses only the standard axioms of Lean. The tool `lake comparator` checks that the proofs establish the stated theorems and depend on no axioms other than `propext`, `Quot.sound` and `Classical.choice`. This check was run on 31 December 2026 with the option `--paranoid`, which replays the proofs through the independent kernels bundled with Lean. No human expert has reviewed this work.

| Statement proved | How it was checked |
|---|---|
| **Theorem 1.1.** Let $d\ge 2$. Then $0<p_c<1$, and there are constants $C$ and $C'$, depending only on $d$, with the following properties. (a) For every integer $n\ge 2$, $\pi(n)>0$ and $\mathbb{E} T_n\le -\log\pi(n)\le \frac{d-1}{2}\log n+C$. (b) For every integer $n\ge 2$ and every real $k>\mu_n$, where $\mu_n=-\log\pi(n)$, one has $\mathbb{P}(T_n\ge k)\le\Phi_{\mu_n}(k)$. (c) The quantity $\Lambda=\limsup_{n\to\infty}\frac{-\log\pi(n)}{\log n}$ is finite and satisfies $\Lambda\le (d-1)/2$. For each real $L\ge\Lambda$ and each $\varepsilon>0$, almost surely $T_n\le (L+\varepsilon)\log n$ for all sufficiently large $n$. (d) For every integer $n\ge 2$ and every $x\in\partial B(n)$, $\tau(x)>0$ and $\mathbb{E} T(0,x)\le -\log\tau(x)\le C\log n$. Moreover, $\mathbb{P}(T(0,x)\ge k)\le\Phi_\mu(k)$ for every real $k>\mu$, where $\mu=-\log\tau(x)$. (e) Almost surely, $T(0,x)\le C'\log\lVert x\rVert_\infty$ for all but finitely many $x\in\mathbb{Z}^d$. All expectations above are finite. | Lean 4: `critical_passage_time_le_log`, `lattice` |
| **Theorem 1.2.** Let $G$ be a finite directed or undirected multigraph, let $S,A\subseteq V$ be such that some walk joins $S$ to $A$, and let the weights follow the Bernoulli model or the Poisson model. Put $T=T_w(S,A)$, $g=\mathbb{P}(T=0)$ and $\mu=-\log g$, and suppose $g>0$. Then the following hold. (i) $\mathbb{E} T\le\mu$. (ii) $\mathbb{E} z^T\ge g^{1-z}$ for $0<z<1$, and $\mathbb{E} z^T\le g^{1-z}$ for $z>1$. (iii) $\mathbb{P}(T\ge k)\le\Phi_\mu(k)$ for every real $k>\mu$. All expectations above are finite. | Lean 4: `graph_passage_time_bounds`, `GraphBounds`, `finite_graph` |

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

## Files

- [explainer](explainer): the narrated explainer, with its animation, voice and captions
- [hexagon:2701.00957](https://hexagonmath.org/abs/2701.00957): the paper, submitted by Brandon Barker (CC BY 4.0)
- [paper.pdf](paper.pdf): the paper as published
- [proof.md](proof.md): the text of the paper
- [Lean proof](https://github.com/ProjectBarks/proofs/tree/b5d0d7ccd5724fa343832f5c12aba9823d5fb1e6): the commit that the paper cites
- [anc/correspondence.csv](anc/correspondence.csv): ancillary file of the paper
- [gallery](gallery): the gallery entry and the record of its checks
