# Finite-time blowup for wave maps from 3+1 dimensional Minkowski space into the hyperbolic plane

Lean proof · Statement proved · Analysis · [Open in the gallery](https://brandonbarker.me/proofs/hyperbolic-wave-maps/) · [All proofs](../../../README.md)

## Question

In 2005 Krieger stated the following conjecture [24, Section 1, p. 2]: “Let $n=3$. There exist (large) smooth initial data $(x,y),(\partial_tx,\partial_ty)\colon\mathbb{R}^3\times\{0\}\to\mathbb{H}^2\times T\mathbb{H}^2$, which lead to breakdown in finite time.”

Singularities in supercritical dimensions were widely expected. Tao notes that “in super-critical dimensions $d>2$, singularities are expected to form” [35, Remark 1.6].

In 2025 Glogić, Hofmanová and Luongo wrote that for targets of constant negative curvature “the existence of blowup remains a major open problem” [16, Section 1.4].

## Result

We prove that wave maps from $3+1$ dimensional Minkowski space into the hyperbolic plane can break down in finite time, as conjectured by Krieger in 2005. There are smooth radial Cauchy data at time $t=-1$, constant with zero velocity outside a ball, whose wave map $Z$ is smooth on $[-1,0)\times\mathbb{R}^3$ and whose speed at the origin, measured in the hyperbolic metric, equals $g_0/(-t)$ for a constant $g_0>0$. Every smooth wave map with these data agrees with $Z$, and none exists beyond $t=0$. Inside the backward light cone the solution has the form $Z=(-t)^w f(r/(-t))$ with $w>0$, so that rescaling spacetime is compensated by an isometry of the hyperbolic plane. This ansatz is known from numerical studies of critical gravitational collapse. We construct the profile $f$ in a reduced first-order system, by matching a core governed by a spiral of the kind known from the radial Gelfand equation to a perturbation of an explicit constant solution of that system at $w=1$. The exterior is obtained from a global solver for the radial equation in characteristic form, and uniqueness from a weighted energy estimate. All results of this paper have been formalized in Lean.

## How it was checked

All results of this paper have been formalized in Lean [39]. Appendix A gives the correspondence and the differences in formulation. The tool `lake comparator` checks that the proof establishes the stated theorem and depends on no axioms other than `propext`, `Quot.sound` and `Classical.choice`. This check was run on 1 January 2027 with the option `--paranoid`, which replays the proof through the independent kernels bundled with Lean. No human expert has reviewed this work.

| Statement proved | How it was checked |
|---|---|
| **Theorem 1.1.** There exist $C^\infty$ radial maps $Z_0\colon\mathbb{R}^3\to\mathbb{H}^2$ and $Z_1\colon\mathbb{R}^3\to\mathbb{C}$, a constant $g_0>0$ and a smooth wave map $Z$ on $[-1,0)\times\mathbb{R}^3$ with the following properties. (a) There are $R\in\mathbb{R}$ and $c\in\mathbb{C}$ such that $Z_0(x)=c$ and $Z_1(x)=0$ whenever $\lvert x\rvert>R$. (b) $Z(-1,x)=Z_0(x)$ and $\partial_tZ(-1,x)=Z_1(x)$ for all $x$, and $\lvert \partial_tZ(t,0)\rvert_h=g_0/(-t)$ for $-1\le t<0$. (c) If $T\in\mathbb{R}$ and $W$ is a smooth wave map on $[-1,T)\times\mathbb{R}^3$ with $W(-1,x)=Z_0(x)$ and $\partial_tW(-1,x)=Z_1(x)$ for all $x$, then $W=Z$ on $[-1,\min\{T,0\})\times\mathbb{R}^3$. (d) For every $T>0$ there is no smooth wave map $W$ on $[-1,T)\times\mathbb{R}^3$ with these initial data, and none that agrees with $Z$ on $[-1,0)\times\mathbb{R}^3$. (e) There are $w>0$ and $f\colon[0,1]\to\mathbb{H}^2$ such that $Z(t,x)=(-t)^w f (\frac{\lvert x\rvert}{-t} )$ whenever $-1\le t<0$ and $\lvert x\rvert\le -t$. | Lean 4: `exists_finite_time_blowup`, `Frame.assembly` |

## References

1. L. Álvarez-Gaumé and E. Hatefi, *Critical collapse in the axion-dilaton system in diverse dimensions*, Classical Quantum Gravity **29** (2012), 025006; [arXiv:1108.0078v1](https://arxiv.org/abs/1108.0078v1).
2. L. Álvarez-Gaumé and E. Hatefi, *More on critical collapse of axion-dilaton system in dimension four*, J. Cosmol. Astropart. Phys. **10** (2013), 037; [arXiv:1307.1378v2](https://arxiv.org/abs/1307.1378v2).
3. R. Antonelli and E. Hatefi, *On critical exponents for self-similar collapse*, J. High Energy Phys. **03** (2020), 180; [arXiv:1912.06103v3](https://arxiv.org/abs/1912.06103v3).
4. R. Antonelli and E. Hatefi, *On self-similar axion-dilaton configurations*, J. High Energy Phys. **03** (2020), 074; [arXiv:1912.00078v3](https://arxiv.org/abs/1912.00078v3).
5. P. Bizoń, *Equivariant self-similar wave maps from Minkowski spacetime into 3-sphere*, Comm. Math. Phys. **215** (2000), 45–56; [arXiv:math-ph/9910026v2](https://arxiv.org/abs/math-ph/9910026v2).
6. T. Cazenave, J. Shatah, and A. S. Tahvildar-Zadeh, *Harmonic maps of the hyperbolic space and development of singularities in wave maps and Yang–Mills fields*, Ann. Inst. H. Poincaré Phys. Théor. **68** (1998), 315–349; <https://www.numdam.org/item/AIHPA_1998__68_3_315_0/>.
7. P.-H. Chavanis, *Gravitational instability of finite isothermal spheres*, Astronom. Astrophys. **381** (2002), 340; [arXiv:astro-ph/0103159v2](https://arxiv.org/abs/astro-ph/0103159v2).
8. D. Christodoulou and A. S. Tahvildar-Zadeh, *On the regularity of spherically symmetric wave maps*, Comm. Pure Appl. Math. **46** (1993), 1041–1091; [doi:10.1002/cpa.3160460705](https://doi.org/10.1002/cpa.3160460705).
9. R. Donninger and I. Glogić, *On the existence and stability of blowup for wave maps into a negatively curved target*, Anal. PDE **12** (2019), 389–416; [arXiv:1705.06352v1](https://arxiv.org/abs/1705.06352v1).
10. R. Donninger, B. Schörkhuber, and A. Wittenstein, *Stable blowup for supercritical wave maps into perturbed spheres*, preprint, 2025, [arXiv:2503.04425v1](https://arxiv.org/abs/2503.04425v1).
11. elvin40, *Target curvature as the homotopy between the sigma model, the scalar field, and vacuum*, unreviewed AI-written note in the repository elvin40/cosmic\_censorship, dated 30 December 2026, <https://github.com/elvin40/cosmic_censorship/blob/c27ca0128845a94ff523af6bf1e9123aa7a22556/feedback/TARGET_CURVATURE.md>.
12. A. Fonda and P. Gidoni, *Generalizing the Poincaré–Miranda theorem: the avoiding cones condition*, Ann. Mat. Pura Appl. (4) **195** (2016), 1347–1371; [doi:10.1007/s10231-015-0519-6](https://doi.org/10.1007/s10231-015-0519-6); preprint version of 10 February 2015, <https://zenodo.org/records/14463318>.
13. I. M. Gelfand, *Some problems in the theory of quasilinear equations*, Uspekhi Mat. Nauk **14** (1959), no. 2, 87–158 (in Russian), <https://www.mathnet.ru/eng/rm7290>; English transl. in Amer. Math. Soc. Transl. (2) **29** (1963), 295–381; [doi:10.1090/trans2/029/12](https://doi.org/10.1090/trans2/029/12).
14. I. Glogić, *Globally stable blowup profile for supercritical wave maps in all dimensions*, Calc. Var. Partial Differential Equations **64** (2025), article 46; [arXiv:2207.06952v2](https://arxiv.org/abs/2207.06952v2).
15. I. Glogić, D. Hilditch, and D. Wallauch, *Existence and stability of discretely self-similar blowup for a wave maps type equation*, preprint, 2025, [arXiv:2512.16623v1](https://arxiv.org/abs/2512.16623v1).
16. I. Glogić, M. Hofmanová, and E. Luongo, *Self-similar blowup from arbitrary data for supercritical wave maps with additive noise*, preprint, 2025, [arXiv:2510.25326v1](https://arxiv.org/abs/2510.25326v1).
17. C. Gundlach, D. Hilditch, and J. M. Martín-García, *Critical phenomena in gravitational collapse*, preprint, 2025, [arXiv:2507.07636v1](https://arxiv.org/abs/2507.07636v1).
18. E. Hatefi and A. Kuntz, *On perturbation theory and critical exponents for self-similar systems*, Eur. Phys. J. C **81** (2021), 15; [arXiv:2010.11603v4](https://arxiv.org/abs/2010.11603v4).
19. E. W. Hirschmann and D. M. Eardley, *Criticality and bifurcation in the gravitational collapse of a self-coupled scalar field*, Phys. Rev. D **56** (1997), 4696–4705; [arXiv:gr-qc/9511052v1](https://arxiv.org/abs/gr-qc/9511052v1).
20. E. W. Hirschmann and A. Wang, *Spherical self-similar solutions in Einstein-multi-scalar gravity*, Phys. Lett. A **249** (1998), 383–388; [arXiv:gr-qc/9802065v1](https://arxiv.org/abs/gr-qc/9802065v1).
21. D. D. Joseph and T. S. Lundgren, *Quasilinear Dirichlet problems driven by positive sources*, Arch. Rational Mech. Anal. **49** (1973), 241–269; [doi:10.1007/BF00250508](https://doi.org/10.1007/BF00250508).
22. P. Korman, *Global solution curves for self-similar equations*, J. Differential Equations **257** (2014), 2543–2564; [arXiv:1610.05152v1](https://arxiv.org/abs/1610.05152v1).
23. J. Krieger, *Global regularity of wave maps from $\mathbb{R}^{3+1}$ to surfaces*, Comm. Math. Phys. **238** (2003), 333–366; preprint titled *Global regularity of wave maps from $\mathbb{R}^{3+1}$ to $\mathbb{H}^2$*, [arXiv:math/0203143v1](https://arxiv.org/abs/math/0203143v1).
24. J. Krieger, *Stability of spherically symmetric wave maps*, Mem. Amer. Math. Soc. **181** (2006), no. 853; [arXiv:math/0503048v1](https://arxiv.org/abs/math/0503048v1).
25. J. Krieger, *Global regularity and singularity development for wave maps*, Surv. Differ. Geom. **12** (2008), 167–201; [doi:10.4310/SDG.2007.v12.n1.a5](https://doi.org/10.4310/SDG.2007.v12.n1.a5).
26. J. Krieger and W. Schlag, *Concentration compactness for critical wave maps*, EMS Monographs in Mathematics, European Mathematical Society, Zürich, 2012; [arXiv:0908.2474v1](https://arxiv.org/abs/0908.2474v1).
27. S. L. Liebling, *Multiply unstable black hole critical solutions*, Phys. Rev. D **58** (1998), 084015; [arXiv:gr-qc/9805043v1](https://arxiv.org/abs/gr-qc/9805043v1).
28. S. L. Liebling, *Nonlinear field dynamics in general relativity: black hole critical phenomena and topological defects*, Ph.D. thesis, The University of Texas at Austin, 1998, <http://had.liu.edu/steve/research/thesis_phd.pdf>.
29. N. Moinvaziri, *Phase-rotating CSS critical collapse at large $D$: the axion–dilaton test*, unreviewed note in the repository nmoinvaz/choptuik-large-d, 2026, <https://github.com/nmoinvaz/choptuik-large-d/blob/8aaa3aa8a9d09d657ce6ec41f740ef1a8cdc5cdf/matter/CSS.md>.
30. J. Schilling, *Polar instabilities of the Hirschmann–Eardley solution in gravitational collapse*, manuscript in the repository jannikls/general-relativity, 28 December 2026, <https://github.com/jannikls/general-relativity/blob/0c30e25130570b8931fe217fe2b44558bfeae70c/critical-collapse-and-censorship/hirschmann-eardley-polar-instability/source/manuscript.tex>.
31. J. Shatah, *Weak solutions and development of singularities of the $SU(2)$ $\sigma$-model*, Comm. Pure Appl. Math. **41** (1988), 459–469; [doi:10.1002/cpa.3160410405](https://doi.org/10.1002/cpa.3160410405).
32. SRestia, *Strong cosmic censorship*, unreviewed AI-written research archive (in Chinese), December 2026, <https://github.com/SRestia/strong-cosmic-censorship/tree/10032356a3c8fa52a8f4a7735bb6e60b02cb3614>; [note N](https://github.com/SRestia/strong-cosmic-censorship/blob/10032356a3c8fa52a8f4a7735bb6e60b02cb3614/Claude/work/OP56-025-%E7%8B%AC%E7%AB%8B%E6%A0%87%E5%87%86%E8%BD%AE-20261226/N.md), [note of the third seat in round 3](https://github.com/SRestia/strong-cosmic-censorship/blob/10032356a3c8fa52a8f4a7735bb6e60b02cb3614/Claude/work/OP56-025-%E7%BB%99GPT%E7%9A%84%E6%83%B3%E6%B3%95-20261227/%E8%BD%AE3-%E4%B8%99.md), [note R2/Chen 6](https://github.com/SRestia/strong-cosmic-censorship/blob/10032356a3c8fa52a8f4a7735bb6e60b02cb3614/Claude/work/OP56-025-%E8%B7%A8%E6%A8%A1%E5%9E%8B%E6%8E%A5%E5%8A%9B-20261230/R2/%E8%BE%B06.md).
33. J. Sterbenz and D. Tataru, *Regularity of wave-maps in dimension $2+1$*, Comm. Math. Phys. **298** (2010), 231–264; [arXiv:0907.3148v1](https://arxiv.org/abs/0907.3148v1).
34. I. Suárez Fernández, R. Vicente, and D. Hilditch, *A semi-linear wave model for critical collapse*, Phys. Rev. D **103** (2021), 044016; [arXiv:2007.13764v1](https://arxiv.org/abs/2007.13764v1).
35. T. Tao, *Global regularity of wave maps III. Large energy from $\mathbb{R}^{1+2}$ to hyperbolic spaces*, preprint, 2008, [arXiv:0805.4666v3](https://arxiv.org/abs/0805.4666v3).
36. D. Tataru, *The wave maps equation*, Bull. Amer. Math. Soc. (N.S.) **41** (2004), 185–204; [doi:10.1090/S0273-0979-04-01005-5](https://doi.org/10.1090/S0273-0979-04-01005-5).
37. The TauCeti contributors, *TauCeti*, Lean 4 library, 2026, <https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0>.
38. X. Wei, *Finite-time blowup for six-dimensional wave maps into a negatively curved target*, preprint, 2026, [arXiv:2611.35933v1](https://arxiv.org/abs/2611.35933v1).
39. *Finite-time blowup for wave maps from $3+1$ dimensional Minkowski space into the hyperbolic plane*, Lean 4 formalization, 2027, <https://github.com/ProjectBarks/proofs/tree/a32b8b79f23bbeb039555198fdb662137253a4fc>.

## Files

- [explainer](explainer): the narrated explainer, with its animation, voice and captions
- [hexagon:2701.01076](https://hexagonmath.org/abs/2701.01076): the paper, submitted by Brandon Barker (CC BY 4.0)
- [paper.pdf](paper.pdf): the paper as published
- [proof.md](proof.md): the text of the paper
- [Lean proof](https://github.com/ProjectBarks/proofs/tree/a32b8b79f23bbeb039555198fdb662137253a4fc): the commit that the paper cites
- [anc/correspondence.csv](anc/correspondence.csv): ancillary file of the paper
- [gallery](gallery): the gallery entry and the record of its checks
