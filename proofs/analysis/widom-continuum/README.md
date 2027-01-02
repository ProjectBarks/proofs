# Widom factors are bounded on every plane continuum

Lean proof · Statement proved · Analysis · [Open in the gallery](https://brandonbarker.me/proofs/widom-continuum/) · [All proofs](../../../README.md)

## Question

At a meeting on function theory in Oberwolfach in February 1970, Pommerenke posed the following problem [23, Problem 4.4, p. 4]: given a plane continuum $E$ with $\operatorname{cap}(E)=1$, find an example for which the Chebyshev minima $t_n(E)$ are unbounded. He added: “The proof of the non-existence of such an example would be preferable, of course.”

Christiansen, Simon and Zinchenko revived the question. They called it “one of the most important open questions in the theory of Chebyshev polynomials” and suggested candidate counterexamples such as Koch antennae, the cauliflower Julia set and sets whose boundaries have inaccessible points [14, Section 5].

## Result

For a compact set $K\subset\mathbb{C}$ let $t_n(K)$ be the infimum of $\sup_K|p|$ over monic complex polynomials $p$ of degree $n$, let $\mathrm{cap}(K)$ be the logarithmic capacity of $K$, and let $W_n(K)=t_n(K)/\mathrm{cap}(K)^n$ be the $n$-th Widom factor. In 1970 Pommerenke asked whether a plane continuum can have unbounded Widom factors. We prove that there is an absolute constant $C$ such that every compact connected set $K\subset\mathbb{C}$ with more than one point has $\mathrm{cap}(K)>0$ and satisfies $W_n(K)\le C$ for every integer $n\ge 1$. No regularity of the boundary is assumed. The constant is unspecified and very large. The proof encloses $K$ in a connected polynomial lemniscate and starts from Andrievskii's reduction to the error of a localized polynomial kernel on a level line of the Green function near height $1/n$. Through duality, the logarithm of the Chebyshev number of the lemniscate is bounded by an average over that level line of the logarithm of a weighted Cauchy transform, following a pattern of Widom. The average is controlled by a weight built over dyadic scales from a smoothed and discretized harmonic measure, using an area packing bound and the growth of maxima of the Green function on concentric discs. The results have been formalized in Lean.

## How it was checked

Theorem 1.1 has been formalized in Lean 4 [34]; see Appendix A. The tool `lake comparator` checks that the proof establishes the stated theorem and depends on no axioms other than `propext`, `Quot.sound` and `Classical.choice`. This check was run on 31 December 2026 with the option `--paranoid`, which replays the proof through the independent kernels bundled with Lean. No human expert has reviewed this work.

| Statement proved | How it was checked |
|---|---|
| **Theorem 1.1.** There is an absolute constant $C$ such that for every compact connected set $K\subset\mathbb{C}$ with more than one point one has $\operatorname{cap}(K)>0$ and $W_n(K)\le C$ for every integer $n\ge 1$. | Lean 4: `widom_bounded`, `main`, `Core.main_of_parts` |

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

## Files

- [explainer](explainer): the narrated explainer, with its animation, voice and captions
- [hexagon:2701.00976](https://hexagonmath.org/abs/2701.00976): the paper, submitted by Brandon Barker (CC BY 4.0)
- [paper.pdf](paper.pdf): the paper as published
- [proof.md](proof.md): the text of the paper
- [Lean proof](https://github.com/ProjectBarks/proofs/tree/a73abc41230aeddc88e5691ac235e92dc1178246): the commit that the paper cites
- [anc/correspondence.csv](anc/correspondence.csv): ancillary file of the paper
- [gallery](gallery): the gallery entry and the record of its checks
