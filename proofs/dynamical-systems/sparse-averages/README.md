# Norm convergence of multiple ergodic averages along ⌊n^c⌋ for commuting transformations, 1 < c < 2

Lean proof · Statement proved · Dynamical systems · [Open in the gallery](https://brandonbarker.me/proofs/sparse-averages/) · [All proofs](../../../README.md)

## Question

In a paper first posted in February 2009, Frantzikinakis [12, Section 2.3.5, Problem 5] asked whether, for every positive real number $c$, the averages

$$\mathbb{E}_{n\le N}\,T_1^{\lfloor n^c\rfloor}f_1\cdots T_\ell^{\lfloor n^c\rfloor}f_\ell \tag{1.1}$$

also converge in $L^2(\mu)$ and whether, when $c$ is not an integer, their limit equals that of the linear averages above. He noted that the case $0<c<1$ reduces easily to $c=1$.

## Result

Let $T_1,\dots,T_\ell$ be commuting invertible measure-preserving transformations of a probability space $(X,\mu)$ and let $f_1,\dots,f_\ell\in L^\infty(\mu)$. We prove that for every real $c$ with $1<c<2$ and every $\ell\ge 1$ the averages $N^{-1}\sum_{n=1}^N\prod_{i=1}^\ell f_i\circ T_i^{\lfloor n^c\rfloor}$ converge in $L^2(\mu)$ as $N\to\infty$, and that their limit equals the limit of the averages $N^{-1}\sum_{n=1}^N\prod_{i=1}^\ell f_i\circ T_i^n$. No ergodicity is assumed. This answers part of a question of Frantzikinakis. For $1<c<2$ and without ergodicity assumptions, the $L^2$ identity was previously known for $\ell=1$, for powers of a single transformation, and for $\ell=2$ with $1<c<23/22$. The proof differences the average by the van der Corput inequality with fixed shifts on separated scales and groups the indices by the exact integer lags. This controls the average directly by a finite box quantity of optimal order, after which Host's scheme gives convergence. Non-integer exponents $c>2$ are not covered. All results of this paper have been formalized in Lean.

## How it was checked

Theorem 1.1, including the existence of the linear limit, and all other results of this paper have been proved in Lean 4 with Mathlib [27]. The formal proof assumes no result from the literature and uses only the standard axioms of Lean. The tool `lake comparator` checks that the proof establishes the stated theorem and depends on no axioms other than `propext`, `Quot.sound` and `Classical.choice`. This check was run on 31 December 2026 with the option `--paranoid`, which replays the proof through the independent kernels bundled with Lean. No human expert has reviewed this work.

| Statement proved | How it was checked |
|---|---|
| **Theorem 1.1.** Let $1<c<2$ and $\ell\ge 1$. Let $T_1,\dots,T_\ell$ be commuting invertible measure-preserving transformations of a probability space $(X,\mu)$ and let $f_1,\dots,f_\ell\in L^\infty(\mu)$ be complex valued. Then both limits below exist in $L^2(\mu)$ and $\lim_{N\to\infty}\mathbb{E}_{n\le N}\prod_{i=1}^\ell T_i^{\lfloor n^c\rfloor}f_i=\lim_{N\to\infty}\mathbb{E}_{n\le N}\prod_{i=1}^\ell T_i^nf_i$. | Lean 4: `tendsto_sparse_average`, `main` |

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

## Files

- [explainer](explainer): the narrated explainer, with its animation, voice and captions
- [hexagon:2701.01078](https://hexagonmath.org/abs/2701.01078): the paper, submitted by Brandon Barker (CC BY 4.0)
- [paper.pdf](paper.pdf): the paper as published
- [proof.md](proof.md): the text of the paper
- [Lean proof](https://github.com/ProjectBarks/proofs/tree/284e8b7eb0dce0f0231e5b528902b42fb3d2939f): the commit that the paper cites
- [anc/correspondence.csv](anc/correspondence.csv): ancillary file of the paper
- [gallery](gallery): the gallery entry and the record of its checks
