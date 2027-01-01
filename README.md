# Norm convergence of multiple ergodic averages along ⌊n^c⌋ for commuting transformations, 1 < c < 2

A Lean 4 proof that, for any number of commuting measure-preserving transformations and every exponent $1<c<2$, multiple ergodic averages along the integer parts of $n^c$ converge in $L^2$ to the same limit as the averages along $n$.

## Abstract

Let $T_1,\dots,T_\ell$ be commuting invertible measure-preserving transformations of a probability space $(X,\mu)$ and let $f_1,\dots,f_\ell\in L^\infty(\mu)$. Write $Tf=f\circ T$ and $\mathbb E_{n\le N}=N^{-1}\sum_{n=1}^N$. By Tao's theorem [Tao08] the linear averages $\mathbb E_{n\le N}\prod_{i=1}^\ell T_i^nf_i$ converge in $L^2(\mu)$.

In 2009 Frantzikinakis asked whether the averages along $\lfloor n^c\rfloor$ also converge in $L^2$ and, when $c$ is not an integer, have the same limit [Fra10, Problem 5]. The case $0<c<1$ reduces to $c=1$, and his later survey asks the question for non-integer $c>1$ [Fra16, Problem 29].

The theorem proved here answers this for every real $c$ with $1<c<2$ and every $\ell\ge1$:

$$\lim_{N\to\infty}\ \mathbb E_{n\le N}\prod_{i=1}^\ell T_i^{\lfloor n^c\rfloor}f_i=\lim_{N\to\infty}\ \mathbb E_{n\le N}\prod_{i=1}^\ell T_i^nf_i\qquad\text{in }L^2(\mu).$$

No ergodicity is assumed. The existence of the linear limit is part of the statement, and the Lean proof assumes nothing from the literature.

The proof differences the average $\ell-1$ times by the van der Corput inequality, with fixed shifts on widely separated scales, and groups the indices $n$ by the exact integer lags $\lfloor(n+k)^c\rfloor-\lfloor n^c\rfloor$. At the leaves of the resulting tree only one transformation remains, and the curvature of $n^c$ cancels its nonzero frequencies. This controls the average directly by a box quantity of Host's type [Hos09] in which each of the $\ell$ relevant directions appears once, the optimal order. Host's scheme then gives convergence by induction on $\ell$.

This is a partial solution of the problem: non-integer exponents $c>2$ are not covered. Several cases were known, among them $\ell=1$, powers of one transformation [Fra10], systems satisfying ergodicity assumptions [DKS25], and $\ell=2$ with $1<c<23/22$ [Das25]. [PROOF.md](PROOF.md) describes the Lean proof and gives the informal argument, which also treats more general iterates, multiple recurrence and averages over primes.

## Question and result

| Original question | Statement proved | Lean name |
|---|---|---|
| Frantzikinakis [Fra10, §2.3.5, Problem 5, (18), p. 10] asks, for commuting invertible measure-preserving $T_1,\dots,T_\ell$ and $f_i\in L^\infty(\mu)$, whether for every positive real $c$ the averages $\mathbb E_{n\le N}\prod_i T_i^{\lfloor n^c\rfloor}f_i$ converge in $L^2(\mu)$ and, if $c$ is not an integer, have the same limit as $\mathbb E_{n\le N}\prod_i T_i^nf_i$. | Yes, for every $1<c<2$ and every $\ell\ge1$. | `SparseCorners.tendsto_sparse_average` |
| Frantzikinakis [Fra16, §6.2, Problem 29, (22), p. 33] asks the same for non-integer $c>1$, together with multiple recurrence along $\lfloor n^c\rfloor$. | The identity of $L^2$ limits for $1<c<2$. Recurrence is argued on paper only (Corollary 3 in [PROOF.md](PROOF.md)). | `SparseCorners.tendsto_sparse_average` |
| Frantzikinakis [Fra15, §2.6, Problem 2, (11), p. 8] asks the same for Hardy field functions $a(t)$ of polynomial growth with $\lvert a(t)-cp(t)\rvert/\log t\to\infty$ for all $c\in\mathbb R$ and $p\in\mathbb Z[t]$. | The case $a(t)=t^c$, $1<c<2$. A wider class of convex functions is treated on paper only (Theorem 2). | `SparseCorners.tendsto_sparse_average` |
| Frantzikinakis and Kuca [FrK25, Conjecture 1, p. 2] state the identity for positive non-integer $c$ in weak form, after integrating against a further function $f_0\in L^\infty(\mu)$. | The stronger $L^2$ identity for $1<c<2$, which implies the weak form in that range. | `SparseCorners.tendsto_sparse_average` |
| Kuca [Kuc26, §6.1.3, Problems 29–31, pp. 58–59] asks whether such Hardy sequences are well-behaved along $\ell$-corners in the sense of [Kuc26, Definition 6.1(iii)], whether the weak identity for two transformations holds in $L^2$, and whether it extends to three transformations. | The $L^2$ identity for every $\ell$, for the sequences $\lfloor n^c\rfloor$ with $1<c<2$. The polynomial half of Problem 31 is not covered. | `SparseCorners.tendsto_sparse_average` |

## Prior work

**The question.** Frantzikinakis posted the problem on 28 February 2009 and published it in 2010 [Fra10]. He restated it in his survey of open problems [Fra16] and extended it to Hardy field functions [Fra15]. Frantzikinakis and Kuca call it a conjecture of the first author [FrK25], and Kuca's 2026 survey lists it and two subcases as open [Kuc26].

**Linear averages.** Convergence of the linear averages was proved for two transformations by Conze and Lesigne [CL84] and in general by Tao [Tao08]. Austin [Aus10] and Host [Hos09] gave ergodic-theoretic proofs.

**One transformation.** For $\ell=1$ the result is classical. It follows from Boshernitzan's equidistribution theorem for Hardy field functions [Bos94]; see also [BKQW05]. Lesigne [Les95] and Boshernitzan, Jones and Wierdl [BJW96] studied how averaging properties pass from a real sequence to its integer parts. Bergelson and Håland Knutson [BHK09] treated tempered functions, a class close to the one in the informal argument. When $T_i=T^i$ for a single $T$, Frantzikinakis proved the identity for all Hardy field functions of the class above [Fra10, Theorem 2.2].

**Commuting transformations.** For iterates of different growth rates, convergence to the product of the conditional expectations was proved by Frantzikinakis [Fra15, Theorem 2.3]; Koutsogiannis [Kou21] treated tempered functions of different growth. For equal iterates, Donoso, Koutsogiannis and Sun [DKS25, Theorem 1.1] characterized joint ergodicity through ergodicity of the differences $T_iT_j^{-1}$ and of the product $T_1\times\dots\times T_\ell$ along the sequence; see also [DKKST25]. For general systems the available control was by box seminorms of nonoptimal order, in which each direction is repeated [DKS25, Theorem 5.1], [DKKST24, Corollary 1.17], [FrK25, Theorem 2.6]. For random sparse sequences and two commuting transformations, Frantzikinakis, Lesigne and Wierdl proved an analogue of the identity [FLW12, Theorem 1.4].

**Two transformations without ergodicity.** Daskalakis proved the $L^2$ identity for $1<c<23/22$ [Das25, Theorem 1.1] and for regularly varying functions in that range, including $n\log n$ [Das25, Theorem 1.5]. Frantzikinakis and Kuca proved the identity of weak limits for all Hardy field functions of the class, hence for all non-integer $c>0$ [FrK25, Theorem 1.1], and deduced multiple recurrence [FrK25, §1.3, (7)]. They explain that "formidable obstacles remain for the case of $\ell\ge3$ transformations or mean convergence analogs of Theorems 1.1 and 1.2" [FrK25, §3.4, p. 26]. Kuca writes that their method "very quickly breaks when applied to strong limits or longer corners" [Kuc26, p. 59].

**Tools.** The proof uses the van der Corput inequality, the second derivative test for exponential sums [KN74, Ch. 1, Theorem 2.7] and Fejér kernels. Differencing with fixed shifts and holding slowly varying iterates or rounding errors fixed is familiar for sequences of at most linear growth [Fra10, proof of Proposition 5.3], [Fra15, §4.7]. Box measures and box seminorms, the control of linear averages, the uniformity estimate over boxes in arbitrary positions, and the reduction to products of invariant functions on an extension come from Host [Hos09]. The consequences on paper use the multiple recurrence theorem of Furstenberg and Katznelson [FK78], Furstenberg's correspondence principle [Fur81] and the comparison between averages over integers and over primes of Koutsogiannis and Tsinas [KT26, Theorem 1.2].

## What is new and what was known

**Known.**

- Convergence of the linear averages [CL84], [Tao08], [Aus10], [Hos09].
- The identity for $\ell=1$ [Bos94], [BKQW05] and when all $T_i$ are powers of one transformation [Fra10, Theorem 2.2].
- The identity for every $\ell$ under difference and product ergodicity [DKS25, Theorem 1.1], [DKKST25], and control by box seminorms of nonoptimal order [DKS25], [DKKST24].
- The $L^2$ identity for $\ell=2$ and $1<c<23/22$ [Das25, Theorem 1.1].
- The weak identity, and with it multiple recurrence, for $\ell=2$ and every non-integer $c>0$ [FrK25, Theorem 1.1].
- The tools listed above and Host's scheme for passing from optimal-order control to convergence [Hos09].

**New, to our knowledge.**

- The $L^2$ identity on general systems for $\ell=2$ and $23/22\le c<2$, and for every $\ell\ge3$ throughout $1<c<2$.
- Direct control of these averages in $L^2$ by a box quantity of optimal order, without degree lowering and without an analysis of eigenfunctions.
- The method behind it for these superlinear sequences: van der Corput differencing with fixed shifts, grouping of the indices by exact integer lags, one fixed Fejér majorant for all groups, and, for $\ell\ge3$, shifts on separated scales that decouple the otherwise proportional lags.
- A version of the estimate in Host's uniformity lemma [Hos09, Lemma 2] for trees of intervals, where the position of each interval depends on its parent.
- On paper only: the same conclusions for a class of convex $C^2$ functions of subquadratic growth, beyond the cases known for $\ell=2$; multiple recurrence and multidimensional configurations along these sequences for $\ell\ge3$, which answers part of [Kuc26, Problem 39]; and the passage to averages along $\lfloor p^c\rfloor$ over primes, a direct application of [KT26, Theorem 1.2].

## Novelty search

To our knowledge no earlier proof or credible disproof of the $L^2$ identity on general systems has been published for $\ell=2$ with $23/22\le c<2$ or for $\ell\ge3$ with $1<c<2$.

**Dates and coverage.** The searches were made on 31 December 2026 (US Eastern time): two broad searches with 279 and 258 queries, a GitHub code search, and a final refresh with 27 queries. They covered arXiv through 31 December 2026, Semantic Scholar citations, zbMATH, Crossref, DataCite, Zenodo, Hexagon, the Palomar registry, HAL, aiXiv, alphaXiv, rStation, LiuXiv, MathOverflow, Left to Solve, World Research State, an index of 253 repositories of proofs, GitHub repositories, issues and commits, and author homepages. Other names for the subject, such as Hardy corners, Piatetski–Shapiro sequences, subpolynomial iterates and tempered functions, were included.

**Status in the literature.** The newest research source that calls the question open is version 4 of [FrK25], dated 1 December 2026 (§3.4). [Kuc26] (March 2026) says of $\lfloor n^{3/2}\rfloor$ and two transformations that not even norm convergence is known. A remark before Corollary 1.17 of [DKKST24] displays an $L^2$ identity for that sequence and attributes it to [FrK25]. That paper proves only the weak identity and still describes the $L^2$ form as open, so we read the remark as loose.

**Nearby recent work.** [Left to Solve](https://lefttosolve.com/p/multiple-ergodic-averages-sparse-sequences-commuting) listed the problem as open. A [pull request](https://github.com/lefttosolve2/open-math-agents/pull/409516) there gives a conditional reduction in Lean whose only proved step passes to an orbit model, and a [We-Solve issue](https://github.com/We-Solve/research/issues/1703) reports the $L^2$ form and $\ell\ge3$ as open. Other recent items treat different questions: polynomial and generalized polynomial iterates ([arXiv:2610.18657](https://arxiv.org/abs/2610.18657), [arXiv:2611.24389](https://arxiv.org/abs/2611.24389), [arXiv:2612.02228](https://arxiv.org/abs/2612.02228)), pointwise convergence for one transformation ([arXiv:2609.01847](https://arxiv.org/abs/2609.01847), [arXiv:2603.22203](https://arxiv.org/abs/2603.22203)), multiplicative actions ([arXiv:2609.00405](https://arxiv.org/abs/2609.00405)), joint ergodicity ([Hexagon 2612.04523](https://hexagonmath.org/2612.04523)) and constructed sequences along which averages diverge ([Hexagon 2612.08580](https://hexagonmath.org/2612.08580)). A Lean formalization by van Doorn, Durcik, Roos, Slavíková and Thiele ([arXiv:2608.27321](https://arxiv.org/abs/2608.27321)) proves norm-variation estimates for linear averages, including Tao's theorem.

**Limits of the search.** The slides accompanying [Kuc26] require sign-in; the written survey was read. OpenAlex citation lookups were rate limited. [Bos94], [BJW96] and [Fur81] were seen only as described in later work. Journal articles with arXiv versions were mostly read as preprints, among them [Fra10], [Fra16] and [KT26]. The GitHub code search used a single phrase. In the final refresh the index of recent preprints began on 20 December 2026, the listing of the Palomar registry reached 25 December 2026, and keyword queries inspected only the top hits. Unpublished work cannot be excluded.

## Scope

- **Proved in Lean:** For every real c with 1 < c < 2, every l >= 1, all commuting invertible measure-preserving transformations T_1,...,T_l of a probability space and all bounded f_1,...,f_l, the averages (1/N) sum_{n<=N} prod_i T_i^floor(n^c) f_i converge in L^2 to the limit of the linear averages (1/N) sum_{n<=N} prod_i T_i^n f_i, proved as `SparseCorners.tendsto_sparse_average`. The statement allows any probability space and complex-valued functions in L^infinity, and includes the existence of the linear limit.
- **On paper only:** The extension to general admissible C^2 functions (Theorem 2); multiple recurrence and the multidimensional Szemeredi-type consequence (Corollary 3); averages along floor(p^c) over primes (Corollary 4); the explicit bound on the limsup by a power of the box seminorm after Proposition 5.3.

### Remarks on coverage

- Numbered results refer to the informal argument in [PROOF.md](PROOF.md).
- Corollary 4 also includes multiple recurrence and multidimensional configurations along $\lfloor p^c\rfloor$ over primes.
- The intermediate lemmas of the informal argument (Lemmas 2.1–5.2 and Proposition 5.3) appear in Lean in finite form, for $a(t)=t^c$ and bounded functions. Lean works with a finite Fejér-weighted box quantity and does not define Host's seminorm.

### Limits

- The theorem covers only $1<c<2$. It is a partial solution of [Fra10, Problem 5] and [Fra16, Problem 29]. Non-integer exponents $c>2$ are not covered, and the method does not apply there because consecutive indices then have distinct lags.
- The informal argument covers only convex functions with $a''\to0$ and $t\,a''\to\infty$. Concave functions, $t\log t$ and the polynomial half of [Kuc26, Problem 31] are not covered. For $\ell=2$ parts of these ranges were known: $n\log n$ in $L^2$ [Das25, Theorem 1.5], and $c>2$ and concave Hardy field functions weakly [FrK25, Theorem 1.1].
- The result is qualitative. It gives no rate of convergence and no bound on the size of sets without such configurations.
- Only Cesàro averages over $1\le n\le N$ are treated.

### Relation to the sources

- Several sources work on a Lebesgue or standard probability space. The Lean statement allows any probability space.
- The functions are complex valued, as in [Fra16, §1.2]. This includes real functions.
- The transformations are measurable bijections that commute at every point. The iterate is computed as the natural-number floor of the real power $n^c$, which agrees with the integer part.
- The Lean proof differs from the informal argument in several technical respects, listed in [PROOF.md](PROOF.md). In particular it replaces the spectral theorem by a positivity argument and Host's magic extension by an approximate decomposition.

## Layout

| Path | Content |
|---|---|
| `Challenge.lean` | The definition and the statement, importing only Mathlib |
| `Solution.lean` | The same theorem with its proof |
| `comparator-sparse-corners-many.json` | Configuration for `lake comparator` |
| `SparseCorners/Defs.lean` | The definition used by the proof |
| `SparseCorners/Basic.lean` | Shared definitions, the finite box quantity and the intermediate statements |
| `SparseCorners/Linear.lean` | Control of the linear averages |
| `SparseCorners/ExponentialSums.lean` | Second derivative test, exponential sums selected by integer parts, curvature of $n^c$ |
| `SparseCorners/Tree.lean` | Control of the averages along $\lfloor n^c\rfloor$ by differencing over a tree |
| `SparseCorners/Joining.lean` | The mean ergodic theorem and relatively independent joinings |
| `SparseCorners/Decomposition.lean` | Host's box system and the decomposition |
| `SparseCorners/Reduction.lean` | Induction on the number of factors, reduction and assembly |
| `SparseCorners/Sanity.lean` | Checks on the definitions; outside the compared theorem |
| `PROOF.md` | Account of the Lean proof and the informal argument |
| `formalization.yaml` | Metadata on provenance, automation and review |
| `scripts/verify.sh` | Build and verification script |
| `.github/workflows/` | Rebuild on push, and Palomar preflight on push to the branch `palomar-sparse-corners-many` |

## Building and verifying

The project uses Lean v4.37.1 and Mathlib at the commit pinned in `lakefile.toml`. With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
```

To check the proof against the statement (Linux, with `bubblewrap` and `python3`):

```sh
scripts/verify.sh          # Lean's kernel and the independent con-ron kernel
scripts/verify.sh --full   # every kernel bundled with Lean
```

The script confirms that all dependencies are at their pinned commits and ends with `VERIFIED`.

## AI disclosure and review

The proof and the formalization were produced autonomously by four AI agents running on Grok, in a multi-agent proof search set up by Brandon Barker. On 31 December 2026 one agent, while exploring another topic, came upon this question. It first wrote an informal proof for two transformations, with grouping by exact integer lags and one fixed Fejér majorant, and then the general informal proof reproduced in [PROOF.md](PROOF.md). The same day a team of three agents formalized the main theorem in Lean 4 with Mathlib. One wrote the control of the linear averages, the induction, the reduction and the assembly, one the decomposition, and one the control of the averages along $\lfloor n^c\rfloor$. They adapted the argument to a finite box quantity.

Another AI agent on Grok packaged this repository on 31 December 2026. It ported the proof from Lean v4.36.0 to v4.37.1, replaced one step that relied on the TauCeti library by a direct argument, arranged the proof in modules, renamed namespaces, the definition and the theorem, gathered checks based on those of the AI auditors into a sanity module, edited comments and wrote the documentation. No human mathematical contribution is claimed.

AI reviewers read the informal proof before it was formalized. For the formalization, separate AI reviewers checked fidelity to the sources and novelty. Five independent AI auditors each examined one of fidelity, vacuity, soundness, generality and style, and all five accepted the proof in its original form, before packaging, on 31 December 2026. Two further AI agents then checked this repository. **No human expert has reviewed this work.**

## License

Copyright 2026 Brandon Barker. Apache License 2.0; see [LICENSE](LICENSE).

## References

Section, theorem, problem and equation numbers and page numbers follow the linked arXiv versions where one is given. Numbers in [BHK09] and [BKQW05] follow the authors' preprints. [Bos94], [BJW96] and [Fur81] are cited as described in later work.

- [Aus10] T. Austin. On the norm convergence of non-conventional ergodic averages. Ergodic Theory Dynam. Systems 30 (2010), 321–338. [doi:10.1017/s014338570900011x](https://doi.org/10.1017/s014338570900011x), [arXiv:0805.0320v3](https://arxiv.org/abs/0805.0320v3).
- [BHK09] V. Bergelson and I. J. Håland Knutson. Weak mixing implies weak mixing of higher orders along tempered functions. Ergodic Theory Dynam. Systems 29 (2009), 1375–1416. [doi:10.1017/S0143385708000862](https://doi.org/10.1017/S0143385708000862).
- [BJW96] M. Boshernitzan, R. L. Jones and M. Wierdl. Integer and fractional parts of good averaging sequences in ergodic theory. In Convergence in Ergodic Theory and Probability, de Gruyter, 1996, 117–132. [doi:10.1515/9783110889383.117](https://doi.org/10.1515/9783110889383.117).
- [BKQW05] M. Boshernitzan, G. Kolesnik, A. Quas and M. Wierdl. Ergodic averaging sequences. J. Anal. Math. 95 (2005), 63–103. [doi:10.1007/BF02791497](https://doi.org/10.1007/BF02791497).
- [Bos94] M. Boshernitzan. Uniform distribution and Hardy fields. J. Anal. Math. 62 (1994), 225–240. [doi:10.1007/BF02835955](https://doi.org/10.1007/BF02835955).
- [CL84] J.-P. Conze and E. Lesigne. Théorèmes ergodiques pour des mesures diagonales. Bull. Soc. Math. France 112 (1984), 143–175. [doi:10.24033/bsmf.2003](https://doi.org/10.24033/bsmf.2003).
- [Das25] L. Daskalakis. Ergodic theorems for bilinear averages, Roth's theorem and corners along fractional powers. 2025. [arXiv:2504.18307v1](https://arxiv.org/abs/2504.18307v1).
- [DKKST24] S. Donoso, A. Koutsogiannis, B. Kuca, W. Sun and K. Tsinas. Seminorm estimates and joint ergodicity for pairwise independent Hardy sequences. 2024. [arXiv:2410.15130v3](https://arxiv.org/abs/2410.15130v3).
- [DKKST25] S. Donoso, A. Koutsogiannis, B. Kuca, W. Sun and K. Tsinas. Resolving the joint ergodicity problem for Hardy sequences. 2025. [arXiv:2506.20459v2](https://arxiv.org/abs/2506.20459v2).
- [DKS25] S. Donoso, A. Koutsogiannis and W. Sun. Joint ergodicity for functions of polynomial growth. Israel J. Math. 268 (2025), 315–363. [doi:10.1007/s11856-025-2737-y](https://doi.org/10.1007/s11856-025-2737-y), [arXiv:2301.06911v2](https://arxiv.org/abs/2301.06911v2).
- [FK78] H. Furstenberg and Y. Katznelson. An ergodic Szemerédi theorem for commuting transformations. J. Anal. Math. 34 (1978), 275–291. [doi:10.1007/BF02790016](https://doi.org/10.1007/BF02790016).
- [FLW12] N. Frantzikinakis, E. Lesigne and M. Wierdl. Random sequences and pointwise convergence of multiple ergodic averages. Indiana Univ. Math. J. 61 (2012), 585–617. [doi:10.1512/iumj.2012.61.4571](https://doi.org/10.1512/iumj.2012.61.4571), [arXiv:1012.1130v3](https://arxiv.org/abs/1012.1130v3).
- [Fra10] N. Frantzikinakis. Multiple recurrence and convergence for Hardy sequences of polynomial growth. J. Anal. Math. 112 (2010), 79–135. [doi:10.1007/s11854-010-0026-z](https://doi.org/10.1007/s11854-010-0026-z), [arXiv:0903.0042v6](https://arxiv.org/abs/0903.0042v6).
- [Fra15] N. Frantzikinakis. A multidimensional Szemerédi theorem for Hardy sequences of different growth. Trans. Amer. Math. Soc. 367 (2015), 5653–5692. [doi:10.1090/S0002-9947-2014-06275-2](https://doi.org/10.1090/S0002-9947-2014-06275-2), [arXiv:1202.4784v1](https://arxiv.org/abs/1202.4784v1).
- [Fra16] N. Frantzikinakis. Some open problems on multiple ergodic averages. Bull. Hellenic Math. Soc. 60 (2016), 41–90. [arXiv:1103.3808v3](https://arxiv.org/abs/1103.3808v3).
- [FrK25] N. Frantzikinakis and B. Kuca. Ergodic averages for sparse corners. 2025. [arXiv:2510.27627v4](https://arxiv.org/abs/2510.27627v4).
- [Fur81] H. Furstenberg. Recurrence in ergodic theory and combinatorial number theory. Princeton Univ. Press, 1981.
- [Hos09] B. Host. Ergodic seminorms for commuting transformations and applications. Studia Math. 195 (2009), 31–49. [doi:10.4064/sm195-1-3](https://doi.org/10.4064/sm195-1-3), [arXiv:0811.3703v1](https://arxiv.org/abs/0811.3703v1).
- [KN74] L. Kuipers and H. Niederreiter. Uniform distribution of sequences. Wiley, 1974.
- [Kou21] A. Koutsogiannis. Multiple ergodic averages for tempered functions. Discrete Contin. Dyn. Syst. 41 (2021), 1177–1205. [doi:10.3934/dcds.2020314](https://doi.org/10.3934/dcds.2020314), [arXiv:2005.04294v2](https://arxiv.org/abs/2005.04294v2).
- [KT26] A. Koutsogiannis and K. Tsinas. Ergodic averages for sparse sequences along primes. J. Mod. Dyn. 22 (2026), 1–71. [doi:10.3934/jmd.2026001](https://doi.org/10.3934/jmd.2026001), [arXiv:2309.04939v1](https://arxiv.org/abs/2309.04939v1).
- [Kuc26] B. Kuca. Joint ergodicity – 40 years on. 2026. [arXiv:2603.18974v1](https://arxiv.org/abs/2603.18974v1).
- [Les95] E. Lesigne. On the sequence of integer parts of a good sequence for the ergodic theorem. Comment. Math. Univ. Carolin. 36 (1995), 737–743. [DML-CZ](https://dml.cz/handle/10338.dmlcz/118801).
- [Tao08] T. Tao. Norm convergence of multiple ergodic averages for commuting transformations. Ergodic Theory Dynam. Systems 28 (2008), 657–688. [doi:10.1017/S0143385708000011](https://doi.org/10.1017/S0143385708000011), [arXiv:0707.1117v3](https://arxiv.org/abs/0707.1117v3).
