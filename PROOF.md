# Structure of the proof

This note describes the Lean proof in `Fried/` and `Solution.lean`. Names in code font are Lean declarations. Each folder uses the namespace of the same name, such as `Fried.Core` for `Fried/Core/`. The derivations in `Final/Assembly.lean` live directly in `Fried`. Within a section the prefix of the folder is usually dropped. Bracketed numbers such as [3] refer to the references in [README.md](README.md).

Comments in the Lean code use a few labels without citation. Theorem A, Corollaries B, C and D and Remark 6.2 are the main results listed in Section 1. Lemma 2.1 is the construction of the cyclic surface (Section 4), Lemma 2.2 the construction of the pseudo-Anosov map on it (Section 5), and Lemma 6.1 the criterion `Fields.lemma_6_1` (Section 8).

## 1. Statements and architecture

A *bi-Perron number* (`IsBiPerron`) is a real algebraic unit $\lambda>1$ such that every Galois conjugate $z\ne\lambda$ is $1/\lambda$ or $-1/\lambda$ or satisfies $1/\lambda<|z|<\lambda$. The two signs cannot both occur (`Core.IsBiPerron.not_both`). Put $\mu=\lambda^2$ if $-1/\lambda$ is a conjugate and $\mu=\lambda$ otherwise (`mu`).

A homeomorphism $f$ of a closed oriented surface is *pseudo-Anosov with stretch factor* $\lambda>1$ (`IsPseudoAnosov`) if it is affine with derivative $\pm\operatorname{diag}(\lambda,1/\lambda)$ for some half-translation structure (`FlatStructure`). It *arises from Penner's construction* (`ArisesFromPenner`) if it is homotopic to a product of positive Dehn twists about the curves of a multicurve $A$ and negative Dehn twists about the curves of a multicurve $B$, where $A$ and $B$ intersect minimally and fill the surface and every curve is used.

| Result | Theorem | Derivation in `Final/Assembly.lean` |
|---|---|---|
| Theorem A | `offCircle_iff_pennerPower` | `theoremA_of` |
| Corollary B | `exists_stretchPower` | `corollaryB_of` |
| Corollary C | `exists_traceField_eq` | `corollaryC_of` |
| Corollary D | `exists_pfDegreeGt` | `corollaryD_of` |
| Remark 6.2, algebraic part | `exists_adjoin_eq_traceField` | `remark62_of` |
| Remark 6.2 | `exists_safZero` | `remark62SAF_of` |

The parts of the proof meet at propositions in the namespace `Fried.Contract`, stated in `Contracts.lean`, `GeoContracts.lean`, `HalfModel.lean`, `StretchBound.lean` and `SAFContracts.lean`. Each derivation uses some of them directly and takes others as hypotheses, which `Solution.lean` discharges. No proposition used by the main theorems is left unproved. The propositions `PennerGrowth` and `GrowthInvariance` in `GeoContracts.lean` describe an alternative route that is not used.

| Contract | Proved by | Section |
|---|---|---|
| `Forward` | `Core.forward` | 2, 3 |
| `CyclicSurface` | `Surface.cyclicSurface` | 4 |
| `CyclicAnosov`, `CyclicAnosovFlat` | `Anosov.cyclicAnosov`, `Anosov.cyclicAnosovFlat` | 5 |
| `Converse` | `Core.converse` | 6.1 |
| `PennerNormalForm` | `NormalForm.pennerNormalForm_of` | 6.2 |
| `ModelGrowth` | `Growth.modelGrowth` | 6.3 |
| `ModelInvariance` | `modelInvariance_of_le` | 6.4 |
| `Pankau`, `DegreeCount` | `Pankau.pankau`, `Pankau.degreeCount` | 7 |
| `ThurstonGeometry` | `Thurston.thurstonGeometry` | 7 |
| `Fields`, `FieldsSAF` | `Fields.fields`, `Fields.fieldsSAF` | 8 |
| `SAFVanishes` | `Fields.safVanishes` | 8 |
| `Yazdi` | `Yazdi.yazdi` | 9 |

For the existence half of Theorem A, `exists_datum` produces a cyclic datum for $\mu$, `rootOfPenner_of` turns it into a pseudo-Anosov map $f$ with stretch factor $\mu$ whose $m$-th power arises from Penner's construction, and `pennerPower_of` takes that power (`IsPseudoAnosov.pow`, `Core.mu_eq_pow`). Corollaries C and D and Remark 6.2 choose a number $\alpha$ with $\mu(\alpha)=\alpha$ and realize $\alpha$ itself in the same way (`exists_datum_self`).

## 2. Cyclic data

Let $\Omega$ be the symmetric intersection matrix of a filling pair, indexed by all curves of $A$ and $B$. A twist about $v$ acts on a weight vector $w$ by adding $(\Omega w)_v$ to $w_v$, and the product of these matrices along a word is the *Penner matrix* (`penner`).

A *cyclic datum* for $x$ (`CyclicDatum`) has a period $m\ge3$ and two types of rows, indexed by `Bool`. A *column* $c=(i,j,l)$ (`Col`) is a singleton when $l=0$ and a pair otherwise. The curves are $a_{i,k}$ and $b_{c,k}$ for $k\in\mathbb Z/m$. The curve $b_{c,k}$ crosses $a_{i,k}$ and, for a pair, $a_{j,k+l}$ (`crosses`). Every delay satisfies $2l<m$. The datum contains the columns $(0,0,0)$, $(0,0,1)$, $(1,1,1)$ and $(0,1,1)$, which connect the intersection graph.

Attach to $c$ the vector $c(x)=e_i+x^le_j$ (just $e_i$ for a singleton) and put $G_c=c(1/x)\,(c(x)\cdot p)$ (`gen`). The datum consists of twist counts $n_c\ge1$ and a positive vector $p$ with

$$\sum_c n_c\,G_c=(x^m+x^{-m}-2)\,p .$$

The block $g_k$ twists each $b_{c,k}$ negatively $n_c$ times and then each $a_{i,k}$ positively once (`CyclicDatum.block`). The Penner matrix of the full word $g_0,\dots,g_{m-1}$ has spectral radius $x^m$ (`Anosov.word_spectralRadius`).

## 3. Solving the eigenvector equation exactly

`Core.forward` applies `Core.nonempty_cyclicDatum` to $\mu$, which is bi-Perron, has no conjugate on the unit circle and does not have $-1/\mu$ among its conjugates. The construction lives in `Core/Construction.lean` and `Core/Rounding.lean`, namespace `Fried.Core.Build`.

**Roots and lattice.** `exists_roots` takes the set of all conjugates of $\mu$ together with their inverses. None lies on the unit circle, so the set splits into pairs $(\theta,1/\theta)$ with $|\theta|>1$; let $\Theta$ be the set of these outer roots (`Roots`). Every $\theta\ne\mu$ in $\Theta$ has $|\theta|<\mu$. An element of the algebra is a function on all roots (`Roots.E`). The integral elements form the image of the Laurent polynomials $\mathbb Z[t^{\pm1}]$, and only finitely many of them lie in any bounded set (`Roots.Lat`), because a number field has finitely many algebraic integers with bounded conjugates.

**Generators.** Evaluated at every root, the generators are `Roots.G` and the target is `Roots.T`. The target lies in the integer span of the generators (`Roots.lat_T`). Each generator couples the value of $p$ at $\theta$ with its value at $1/\theta$, and every vector in their span satisfies one linear relation per $\theta$ (`Roots.Rel`). When the first coordinate of $p$ vanishes nowhere, three of the four coordinates per $\theta$ therefore determine the vector. `Roots.N` records these three, scaled by $\nu\,\theta^{-t}$ at scale $t$.

**The limit at large delays.** At scale $t$ use the four kinds of pairs with $|\Theta|$ consecutive delays near $t$ (`Roots.col`). For an eigenvector taking the same value at $\theta$ and $1/\theta$, the scaled generators converge as $t\to\infty$ to a limit `Roots.g` (`Roots.L_tend`). If the first coordinate of $p$ vanishes at no root, these limiting generators span everything over $\mathbb C$, by a Vandermonde argument (`Roots.g_surj`, `vander`). A spanning system keeps bounded real solutions under small perturbations (`stable`). The scaled target converges to a vector supported at $\theta=\mu$ alone (`Roots.T_tend`).

**The model eigenvector.** Take the model $p=(1,\,2\cdot\mathbf 1_\mu-1)$, that is $(1,1)$ at $\mu$ and $(1,-1)$ at every other root (`Roots.vhat`). With equal positive weights on all four kinds of pairs, rescaled for the delay (`Roots.chat`), the contributions cancel at every $\theta\ne\mu$ and add up to the limiting target at $\mu$ (`Roots.model`).

**An integral eigenvector.** For a large $n$ put $p=(\lceil\mu^n\rceil,\;2(t^n+t^{-n})-\lceil\mu^n\rceil)$ (`Roots.cand`). After division by $\mu^n$ this tends to the model (`Roots.tend_cand`), so for some $n$ the limiting target is still a strictly positive real combination of the limiting generators (`Roots.perturb`).

**Rounding over scales.** Real coefficients must become nonnegative integers, and the rounding error at a large delay is large in absolute terms.
- `bottom`: only finitely many lattice vectors have bounded norm at the lowest scale (`Roots.finite_lat`). Choose any integer representation of each, collect their columns together with the four required columns, and add a fixed reserve large enough to make every coefficient nonnegative.
- `rstep`, `descent`: at each scale solve for the remainder with bounded real coefficients and round them. The error, measured at the next lower scale, is bounded independently of the scale. A fixed reserve on the columns of the scales (`res`) absorbs negative corrections. The descent goes down one unit of delay at a time and ends in the table of `bottom`.
- `multiscale`: choose the top scale $q$ large. Then the reserve is negligible against the target, the corrected positive coefficients at the top scale stay nonnegative after rounding, and the descent removes the rest exactly.

The period is $m=2q+s+d$, where $s$ is a fixed offset and $d$ is chosen large enough that every delay is below $m/2$ (`Roots.main_aux`). `datum_of` packages the result. Finally `Core.canonDatum` merges the two encodings of a singleton, after which distinct $b$-curves have distinct sets of neighbours (`Core.canonDatum_crosses_inj`).

## 4. The surface (Lemma 2.1)

A `Gluing` is a finite set of squares, one per crossing, whose right and top sides are glued to left and bottom sides by translations. Rows carry the curves of $A$ and columns those of $B$. `Surface.realize` builds the closed oriented surface of any gluing.

For each core curve (`Side.core`) there is a map to the circle that winds once across its cylinder and is constant elsewhere (`Side.dual`). Winding numbers under these maps are homotopy invariant and give the intersection numbers, which shows that the curves are essential and in minimal position (`Surface.pair`). Shears of whole cylinders are Dehn twists (`Surface.twist`).

`Surface.cyclicSurface` applies this to a cyclic datum with an equivariant order of crossings, so that shifting $k$ by one is a symmetry $\sigma$ of the surface. The curves $a_{0,0}$, $a_{0,1}$ and two $b$-curves of the column $(0,0,1)$, with their dual maps, give an invertible $4\times4$ winding matrix, so the genus is at least 2 (`genus_of_cross`). The result is a `CyclicModel`, which also records that distinct $a$-curves, and $b$-curves with different neighbours, lie in distinct homotopy classes.

## 5. The pseudo-Anosov map (Lemma 2.2)

The proof builds the flat structure and the affine map directly.

- **Two eigenvectors.** From the datum one reads off a positive weight vector $w$, with $w(a_{i,k})=x^kp_i$ for $0\le k<m$, which the full word multiplies by $x^m$ (`solW`). The same $2\times2$ equation at $1/x$, whose matrix is the transpose, also has a positive solution (`exists_dual`), giving a second positive vector $\ell$ on which twists act with the opposite sign and which the full word multiplies by $x^{-m}$ (`solL`).
- **Shape.** The cell at the crossing of $a$ and $b$ is the parallelogram with sides $(\ell_b,-w_b)$ and $(\ell_a,w_a)$ (`shp`).
- **Re-cutting.** Twisting $k$ times about a curve replaces the side crossing its cylinder by that side minus $k$ times the period of the cylinder. The new parallelograms fill the same band of the plane (`Anosov/Band.lean`). The map that is the identity in flat coordinates between the two cuttings is a homeomorphism (`Lane.Twisted.recut`), homotopic to the corresponding shears (`Lane.Twisted.homotopic_recut`).
- **The root.** After the block $g_0$, the shape of the shifted cell is $\operatorname{diag}(1/x,x)$ times the original shape (`coord_shift`). So re-cutting followed by $\sigma^{-1}$ is affine with derivative $\operatorname{diag}(x,1/x)$, and its $m$-th power is homotopic to the full word (`exists_root`).
- `Thurston.cellFlat` turns the shaped cells into a translation structure, with cone charts at the vertices.

## 6. The converse of Theorem A

### 6.1 Algebra

Following Shin and Strenner [3], `Core.height` is the Hermitian form $\operatorname{Re}(y^*\Omega y)$. A twist about $v$ raises it by $2|(\Omega y)_v|^2$ (`height_twist`). An eigenvector of a Penner matrix with eigenvalue of modulus one keeps its height, so the word fixes it and the eigenvalue is $1$ (`penner_eigen_eq_one`). Conjugates of an eigenvalue are eigenvalues (`exists_eigen_of_isConj`), and having no conjugate on the unit circle passes between $\lambda$ and $\lambda^k$ (`offCircle_pow_iff`). This gives `Core.converse`.

It remains to show that the stretch factor of an arbitrary pseudo-Anosov map arising from Penner's construction is the spectral radius of its Penner matrix (`PennerStretch`). `pennerStretch_of_model` splits this into three steps around Fathi's model [6]: one square per crossing, glued by translations or half turns, with no bigons (`HalfGluing`, `HalfRealization`).

### 6.2 Normal form

`NormalForm.pennerNormalForm_of` combines two facts.

*Realization* (`Invariance.realizeFilling`). Every curve of a filling pair is crossed and the graph is connected (`Invariance/Isolated.lean`). Minimal position forces transverse crossings and excludes bigons (`Invariance/Transverse.lean`, `Invariance/Signs.lean`). Each complementary disc is filled with prescribed boundary, using the Schoenflies theorem and collar results from TauCeti, and the pieces are assembled into squares (`Final.realize_of_fill'`).

*Uniqueness of twists* (`NormalForm.twistUnique_of`). Any Dehn twist of the right sign about a curve in the class of a core curve is homotopic to the shear of its cylinder. In the universal cover a lifted strip separates the cover (`NormalForm/Band.lean`). Two twists whose lifted strips cut the cover the same way far out induce the same action on the deck group and are therefore homotopic (`homotopic_rtwist`, `homotopic_of_push_eq`). This needs that the deck transformation of a core curve has infinite order and generates a root-closed cyclic group (`Final.coreGood`), and that the two cuts agree far out (`sidesAgree`). Chains on the grid of lifted squares reduce the latter to the direction in which a cut rises (`ChgOne`), which follows from a complex field on the cover with a single zero of index one.

### 6.3 Growth of intersection numbers

`Growth.modelGrowth` proves Fathi's theorem on the model. When every curve is used, the Penner matrix dominates $I+\Omega$ (`penner_ge`) and is primitive, with a positive eigenvector and spectral radius $\rho>1$ (`exists_perron`, `penner_growth`). Vectors of intersection numbers transform by products of the transposed factors (`fathi`), and $\Omega$ intertwines the two actions (`intertwine`).

Every loop is homotopic to a closed walk on the 1-skeleton (`exists_walk`), and shears act on walks by a substitution (`tw`). This bounds the growth from above for every loop (`interGrowsLe_shear`). For the lower bound, `tree` is a covering of the skeleton modelled on the Bass–Serre tree of the splitting along the horizontal cylinders. A positive walk follows a geodesic in this tree, and along any path the depth grows by at most the number of crossings, so such a walk realizes the intersection number with each horizontal curve (`cnt_le_intersectionNumber`). Applied to the iterates of one core curve this gives growth at least like $\rho^n$ (`le_totalInter_core`).

### 6.4 Comparison with the stretch factor

Both inequalities compare pseudometrics on the universal cover: the flat $\ell^1$ metric `Invariance.fd` and the weighted distance `Invariance.sg` along the lifted skeleton.

$\rho\le\lambda$ (`Invariance.growthLeStretch`). A lift of the pseudo-Anosov map stretches the flat metric by at most $\lambda$. The skeleton distance is coarsely dominated by it and bounds the number of crossings, so intersection numbers of every loop grow at most like $\lambda^n$ (`interGrowsLe_of_isPseudoAnosov`).

$\lambda\le\rho$ (`Stretch.stretchLeGrowth`). With weights taken from an eigenvector, a lift of the product of shears stretches the skeleton distance by at most $\rho$ up to a constant (`Invariance.exists_shearGauge`). If the pseudo-Anosov map expands some other pseudometric by at least $\lambda$, then $\lambda\le\rho$ (`Invariance.le_of_expanding`, `Invariance.le_of_gauges`). Such a pseudometric comes from one pair of points whose flat distance grows like $\lambda^n$ (`Final.FlatGrowth`, `Final.stretchLeGrowth_of_growth`). For this it suffices that horizontal segments in the cover are coarsely geodesic (`Stretch.flatGrowth_of_hseg`).

To prove that, any half-translation structure is cut into finitely many flat rectangles (`Stretch.nonempty_tiling`), whose adjacencies along pieces of sides are recorded (`Stretch.exists_geoSeams`). Replacing the lengths of these pieces by balanced positive integers (`Final.exists_pos_nat_sol`) gives a grid of unit cells of the same combinatorial type (`Final.Wt.G`). Its Bass–Serre tree labels the lifted rectangles. A horizontal segment advances steadily in the tree, and depth in the tree is coarsely Lipschitz for the flat metric (`Final.GeoSeams.hsegLower`, `Final.stretchLeGrowth_of_geoSeams`).

## 7. Corollary B

If no conjugate lies on the unit circle, Theorem A applies. Otherwise, if every conjugate is real or on the unit circle, the direction of the theorem of Liechti and Pankau [4] needed here is proved again.

`Pankau.pankau` works with $\theta=\lambda^2+\lambda^{-2}$, a totally real algebraic integer.
- `exists_frame` embeds $K=\mathbb Q(\theta)$ isometrically, for the trace form, in a Euclidean space of four times the dimension, writing each diagonal coefficient of the form as a sum of four rational squares. Multiplication in $K$ becomes a symmetric rational matrix. This replaces the appeal to Estes's theorem in [4].
- `exists_refl` applies a rational reflection so that all coordinates of the leading eigenvector have one sign.
- The Chebyshev-type sequence with $c_k(\lambda^2+\lambda^{-2})=\lambda^{2k}+\lambda^{-2k}$ gives matrices in which the leading term dominates. Periodicity modulo a common denominator makes them integral along an arithmetic progression (`cheb_periodic`), and for large $k$ every entry is at least 2 (`realize_of_field`).
- `realize_of_matrix` replaces each entry by a circulant $0/1$ block, giving a connected simple bipartite graph of spectral radius $r=\lambda^{2k}+\lambda^{-2k}$. The product of the two parabolic matrices with parameter $r$ then has leading eigenvalue of modulus $\lambda^{4k}$ (`ThurstonRealizes`).

`Thurston.thurstonGeometry` carries out Thurston's construction [7]. Rectangles sized by the Perron vector make every cylinder have the same modulus, so one twist along any cylinder is a shear with parameter $r$. A change of coordinates conjugates their hyperbolic product to $\pm\operatorname{diag}(\rho,1/\rho)$ (`exists_conj_thurstonWord`).

`Pankau.degreeCount`: a conjugate on the unit circle makes the set of conjugates closed under inversion, so the degree is even, and a further conjugate outside $\mathbb R\cup S^1$ forces at least eight conjugates.

## 8. Trace fields and the Sah–Arnoux–Fathi invariant

**Lemma 6.1** (`Fields.lemma_6_1`). If $\gamma>2$ is an algebraic integer whose other conjugates have modulus strictly between $2$ and $\gamma-2$, then $\alpha>1$ with $\alpha+1/\alpha=\gamma$ is bi-Perron, has no conjugate on the unit circle, and does not have $-1/\alpha$ among its conjugates.

For Corollary C, the integers of $K$ form a lattice in $K\otimes\mathbb R$, so some algebraic integer $\gamma$ has prescribed moduli at the infinite places up to a bounded error (`exists_near`). `fields` makes $\gamma$ large at the given embedding and of intermediate size elsewhere. Since only that embedding attains the largest modulus, $\mathbb Q(\gamma)=K$ (`adjoin_eq_of_lt`).

For Remark 6.2, `fieldsSAF` takes a unit $x$ from the construction behind Dirichlet's unit theorem, with modulus below 1 at every other place (`exists_pisot_unit`). With at least two other embeddings and norm of absolute value 1, each other conjugate has modulus strictly between $1/x$ and $1$. As $1/x$ is not a conjugate, $\mathbb Q(x+1/x)=\mathbb Q(x)=K$ (`traceField_eq`).

The invariant of a foliation is computed as a coordinate projection of the $J$ invariant of a decomposition into parallelograms (`shapeSAF`, `FlatSAFZero`). It equals, up to sign, the cohomological expression $\sum_{i,j}J_{ij}\,v_i\wedge v_j$ for the edge cocycle $v$ (`shapeSAF_eq`, `saf`). If a rational matrix preserving $J$ has $v$ as eigenvector with eigenvalue $c$ not conjugate to $1/c$, this expression vanishes (`saf_eq_zero`, `saf_eq_zero_of_traceField`), which is one direction of the criterion of Calta and Schmidt [11] as stated by Strenner [12]. Penner matrices preserve the intersection form (`pennerQ_preserves`), and both edge cocycles of the shape of Section 5 are such eigenvectors (`HasPennerShape`), so `safVanishes` applies.

On a fixed gluing the value depends only on the holonomy of the core curves (`shapeSAF_congr`). For suspension polygons of interval exchanges the same construction agrees up to sign with the classical interval-exchange formula (`veechJ_eq`).

## 9. Corollary D

`Yazdi.yazdi` uses Yazdi's cubic [5], made monic, $h(y)=(y-c)((y-a)^2+b^2)-1$, with $a=100m^3$, $b=100m^2$, $c=a+100m$ and $m=10(N+1)$ (`family`). Let $\alpha>1$ satisfy $h(\alpha+1/\alpha)=0$. The parameters are divisible by 5, so $h(2)h(-2)$ is not a square (`not_isSquare_of_dvd`) and the sextic $x^3h(x+1/x)$ is irreducible (`minpoly_sext`). The location of the roots shows that $\alpha$ is admissible for Theorem A with $\mu=\alpha$ (`of_params`).

For the lower bound, take an eigenvector over $\mathbb Q(\alpha)$ of a primitive nonnegative integer matrix of size $n$ and carry it to a nonreal conjugate $z$ with $\operatorname{Im}z>0$. If $\alpha-\operatorname{Re}z\le\eta\operatorname{Im}z$, a walk around the convex hull of its coordinates shows $3\le4\eta n$ (`card_bound`, `pf_bound`), a variant of Yazdi's Theorem 1.1. With $\eta=1/(2(N+1))$ this excludes every $n\le N$.

## 10. Checks on the definitions

`Fried/Sanity.lean`, in the namespace `Fried.Sanity`, is outside the compared theorems. It shows, among other things, that no rational number is bi-Perron (`not_biPerron_rat`), that the golden ratio is bi-Perron with $\mu=\varphi^2$ (`golden`), that the hypothesis of Corollary B excludes exactly the mixed class (`corollaryB_hyp`), that `PFDegreeGt` means what it says when some matrix exists (`pfDegreeGt_iff`), that the identity is not pseudo-Anosov (`not_pA_refl`), that the stretch factor is unique in a fixed flat structure (`stretch_unique`), and that the Sah–Arnoux–Fathi invariant can be nonzero (`saf_nonzero`).
