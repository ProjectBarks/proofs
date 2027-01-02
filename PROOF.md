# The proof

This note describes the Lean proof of `ThinPart.power_saving_thin_part`, Conjecture 1.1 of Frączyk, Hurtado and Raimbault (arXiv:2602.01784) for irreducible congruence arithmetic lattices. For a fixed connected adjoint semisimple Lie group `G` without compact factors and a fixed invariant metric on `X = G/K`, there are `α, β, V₀ > 0` such that every irreducible congruence arithmetic lattice `Γ` in `G` of covolume `V ≥ V₀` satisfies `vol(M_{≤ β log V}) ≤ V^(1-α)`.

The proof has three parts: an effective reduction by a uniform spectral gap, a bound when the degree of the trace field is large, and an arithmetic estimate. The arithmetic estimate works with families of short elements that span the matrix algebra over the trace field. It uses neither the adelic trace formula nor Prasad's volume formula, and several classical inputs are replaced by weaker statements proved directly. Every input is proved in Lean.

Paths are relative to the folder `ThinPart/`. Declarations live in the namespaces `Shared`, `GapTheory`, `LieArith`, `LevelTheory`, `OrbitGeom` and `WeightModel`, which mostly coincide with the folders of the same names. Intermediate statements are propositions whose names end in `C`, most of them in `Shared/Defs.lean` and `Shared/Level.lean`. Each one used by the assembly is proved in a later module. Some comments in the code refer to numbered statements of the written proof from which the formalization started; these numbers are not needed to follow the proof.

Throughout, `k` is the trace field, `d = [k:ℚ]`, `δ = |disc k|`, `D` is the dimension of the absolutely simple Lie algebra `𝔤_k` over `k`, and `E(C) = exp(C(R+d))`. Constants `C` depend only on `G` and the metric.

## 1. Setting and overall deduction

All distances inside the proof are measured by the operator length `log max(‖g‖, ‖g⁻¹‖)` on `G`. The Riemannian distance controls this length, so the Riemannian thin part of radius `R` lies in the thin set of radius `C(R+1)` for the operator length (`OrbitGeom.exists_thinPart_subset` in `OrbitGeom/OpLen.lean`, using `OrbitGeom/PathBound.lean`).

The main theorem follows from four statements. They are combined in `Shared.conclude_of_contractsR` (`Shared/Level.lean`), and `Shared.conclude_of_shell` (`Shared/Join2.lean`) supplies their proofs. `Solution.lean` applies the latter to the torus count `Shared.Tm.torusC` and to the cover `Shared.Asm.shellC`.

1. Rationality (`LieArith.rational` in `LieArith/RationalC.lean`). `Γ` acts on `k^D` by automorphisms of `𝔤_k` with integral traces, its image spans `M_D(k)`, and it preserves a lattice.
2. Effective reduction (`Shared.reductionR` in `Shared/Level.lean`). For each `q` there are `C, c > 0` with `vol(thin R) ≤ vol(good_q(C(R+L))) + C e^(-cL) V`. Here `good_q(R)` is the set of points `x` at which the elements of `Γ` moving `x` by at most `R` generate the same real algebra as all of `Γ` in the `q`-th tensor power of the sum of the trivial representation, the adjoint representation and its dual.
3. Large degree (`GapTheory.degreeC` in `GapTheory/AdjDegree.lean`). Either `d` is bounded or `vol(thin(η d)) ≤ C e^(-c d) V`.
4. The arithmetic bound (`Shared.goodR_of_save` in `Shared/Level.lean`). For some fixed `q`, `vol(good_q(R)) ≤ E(C) V^(1-α₀)`.

The numerical combination (`GapTheory.power_saving_of_bounds` in `GapTheory/Assembly.lean`) separates two regimes. When `log V` is small compared with `d` the third statement applies. Otherwise `d` is bounded or small compared with `log V`, the factor `exp(C d)` costs at most a constant times `V^(α₀/4)`, and the reduction with `R = L = β log V` gives the saving.

## 2. Rationality

The stabilizer of an integral order in a real semisimple Lie algebra has finite covolume by the theorem of Borel and Harish-Chandra (`BorelHarishChandra/`, `LieArith/OrderLat.lean`). The image of the congruence subgroup given in the statement has finite index in that stabilizer: over an algebraic closure the image of the cover has finite index in the automorphism group, lifts of integral automorphisms have bounded denominators, and rationality of the lifts is controlled by finitely many Kummer classes and Galois cocycles (`LieArith/LieBridge.lean`, `LieArith/Kummer.lean`, `LieArith/Ctrl.lean`, `LieArith/Descent.lean`, `LieArith/IsoIndex.lean`). Hence the image of the congruence subgroup has finite index in every discrete overgroup (`LieArith/Commens.lean`).

Borel density (`GapTheory.density` in `GapTheory/AdjDensity.lean`) is derived from the contracting walk of Section 3 below: a subspace preserved by a lattice must be preserved by the Lie algebra, since otherwise an invariant ratio function would have an integral contradicting the symmetry of the walk. An element of `G` that conjugates a spanning set of rational matrices to rational matrices is itself rational (`LieArith/Rational.lean`). By the argument of Ramanathan and Borel, a spanning group in which a subgroup of finite index preserves a lattice has integral traces and preserves a lattice itself (`LieArith/Overgroup.lean`).

## 3. The uniform gap and the reduction

Minimizing the norm of the structure constants gives coordinates in which the Lie algebra of `G` is stable under transposition, after Mostow, Kempf–Ness and Lauret (`GapTheory/MinBracket.lean`). The symmetric part of this realization yields a finite family of symmetric generators. For a subspace not preserved by some generator, a small negative moment of the norm of its Plücker vector, with the fixed part removed, contracts on average under a fixed finite symmetric walk (`GapTheory/Drift.lean`, `GapTheory/CartanWalk.lean`). This is an elementary form of Furstenberg's positivity of the top Lyapunov exponent. Through Schur's test it gives one averaging operator on `G` that contracts `L²` norms uniformly on all quotients by stabilizers of such subspaces (`GapTheory/UniformGap.lean`). This takes the place of the representation-theoretic gap of Frączyk, Hurtado and Raimbault.

The envelope of a set of elements of `Γ` is the real algebra spanned by the monoid it generates. If the real span of an envelope were stable under the Lie algebra, the elements of the Lie algebra it contains would form an ideal containing `gXg⁻¹ - X` for each generator. Every nontrivial rational element acts nontrivially on each simple factor, so proper envelopes are moved by the generators and carry the gap (`GapTheory/EnvGap.lean`). The abstract reduction `GapTheory.reduction_of_le` (`GapTheory/Reduction.lean`) then bounds the volume of points whose envelope stabilizes at a proper value: the thin set at scale `R` has volume at most that of the points with full envelope at scale `R + 4JL`, plus `Jθ` times the total volume, where `J` is the height of the poset of envelopes and `θ` the expansion factor at scale `L`.

At a good point, every function of bounded degree on tuples that does not vanish identically on `Γ` is nonzero at a tuple of short elements (`GapTheory/PolyFun.lean`). Because envelopes are taken over `ℝ`, this includes functions mixing several archimedean places (`Shared/Level.lean`).

## 4. Large degree

At all but boundedly many complex embeddings of `k` the automorphisms realized in `G` are unitary in one fixed basis, and at the others their traces are controlled by displacement (`OrbitGeom.places` in `OrbitGeom/PlacesC.lean`). Following Thom and Chen, Hurtado and Lee, a tree of commutators built from powers of one variable takes values uniformly close to the identity in `U(D)` (`GapTheory/AlmostLaw.lean`, `GapTheory/UnitaryLaw.lean`). The defect `tr(t u) - tr u` is an algebraic integer that is small at the compact places. If it is nonzero at a tuple of elements of displacement at most `R`, the product formula bounds `d` linearly in `R` (`GapTheory/HeightGap.lean`). The defect does not vanish identically, by a first-order expansion along a curve in `G` and density (`GapTheory/InfWitness.lean`). Combined with the reduction this gives the bound in large degree.

## 5. The arithmetic bound

Let `Δ` be the group of elements of `G` realized by automorphisms over `k` that normalize the order `𝒪_k[Γ]`, and let `J = [Δ:Γ]`, which is finite (`LieArith.idx_ne_zero` in `LieArith/IdxFin.lean`).

At every good point there is a short rich family: a family of elements of `Γ` spanning `M_D(k)` whose conjugation operators span all derivations `X ↦ [ad z, X]` (`OrbitGeom/RichFam.lean`). The points moved by at most `R` by one such family form a set of diameter `O(R+d)` and volume at most `E(C)`, because two norms in which a spanning family is bounded are comparable up to its discriminant (`OrbitGeom/Span.lean`, `OrbitGeom/TupleVol.lean`). A spanning family is determined up to conjugacy by the traces of products of two and three members, so there are at most `E(C)` conjugacy classes (`LieArith/TraceInv.lean`, `LieArith/FamCount.lean`, `OrbitGeom/TraceConj.lean`). A conjugator between rich families is an automorphism up to a scalar (`OrbitGeom/Rigid.lean`), and inside one class the number of orbits under the normalizer is again at most `E(C)`. Consequently the volume of the points moved by at most `R` by some rich family of a given class is at most `m E(C)`, where `m` bounds the number of `Γ`-orbits of such families inside one `Δ`-orbit (`OrbitGeom.exists_meas_richSet_le` in `OrbitGeom/Orbits.lean`).

Two estimates control `m`.

- The level bound (`LevelTheory.save_of_shell` in `LevelTheory/ShellSave.lean`): `m ≤ E(C) δ^ε J^(1-a)` for fixed `ε ≥ 0` and `a > 0`.
- The covolume bound (`Shared.baseR_all` in `Shared/Join.lean`): `J δ^β ≤ E(C) V` for some `β > 0`, at the radius of any point carrying a suitable short family.

Interpolating geometrically between the level bound and the trivial bound `m ≤ J` absorbs any fixed power of `δ` and gives `m ≤ E(C) V^(1-α₀)` (`Shared.interp_log` in `Shared/Glue.lean`).

## 6. The level bound

### The cover

The count takes place in an explicit model of the simply connected cover. From a short strongly regular element `γ` of `Γ` with splitting field `L` one obtains a split Cartan subalgebra over `L`. The Lie lattice `M = {x : ad x ∈ 𝒪_k[Γ]}` is self-dual, and `𝒪_k[Γ]` is its full endomorphism ring, outside the primes dividing a modulus of logarithmic norm `O(R+d)` (`GapTheory/CoreLat.lean`, `GapTheory/CoreMod.lean`).

Over `L` one builds a canonical model of the direct sum of the fundamental representations, depending only on the Cartan matrix, and rescales it so that it compares with `M` up to a modulus `b` of logarithmic norm `O(R+d)` (`WeightModel.HW.coreModel` in `WeightModel/Glob.lean`). The group generated by its root groups over an algebraic closure plays the role of the simply connected cover (`LieArith/CvGrp.lean` and neighbouring modules). It is recognized by polynomial relations among highest weight coefficients (`LieArith/CvRec.lean`, `LieArith/CvWit.lean`).

The pre-cover consists of the elements of this group whose adjoint image lies in the rational model of `Δ` (`LieArith/CvPre.lean`). The cover `X` is the subgroup of elements defined over `L` and fixed by the lifted action of `Gal(k̄/k)` (`LieArith.Cv.Mdl.XR` in `LieArith/CvRat.lean`). The index of its image in `Δ` has three factors: at most the factorial of the number of roots for the outer automorphisms, a count of Selmer classes in `L^×/L^×ⁿ` for rationality over `L` (`GapTheory/CoreSel.lean`, `GapTheory/LiftBlk.lean`), and a count of cocycles with values in the centre for Galois invariance. Its logarithm is at most `C(R+d) + B log δ`, and a fixed power `e` of every element of `Δ` lies in the image (`Shared.Asm.kitOf` in `Shared/Asm/Core.lean`).

A homomorphism given by polynomials carries `X` into the cover group that defines the congruence subgroup in the statement (`Shared.Tr.exists_cover_transfer` in `Shared/Tr/Main.lean`); on `X` its values are rational over `k`. From this one builds a filtration of `X` at finitely many primes such that elements deep at all of them map into `Γ`, and such that inside a shallow subgroup the deep subgroup is cut out by a congruence condition on the adjoint action (`GapTheory.Flt.filtC` in `GapTheory/CoreFilt.lean`).

### Good primes

A prime `v` is good if it avoids the modulus, is unramified and has large residue characteristic. Two facts hold there.

Strong approximation on the top layer (`Shared.approxC` in `Shared/Exp/Final.lean`): the `e`-th powers of elements of `Δ` that are deep at any given finite set of other primes fill all unipotent automorphisms of `M/vM`. One finds a regular element of `𝔤_k` whose centralizer is isotropic at `v` (`WeightModel.iso` in `WeightModel/Iso.lean`). The closure at `v` of the group of elements integral elsewhere is open, conjugation by a rational point of that torus with nontrivial divisor at `v` spreads it over a unipotent subgroup, and one resulting line of unipotents modulo `v`, together with its conjugates, generates all unipotent automorphisms (`Shared/Exp/Main.lean`, `LevelTheory.spread` in `LevelTheory/Spread.lean`).

Absorption (`LieArith.Cv.At.absorb1` in `LieArith/CvLoc1.lean`): every subgroup of `X` filling the unipotent automorphisms of `M/vM` contains all of `X` modulo the shallow subgroup. In characteristic zero, fixed points of a Galois action of Frobenius type on the cover are products of boundedly many exponentials of fixed nilpotents (`Shared/Gen/Frob.lean`, `LieArith/CvFix.lean`). This is transferred to large characteristic through ultraproducts (`LieArith/CvAbs1.lean`). Intertwiners between the model and its Galois twist certify that a reduced element is fixed by the lifted Frobenius (`LieArith/CvItw.lean`).

### Counting fixed cosets

The witness is a short family whose `e`-th powers have nonzero Laplacian determinant, the determinant of `Σ (Ad t + Ad t⁻¹ - 2) + tr` on matrices, and whose first member has a strongly regular `e`-th power (`LevelTheory/RegWit.lean`). The number of cosets fixed by the witness is decomposed prime by prime along the filtration (`LevelTheory/LevelChain.lean`, `LevelTheory/LvlSys.lean`).

Inside the congruence filtration at `v`, a graded argument bounds the number of fixed cosets of any subgroup normalized by the witness by `q_v^(2cD²)`, where `c` is the valuation of the Laplacian determinant (`LevelTheory/Graded.lean`, `LevelTheory/MatGraded.lean`). No bounds on representation zeta functions are needed.

On the top layer at a good prime, the reduction of `X` is generated by unipotents. Frączyk's bound controls every irreducible character at the regular element (`LevelTheory/Fraczyk.lean`), and a single root group acted on by a torus gives a lower bound of order `q_v` for the degree of nontrivial characters, a weak form of the Landazuri–Seitz bound (`LevelTheory/RootTorus.lean`). Hence the regular element fixes at most about `1 + C J_v/q_v` cosets of a subgroup of index `J_v` (`LevelTheory/CharTop.lean`). The structural facts in large characteristic are obtained by transfer through ultraproducts (`LevelTheory/Ultra.lean`, `LevelTheory/TorWall.lean`). At the remaining primes the trivial bound is used; their total cost is `O(R + d + log δ)`.

## 7. The covolume bound in dimension three

When `D = 3`, `𝔤_k` is the pure part of a quaternion algebra `(a,b)` over `k`, with `a, b` integral of controlled size, chosen from a spanning family at the good point (`GapTheory/QFrame.lean`). For a large scale `X = T^(2d)` one takes integral quaternions with reduced norm near `X`, lying in distinct left cosets of the norm-one units of the standard order. There are about `u X²` of them, where `u ≍ δ^(-1/2)` is the density of `𝒪_k`. In the split case they are explicit triangular matrices; in the division case local families are realized globally by strong approximation (`GapTheory/QSplit.lean`, `GapTheory/QDiv.lean`, using the modules under `Quaternion/`).

Each such quaternion moves the base point through its adjoint action. Inside one square class of norms of lifts of `Δ`, the number of collisions among these points is about `u⁴ X²`, and the number of square classes is at most `E(C) h_k`, where `h_k ≤ C^d δ` (`GapTheory/QOver2.lean`, `GapTheory/QColl.lean`). The ratio gives `J δ^(1/2) ≤ E(C) V` (`GapTheory.quat` in `GapTheory/Quat.lean`).

## 8. The covolume bound in higher dimension

### The torus packet

When `D > 3` one chooses at the good point a short strongly regular `γ` whose centralizer `T` is a `k`-anisotropic torus of rank `r ≥ 2`. If some archimedean place is compact, anisotropy is automatic. Otherwise it is secured by maximizing the number of distinct eigenvalues in a tensor power of the representation over `ℚ` (`LieArith/Aniso.lean`, `LieArith/Probe.lean`). The splitting field `L/k` has bounded degree and relative discriminant of logarithmic norm `O(R+d)`.

Let `Y` be the coweight lattice and `Y₁` the coroot lattice. A divisor on completely split primes with values in `Y₁` is realized by a rational automorphism `g_δ` such that `g_δ γ g_δ⁻¹` lies in `𝒪_k[Γ]`: the closure of `Γ` at such a prime is open, and conjugation by a rational point of `T` supported there expands it to the root groups and the coroot translations (`Shared.Tor.realC` in `Shared/Tor/Real.lean`). Each pair of a divisor and a vector `u` of logarithms gives a point `g_δ t(u) x` of `G`. For pairs that are separated modulo `T(k)`, at most `E(C)` translates under `Δ` come close to a given point (`LevelTheory/TorGeom.lean`). The covolume of `Δ` is therefore at least the number of separated pairs divided by `E(C)`.

### Counting separated pairs

The count `Shared.Tm.torusC` in `Shared/Tm/Torus.lean` provides at least `δ^((r-q)/2 - ε)` separated pairs up to losses, where `Y/Y₁` embeds equivariantly in `W/eW` for an auxiliary Galois lattice `W` of rank `q < r`. Such a `W` is the signed permutation lattice on pairs `{χ, -χ}` of characters of `Y/Y₁` (`LieArith/AuxW.lean`). The resulting exponent is `β = 1/4` (`LevelTheory.base` in `LevelTheory/Base.lean`).

One fixes a finite family of completely split primes that generates a subgroup of index at most `[L:k]` in the class group of each intermediate field; this uses the density of primes in ideal classes from TauCeti (`OrbitGeom/TDens.lean`, `OrbitGeom/TFull.lean`). For a Galois lattice `Z`, the class number `h(Z)` counts Galois-invariant `Z`-valued divisors on this family modulo those coming from invariant tensors with principal divisors, and the regulator `R(Z)` is the covolume of the invariant tensors of `Z` with the unit lattice of `L`. The norm index of the module of principal divisors is bounded by `exp(C(d + t))`, with `t` the number of ramified primes, by the ambiguous class number formula for cyclic steps, dévissage on `p`-groups and modular Artin induction (`OrbitGeom/TCoh.lean`, `OrbitGeom/TDev.lean`, `OrbitGeom/TNrm.lean`). As a result `log h(Z) + log R(Z)` is additive on direct sums and changes boundedly under passage to a sublattice of finite index (`OrbitGeom/TMass.lean`, `Shared/Tm/Mass.lean`). This avoids Tate–Nakayama duality.

On the permutation lattice `ℤ[Gal/H]` this mass is close to `log(h R)` of the fixed field `L^H`. Artin induction expresses a multiple of any `Z` through permutation lattices. The coefficients in that expression add up to the rank of the invariants, which is zero for anisotropic `Z`, so the residues of the Dedekind zeta functions enter only through a balanced product. Hence `log(h(Z)R(Z)) = (rk Z / 2) log δ` up to `ε log δ + O(d + log N(disc L/k))` (`Shared.Tm.exists_mass_bounds` in `Shared/Tm/Main.lean`). The classes lost in restricting divisors to `Y₁` are controlled by `h(W)` (`Shared/Tm/Loss.lean`). Choosing one divisor in each class and a separated net of log vectors gives the pairs (`Shared.Tm.countC` in `Shared/Tm/Cnt.lean`).

### Balanced products of residues

`Shared.residueC` in `Shared/Res/Final.lean` shows that for `L/k` Galois of bounded degree and integers `c_H` summing to zero, `∏_H κ(L^H)^(c_H) ≥ e^(-C d) |disc L|^(-ε)`, where `κ` is the residue of the Dedekind zeta function at `1`. It suffices to compare `κ(L)` with `κ(F)` for each intermediate field `F`. This avoids the separate treatment of exceptional zeros in the Brauer–Siegel theorem.

The zeta function is continued to the right half-plane through Hecke's integral (`Shared/Zf/`). By Landau's lemma the logarithmic derivative near `1` is governed by a single nearest zero at distance `b` (`Shared/Res/Zeta.lean`, `Shared/Res/Model.lean`). Green's derivative determinant method bounds the contribution of each nontrivial Frobenius class to `-ζ'/ζ(1+u)` by about `1/u` (`Shared/Res/Det.lean`, `Shared/Res/Mass.lean`). Writing `A = -ζ'/ζ(1+u)` and `h = [L:F]`, this gives `A_L ≤ h A_F` and `h A_F ≤ A_L + (h - 1/2)/u` up to an error polynomial in `d + log |disc L|`. These inequalities make the distances to the nearest zeros of `F` and `L` comparable, and integrating from a small scale, where `log ζ(1+u)` is controlled from above by the monotonicity of theta series (`Shared/Res/Upper.lean`), shows that the two residues differ by at most the stated factor.

## 9. Reused code

The proof builds on Mathlib and TauCeti, including TauCeti's character tables, its Artin induction and its results on the density of primes in ideal classes. Modules that copy or adapt public code name their source in their headers.

- `BorelHarishChandra/`: the Borel–Harish-Chandra theorem, copied from `lean/OAI/NumberTheory/ArithmeticGroups/Lattices` in [openai/math](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185), Apache License 2.0.
- `Shared/Zf/`: the continuation of Dedekind zeta functions, copied from the note `notes/000182-polynomial-factoring-under-grh`, *Factoring polynomials over finite fields deterministically in time n^O(log log n), under GRH* in [anthropics/crypto-notes](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9), written by Claude, copyright 2026 Anthropic PBC, dual-licensed under the MIT License or CC0 1.0.
- `Shared/Res/Dt.lean`, `Shared/Res/DtNum.lean` and `Shared/Res/Det.lean`: the derivative determinant method, adapted from Peter W. Murphy's [The Boundaries of Class](https://github.com/DrMurphyIsIn/boundaries-of-class/tree/d7d82c3656586778391f224a82ab222b1530b106), Apache License 2.0, in part through the quaternion development cited next.
- Two lemmas in `LevelTheory/Count.lean` and parts of `GapTheory/UnitaryLaw.lean` are copied or adapted from [constantterm/gln](https://github.com/constantterm/gln), Apache License 2.0.
- One proof in `LieArith/Reg.lean` is copied from Johan Commelin's `Mathlib/Algebra/Lie/CartanExists.lean` (Apache License 2.0).

Two earlier Lean developments from the same proof search, written by AI agents, contribute auxiliary code.

- From [The congruence subgroup property for quaternion division algebras over number fields in S-rank at least two](https://github.com/ProjectBarks/proofs/tree/54d78f8210d5464d6b79b65cfadf8bf9d4a711d4): the modules under `Quaternion/`, parts of `LieArith/ClassNumber.lean` and `LieArith/Geom.lean`, and the adaptation of the determinant method in `Shared/Res/Dt.lean`, `Shared/Res/DtNum.lean` and `Shared/Res/Det.lean`.
- From [The super-approximation conjecture over ℚ](https://github.com/ProjectBarks/proofs/tree/5c86eff0c78070ea96c291d2182620ced4f6a010): `Series.lean`, `BCH.lean`, `Gauge.lean`, `Bridge.lean` and `ExpCalc.lean` in `LevelTheory/EC/`, `LieArith/CvSer.lean` and `LieArith/CvBch.lean`, and parts of `LieArith/Hankel.lean`, `LevelTheory/Ultra.lean`, `LevelTheory/RootGrp.lean`, `LevelTheory/Count.lean` and `LevelTheory/SpreadFin.lean`.
