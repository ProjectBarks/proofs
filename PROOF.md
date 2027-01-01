# The proof

This note describes the architecture and the decisive steps of the Lean proof of `OddDegreeKernel.congruence_subgroup_property`. File paths are relative to the folder `OddDegreeKernel/`. References are listed in full in `README.md`.

## 1. Statement and plan

Let `n ≥ 5` be odd, `D` a central division algebra of degree `n` over `ℚ`, `G = SL₁(D)` and `O` any maximal order of `D`. For every finite set `S` of finite places at which `D_v = ℚ_v ⊗ D` is not a division algebra, the natural map `θ` from the `S`-arithmetic completion `Ghat` of `G(ℚ)` to `G(𝔸_S)` is surjective with trivial kernel, and every finite-index subgroup of `Γ = O¹` contains a principal congruence subgroup. In Lean `S` is the finite part of the set of places. The archimedean place belongs to `S` implicitly, since `𝔸_S` is built from finite places only. The statement also asserts that `Ghat` induces the `S`-arithmetic topology on `G(ℚ)`, that every such `D` has a splitting and a maximal order, and that some such algebra exists. The witness for the last claim is the cyclic quintic algebra attached to the real subfield of `ℚ(ζ₁₁)` and the parameter 2 (`Example/`).

The definitions of `Challenge.lean` are repeated in `Defs.lean`. The reduced norm `nrd` is the determinant under an embedding `Splitting` of `D` into matrices over an algebraic closure of `ℚ`, and `G` is its kernel on `Dˣ`. `Anisotropic` says that `D_v` is a division ring. `arith` is the group `Γ_S` of elements of `G(ℚ)` that are `S`-integral, `Adeles` and `GA` are the rings of adeles outside `S` and the adelic group, and `Ghat`, `theta` and `kernel` are the completion, the projection and its kernel. `InducesArithmeticTopology` and `CongruenceSubgroupProperty` state the two remaining properties. `Sanity.lean` checks that these definitions have their intended meaning, for example that every prime number is a place (`prime_surj`), that `S`-integrality for empty `S` is membership in `O` (`inOS_empty`), that the adeles carry the restricted product topology (`adeles_top`), and that the kernel consists of the elements over `1` (`mem_kernel`).

Throughout, `r = (n−1)/2`, `P = n(n−1)/2`, and `Ram` is the set of primes at which `D` does not split. `Inputs.lean` states the intermediate results as propositions and bundles `D`, a splitting and a maximal order into `Inputs.Setup`. `Inputs.csp` in `Main.lean` chains them together, and `Inputs.main` assembles the theorem.

The plan is as follows. The theorem reduces to the case `S = ∅`, where it says that the kernel `C` of the completion over `G(𝔸_f)` is trivial (Section 2). Finite quotients of `G(ℚ)` are controlled at `Ram` (Sections 3 and 4). No nontrivial quotient of `C` is central (Section 5), and every noncentral quotient is moved by infinitely many places (Section 6). Sections 7 to 9 produce, for a fixed number `m` of split primes, enough elements `t ∈ Γ` commuting with an element `s ∈ Γ` that is visibly nonscalar modulo one of those primes: such elements cannot all fall into an exponentially small part of a finite quotient of `Γ` of controlled size. Section 10 shows that a nontrivial abelian or nonabelian layer of `C` would produce such a quotient and such a part, so `C` is trivial.

The overall scheme, the family `t = 1 + Nu`, the encoding by pairs of forms, the measure, the criterion and the windows come from [The congruence subgroup property for cubic division algebras over Q](https://github.com/ProjectBarks/proofs/tree/4d9945f8f962a8a386df69f293a4f37af060e495), produced by AI agents in the same proof search. Lean code is adapted from that development and from [The congruence subgroup property for quaternion division algebras over number fields in S-rank at least two](https://github.com/ProjectBarks/proofs/tree/54d78f8210d5464d6b79b65cfadf8bf9d4a711d4), also produced by AI agents in the same proof search. The provenance section of `README.md` gives the details.

Lean: `LayerPart.existsAlg` (Example/Result.lean), `LayerPart.orders` (Orders/Result.lean), `Inputs.csp` (Main.lean), `Inputs.main` (Main.lean).

## 2. Local groups, approximation and reduction to `S = ∅`

At every finite place `G_v` lies in the commutator subgroup of `D_vˣ`, by the theorem of Nakayama and Matsushima for local division algebras. If `D_v ≅ M_k(Δ)` with `k ≥ 3`, then `G_v` is the elementary group, which is simple modulo its centre by Iwasawa's criterion and so has no proper finite-index subgroup (`Local/`). A field of degree `n` that stays a field at every place of `Ram` embeds in `D`, because the Brauer class of `D` dies at every place of that field and a class of odd order that dies everywhere locally is zero (`Brauer/`).

Lean: `LayerPart.Loc.IsNrd.mem_commutator` (Local/SK.lean), `LayerPart.Loc.exists_elE` (Local/Result.lean), `LayerPart.isotropic` (Local/Result.lean), `LayerPart.EM.exists_root_of_loc` (Brauer/Glob.lean), `LayerPart.embed` (Orders/Result.lean).

Strong approximation (`Approx/`) follows Platonov's argument. Weak approximation holds because local elements of norm one are products of commutators. The closure of an `S`-arithmetic subgroup is open: powers of one element of infinite order in `O¹`, combined with finitely many conjugations spanning the endomorphisms of the traceless elements, fill a neighbourhood of `1`. Finiteness of double cosets and the absence of proper finite-index subgroups at isotropic places finish the proof.

Lean: `LayerPart.Ap.weak` (Approx/Weak.lean), `LayerPart.Ap.CjFam.openG` (Approx/Result.lean), `LayerPart.Ap.Sys.strong_of` (Approx/Reduce.lean), `LayerPart.approx` (Approx/Result.lean).

The completion `Ghat` is the closure of the diagonal image of `G(ℚ)` in `G(𝔸_S)` times the permutations of the cosets of finite-index subgroups of `Γ_S`. Triviality of the kernel of `θ : Ghat → G(𝔸_S)` is equivalent to the finite-index form of the congruence subgroup property for `Γ_S` (`Completion/`). This property passes from `S = ∅` to every admissible `S`, since `G_v` has no proper finite-index subgroup for `v ∈ S` (`Completion/Bridge.lean`). The rest of the proof works with an abstract completion over `G(𝔸_f)` with kernel `C`.

Lean: `CountPart.Gr.Abs.Ext.C_eq_bot_iff` (Completion/Abs/Ext.lean), `CountPart.Gr.kernel_eq_bot` (Completion/Group.lean), `CountPart.Gr.Abs.Sys.cspW_of_csp` (Completion/Abs/Reduce.lean), `CountPart.groupApi` (Completion/Result.lean), `CountPart.bridge` (Completion/Bridge.lean).

## 3. Abelian quotients of `G(ℚ)`

Every homomorphism `χ` from a congruence subgroup of `G(ℚ)` defined at `Ram` to a finite abelian group `B` vanishes on a smaller such subgroup (`AbelianQuotients/`).

Fix a cyclic extension `K/ℚ` of odd degree `f` that splits `D`. It is cut out inside `ℚ(ζ_{n^j})`, for large `j`, by a character chosen so that `n` divides the local degrees at the places where `D` does not split. Let `V` be a finite set of primes containing `Ram` and every prime at which a compositum with `K` can ramify. Below, deep means close to `1` at the places of `V`. Since `G_v` is perfect at split places, the commutators of elements deep at `Ram` are dense at finitely many split places, so an element of `G(ℚ)` may be moved by such commutators to satisfy prescribed local conditions there.

Lean: `Inputs.AM.exists_split` (AbelianQuotients/Cyc.lean), `Inputs.AM.exists_move_abs` (AbelianQuotients/Move.lean), `Inputs.AM.Kills.move` (AbelianQuotients/Move.lean).

Let `U` be the group of deep elements of `Dˣ` and `F = G(ℚ) ∩ U`. Commutators of sufficiently deep elements of `U` lie in `[F, F]`. For this it suffices that, given `x ∈ U`, every deep `c ∈ ℚˣ` is the reduced norm of an element of `U` commuting with `x` modulo `[F, F]`. The group `A` of such norms contains `cⁿ` and the norms of deep elements of every field `ℚ(xz)` with `z ∈ [F, F]`, and `z` can be chosen so that this field splits at any prescribed finite set of primes outside `V`. An adaptive multinorm principle (`Multinorm/`) concludes that `A` contains every deep `c`. Take the normal closure of one such field and, for each prime `ℓ ∣ n`, the fixed field `F₀` of an `ℓ`-Sylow subgroup. Descending a tower of cyclic steps of degree `ℓ`, at each step a binorm principle writes a deep element of the lower field as the product of a norm from the upper field and a norm from the splitting field of a fresh field, chosen to split where needed. This gives `c^[F₀:ℚ] ∈ A`. A norm preimage in a cyclic extension is made deep by a coboundary computed from a Hilbert 90 resolvent, chosen by a Vandermonde argument to be uniformly large at all places above `V`.

Lean: `Inputs.AM.cm_mem_NU` (AbelianQuotients/Comm.lean), `Inputs.AM.exists_att` (AbelianQuotients/Comm.lean), `Inputs.MN.multinormV` (Multinorm/Tower.lean), `Inputs.MN.binorm` (Multinorm/Core.lean), `Inputs.MN.Cyc.adjust` (Multinorm/Adjust.lean).

Hence the projection `φ` to the abelianization of a group of deep elements of `Dˣ` detects, on sufficiently deep elements of `G(ℚ)`, membership in the group generated by the commutators of `F`, and it suffices to show that `φ` kills suitable representatives modulo `ker χ`. The map `φ` extends to matrices over `D` near `1` through the product of the successive pivots of Gaussian elimination. The extension is multiplicative near `1` and invariant under conjugation by any fixed invertible matrix, and over a field every such map factors through the determinant (`Determinant/`).

Lean: `Inputs.AM.exists_hom` (AbelianQuotients/Comm.lean), `Inputs.DT.Hom.det_mul` (Determinant/Det.lean), `Inputs.DT.Hom.det_conj` (Determinant/Gen.lean), `Inputs.DT.MHom.factor` (Determinant/Fld.lean).

Given `g ∈ G(ℚ)` deep at `Ram`, move it by commutators so that it is deep on `V`, integral elsewhere, and generates a maximal subfield `L` that splits at finitely many primes chosen so that every nontrivial subfield of `K` fails to split at one of them. Then `L` and `K` are linearly disjoint. Multiply by `s^{|B|f}`, where `s = qⁿ/N(q)` is a deep element of norm one in `L` and `q` is found by Newton's method, so that the product `d` is as deep as the field `L` requires; the factor lies in `ker χ`. By Hasse's norm theorem `d = N_{LK/L}(z)` with `z` deep. Represent `K ⊗ D ≅ Mₙ(K)` inside `M_f(D)`. Computed in `M_f(L)`, the extension of `φ` takes the value `φ(d)` at `z`. Computed in `Mₙ(K)`, it is `θ(det z)` for a Galois-invariant homomorphism `θ` on deep elements of `Kˣ`. Here `det z` has norm one, so by Hilbert 90 near `1` it is a coboundary and `φ(d) = 1` (`Transfer/`, `AbelianQuotients/Main.lean`). Because one cyclic extension splits `D` completely, the descent takes a single step and needs no norm theorem for division algebras.

Lean: `Inputs.AM.exists_deepen_ker` (AbelianQuotients/Trans.lean), `Inputs.AM.exists_pre` (AbelianQuotients/Main.lean), `Inputs.TR.exists_factor` (Transfer/Core.lean), `Inputs.TR.exists_kill` (Transfer/Kill.lean), `Inputs.AM.exists_kill_int` (AbelianQuotients/Main.lean), `Inputs.abelianMP` (AbelianQuotients/Result.lean).

## 4. Finite quotients of `G(ℚ)`

Every finite-index normal subgroup `N` of `G(ℚ)` contains all elements of `G(ℚ)` sufficiently close to `1` at `Ram` (`MargulisPlatonov/`). By strong approximation `G(ℚ) = N T Γ` for a fixed finite set `T` accounting for the anisotropic places, and `Γ` is finitely generated because it is cocompact in `SLₙ(ℝ)`. Hence the intersection of the `Dˣ`-conjugates of `N` has finite index, and we induct on the index. A minimal step is either abelian, and is handled by the previous section, or gives a finite centerless quotient of `Dˣ`. A commuting-graph argument, after Pstrągowski (arXiv:2612.34634) and the work of Segev, Seitz, Rapinchuk and Efrat on commuting graphs and valuations, attaches to such a quotient a V-topology on `D`. Its restriction to `ℚ` is `p`-adic or real. Approximate zero divisors exclude the real place and the split primes, so the kernel is open at a place of `Ram`. This avoids the classification of finite simple groups.

Lean: `LayerPart.MP.exists_supp` (MargulisPlatonov/Supp.lean), `LayerPart.MP.finiteIndex_core` (MargulisPlatonov/Core.lean), `LayerPart.MP.opn_of_inv` (MargulisPlatonov/Induct.lean), `LayerPart.MP.QM.opn_ker` (MargulisPlatonov/Obstr.lean), `LayerPart.MP.dichotomy` (MargulisPlatonov/RatV.lean), `LayerPart.MP.exists_dm_of_vt` (MargulisPlatonov/Place.lean), `LayerPart.mp` (MargulisPlatonov/Result.lean).

## 5. Central quotients

No nontrivial quotient of `C` is central in the completion (`Covers/`, `Metaplectic/`, `Kummer/`, after Prasad–Rapinchuk 1996). Such a quotient gives a central extension of `G(𝔸_f)` by `𝔽_q` that splits over `G(ℚ)` and over some congruence subgroup. Over each split `G_v ≅ SLₙ(ℚ_v)` the extension has a Steinberg symbol `c_v`, the commutator pairing on the diagonal torus is `Σᵢ c_v(aᵢ, bᵢ)`, and the extension splits over `G_v` when `c_v` vanishes. For `v ≠ q` the symbol is tame. For commuting elements of `G(ℚ)` lying in that congruence subgroup at `Ram` the local pairings at the split places sum to zero.

Lean: `CoverPart.St.exists_section_of_sy` (Covers/Fld.lean), `CoverPart.St.exists_section` (Covers/Bruhat.lean), `CoverPart.PQ.sum_lc` (Metaplectic/Dec.lean).

To kill `c_v` we choose a monic `f ∈ ℤ[X]` of degree `n`, irreducible modulo the primes of `Ram`, with `n` distinct roots in `ℚ_v` and in `ℝ`. Let `M` be the splitting field of `f`, together with the `q`-th cyclotomic polynomial in the tame case, and `θ ∈ M` a root of `f`. For `σ ∈ Gal(M/ℚ)` and `d ∈ Mˣ` the element `t_σ(d) = N_{M/ℚ(θ)}(d/σd)` has norm one and is carried into `D` by evaluating the same rational polynomial at a root of `f` in `D`. At a place where `M` splits, the pairing of `s = t_τ(x)` and `t_σ(d)` is `Σ_ρ c_v(ρA, ρd)` with `A = s/σ⁻¹s`. Outside the prescribed places `x` and `d` are units wherever `M` does not split completely; this is arranged by approximation with support in unramified primes of prime norm, which generate every ray class group (`RayClass/`). Reciprocity for the Kummer extension `M(A^{1/q})` supplies `d`, with a real place as the second place for `q = 2` and otherwise a place above a prime `w ≡ −1 mod q` at which `f` splits. Once the tame symbols vanish, weak approximation and the same product formula kill `c_q`. The local splittings then glue, and the difference with the global splitting is a character of a congruence subgroup defined at `Ram`, which is continuous by the result on abelian quotients. So the two splittings agree near `1`, which is impossible.

Lean: `CoverPart.PQ.exists_hasTor` (Metaplectic/Emb.lean), `CoverPart.Ray.exists_approx_pos` (RayClass/Supp.lean), `CoverPart.Kum.kummerPair` (Kummer/Kummer.lean), `CoverPart.kill_all` (Metaplectic/Kill.lean), `CoverPart.PQ.LSec.false` (Metaplectic/Dec.lean), `CoverPart.noCentral` (Metaplectic/Emb.lean).

## 6. Moving places

If `C/N` is a noncentral quotient, infinitely many split places move it (`Moving/`, after Prasad–Rapinchuk, arXiv:1503.03713, Propositions 2.2 and 2.5 and Theorem 4.3). Otherwise, for each isotropic place `v` in the finite exceptional set and near each element of `C`, there is `t ∈ Γ` with a commuting element `yⁿ/nrd(y)`, `y` an affine function of `t`, that is close to a fixed noncentral element at `v` and close to `1` at the other exceptional places. The centrality criterion then gives lifts at every isotropic place that centralize `C/N`, and with the result on finite quotients of `G(ℚ)` this makes `C/N` central.

Lean: `CountPart.Mv.exists_pair` (Moving/Pair.lean), `CountPart.Mv.exists_lift_of_good` (Moving/Crit.lean), `CountPart.Mv.central_of_inZ` (Moving/Adelic.lean), `CountPart.Mv.moving'` (Moving/Main.lean).

## 7. The family and the sieve

A datum consists of `m` split primes `v > n`, forming the set `Qv`, and a level. An element `t ∈ Γ` is good at `v` if it is congruent to `1` modulo the level, its leading term at `v` has `n` distinct eigenvalues, and it commutes with some `s ∈ Γ` that is nonscalar modulo `v`. For one fixed `m` and large `T` there is `v ∈ Qv` such that the elements good at `v` do not map into an exponentially small subset of a finite quotient of `Γ` of controlled size (`Supply/`).

Lean: `Inputs.Datum` (Inputs.lean), `Inputs.NoCover` (Inputs.lean), `LayerPart.supply` (Supply/Result.lean).

The family is defined in `Inputs.lean`: `f(x) = Nⁿ g((x−1)/N)` with `f(0) = −1`, roots near `X yᵢ` for `(yᵢ) = (−2, −1, 0, 3, …, n−1)`, `g` split modulo the primes of `Qv` and irreducible modulo the other primes dividing `N`. A member defines a totally real field `L = ℚ(u)` in which the index of `ℤ[u]` has at most `r−1` prime factors, all larger than `X^{n−1.1}`.

Lean: `Inputs.fPoly` (Inputs.lean), `Inputs.InRegion` (Inputs.lean), `Inputs.Member` (Inputs.lean), `Inputs.Witness` (Inputs.lean).

The sieve (`Sieve/`) counts points of a triangular grid in coefficient space. Polynomials deficient at a prime `q` below the threshold are removed using Dedekind's criterion and a uniformity estimate: by the Mason–Stothers theorem a weighted homogeneous map attached to factorizations `h²k` has only the origin over the origin, so its fibers are uniformly bounded in large characteristic. Polynomials whose index has `r` or more prime factors come from fields of discriminant `O(X^{n−1+r/5})`, each carrying boundedly many of them. In place of Schmidt's bound we use that every proper subfield of a field of odd degree `n` has degree at most `l = ⌊n/3⌋`, so that `l+1` independent integers found by Minkowski's second theorem generate the field; this gives `O(Y^a)` fields with `a = n(n+1)/(4(n−l))` (`FieldCount/`). The sieve leaves `≫ X^P` members.

Lean: `CountPart.Sv.def_of_dvd` (Sieve/Fld.lean), `CountPart.Sv.ser_trivial` (Sieve/Sq.lean), `CountPart.Sv.exists_deficient_le` (Sieve/Def.lean), `CountPart.Sv.card_small_le` (Sieve/Tail.lean), `LayerPart.card_le_of_discr_le` (FieldCount/Bound.lean), `CountPart.sieve` (Sieve/Result.lean).

## 8. Counting bad members

A member is bad if every norm-one unit of `ℤ[u]` is a square above all primes of `Qv`. The units of `O_L` fall into at most `4^{r−1}` classes in each of which two units differ by a square times a unit lying in `ℤ[u]`, so `ℤ[u]` has a norm-one unit `s` such that neither `s` nor `s/t` is a square. The pair of integral unimodular forms `(A, B)` attached to `s` has pencil `f`, and by the characterization of the distinguished square class neither `B` nor `A B⁻¹ A` shares an isotropic subspace of dimension `r` with `A` (`Forms/`). Every integral unimodular form of odd rank is congruent over `ℚ` to a diagonal form with entries `±1`, using Hasse–Minkowski and Meyer's theorem (`HasseMinkowski/`), hence to a standard form `A_ν`, and there are finitely many classes under `SLₙ(ℤ)`. The matrix `B` satisfies a condition modulo `N rad(N)` whose density drops by a factor `1/2` for each prime of `Qv`.

Lean: `LayerPart.CongUnits.exists_classes` (Forms/CongUnits.lean), `LayerPart.NonExc.exists_nonexc` (Forms/NonExc.lean), `LayerPart.isSquare_of_common_isotropic` (Forms/Distinguished.lean), `Inputs.Admissible` (Inputs.lean), `LayerPart.Enc.exists_pair` (Forms/Encode.lean), `LayerPart.Reps.has_of_un` (Forms/Classify.lean), `LayerPart.Reps.exists_reps` (Forms/Reps.lean), `LayerPart.Density.dens_Phi_le` (Forms/Density.lean).

In the cusp of `SO_A` the number of admissible matrices of fixed determinant in a skewed box, weighted by the modulus character, is `≪ X^{P+ε} α₀^{−1/(3r+1)}` (`Cusp/`). Matrices are sorted by the involution recording how the radicals of their leading blocks evolve, counted one index at a time according to the determinant of a nonsingular principal block, and the exponent is majorized and compared with the modulus character layer by layer. The steps rest on counts of lattice points on which a linear or quadratic form takes a fixed value modulo `1`.

Lean: `CountPart.Cusp.exists_pat` (Cusp/Pat.lean), `CountPart.Cusp.adm_of_pat` (Cusp/Adm.lean), `CountPart.Cusp.card_lin_le` (Cusp/Coset.lean), `CountPart.Cusp.card_quad_le` (Cusp/Coset.lean), `CountPart.Cusp.count_le` (Cusp/Cnt.lean), `CountPart.Cusp.slack_cases` (Cusp/Layer.lean), `CountPart.Cusp.decay` (Cusp/Exp.lean), `CountPart.Cusp.theta` (Cusp/Main.lean), `CountPart.cuspCount` (Cusp/Result.lean).

The equidistribution theorem of Benoist and Oh is replaced by a cell count in `SLₙ(ℤ)` (`DirectCount/`). Write `B = γᵀ B₀ γ` with `B₀` in the finite set of representatives. An eigenframe of `(A, B)` gives, after applying `γ` and rescaling, an eigenframe of the dual pair `(B₀, B₀ A'⁻¹ B₀)` with `A' = γ⁻ᵀ A γ⁻¹`, which is again admissible. Both frames are reduced by integral isometries into dyadic cells of Siegel sets built from Minkowski's theorem and Witt's theorem (`Reduction/`). For a pair of shallow cells the number of `γ` in the allowed residue classes modulo `q` is at most `(C·dens + ε) X^P`, by the same averaged kernel and decay estimate as in the next section, applied on `SLₙ(ℤ)\SLₙ(ℝ)`, whose finite covolume is proved by reduction theory (`Lattice/`). Each point is represented by many translates under unipotent isometries on both sides, which divides the count by the weights of the two cells. Deep cells on either side are bounded by the cusp count. Altogether there are `≪ 2^{−m} X^P` bad members, and choosing `m` large leaves `≫ X^P` members with a witness unit (`Sieve/Count.lean`).

Lean: `DirectPart.A.adm_dual` (DirectCount/Dual.lean), `Inputs.BB.exists_cover` (Reduction/Cover.lean), `DirectPart.A.exists_asg` (DirectCount/Assign.lean), `DirectPart.D.dens_ev_le` (Density/Dens.lean), `DirectPart.K.kerCount` (Lattice/Ker.lean), `DirectPart.K.dom_finite` (Lattice/Vol.lean), `DirectPart.A.count_main` (DirectCount/Pair.lean), `DirectPart.A.Side.deep_count` (DirectCount/Side.lean), `DirectPart.badDirect` (DirectCount/Result.lean), `CountPart.count` (Sieve/Count.lean).

## 9. The measure and the supply

The product of class number and regulator of a totally real field of degree `n` is `≫ √d_L / (log d_L)^k` (`Zeta/`), in place of Stark's bound. The mass `Σ log p / p` of rational primes is spread over the Frobenius elements of the Galois closure. For each element fixing no embedding of `L`, Green's derivative determinant bounds the mass charged to it, nonvanishing coming from a Wronskian argument. The remaining mass lies on primes of degree one and forces a large residue of the Dedekind zeta function.

Lean: `CountPart.Zeta.qmass_le` (Zeta/Minor.lean), `CountPart.Zeta.residue_ge` (Zeta/Growth.lean), `CountPart.Zeta.bound` (Zeta/Bound.lean), `CountPart.classes` (Zeta/Result.lean).

For each member, right ideals of `O` attached to the ideal classes of `L` and to the classes of `(O_L/c)ˣ` modulo norm-one units and `(ℤ[u]/c)ˣ`, `c = [O_L : ℤ[u]]`, give pairwise nonconjugate embeddings `ψ : L → D` with `ψ(t) ∈ Γ` and total weight `≫ h_L c`, where the weight of `ψ` is the index in the norm-one units of those carried into `O` (`Orbits/`). A fixed loss and a fixed odd power of the witness replace Eichler's theorem and the optimal embeddings of the written proof.

Lean: `CountPart.OR.exists_weighted` (Orbits/Weight.lean), `CountPart.OR.exists_odd_exponent` (Orbits/Power.lean), `CountPart.orbits` (Orbits/Result.lean).

The measure on `Γ` (`Shell/`) is a kernel `∫ a(x) a(γ⁻¹ x d) dx` for one fixed bump `a` on `SLₙ(ℝ)` and the diagonal matrix `d` of the model roots, averaged over finitely many small shears. Its mass on the preimage of a subset of a finite quotient is a matrix coefficient in the induced representation. Decay with a power saving comes from the Bochner measures of a two-dimensional unipotent subgroup `1 + a E_{ij} + b E_{ik}`: conjugation by `d` scales the two coordinates unequally, so only a narrow cone of the dual plane contributes, and averaging over shears bounds the mass in that cone. Absence of spectral mass at the origin follows from the Mautner phenomenon and the smallness of almost invariant mean-zero sections. The conjugacy class of `ψ(t)` carries mass `≫ X^{−2P}` times the weight of `ψ` times the regulator, by counting points of the flat separated modulo the centralizer. Since `c √d_L` is comparable to `X^P`, the good elements carry total mass `≫ (log X)^{−k}`.

Lean: `Inputs.Equidistributes` (Inputs.lean), `LayerPart.Sh.Rep.decay` (Shell/Decay.lean), `LayerPart.Sh.Rep.sm_zero` (Shell/NoAtom.lean), `LayerPart.Sh.Lat.equidistributes` (Shell/Equi.lean), `LayerPart.Sh.orb_count` (Shell/Cnt.lean), `LayerPart.shell` (Shell/Result.lean), `LayerPart.Sup.disc_bounds` (Supply/Fld.lean), `LayerPart.Sup.noCover_of_mass` (Supply/Crit.lean).

## 10. Exclusion of layers

The exclusion is carried out in `AbelianLayers/` and `NonabelianLayers/`. At each `v ∈ Qv` a good element `t` and its commuting `s` are simultaneously diagonalizable, and they act on `((ℤ/v^l)ˣ)^{n−1}` through the ratios of their eigenvalues. Windows are obtained by translating a fixed vector or point by `diag(v^{(n−1)e}, v^{−e}, …)`.

Lean: `LayerPart.diag` (Orders/Diag.lean), `LayerPart.NA.Windows.eventually` (NonabelianLayers/Endgame.lean).

If `C` is not topologically perfect, a continuous character of `C` of prime order generates a space of characters. At each chosen moving place we build, one axis at a time, a character moved along all `n−1` axes of the unipotent radical. Eigenfunctionals of that radical give a lower bound for the rank of `s − 1` on the invariants of `t`, characters extend across a coprime extension by transfer, and the resulting finite quotients of `Γ` contradict the supply (`AbelianLayers/`). If `C` is perfect and nontrivial, it has a finite nonabelian simple quotient. The conjugates of its kernel form a subdirect product, which is a full product by Ribet's lemma, and the holonomies of good elements along cycles in one orbit of factors under the maximal compact subgroup again contradict the supply (`NonabelianLayers/`).

Lean: `LayerPart.AB.exists_seed` (AbelianLayers/Seed.lean), `LayerPart.AB.exists_rank_sub_one` (AbelianLayers/Graded.lean), `LayerPart.AB.T.exists_extend_of_coprime` (AbelianLayers/TExtend.lean), `LayerPart.AB.false_of_char` (AbelianLayers/Main.lean), `LayerPart.abelian` (AbelianLayers/Result.lean), `LayerPart.NA.NL.joint_surjective` (NonabelianLayers/Ribet.lean), `LayerPart.NA.NL.Socle.exists_centralizing_lift` (NonabelianLayers/Central.lean), `LayerPart.NA.Mono.card_commSet_le_of_emb` (NonabelianLayers/Cycles.lean), `LayerPart.nonabelian` (NonabelianLayers/Result.lean).

## 11. Differences from the written proof

The Lean proof establishes the same theorem as the written proof from which it was formalized. That proof cited several published theorems. The Lean proof assumes none of them and takes the following routes.

- The passage from `S = ∅` to every admissible `S` is proved directly from the absence of proper finite-index subgroups at isotropic places, in place of Raghunathan's surjection between kernels.
- The Margulis–Platonov property for finite quotients, the vanishing of the metaplectic kernel and the infinitude of moving places are proved in Lean for the groups at hand, in place of citations of Prasad and Rapinchuk.
- Schmidt's bound on the number of fields of bounded discriminant is replaced by a weaker count through Minkowski's second theorem.
- Stark's bound for the residue of the Dedekind zeta function is replaced by a lower bound obtained with the determinant method, so the supply of good elements carries mass `≫ (log X)^{−k}` where the written proof has `≫ 1/log X`.
- The equidistribution theorem of Benoist and Oh on `SLₙ/SOₙ` is replaced by a cell count in `SLₙ(ℤ)`.
- The local densities computed with an adelic normalization are replaced by a cruder count, so the number of bad members decays like `2^{−m}` where the written proof has `2^{(1−n)m}`.
- The control of lost square classes and the counts of cosets and of isotropic elements in the cusp take cruder forms.
- Eichler's theorem and optimal embeddings are replaced by a weighted count of embeddings with a fixed loss and a fixed odd power of the witness.
- The uniform decay of matrix coefficients of Cowling and Oh is replaced by a direct decay estimate for the averaged kernel.

## 12. Remarks on the written proof

The following remarks belong to Section 13 of the written proof and are kept as commentary.

1. The constant `m` depends only on `n` and was not computed. The datum is fixed before `X` grows.
2. A loss of a power of `X` in the main term would be fatal, since `m` is fixed. The factor `X^ε` in the cusp count is harmless because it is absorbed by the decay `α₀^{−1/(3r+1)}` in the cusp.
3. The nonabelian window is a full orbit under the maximal compact subgroup.
4. The hypothesis that coranks are at most `r−1` enters only in the layer `K = r` of the exponent comparison, which occurs only for split `A`. For `ν < r` the written proof of the cusp count does not use the exclusion of common isotropic subspaces of dimension `r`.
5. A script accompanying the written proof tested, on examples, identities and intermediate estimates of the cusp count and the uniformity estimate. The proof does not rely on it.
6. The exponent comparison in the cusp count uses the symmetry of the cusp of `SO_A`, in which the logarithmic scale of coordinate `n−1−i` is the negative of that of coordinate `i`.
