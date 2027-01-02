/-
Copyright 2026 Brandon Barker.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# A power saving for the thin part of congruence arithmetic locally symmetric spaces

For every connected adjoint semisimple Lie group `G` without compact factors, with symmetric
space `X = G/K` whose measure is normalized as in Section 2.3 of Frączyk, Hurtado and
Raimbault, arXiv:2602.01784, and for every invariant Riemannian metric on `X`, there are
`α, β, V₀ > 0` such that every
irreducible congruence arithmetic lattice `Γ ⊂ G` of covolume `V ≥ V₀` satisfies
`vol(M_{≤ β log V}) ≤ V^(1-α)`. Here `M = Γ\X` and `M_{≤ R}` is the set of points `Γx` with
`d(x, γx) ≤ 2R` for some `γ ≠ 1` in `Γ`.

This is Conjecture 1.1 of that paper for irreducible lattices, with a threshold `V₀` on the
covolume. The printed conjecture does not mention irreducibility; the bound fails for
products of lattices, and Theorem B of the same paper states the hypothesis. The same
conjecture appeared in the first version of arXiv:2202.13619. For congruence subgroups of one
fixed lattice a similar result is Theorem 1.12 of Abért, Bergeron, Biringer, Gelander,
Nikolov, Raimbault and Samet.

`G` is realized as the identity component of the automorphism group of its Lie algebra `𝔤`,
acting through the adjoint representation. Every connected adjoint semisimple Lie group is
of this form. Points of `X` are represented by elements of `G`, and volumes of subsets of
`Γ\X` are computed on a fundamental domain of `Γ` in `G`; since `K` is given mass one, the
two agree.

*References:*
- M. Frączyk, S. Hurtado and J. Raimbault, *Benjamini–Schramm convergence of arithmetic
  locally symmetric spaces*, Conjecture 1.1. [arXiv:2602.01784](https://arxiv.org/abs/2602.01784)
- M. Frączyk, S. Hurtado and J. Raimbault, *Topological complexity of arithmetic locally
  symmetric spaces*. [arXiv:2202.13619](https://arxiv.org/abs/2202.13619)
- M. Frączyk, *Strong limit multiplicity for arithmetic hyperbolic surfaces and 3-manifolds*,
  Invent. Math. 224 (2021), 917–985. [arXiv:1612.05354](https://arxiv.org/abs/1612.05354)
- M. Abért, N. Bergeron, I. Biringer, T. Gelander, N. Nikolov, J. Raimbault and I. Samet,
  *On the growth of `L²`-invariants for sequences of lattices in Lie groups*,
  Ann. of Math. 185 (2017), 711–790. [arXiv:1210.2961](https://arxiv.org/abs/1210.2961)
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ThinPart

noncomputable section

/-! ## Lie algebras given by structure constants -/

/-- Vectors of length `n`. -/
abbrev Vec (n : ℕ) (R : Type) : Type := Fin n → R

/-- `n × n` matrices. -/
abbrev Mat (n : ℕ) (R : Type) : Type := Matrix (Fin n) (Fin n) R

/-- Structure constants of a bilinear bracket on `R^n`: `[e_i, e_j] = ∑_l c_ijl e_l`. -/
abbrev Bracket (n : ℕ) (R : Type) : Type := Fin n → Fin n → Fin n → R

section Lie

variable {n : ℕ} {R : Type} [CommRing R]

/-- The bracket `[x, y]`. -/
def br (c : Bracket n R) (x y : Vec n R) : Vec n R :=
  fun l => ∑ i, ∑ j, x i * y j * c i j l

/-- The matrix of `ad x : y ↦ [x, y]`. -/
def ad (c : Bracket n R) (x : Vec n R) : Mat n R :=
  Matrix.of fun l j => ∑ i, x i * c i j l

/-- The Killing form `B(x, y) = tr(ad x ∘ ad y)`. -/
def killing (c : Bracket n R) (x y : Vec n R) : R :=
  (ad c x * ad c y).trace

/-- The Gram matrix of the Killing form. -/
def killingMat (c : Bracket n R) : Mat n R :=
  Matrix.of fun i j => killing c (Pi.single i 1) (Pi.single j 1)

/-- Change of coefficients. -/
def Bracket.map {S : Type} (f : R → S) (c : Bracket n R) : Bracket n S :=
  fun i j l => f (c i j l)

/-- `c` defines a semisimple Lie algebra: the bracket is alternating, satisfies the Jacobi
identity, and the Killing form is nondegenerate (Cartan's criterion). -/
structure IsSemisimple (c : Bracket n R) : Prop where
  alt : ∀ x, br c x x = 0
  jacobi : ∀ x y z, br c x (br c y z) = br c (br c x y) z + br c y (br c x z)
  nondeg : IsUnit (killingMat c).det

/-- `I` is an ideal. -/
def IsIdeal (c : Bracket n R) (I : Submodule R (Vec n R)) : Prop :=
  ∀ x, ∀ y ∈ I, br c x y ∈ I

/-- The matrix `g` preserves the bracket. -/
def PreservesBracket (c : Bracket n R) (g : Mat n R) : Prop :=
  ∀ x y, g.mulVec (br c x y) = br c (g.mulVec x) (g.mulVec y)

end Lie

/-- The Killing form is negative definite: the Lie algebra of a compact semisimple group. -/
def IsCompactType {n : ℕ} (c : Bracket n ℝ) : Prop :=
  ∀ x, x ≠ 0 → killing c x x < 0

/-- A nonzero real semisimple Lie algebra without compact factors: no nonzero ideal has
negative definite Killing form. -/
def IsAdmissible {n : ℕ} (c : Bracket n ℝ) : Prop :=
  0 < n ∧ IsSemisimple c ∧
    ∀ I : Submodule ℝ (Vec n ℝ), IsIdeal c I → I ≠ ⊥ → ∃ x ∈ I, x ≠ 0 ∧ 0 ≤ killing c x x

/-! ## The adjoint group -/

/-- The automorphisms of the real Lie algebra `c`. -/
def autSet {n : ℕ} (c : Bracket n ℝ) : Set (GL (Fin n) ℝ) :=
  {g | PreservesBracket c (g : Mat n ℝ)}

/-- The connected adjoint group with Lie algebra `c`: the identity component of `Aut(c)`.
(This component is a subgroup, so taking the generated subgroup changes nothing.) -/
def AdjointGroup {n : ℕ} (c : Bracket n ℝ) : Subgroup (GL (Fin n) ℝ) :=
  Subgroup.closure (connectedComponentIn (autSet c) 1)

/-- The underlying matrix of an element of a matrix group. -/
abbrev mat {n : ℕ} {G : Subgroup (GL (Fin n) ℝ)} (g : G) : Mat n ℝ :=
  ((g : GL (Fin n) ℝ) : Mat n ℝ)

/-- Borel σ-algebra on matrix groups. -/
instance instMeasurableSpaceGL {n : ℕ} : MeasurableSpace (GL (Fin n) ℝ) := borel _

instance instBorelSpaceGL {n : ℕ} : BorelSpace (GL (Fin n) ℝ) := ⟨rfl⟩

/-! ## Normalization of Haar measure (Section 2.3) -/

/-- The image under `x ↦ exp(ad x)` of the cube `b([-t, t]^r)`. -/
def expCube {n r : ℕ} (c : Bracket n ℝ) (b : Vec r ℝ → Vec n ℝ) (t : ℝ) : Set (Mat n ℝ) :=
  {g | ∃ y : Vec r ℝ, (∀ i, |y i| ≤ t) ∧ g = NormedSpace.exp (ad c (b y))}

/-- The measure `μ` on a group of matrices `S`, read through `f`, has density `a` at the
identity with respect to Lebesgue measure in the exponential coordinates `b` on its Lie
algebra. For a Haar measure this fixes the invariant volume form. -/
def HasDensity {n r : ℕ} {S : Type} [MeasurableSpace S] (c : Bracket n ℝ) (f : S → Mat n ℝ)
    (μ : Measure S) (b : Vec r ℝ → Vec n ℝ) (a : ℝ) : Prop :=
  0 < a ∧ Tendsto (fun t : ℝ => (μ (f ⁻¹' expCube c b t)).toReal / (2 * t) ^ r)
    (𝓝[>] 0) (𝓝 a)

/-- `P` identifies the complexification of `c'` with that of `c`: the linear map
`x ↦ P x` is an isomorphism of complex Lie algebras. -/
def IsComplexIso {n : ℕ} (c c' : Bracket n ℝ) (P : Mat n ℂ) : Prop :=
  IsUnit P.det ∧ ∀ x y, P.mulVec (br (c'.map Complex.ofReal) x y) =
    br (c.map Complex.ofReal) (P.mulVec x) (P.mulVec y)

/-- `μ` is the Haar measure on `G` normalized through the compact dual in adjoint form: `c'` is a compact
real form of the complexification of `c`, `ν` is the Haar probability measure of its adjoint
group, and `μ` is defined by the same complex volume form as `ν`. If `ν` has density `a` in
the coordinates of `c'`, the transported form has density `a / |det P|` in those of `c`. -/
def IsNormalizedHaar {n : ℕ} (c : Bracket n ℝ) (μ : Measure (AdjointGroup c)) : Prop :=
  μ.IsHaarMeasure ∧
    ∃ (c' : Bracket n ℝ) (P : Mat n ℂ) (ν : Measure (AdjointGroup c')) (a : ℝ),
      IsSemisimple c' ∧ IsCompactType c' ∧ IsComplexIso c c' P ∧
      ν.IsHaarMeasure ∧ IsProbabilityMeasure ν ∧
      HasDensity c' mat ν id a ∧ HasDensity c mat μ id (a / ‖P.det‖)

/-! ## The symmetric space and its metric (Section 2.4) -/

/-- `K` is a maximal compact subgroup of `G`. -/
def IsMaxCompact {n : ℕ} {G : Subgroup (GL (Fin n) ℝ)} (K : Subgroup G) : Prop :=
  Maximal (fun L : Subgroup G => IsCompact (L : Set G)) K

/-- The Lie algebra of `K`. -/
def lieAlg {n : ℕ} (c : Bracket n ℝ) (K : Subgroup (AdjointGroup c)) : Set (Vec n ℝ) :=
  {x | ∀ t : ℝ, ∃ g ∈ K, mat g = NormedSpace.exp (ad c (t • x))}

/-- The bilinear form with Gram matrix `Q`. -/
def form {n : ℕ} (Q : Mat n ℝ) (x y : Vec n ℝ) : ℝ := x ⬝ᵥ Q.mulVec y

/-- `Q` is the inner product on `𝔤/𝔨 = T_o X` defining a `G`-invariant Riemannian metric on
`X = G/K`: a positive semidefinite symmetric form with kernel `𝔨`, invariant under `K`. -/
structure IsInvMetric {n : ℕ} (c : Bracket n ℝ) (K : Subgroup (AdjointGroup c))
    (Q : Mat n ℝ) : Prop where
  symm : Q.transpose = Q
  nonneg : ∀ x, 0 ≤ form Q x x
  ker : ∀ x, form Q x x = 0 ↔ x ∈ lieAlg c K
  inv : ∀ g ∈ K, ∀ x y, form Q ((mat g).mulVec x) ((mat g).mulVec y) = form Q x y

/-- A condition on the scale of the metric `Q`, meant to express that the Riemannian volume
of `Q` is the quotient of `μ` by the probability Haar measure of `K`. In a basis
`u₁, …, u_r` of `𝔨` followed by a `Q`-orthonormal basis `w₁, …, w_s` of a complement, let the
Haar measure `ν` of `K` have density one in the coordinates `u`. The condition asks that `μ`
have density `ν(K)` in the coordinates `(u, w)`, where the intended normalization would ask
for `1 / ν(K)`. Since `u` may be rescaled, every invariant metric satisfies the condition as
written when `r ≥ 1`, in particular every metric normalized as intended. -/
def IsNormalizedMetric {n : ℕ} (c : Bracket n ℝ) (K : Subgroup (AdjointGroup c))
    (μ : Measure (AdjointGroup c)) (Q : Mat n ℝ) : Prop :=
  ∃ (r s : ℕ) (u : Matrix (Fin n) (Fin r) ℝ) (w : Matrix (Fin n) (Fin s) ℝ)
    (ν : Measure K),
    r + s = n ∧ Set.range u.mulVec = lieAlg c K ∧
    (∀ i j, form Q (w.col i) (w.col j) = if i = j then 1 else 0) ∧
    ν.IsHaarMeasure ∧ HasDensity c (fun g : K => mat g.1) ν u.mulVec 1 ∧
    HasDensity c mat μ (fun y : Vec (r + s) ℝ =>
      u.mulVec (fun i => y (Fin.castAdd s i)) + w.mulVec (fun j => y (Fin.natAdd r j)))
      (ν Set.univ).toReal

/-- `γ` is a `C¹` curve in `G` on `[0, 1]` from `g` to the coset `hK`, with left-trivialized
velocity `v`: `γ' = γ · ad v`. -/
def IsPath {n : ℕ} (c : Bracket n ℝ) (K : Subgroup (AdjointGroup c))
    (g h : AdjointGroup c) (γ : ℝ → Fin n → Fin n → ℝ) (v : ℝ → Vec n ℝ) : Prop :=
  γ 0 = mat g ∧ (∃ k ∈ K, γ 1 = mat (h * k)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ x : AdjointGroup c, γ t = mat x) ∧
    ContinuousOn v (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt γ (Matrix.of (γ t) * ad c (v t) : Mat n ℝ) (Set.Icc 0 1) t

/-- The length in `X` of a curve with velocity `v`. -/
def pathLength {n : ℕ} (Q : Mat n ℝ) (v : ℝ → Vec n ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (form Q (v t) (v t))

/-- The Riemannian distance `d_X(gK, hK)`. -/
def dist {n : ℕ} (c : Bracket n ℝ) (K : Subgroup (AdjointGroup c)) (Q : Mat n ℝ)
    (g h : AdjointGroup c) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → Fin n → Fin n → ℝ) (v : ℝ → Vec n ℝ) (_ : IsPath c K g h γ v),
    ENNReal.ofReal (pathLength Q v)

/-- The preimage in `G` of the `R`-thin part `M_{≤ R}`: points `gK` with
`d_X(gK, δgK) ≤ 2R` for some `δ ≠ 1` in `Γ`. -/
def thinPart {n : ℕ} (c : Bracket n ℝ) (K : Subgroup (AdjointGroup c)) (Q : Mat n ℝ)
    (Γ : Subgroup (AdjointGroup c)) (R : ℝ) : Set (AdjointGroup c) :=
  {g | ∃ δ ∈ Γ, δ ≠ 1 ∧ dist c K Q g (δ * g) ≤ ENNReal.ofReal (2 * R)}

/-! ## Irreducible congruence arithmetic lattices -/

/-- An absolutely simple Lie algebra over `k`. -/
def IsAbsSimple {k : Type} [Field k] {D : ℕ} (c : Bracket D k) : Prop :=
  0 < D ∧ IsSemisimple c ∧
    ∀ I : Submodule (AlgebraicClosure k) (Vec D (AlgebraicClosure k)),
      IsIdeal (c.map (algebraMap k (AlgebraicClosure k))) I → I = ⊥ ∨ I = ⊤

/-- `φ` identifies `𝔤_k ⊗_ℚ ℝ` with `𝔤 × 𝔤'`, where `𝔤' = c'` is of compact type, followed by
the projection to `𝔤`. -/
def IsRealProjection {k : Type} [Field k] [NumberField k] {D n : ℕ} (ck : Bracket D k)
    (c : Bracket n ℝ) (φ : Vec D k →+ Vec n ℝ) : Prop :=
  ∃ (n' : ℕ) (c' : Bracket n' ℝ) (ψ : Vec D k →+ Vec n' ℝ),
    IsSemisimple c' ∧ IsCompactType c' ∧ n + n' = D * Module.finrank ℚ k ∧
    (∀ x y, φ (br ck x y) = br c (φ x) (φ y)) ∧
    (∀ x y, ψ (br ck x y) = br c' (ψ x) (ψ y)) ∧
    Submodule.span ℝ (Set.range fun x => (φ x, ψ x)) = ⊤

/-- The extension of a `k`-linear map `ρ : k^D → M_m(k)` to an extension field. -/
def extendRep {k : Type} [Field k] {D m : ℕ} (ρ : Vec D k →ₗ[k] Mat m k)
    (F : Type) [Field F] [Algebra k F] (x : Vec D F) : Mat m F :=
  ∑ i, x i • (ρ (Pi.single i 1)).map (algebraMap k F)

/-- The exponential of a nilpotent `m × m` matrix. -/
def nilExp {F : Type} [Field F] {m : ℕ} (A : Mat m F) : Mat m F :=
  ∑ i ∈ Finset.range (m + 1), ((i.factorial : F)⁻¹) • A ^ i

/-- `ρ` is a faithful representation of the Lie algebra `ck`. -/
def IsFaithfulRep {k : Type} [Field k] {D m : ℕ} (ck : Bracket D k)
    (ρ : Vec D k →ₗ[k] Mat m k) : Prop :=
  Function.Injective ρ ∧ ∀ x y, ρ (br ck x y) = ρ x * ρ y - ρ y * ρ x

/-- The points over an algebraic closure of the connected algebraic `k`-subgroup
`H ⊂ GL_m` with Lie algebra `ρ(𝔤_k)`. For semisimple `𝔤_k` in characteristic zero this group
is generated by the exponentials of the nilpotent elements of its Lie algebra. -/
def coverGroup {k : Type} [Field k] {D m : ℕ} (ρ : Vec D k →ₗ[k] Mat m k) :
    Subgroup (GL (Fin m) (AlgebraicClosure k)) :=
  Subgroup.closure {u | ∃ x : Vec D (AlgebraicClosure k),
    IsNilpotent (extendRep ρ (AlgebraicClosure k) x) ∧
      (u : Mat m (AlgebraicClosure k)) = nilExp (extendRep ρ (AlgebraicClosure k) x)}

/-- The principal congruence subgroup of level `N` in `H(k)`. These subgroups form a basis
of neighborhoods of `1` for the congruence topology: a subgroup of `H(k)` contains
`H(k) ∩ V` for some open compact `V ⊂ H(𝔸_f)` exactly when it contains one of them. -/
def congruenceSet {k : Type} [Field k] {D m : ℕ} (ρ : Vec D k →ₗ[k] Mat m k) (N : ℕ) :
    Set (Mat m k) :=
  {h | (∃ u ∈ coverGroup ρ, (u : Mat m (AlgebraicClosure k)) = h.map (algebraMap k _)) ∧
    ∀ i j, ∃ a : NumberField.RingOfIntegers k, (h - 1 : Mat m k) i j = (N : k) * (a : k)}

/-- `g` is the image of `h` under the central isogeny `H → Aut(𝔤_k)` given by conjugation
on `ρ(𝔤_k)`. -/
def IsAdjointImage {k : Type} [Field k] {D m : ℕ} (ρ : Vec D k →ₗ[k] Mat m k)
    (h : Mat m k) (g : Mat D k) : Prop :=
  ∀ x, h * ρ x = ρ (g.mulVec x) * h

/-- `Γ` contains the image of a congruence subgroup of a central cover `H` of the adjoint
group of an absolutely simple Lie algebra `𝔤_k` over a number field `k`, where `G` is the
identity component of the adjoint group of `𝔤_k ⊗_ℚ ℝ` modulo compact factors. Every
connected `k`-group isogenous to this adjoint group, in particular its simply connected
cover, occurs as such an `H` through a faithful `k`-rational representation. -/
def ContainsCongruenceSubgroup {n : ℕ} (c : Bracket n ℝ)
    (Γ : Subgroup (AdjointGroup c)) : Prop :=
  ∃ (k : Type) (_ : Field k) (_ : NumberField k) (D : ℕ) (ck : Bracket D k)
    (φ : Vec D k →+ Vec n ℝ) (m : ℕ) (ρ : Vec D k →ₗ[k] Mat m k) (N : ℕ),
    IsAbsSimple ck ∧ IsRealProjection ck c φ ∧ IsFaithfulRep ck ρ ∧ 0 < N ∧
    ∀ h ∈ congruenceSet ρ N, ∀ g : Mat D k, IsAdjointImage ρ h g →
      ∀ γ : AdjointGroup c, (∀ x, (mat γ).mulVec (φ x) = φ (g.mulVec x)) → γ ∈ Γ

/-! ## The theorem -/

/-- **Power saving for the thin part.** For every connected adjoint semisimple Lie group
without compact factors and every invariant metric on `X = G/K` satisfying
`IsNormalizedMetric`, with Haar measure normalized as in Section 2.3 of arXiv:2602.01784,
there are `α, β, V₀ > 0` such that each irreducible congruence arithmetic lattice `Γ` of
covolume `V ≥ V₀` has `vol(M_{≤ β log V}) ≤ V^(1-α)`. This is Conjecture 1.1 of Frączyk,
Hurtado and Raimbault for irreducible lattices. -/
theorem power_saving_thin_part :
    ∀ (n : ℕ) (c : Bracket n ℝ), IsAdmissible c →
    ∀ K : Subgroup (AdjointGroup c), IsMaxCompact K →
    ∀ μ : Measure (AdjointGroup c), IsNormalizedHaar c μ →
    ∀ Q : Mat n ℝ, IsInvMetric c K Q → IsNormalizedMetric c K μ Q →
    ∃ α β V₀ : ℝ, 0 < α ∧ 0 < β ∧ 0 < V₀ ∧
      ∀ Γ : Subgroup (AdjointGroup c), ContainsCongruenceSubgroup c Γ →
      DiscreteTopology Γ →
      ∀ F : Set (AdjointGroup c), IsFundamentalDomain Γ F μ → μ F ≠ ∞ →
        V₀ ≤ (μ F).toReal →
        μ (F ∩ thinPart c K Q Γ (β * Real.log (μ F).toReal)) ≤
          ENNReal.ofReal ((μ F).toReal ^ (1 - α)) := sorry

end

end ThinPart
