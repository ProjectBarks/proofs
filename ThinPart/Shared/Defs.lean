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

public import ThinPart.Definitions
public import ThinPart.GapTheory.WordEscape
public import ThinPart.LieArith.RealProj
public import ThinPart.OrbitGeom.OpLen
public import ThinPart.OrbitGeom.Span

@[expose] public section

set_option linter.all false

/-!
# Contracts for the power saving in the thin part

All distances are measured by the operator length `OrbitGeom.opLen` on the adjoint group `G`:
`dst x y = len (x⁻¹ y)`. The Riemannian thin part lies in the thin set for this length
(`OrbitGeom.exists_thinPart_subset`).

The proof has four top-level inputs.
* `RationalC`: a lattice containing a congruence subgroup acts on `k^D` by automorphisms with
  integral traces and preserves a lattice.
* `ReductionC`: the thin part is controlled by the set `good q` of points at which the short
  elements span, in the `q`-th tensor power, the same space as the whole lattice.
* `DegreeC`: in large degree the thin part of radius proportional to the degree is small.
* `GoodC`: for some `q` the set `good q` has volume at most `exp (C (R + d)) V^(1-α)`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Shared

open MeasureTheory Matrix ThinPart Real
open scoped ENNReal

noncomputable section

/-! ## The ambient group -/

/-- The data fixed before the constants `α, β, V₀` are chosen. -/
structure Amb where
  n : ℕ
  c : Bracket n ℝ
  adm : IsAdmissible c
  K : Subgroup (AdjointGroup c)
  maxc : IsMaxCompact K
  μ : Measure (AdjointGroup c)
  haar : IsNormalizedHaar c μ
  Q : Mat n ℝ
  metric : IsInvMetric c K Q
  normalized : IsNormalizedMetric c K μ Q

/-- The adjoint group. -/
abbrev Amb.G (A : Amb) : Type := AdjointGroup A.c

/-- The left-invariant pseudometric of the operator length. -/
abbrev Amb.pdist (A : Amb) : GapTheory.PDist A.G := (OrbitGeom.opLen A.c).toPDist

/-- `d(x, y)`. -/
def Amb.dst (A : Amb) (x y : A.G) : ℝ := (OrbitGeom.opLen A.c).len (x⁻¹ * y)

/-- The displacement of `x` by `g`. -/
def Amb.disp (A : Amb) (g x : A.G) : ℝ := A.dst x (g * x)

/-- A discrete subgroup of finite covolume with a fundamental domain. -/
structure Lat (A : Amb) where
  Γ : Subgroup A.G
  discrete : DiscreteTopology Γ
  F : Set A.G
  dom : IsFundamentalDomain Γ F A.μ
  fin : A.μ F ≠ ∞

/-- The covolume. -/
def Lat.vol {A : Amb} (Λ : Lat A) : ℝ≥0∞ := A.μ Λ.F

/-- The volume of the image of `Y` in `Γ\G`. -/
def Lat.meas {A : Amb} (Λ : Lat A) (Y : Set A.G) : ℝ≥0∞ := A.μ.restrict Λ.F Y

/-- Points moved by at most `R` by a nontrivial element. -/
def Lat.thin {A : Amb} (Λ : Lat A) (R : ℝ) : Set A.G :=
  @GapTheory.thinSet Λ.Γ _ _ A.pdist _ R

/-! ## Arithmetic data -/

/-- The witness in `ContainsCongruenceSubgroup`. -/
structure Arith (A : Amb) extends Lat A where
  k : Type
  [field : Field k]
  [nf : NumberField k]
  D : ℕ
  ck : Bracket D k
  φ : Vec D k →+ Vec A.n ℝ
  m : ℕ
  ρ : Vec D k →ₗ[k] Mat m k
  N : ℕ
  simple : IsAbsSimple ck
  proj : IsRealProjection ck A.c φ
  faithful : IsFaithfulRep ck ρ
  N_pos : 0 < N
  contains : ∀ h ∈ congruenceSet ρ N, ∀ g : Mat D k, IsAdjointImage ρ h g →
    ∀ γ : AdjointGroup A.c, (∀ x, (mat γ).mulVec (φ x) = φ (g.mulVec x)) → γ ∈ Γ

attribute [instance] Arith.field Arith.nf

/-- The degree `[k : ℚ]`. -/
def Arith.deg {A : Amb} (P : Arith A) : ℝ := Module.finrank ℚ P.k

/-- The real projection. -/
theorem Arith.pr {A : Amb} (P : Arith A) : LieArith.Proj P.ck A.c P.φ :=
  LieArith.Proj.of_isRealProjection P.simple P.proj

/-- The adjoint images of the `k`-points of the cover group. -/
def Arith.coverImage {A : Amb} (P : Arith A) : Set (Mat P.D P.k) :=
  {g | ∃ h : Mat P.m P.k, (∃ u ∈ coverGroup P.ρ,
    (u : Mat P.m (AlgebraicClosure P.k)) = h.map (algebraMap P.k _)) ∧ IsAdjointImage P.ρ h g}

/-- The adjoint images of the congruence subgroup of level `N`. -/
def Arith.congImage {A : Amb} (P : Arith A) : Set (Mat P.D P.k) :=
  {g | ∃ h ∈ congruenceSet P.ρ P.N, IsAdjointImage P.ρ h g}

/-- A full `𝓞 k`-lattice in `k^D`. -/
def IsLattice {k : Type} [Field k] [NumberField k] {D : ℕ}
    (L : Submodule (NumberField.RingOfIntegers k) (Vec D k)) : Prop :=
  L.FG ∧ Submodule.span k (L : Set (Vec D k)) = ⊤

/-- The rational model of the lattice. -/
structure Rat {A : Amb} (P : Arith A) where
  σ : P.Γ →* Mat P.D P.k
  real_eq : ∀ γ, P.pr.real (σ γ) = mat (γ : A.G)
  aut : ∀ γ, PreservesBracket P.ck (σ γ)
  integral : ∀ γ, IsIntegral ℤ (σ γ).trace
  span : Submodule.span P.k (Set.range σ) = ⊤
  L : Submodule (NumberField.RingOfIntegers P.k) (Vec P.D P.k)
  isLattice : IsLattice L
  stable : ∀ γ, ∀ v ∈ L, σ γ *ᵥ v ∈ L

/-! ## Good points -/

/-- Elements of `Γ` moving `x` by at most `R`. -/
def Arith.short {A : Amb} (P : Arith A) (R : ℝ) (x : A.G) : Set P.Γ :=
  @GapTheory.short P.Γ _ _ A.pdist _ R x

/-- The linearization of polynomial functions of degree at most `q` in the entries of `g`
and `g⁻¹`. -/
abbrev Rat.tens {A : Amb} {P : Arith A} (r : Rat P) (q : ℕ) :=
  GapTheory.wordRep P.k r.σ q

/-- Points at which the monoid generated by the elements moving `x` by at most `R` spans,
under `r.tens q`, the same space as all of `Γ`. Products of boundedly many short elements
then suffice, and every function on `Γ^s` that is linear in `r.tens q` of each variable
separately and does not vanish identically is nonzero at some tuple of such products. -/
def Rat.good {A : Amb} {P : Arith A} (r : Rat P) (q : ℕ) (R : ℝ) : Set A.G :=
  {x | GapTheory.env P.k (r.tens q) (P.short R x) = GapTheory.envTop P.k (r.tens q)}

/-- A family of `D²` elements. -/
abbrev Fam (D : ℕ) (X : Type) : Type := Fin D × Fin D → X

/-- Points moved by at most `R` by every member of the family `t`. -/
def moved {A : Amb} {X : Type} (j : X → A.G) {ι : Type} (t : ι → X) (R : ℝ) : Set A.G :=
  {x | ∀ i, A.disp (j (t i)) x ≤ R}

/-! ## Top-level contracts -/

/-- **Borel density.** The real span of every finite-index subgroup of a lattice contains
the adjoint operators. -/
def DensityC (A : Amb) : Prop :=
  ∀ (Λ : Lat A) (H : Subgroup Λ.Γ), H.FiniteIndex → ∀ v,
    ad A.c v ∈ Submodule.span ℝ ((fun g : Λ.Γ => mat (g : A.G)) '' H)

/-- **Rationality.** Every lattice containing a congruence subgroup has a rational model. -/
def RationalC (A : Amb) : Prop := ∀ P : Arith A, Nonempty (Rat P)

/-- **Effective reduction.** -/
def ReductionC (A : Amb) : Prop :=
  ∀ q : ℕ, ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ (P : Arith A) (r : Rat P) (R L : ℝ), 0 ≤ R → 1 ≤ L →
      P.meas (P.thin R) ≤ P.meas (r.good q (C * (R + L))) +
        ENNReal.ofReal (C * exp (-δ * L)) * P.vol

/-- **Large degree.** Either the degree is bounded or the thin part of radius `η d` is
exponentially small in `d`. -/
def DegreeC (A : Amb) : Prop :=
  ∃ η c C D₀ : ℝ, 0 < η ∧ 0 < c ∧ 0 ≤ C ∧
    ∀ (P : Arith A) (_ : Rat P), P.deg ≤ D₀ ∨
      P.meas (P.thin (η * P.deg)) ≤ ENNReal.ofReal (C * exp (-c * P.deg)) * P.vol

/-- **The arithmetic bound.** -/
def GoodC (A : Amb) : Prop :=
  ∃ (q : ℕ) (C α : ℝ), 0 ≤ C ∧ 0 < α ∧
    ∀ (P : Arith A) (r : Rat P) (R : ℝ), 0 ≤ R →
      P.meas (r.good q R) ≤ ENNReal.ofReal (exp (C * (R + P.deg)) * P.vol.toReal ^ (1 - α))

/-! ## Geometry at the archimedean places -/

/-- `a` is an automorphism of `ck` realized by the element `g` of `G`. -/
def Arith.Realizes {A : Amb} (P : Arith A) (a : Mat P.D P.k) (g : A.G) : Prop :=
  PreservesBracket P.ck a ∧ P.pr.real a = mat g

/-- **Places.** All but boundedly many complex embeddings of `k` carry every realized
automorphism to a unitary matrix, through one fixed change of basis; at the others the trace
is controlled by the displacement. -/
def PlacesC (A : Amb) : Prop :=
  open Classical in
  ∃ C s : ℝ, 0 ≤ C ∧ 0 ≤ s ∧ ∀ P : Arith A,
    ∃ (S : Finset (P.k →+* ℂ)) (b : (P.k →+* ℂ) → (Mat P.D ℂ)ˣ), (S.card : ℝ) ≤ s ∧
      ∀ (a : Mat P.D P.k) (g : A.G), P.Realizes a g →
        (∀ e ∉ S, ((b e : Mat P.D ℂ) * a.map e * ((b e)⁻¹ : (Mat P.D ℂ)ˣ) : Mat P.D ℂ) ∈
          Matrix.unitaryGroup (Fin P.D) ℂ) ∧
        ∀ e (x : A.G), ‖e a.trace‖ ≤ exp (C + (if e ∈ S then C else 0) * A.disp g x)

/-- **Volume attached to one spanning family.** The points moved by at most `R` by a family
of realized automorphisms with integral traces of products and nonzero discriminant form a
set of diameter at most `C (R + d)` and measure at most `exp (C (R + d))`. -/
def TupleVolC (A : Amb) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Arith A) (a : Fam P.D (Mat P.D P.k)) (g : Fam P.D A.G),
    (∀ i, P.Realizes (a i) (g i)) → (∀ i j, IsIntegral ℤ (a i * a j).trace) →
    OrbitGeom.disc a ≠ 0 → ∀ R : ℝ, 0 ≤ R →
      (∀ x ∈ moved id g R, ∀ y ∈ moved id g R, A.dst x y ≤ C * (R + P.deg)) ∧
      A.μ (moved id g R) ≤ ENNReal.ofReal (exp (C * (R + P.deg)))

end

end Shared
