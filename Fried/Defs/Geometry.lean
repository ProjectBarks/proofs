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

/-! Geometric definitions used by the main statements: surfaces, orientation, flat structures,
pseudo-Anosov maps and genus. -/

@[expose] public section


namespace Fried

open Set Filter Topology

/-! ### The plane and linear maps -/

/-- The coordinate plane. -/
abbrev Plane := ℝ × ℝ

/-- A real `2 × 2` matrix, acting on the plane. -/
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

/-- The action of a matrix on the plane. -/
def act (M : Mat2) (p : Plane) : Plane := (M 0 0 * p.1 + M 0 1 * p.2, M 1 0 * p.1 + M 1 1 * p.2)

/-- `diag(λ, 1/λ)`. -/
noncomputable def stretch (lam : ℝ) : Mat2 := !![lam, 0; 0, lam⁻¹]

/-- Near `p`, the map `g` is `q ↦ M q + c`. -/
def AffineNear (g : Plane → Plane) (M : Mat2) (p : Plane) : Prop :=
  ∃ c : Plane, ∀ᶠ q in 𝓝 p, g q = act M q + c

/-! ### Orientation -/

/-- The unit circle run once counterclockwise for `t ∈ [0, 1]`. -/
noncomputable def unitLoop (t : ℝ) : Plane := (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))

/-- The loop `γ` on `[0, 1]` winds once counterclockwise around `0`: it is homotopic in the
punctured plane to the counterclockwise unit circle. -/
def WindsOnce (γ : ℝ → Plane) : Prop :=
  ∃ H : ℝ × ℝ → Plane, ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, H (s, t) ≠ 0) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = H (s, 1)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = unitLoop t) ∧ ∀ t ∈ Icc (0 : ℝ) 1, H (1, t) = γ t

/-- The (injective, continuous) map `g` on `U` preserves orientation at `p`: some circle about
`p` bounding a disc in `U` is sent to a loop winding once counterclockwise about `g p`. -/
def OrientationPreservingAt (g : Plane → Plane) (U : Set Plane) (p : Plane) : Prop :=
  ∃ r : ℝ, 0 < r ∧ (∀ v : Plane, v.1 ^ 2 + v.2 ^ 2 ≤ r ^ 2 → p + v ∈ U) ∧
    WindsOnce fun t => g (p + r • unitLoop t) - g p

/-- A chart on a surface. -/
abbrev Chart (X : Type) [TopologicalSpace X] := OpenPartialHomeomorph X Plane

/-- The transition from chart `e` to chart `e'` preserves orientation at `x`. -/
def ChartsAgreeAt {X : Type} [TopologicalSpace X] (e e' : Chart X) (x : X) : Prop :=
  OrientationPreservingAt (fun p => e' (e.symm p)) {p | p ∈ e.target ∧ e.symm p ∈ e'.source} (e x)

/-! ### Surfaces -/

/-- A closed connected oriented topological surface. The orientation is an atlas with
orientation-preserving transitions covering all but finitely many points. -/
structure Surface where
  carrier : Type
  [top : TopologicalSpace carrier]
  [compact : CompactSpace carrier]
  [connected : ConnectedSpace carrier]
  [t2 : T2Space carrier]
  [secondCountable : SecondCountableTopology carrier]
  locallyEuclidean : ∀ x : carrier, ∃ e : Chart carrier, x ∈ e.source
  atlas : Set (Chart carrier)
  atlas_finite_compl : {x | ∀ e ∈ atlas, x ∉ e.source}.Finite
  atlas_oriented : ∀ e ∈ atlas, ∀ e' ∈ atlas, ∀ x ∈ e.source ∩ e'.source, ChartsAgreeAt e e' x

attribute [instance] Surface.top Surface.compact Surface.connected Surface.t2
  Surface.secondCountable

instance : CoeSort Surface Type := ⟨Surface.carrier⟩

/-- The parametrization `g : U → S` of an open piece of the plane is compatible with the
orientation of `S` at `p`. -/
def Surface.PositiveAt (S : Surface) (g : Plane → S) (U : Set Plane) (p : Plane) : Prop :=
  ∃ e ∈ S.atlas, g p ∈ e.source ∧
    OrientationPreservingAt (fun q => e (g q)) {q | q ∈ U ∧ g q ∈ e.source} p

/-- An orientation-preserving homeomorphism. On a connected surface one point decides. -/
def PreservesOrientation {S : Surface} (f : S ≃ₜ S) : Prop :=
  ∃ e ∈ S.atlas, ∃ p ∈ e.target, S.PositiveAt (fun q => f (e.symm q)) e.target p

/-! ### Half-translation structures and pseudo-Anosov maps -/

/-- Complex numbers as points of the plane. -/
def ofC (z : ℂ) : Plane := (z.re, z.im)

/-- Near `x`, chart `e'` is `±e + c`. -/
def HalfTransNear {X : Type} [TopologicalSpace X] (e e' : Chart X) (x : X) : Prop :=
  AffineNear (fun p => e' (e.symm p)) 1 (e x) ∨ AffineNear (fun p => e' (e.symm p)) (-1) (e x)

/-- `s` is a cone point with `k` prongs (cone angle `kπ`) for the flat atlas `A`.
In a topological chart `e` centered at `s`, written through `z ↦ exp z`, the flat coordinates
are locally `± L (exp (k z / 2)) + c`, that is `± L (w ^ (k/2)) + c`, for a fixed linear `L`
of positive determinant. -/
def IsConePoint {X : Type} [TopologicalSpace X] (A : Set (Chart X)) (s : X) (k : ℕ) : Prop :=
  ∃ (e : Chart X) (R : ℝ) (L : Mat2), s ∈ e.source ∧ e s = 0 ∧ 0 < L.det ∧
    (∀ w : ℂ, ‖w‖ < Real.exp R → ofC w ∈ e.target) ∧
    ∀ z : ℂ, z.re < R → ∃ c ∈ A, e.symm (ofC (Complex.exp z)) ∈ c.source ∧
      ∃ (ε : ℝ) (t : Plane), (ε = 1 ∨ ε = -1) ∧ ∀ᶠ z' in 𝓝 z,
        c (e.symm (ofC (Complex.exp z'))) = ε • act L (ofC (Complex.exp ((k : ℂ) / 2 * z'))) + t

/-- A half-translation structure, which encodes a transverse pair of singular measured
foliations (horizontal and vertical leaves, measured by `|dy|` and `|dx|`). Every singular
point is a cone point with at least two prongs. -/
structure FlatStructure (S : Surface) where
  sing : Set S
  sing_finite : sing.Finite
  atlas : Set (Chart S)
  atlas_sub : ∀ c ∈ atlas, c.source ⊆ singᶜ
  atlas_cover : ∀ x ∉ sing, ∃ c ∈ atlas, x ∈ c.source
  atlas_compat : ∀ c ∈ atlas, ∀ c' ∈ atlas, ∀ x ∈ c.source ∩ c'.source, HalfTransNear c c' x
  cone : ∀ s ∈ sing, ∃ k, 2 ≤ k ∧ IsConePoint atlas s k
  oriented : ∃ c ∈ atlas, ∃ p ∈ c.target, S.PositiveAt c.symm c.target p

/-- All transitions are translations: both foliations are orientable. -/
def FlatStructure.IsTranslation {S : Surface} (F : FlatStructure S) : Prop :=
  ∀ c ∈ F.atlas, ∀ c' ∈ F.atlas, ∀ x ∈ c.source ∩ c'.source,
    AffineNear (fun p => c' (c.symm p)) 1 (c x)

/-- `f` is affine for `F` with derivative `M` or `-M`, at every regular point with regular image. -/
def FlatStructure.IsAffine {S : Surface} (F : FlatStructure S) (f : S ≃ₜ S) (M : Mat2) : Prop :=
  ∀ x ∉ F.sing, f x ∉ F.sing → ∃ c ∈ F.atlas, ∃ c' ∈ F.atlas, x ∈ c.source ∧ f x ∈ c'.source ∧
    (AffineNear (fun p => c' (f (c.symm p))) M (c x) ∨
      AffineNear (fun p => c' (f (c.symm p))) (-M) (c x))

/-- `f` is a pseudo-Anosov homeomorphism with stretch factor `lam`: `1 < lam` and `f` is an
affine automorphism of a half-translation structure with derivative `±diag(lam, 1/lam)`. -/
def IsPseudoAnosov {S : Surface} (f : S ≃ₜ S) (lam : ℝ) : Prop :=
  1 < lam ∧ ∃ F : FlatStructure S, F.IsAffine f (stretch lam)

/-- `f` is a pseudo-Anosov homeomorphism with stretch factor `lam` and orientable invariant
foliations: `1 < lam` and `f` is an affine automorphism of a translation structure with
derivative `±diag(lam, 1/lam)`. -/
def IsPseudoAnosovOrientable {S : Surface} (f : S ≃ₜ S) (lam : ℝ) : Prop :=
  1 < lam ∧ ∃ F : FlatStructure S, F.IsTranslation ∧ F.IsAffine f (stretch lam)

/-! ### Genus -/

/-- A closed curve. -/
abbrev Loop (X : Type) [TopologicalSpace X] := C(UnitAddCircle, X)

/-- The loop `γ` in `ℝ/ℤ` has winding number `n`. -/
def HasWinding (γ : Loop UnitAddCircle) (n : ℤ) : Prop :=
  ∃ ℓ : ℝ → ℝ, Continuous ℓ ∧ (∀ t : ℝ, (ℓ t : UnitAddCircle) = γ t) ∧ ℓ 1 = ℓ 0 + n

/-- Genus at least `2`: four classes in `H¹(S; ℤ)` and four loops with invertible pairing
matrix, so the first Betti number is at least `4`. -/
def GenusAtLeastTwo (S : Surface) : Prop :=
  ∃ (φ : Fin 4 → C(S, UnitAddCircle)) (γ : Fin 4 → Loop S) (W : Matrix (Fin 4) (Fin 4) ℤ),
    (∀ i j, HasWinding ((φ i).comp (γ j)) (W i j)) ∧ W.det ≠ 0

end Fried
