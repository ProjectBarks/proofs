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

public import Fried.Algebra
public import Fried.Defs.Geometry

/-! Further geometric vocabulary: homotopies, closed curves, annuli and Dehn twists. -/

@[expose] public section


namespace Fried

open Set Filter Topology

/-! ### Homotopy and powers -/

/-- `f` as a continuous map. -/
def toC {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y) : C(X, Y) := ⟨f, f.continuous⟩

/-- Homotopic homeomorphisms. -/
def Homotopic {S : Surface} (f g : S ≃ₜ S) : Prop := (toC f).Homotopic (toC g)

/-- The `n`-th power of a homeomorphism. -/
def hpow {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) : ℕ → X ≃ₜ X
  | 0 => Homeomorph.refl X
  | n + 1 => (hpow f n).trans f

/-- The composite of a list of homeomorphisms, the first acting first. -/
def hcomp {X : Type} [TopologicalSpace X] (l : List (X ≃ₜ X)) : X ≃ₜ X :=
  l.foldl (fun g h => g.trans h) (Homeomorph.refl X)

/-! ### Stretch factors -/

/-- `lam` is the stretch factor of some pseudo-Anosov homeomorphism of some closed orientable
surface. -/
def IsStretchFactor (lam : ℝ) : Prop := ∃ (S : Surface) (f : S ≃ₜ S), IsPseudoAnosov f lam

/-! ### Curves -/

/-- The reversed curve. -/
def Loop.rev {X : Type} [TopologicalSpace X] (c : Loop X) : Loop X :=
  c.comp ⟨Neg.neg, continuous_neg⟩

/-- The image of a curve under a homeomorphism. -/
def Loop.map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y) (c : Loop X) :
    Loop Y := (toC f).comp c

/-- An essential simple closed curve. -/
def IsEssential {X : Type} [TopologicalSpace X] (c : Loop X) : Prop :=
  Function.Injective c ∧ ¬ c.Nullhomotopic

/-- Same unoriented free homotopy class. -/
def SameClass {X : Type} [TopologicalSpace X] (c d : Loop X) : Prop :=
  c.Homotopic d ∨ c.Homotopic (Loop.rev d)

/-- The number of crossings of two parametrized curves. -/
noncomputable def crossings {X : Type} [TopologicalSpace X] (c d : Loop X) : ℕ∞ :=
  {st : UnitAddCircle × UnitAddCircle | c st.1 = d st.2}.encard

/-- Geometric intersection number of the class of `c` with the fixed curve `d`: the least number
of crossings of `d` by a curve freely homotopic to `c`. When `d` is an essential simple closed
curve this is the usual geometric intersection number. -/
noncomputable def intersectionNumber {X : Type} [TopologicalSpace X] (c d : Loop X) : ℕ∞ :=
  ⨅ (c' : Loop X) (_ : c.Homotopic c'), crossings c' d

/-- Every component of the complement of `K` is an open disc. -/
def Fills {X : Type} [TopologicalSpace X] (K : Set X) : Prop :=
  ∀ x ∉ K, Nonempty (connectedComponentIn Kᶜ x ≃ₜ Metric.ball (0 : ℂ) 1)

/-- Two multicurves `A`, `B` in minimal position whose union fills `S`. -/
structure FillingPair (S : Surface) (A B : Type) where
  curve : A ⊕ B → Loop S
  finite : Finite (A ⊕ B)
  essential : ∀ v, IsEssential (curve v)
  disjoint : ∀ v w, v ≠ w → v.isLeft = w.isLeft → Disjoint (range (curve v)) (range (curve w))
  minimal : ∀ a b, crossings (curve (.inl a)) (curve (.inr b)) ≠ ⊤ ∧
    crossings (curve (.inl a)) (curve (.inr b)) = intersectionNumber (curve (.inl a)) (curve (.inr b))
  fills : Fills (⋃ v, range (curve v))

/-- The geometric intersection matrix. -/
noncomputable def FillingPair.inter {S : Surface} {A B : Type} (P : FillingPair S A B) :
    Matrix A B ℕ := fun a b => (intersectionNumber (P.curve (.inl a)) (P.curve (.inr b))).toNat

/-! ### Dehn twists -/

/-- The closed strip covering the annulus. -/
def strip : Set Plane := {p | p.2 ∈ Icc (0 : ℝ) 1}

/-- The open strip covering the interior of the annulus. -/
def openStrip : Set Plane := {p | p.2 ∈ Ioo (0 : ℝ) 1}

/-- An embedded oriented annulus, parametrized by `(θ, t) ∈ ℝ/ℤ × [0, 1]`. The interior is
embedded; the two boundary circles may touch, as for a cylinder of a flat surface. -/
structure Annulus (S : Surface) where
  param : Plane → S
  periodic : ∀ p ∈ strip, param (p.1 + 1, p.2) = param p
  continuousOn : ContinuousOn param strip
  injOn : ∀ p ∈ openStrip, ∀ q ∈ openStrip, param p = param q → p.2 = q.2 ∧ ∃ n : ℤ, q.1 = p.1 + n
  isOpen_image : ∀ U ⊆ openStrip, IsOpen U → IsOpen (param '' U)
  core : Loop S
  core_eq : ∀ θ : ℝ, core θ = param (θ, 1 / 2)
  oriented : ∃ p ∈ openStrip, S.PositiveAt param openStrip p

/-- `f` is a Dehn twist about `c`, positive (`(θ, t) ↦ (θ + t, t)` up to the profile `τ`) or
negative (`(θ, t) ↦ (θ - t, t)`), supported in an annulus about `c`. -/
def IsDehnTwist {S : Surface} (c : Loop S) (pos : Bool) (f : S ≃ₜ S) : Prop :=
  ∃ (N : Annulus S) (τ : ℝ → ℝ), SameClass c N.core ∧ range c ⊆ N.param '' strip ∧
    ContinuousOn τ (Icc 0 1) ∧ τ 0 = 0 ∧ τ 1 = (if pos then 1 else -1) ∧
    (∀ p ∈ strip, f (N.param p) = N.param (p.1 + τ p.2, p.2)) ∧
    ∀ x ∉ N.param '' openStrip, f x = x

end Fried
