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

public import Fried.GeoContracts

/-! Fathi's model of an arbitrary filling pair: one square per crossing, glued by translations
or half turns, and the three contracts that split the converse of Theorem A along it. -/

@[expose] public section

namespace Fried

open Set Filter Topology

noncomputable section

/-- The same cell turned by a half turn. -/
def halfTurn {Q : Type} (x : Q × Bool) : Q × Bool := (x.1, !x.2)

/-- Coordinates in the turned cell. -/
def turnPt (p : Plane) : Plane := (1 - p.1, 1 - p.2)

/-- A gluing of one square per crossing by translations and half turns. An element `x : Q × Bool`
is the cell `x.1`, seen after a half turn when `x.2`. The right side of `x` is glued to the left
side of `right x` and the top side of `x` to the bottom side of `up x`. -/
structure HalfGluing (A B Q : Type) where
  finite : Finite Q
  row : Q → A
  col : Q → B
  right : Equiv.Perm (Q × Bool)
  up : Equiv.Perm (Q × Bool)
  right_turn : ∀ x, right (halfTurn x) = halfTurn (right.symm x)
  up_turn : ∀ x, up (halfTurn x) = halfTurn (up.symm x)
  /-- No side is glued to itself. -/
  right_ne : ∀ x, right x ≠ halfTurn x
  up_ne : ∀ x, up x ≠ halfTurn x
  sameCycle_right : ∀ x y, (right.SameCycle x y ∨ right.SameCycle (halfTurn x) y) ↔
    row x.1 = row y.1
  sameCycle_up : ∀ x y, (up.SameCycle x y ∨ up.SameCycle (halfTurn x) y) ↔ col x.1 = col y.1
  row_surj : Function.Surjective row
  col_surj : Function.Surjective col
  nonempty : Nonempty Q
  connected : ∀ q q' : Q, Relation.EqvGen
    (fun a b => (right (a, false)).1 = b ∨ (right (a, true)).1 = b ∨
      (up (a, false)).1 = b ∨ (up (a, true)).1 = b) q q'
  /-- No bigon: every vertex has at least four corners, so cone angle at least `2π`. -/
  noBigon : ∀ x, halfTurn (up.symm (right.symm x)) ≠ x

namespace HalfGluing
variable {A B Q : Type} (G : HalfGluing A B Q)

/-- The number of crossings. -/
def inter : Matrix A B ℕ := fun a b => Nat.card {q // G.row q = a ∧ G.col q = b}

/-- The curve `v` passes through cell `q`. -/
def label (v : A ⊕ B) (q : Q) : Prop := match v with
  | .inl a => G.row q = a
  | .inr b => G.col q = b

/-- The number of cells on curve `v`. -/
def len (v : A ⊕ B) : ℕ := Nat.card {q // G.label v q}

/-- Rotation by two corners about the lower-left vertex of `x`. -/
def rot (x : Q × Bool) : Q × Bool := halfTurn (G.up.symm (G.right.symm x))

/-- Coordinates of the point `p` of the turned cell `x` in the cell `x.1`. -/
def unturn (x : Q × Bool) (p : Plane) : Q × Plane := (x.1, if x.2 then turnPt p else p)

/-- The generating identifications of boundary points. -/
inductive Glue : Q × Plane → Q × Plane → Prop
  | right (x : Q × Bool) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      Glue (unturn x (1, y)) (unturn (G.right x) (0, y))
  | up (x : Q × Bool) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      Glue (unturn x (s, 1)) (unturn (G.up x) (s, 0))

end HalfGluing

/-- A realization of the gluing `G` on the surface `S`, compatible with its orientation. -/
structure HalfRealization {A B Q : Type} (G : HalfGluing A B Q) (S : Surface) where
  cell : Q → Plane → S
  continuousOn : ∀ q, ContinuousOn (cell q) unitSq
  surj : ∀ x, ∃ q, ∃ p ∈ unitSq, cell q p = x
  eq_iff : ∀ q q', ∀ p ∈ unitSq, ∀ p' ∈ unitSq,
    cell q p = cell q' p' ↔ Relation.EqvGen G.Glue (q, p) (q', p')
  oriented : ∀ q, S.PositiveAt (cell q) openSq (1 / 2, 1 / 2)

namespace HalfRealization
variable {A B Q : Type} {G : HalfGluing A B Q} {S : Surface} (R : HalfRealization G S)

/-- The point `p` of the turned cell `x`. -/
def pt (x : Q × Bool) (p : Plane) : S := R.cell x.1 (HalfGluing.unturn x p).2

/-- The core curve of `v`, as a set. -/
def coreSet : A ⊕ B → Set S
  | .inl a => ⋃ q ∈ {q | G.row q = a}, R.cell q '' (Icc 0 1 ×ˢ {1 / 2})
  | .inr b => ⋃ q ∈ {q | G.col q = b}, R.cell q '' ({1 / 2} ×ˢ Icc 0 1)

/-- The vertices. -/
def vertices : Set S := {y | ∃ x : Q × Bool, R.pt x (0, 0) = y ∨ R.pt x (1, 0) = y}

/-- Point at position `s ≥ 0` (in cell units) along the row of `x`, at height `y`. -/
def rowPt (x : Q × Bool) (s y : ℝ) : S := R.pt ((G.right)^[⌊s⌋₊] x) (Int.fract s, y)

/-- Point at position `s ≥ 0` (in cell units) along the column of `x`, at abscissa `t`. -/
def colPt (x : Q × Bool) (t s : ℝ) : S := R.pt ((G.up)^[⌊s⌋₊] x) (t, Int.fract s)

/-- Fathi's twist on the whole cylinder of `v`, as `Realization.IsShear`. The formula does not
depend on the choice of orientation of the cell. -/
def IsShear (v : A ⊕ B) (f : S ≃ₜ S) : Prop :=
  let n : ℝ := G.len v
  (∀ x : Q × Bool, G.label v x.1 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    match v with
    | .inl _ => f (R.rowPt x s t) = R.rowPt x (s + n * t) t
    | .inr _ => f (R.colPt x t s) = R.colPt x t (s + n * t)) ∧
  ∀ q, ¬ G.label v q → ∀ p ∈ unitSq, f (R.cell q p) = R.cell q p

/-- `core` is the family of core curves. -/
def Carries (core : A ⊕ B → Loop S) : Prop :=
  ∀ v, Function.Injective (core v) ∧ range (core v) = R.coreSet v

end HalfRealization

end

end Fried

namespace Fried.Contract

/-- Every Penner map on every surface is, up to homotopy of each twist,
a product of shears on a gluing of squares with the same intersection matrix. -/
def PennerNormalForm : Prop :=
  ∀ (S : Surface) (a b : ℕ) (P : PennerMap S (Fin a) (Fin b)),
    ∃ (Q : Type) (G : HalfGluing (Fin a) (Fin b) Q) (R : HalfRealization G S),
      G.inter = P.inter ∧ ∀ v (t : S ≃ₜ S), R.IsShear v t → Homotopic (P.twist v) t

/-- Fathi's growth of intersection numbers on the model. -/
def ModelGrowth : Prop :=
  ∀ (a b : ℕ) (Q : Type) (G : HalfGluing (Fin a) (Fin b) Q) (S : Surface)
    (R : HalfRealization G S) (w : List (Fin a ⊕ Fin b)), (∀ v, v ∈ w) →
    0 < a ∧ 0 < b ∧ GraphConnected G.inter ∧
    ∃ (t : Fin a ⊕ Fin b → S ≃ₜ S) (core : Fin a ⊕ Fin b → Loop S) (ρ : ℝ),
      (∀ v, R.IsShear v (t v)) ∧ R.Carries core ∧ 1 < ρ ∧ PennerRadius G.inter w ρ ∧
      HasGrowthRate (hcomp (w.map t)) core ρ ∧ ∃ v, InterGrowsGe (hcomp (w.map t)) (core v) core ρ

/-- On the model, the growth rate of intersection numbers with the core
curves under a product of shears is the stretch factor of any homotopic pseudo-Anosov map. -/
def ModelInvariance : Prop :=
  ∀ (a b : ℕ) (Q : Type) (G : HalfGluing (Fin a) (Fin b) Q) (S : Surface)
    (R : HalfRealization G S) (t : Fin a ⊕ Fin b → S ≃ₜ S) (core : Fin a ⊕ Fin b → Loop S)
    (w : List (Fin a ⊕ Fin b)) (f : S ≃ₜ S) (lam ρ : ℝ),
    (∀ v, R.IsShear v (t v)) → R.Carries core → (∀ v, v ∈ w) → IsPseudoAnosov f lam →
    Homotopic f (hcomp (w.map t)) → 1 < ρ → PennerRadius G.inter w ρ →
    HasGrowthRate (hcomp (w.map t)) core ρ →
    (∃ v, InterGrowsGe (hcomp (w.map t)) (core v) core ρ) → ρ = lam

end Fried.Contract
