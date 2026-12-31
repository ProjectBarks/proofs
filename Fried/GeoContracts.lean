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
public import Fried.Geometry

/-! The shared model of a surface glued from rectangles, one per crossing, and the statements
proved about it. -/

@[expose] public section


namespace Fried

open Set Filter Topology

noncomputable section

/-! ### Combinatorial gluing by translations -/

/-- One cell per crossing. The right side of `q` is glued to the left side of `right q`, the
top side of `q` to the bottom side of `up q`, by translations. Cycles of `right` are the rows
(curves of `A`), cycles of `up` the columns (curves of `B`). -/
structure Gluing (A B Q : Type) where
  finite : Finite Q
  row : Q → A
  col : Q → B
  right : Equiv.Perm Q
  up : Equiv.Perm Q
  sameCycle_right : ∀ q q', right.SameCycle q q' ↔ row q = row q'
  sameCycle_up : ∀ q q', up.SameCycle q q' ↔ col q = col q'
  row_surj : Function.Surjective row
  col_surj : Function.Surjective col
  nonempty : Nonempty Q
  connected : ∀ q q', Relation.ReflTransGen (fun x y => right x = y ∨ up x = y) q q'


/-- The closed unit square. -/
def unitSq : Set Plane := Icc 0 1 ×ˢ Icc 0 1

/-- The open unit square. -/
def openSq : Set Plane := Ioo 0 1 ×ˢ Ioo 0 1

namespace Gluing
variable {A B Q : Type} (G : Gluing A B Q)

/-- The number of crossings. -/
noncomputable def inter : Matrix A B ℕ := fun a b => Nat.card {q // G.row q = a ∧ G.col q = b}

/-- The curve of `A ⊕ B` through cell `q` in the given direction. -/
def label (v : A ⊕ B) (q : Q) : Prop := match v with
  | .inl a => G.row q = a
  | .inr b => G.col q = b

/-- The number of cells on curve `v`. -/
noncomputable def len (v : A ⊕ B) : ℕ := Nat.card {q // G.label v q}

/-- The generating identifications of boundary points. -/
inductive Glue : Q × Plane → Q × Plane → Prop
  | right (q : Q) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : Glue (q, (1, y)) (G.right q, (0, y))
  | up (q : Q) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : Glue (q, (x, 1)) (G.up q, (x, 0))

/-- Flat shapes of the cells: cell `q` is the parallelogram spanned by `ex (col q)` (its bottom
side) and `ey (row q)` (its left side). Rectangles have `ex b = (w b, 0)`, `ey a = (0, h a)`. -/
structure Shape (A B : Type) where
  ex : B → Plane
  ey : A → Plane

/-- Rectangles of widths `w` and heights `h`. -/
def Shape.rect (w : B → ℝ) (h : A → ℝ) : Shape A B := ⟨fun b => (w b, 0), fun a => (0, h a)⟩

/-- Every cell has positive orientation. -/
def Shape.Valid (σ : Shape A B) : Prop :=
  ∀ q, 0 < (σ.ex (G.col q)).1 * (σ.ey (G.row q)).2 - (σ.ex (G.col q)).2 * (σ.ey (G.row q)).1

/-- Flat coordinates inside cell `q`. -/
def coord (σ : Shape A B) (q : Q) (p : Plane) : Plane := p.1 • σ.ex (G.col q) + p.2 • σ.ey (G.row q)

end Gluing

/-- A realization of the gluing `G` as the surface `S`. -/
structure Realization {A B Q : Type} (G : Gluing A B Q) (S : Surface) where
  cell : Q → Plane → S
  continuousOn : ∀ q, ContinuousOn (cell q) unitSq
  surj : ∀ x, ∃ q, ∃ p ∈ unitSq, cell q p = x
  eq_iff : ∀ q q', ∀ p ∈ unitSq, ∀ p' ∈ unitSq,
    cell q p = cell q' p' ↔ Relation.EqvGen G.Glue (q, p) (q', p')
  oriented : ∀ q, S.PositiveAt (cell q) openSq (1 / 2, 1 / 2)

namespace Realization
variable {A B Q : Type} {G : Gluing A B Q} {S : Surface} (R : Realization G S)

/-- The core curve of row `a` or column `b`, as a set. -/
def coreSet : A ⊕ B → Set S
  | .inl a => ⋃ q ∈ {q | G.row q = a}, R.cell q '' (Icc 0 1 ×ˢ {1 / 2})
  | .inr b => ⋃ q ∈ {q | G.col q = b}, R.cell q '' ({1 / 2} ×ˢ Icc 0 1)

/-- The vertices. -/
def vertices : Set S := {x | ∃ q, R.cell q (0, 0) = x}

/-- Point at position `s` (in cell units, `s ≥ 0`) along the row of `q`, at height `y`. -/
noncomputable def rowPt (q : Q) (s y : ℝ) : S := R.cell ((G.right)^[⌊s⌋₊] q) (Int.fract s, y)

/-- Point at position `s` (in cell units, `s ≥ 0`) along the column of `q`, at abscissa `x`. -/
noncomputable def colPt (q : Q) (x s : ℝ) : S := R.cell ((G.up)^[⌊s⌋₊] q) (x, Int.fract s)

/-- Fathi's twist on the whole cylinder of `v`: the positive shear `(s, y) ↦ (s + n y, y)` for a
row, the negative shear `(x, s) ↦ (x, s + n x)` for a column, `n` the number of cells. -/
def IsShear (v : A ⊕ B) (f : S ≃ₜ S) : Prop :=
  let n : ℝ := G.len v
  (∀ q, G.label v q → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    match v with
    | .inl _ => f (R.rowPt q s t) = R.rowPt q (s + n * t) t
    | .inr _ => f (R.colPt q t s) = R.colPt q t (s + n * t)) ∧
  ∀ q, ¬ G.label v q → ∀ p ∈ unitSq, f (R.cell q p) = R.cell q p

/-- `P` is the pair of core curves. -/
def Carries (P : FillingPair S A B) : Prop := ∀ v, range (P.curve v) = R.coreSet v

/-- `f` carries cell `q` onto cell `π q` by the identity in cell coordinates. -/
def IsCellPerm (π : Q → Q) (f : S ≃ₜ S) : Prop := ∀ q, ∀ p ∈ unitSq, f (R.cell q p) = R.cell (π q) p

/-- `F` is the flat structure of the shaped cells, read through the linear map `L`. -/
def IsFlatOf (σ : Gluing.Shape A B) (L : Mat2) (F : FlatStructure S) : Prop :=
  F.sing ⊆ R.vertices ∧ ∀ q, ∀ p ∈ openSq, ∃ c ∈ F.atlas, R.cell q p ∈ c.source ∧
    ∃ t : Plane, ∀ᶠ p' in 𝓝 p, c (R.cell q p') = act L (G.coord σ q p') + t

/-- `f` is affine with derivative `M` in the shaped cells, wherever source and image are
interior to cells. -/
def IsAffineOn (σ : Gluing.Shape A B) (f : S ≃ₜ S) (M : Mat2) : Prop :=
  ∀ q q', ∀ p ∈ openSq, ∀ r ∈ openSq, f (R.cell q p) = R.cell q' r →
    ∃ t : Plane, G.coord σ q' r = act M (G.coord σ q p) + t ∧
      ∀ᶠ p' in 𝓝 p, ∃ r' ∈ openSq, f (R.cell q p') = R.cell q' r' ∧
        G.coord σ q' r' = act M (G.coord σ q p') + t

end Realization

end

end Fried

namespace Fried.Contract

/-- Every connected gluing is realized by a surface. -/
def Realize : Prop :=
  ∀ (A B Q : Type) (G : Gluing A B Q), ∃ S : Surface, Nonempty (Realization G S)

/-- Lemma 4.7: shaped cells carry a translation structure, read
through any `L` of positive determinant, in which cellwise affine maps are affine. -/
def CellFlat : Prop :=
  ∀ (A B Q : Type) (G : Gluing A B Q) (S : Surface) (R : Realization G S)
    (σ : Gluing.Shape A B) (L L' : Mat2), Gluing.Shape.Valid G σ → 0 < L.det → L * L' = 1 →
    ∃ F : FlatStructure S, F.IsTranslation ∧ R.IsFlatOf σ L F ∧
      ∀ (f : S ≃ₜ S) (M : Mat2), R.IsAffineOn σ f M → F.IsAffine f (L * M * L')

end Fried.Contract
