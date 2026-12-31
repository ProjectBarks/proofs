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

public import Fried.Defs.Statements
public import Fried.Full.Base
public import Fried.Anosov.Cells

/-! Shared geometric vocabulary. The surface is the `4m`-fold cyclic quotient of an infinite
cyclic cover, its cells are parallelograms shaped by eigenvectors, and its map is one step of
staggered re-cuttings followed by a shift of one deck. Comments call this surface the fibre. -/

@[expose] public section


namespace Fried.Full

open Finset

noncomputable section

namespace Datum
variable (d : Datum)

/-- The rectangles of `S`, one for each crossing: `((i, j, l), c)`. -/
abbrev Cell : Type := Σ t : {t : Term // t.2.2 ∈ d.D}, Fin (d.n t.1.1 t.1.2.1 t.1.2.2)

variable {d}

def Cell.i (c : d.Cell) : Bool := c.1.1.1
def Cell.j (c : d.Cell) : Bool := c.1.1.2.1
def Cell.l (c : d.Cell) : ℤ := c.1.1.2.2

end Datum

/-! ### The infinite cover -/

/-- A cylinder of the infinite cover: `(i, q)` is `a_{i,q}` or `b_{i,q}`. -/
abbrev CCyl := Bool × ℤ

/-- The rectangle `c` at deck `q` of the infinite cover. -/
abbrev CTile (d : Datum) := d.Cell × ℤ

/-- The horizontal cylinder `a_{i,q+l}` of a rectangle of the cover. -/
def CTile.row {d : Datum} (t : CTile d) : CCyl := (t.1.i, t.2 + t.1.l)
/-- The vertical cylinder `b_{j,q}` of a rectangle of the cover. -/
def CTile.col {d : Datum} (t : CTile d) : CCyl := (t.1.j, t.2)

/-- Sides of the parallelograms on the infinite cover. -/
abbrev CoverShape := Gluing.Shape CCyl CCyl

/-- The holonomy of the core of `a_{i,r}`: the sum of the bottom sides of its cells. -/
def rowHol (d : Datum) (σ : CoverShape) (a : CCyl) : Plane :=
  ∑ j : Bool, ∑ l ∈ d.D, (d.n a.1 j l : ℝ) • σ.ex (j, a.2 - l)

/-- The holonomy of the core of `b_{j,q}`: the sum of the left sides of its cells. -/
def colHol (d : Datum) (σ : CoverShape) (b : CCyl) : Plane :=
  ∑ i : Bool, ∑ l ∈ d.D, (d.n i b.1 l : ℝ) • σ.ey (i, b.2 + l)

/-- Every cell of the cover has positive orientation. -/
def CoverShape.Valid (d : Datum) (σ : CoverShape) : Prop :=
  ∀ i j, ∀ l ∈ d.D, ∀ q : ℤ,
    0 < (σ.ex (j, q)).1 * (σ.ey (i, q + l)).2 - (σ.ex (j, q)).2 * (σ.ey (i, q + l)).1

/-- `σ` is periodic in the deck with period `4m`. -/
def CoverShape.Periodic (m : ℕ) (σ : CoverShape) : Prop :=
  ∀ v : CCyl, σ.ex (v.1, v.2 + 4 * m) = σ.ex v ∧ σ.ey (v.1, v.2 + 4 * m) = σ.ey v

/-- The three shapes of Proposition 5.1 on the cover: twists about some columns (`σ₀ → σ₁`), then about
some rows (`σ₁ → σ₂`), after which the cell one deck up has the shape of the original cell
scaled by `diag(1/x, x)`. -/
structure Step (d : Datum) (m : ℕ) (x : ℝ) where
  σ₀ : CoverShape
  σ₁ : CoverShape
  σ₂ : CoverShape
  valid₀ : σ₀.Valid d
  valid₁ : σ₁.Valid d
  valid₂ : σ₂.Valid d
  per₀ : σ₀.Periodic m
  per₁ : σ₁.Periodic m
  per₂ : σ₂.Periodic m
  ey₁ : σ₁.ey = σ₀.ey
  ex₁ : ∀ b, ∃ k : ℤ, σ₁.ex b = σ₀.ex b + (k : ℝ) • colHol d σ₀ b
  ex₂ : σ₂.ex = σ₁.ex
  ey₂ : ∀ a, ∃ k : ℤ, σ₂.ey a = σ₁.ey a + (k : ℝ) • rowHol d σ₁ a
  ex_shift : ∀ v : CCyl, act (stretch x) (σ₂.ex (v.1, v.2 + 1)) = σ₀.ex v
  ey_shift : ∀ v : CCyl, act (stretch x) (σ₂.ey (v.1, v.2 + 1)) = σ₀.ey v

/-! ### The fibre -/

/-- A cylinder of the fibre. -/
abbrev Cyl (m : ℕ) := Bool × ZMod (4 * m)

/-- A rectangle of the fibre. -/
abbrev Tile (d : Datum) (m : ℕ) := d.Cell × ZMod (4 * m)

def Tile.row {d : Datum} {m : ℕ} (t : Tile d m) : Cyl m := (t.1.i, t.2 + (t.1.l : ZMod (4 * m)))
def Tile.col {d : Datum} {m : ℕ} (t : Tile d m) : Cyl m := (t.1.j, t.2)
/-- The deck shift. -/
def Tile.shift {d : Datum} {m : ℕ} (t : Tile d m) : Tile d m := (t.1, t.2 + 1)

/-- The shape induced on the fibre. -/
def CoverShape.descend (m : ℕ) (σ : CoverShape) : Gluing.Shape (Cyl m) (Cyl m) :=
  ⟨fun b => σ.ex (b.1, (b.2.val : ℤ)), fun a => σ.ey (a.1, (a.2.val : ℤ))⟩

/-- The topological surface of the fibre with its deck shift. -/
structure FibreModel (d : Datum) (m : ℕ) where
  S : Surface
  genus : GenusAtLeastTwo S
  G : Gluing (Cyl m) (Cyl m) (Tile d m)
  row_eq : ∀ t, G.row t = t.row
  col_eq : ∀ t, G.col t = t.col
  R : Realization G S
  τ : S ≃ₜ S
  τ_cells : R.IsCellPerm Tile.shift τ

/-! ### Re-cutting on a finite gluing -/

section Recut
variable {A B Q : Type} (G : Gluing A B Q)

/-- The sum of the bottom sides along row `a`. -/
def rowTotal [Fintype B] (σ : Gluing.Shape A B) (a : A) : Plane :=
  ∑ b, (G.inter a b : ℝ) • σ.ex b

/-- The sum of the left sides along column `b`. -/
def colTotal [Fintype A] (σ : Gluing.Shape A B) (b : B) : Plane :=
  ∑ a, (G.inter a b : ℝ) • σ.ey a

/-- `σ'` arises from `σ` by `k b` twists about each column `b`. -/
def ColTwist [Fintype A] (σ σ' : Gluing.Shape A B) (k : B → ℤ) : Prop :=
  σ'.ey = σ.ey ∧ ∀ b, σ'.ex b = σ.ex b + (k b : ℝ) • colTotal G σ b

/-- `σ'` arises from `σ` by `k a` twists about each row `a`. -/
def RowTwist [Fintype B] (σ σ' : Gluing.Shape A B) (k : A → ℤ) : Prop :=
  σ'.ex = σ.ex ∧ ∀ a, σ'.ey a = σ.ey a + (k a : ℝ) • rowTotal G σ a

end Recut

end

end Fried.Full
