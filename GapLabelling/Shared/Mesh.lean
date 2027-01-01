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

public import GapLabelling.Shared.Basic

@[expose] public section

section
/-!
# A mesh of squares over a rotation system and a cover by three families

Each dart `d` of a rotation system carries a `4 × 4` block of unit squares `(d, i, j)`.
The corner `(0, 0)` of the block is the initial vertex of `d`, `(4, 0)` the midpoint of its
edge, `(4, 4)` the centre of its face and `(0, 4)` the midpoint of the previous edge.

Sides of a square: `0` bottom (`y = 0`), `1` right (`x = 1`), `2` top (`y = 1`),
`3` left (`x = 0`). Corners: `0 = (0,0)`, `1 = (1,0)`, `2 = (1,1)`, `3 = (0,1)`.
The parameter along a side increases with `x` or `y`, from corner `sideLo s` to corner `sideHi s`.
Every gluing joins a side in `{0, 1}` to a side in `{2, 3}` and preserves the parameter.

The mesh is covered by three families of patches: around vertices (`node`), around edge
midpoints (`edge`) and around face centres (`face`). `Kind` lists these and the components
of their intersections.
-/

namespace GapLabelling.Shared

/-- A closed oriented rotation system in which all faces and vertices have finite degree. -/
structure RSys (D : Type) where
  next : D → D
  prev : D → D
  twin : D → D
  next_prev : ∀ d, next (prev d) = d
  prev_next : ∀ d, prev (next d) = d
  twin_twin : ∀ d, twin (twin d) = d
  twin_ne : ∀ d, twin d ≠ d
  next_per : ∀ d, ∃ k, 0 < k ∧ next^[k] d = d
  rot_per : ∀ d, ∃ k, 0 < k ∧ (next ∘ twin)^[k] d = d

/-- A square of the mesh. -/
abbrev Cell (D : Type) : Type := D × Fin 4 × Fin 4

/-- Corner at parameter `0` of a side. -/
def sideLo : Fin 4 → Fin 4 := ![0, 1, 3, 0]

/-- Corner at parameter `1` of a side. -/
def sideHi : Fin 4 → Fin 4 := ![1, 2, 2, 3]

/-- Column offset of a corner. -/
def corX : Fin 4 → ℕ := ![0, 1, 1, 0]

/-- Row offset of a corner. -/
def corY : Fin 4 → ℕ := ![0, 0, 1, 1]

/-- The three covering families. -/
inductive Fam3 : Type
  | node | edge | face
  deriving DecidableEq

/-- The square `(i, j)` lies in the patch around the initial vertex. -/
def inN (i j : Fin 4) : Prop := i.1 < 3 ∧ j.1 < 3
/-- The square `(i, j)` lies in the patch around the face centre. -/
def inF (i j : Fin 4) : Prop := 1 ≤ i.1 ∧ 1 ≤ j.1
/-- The square `(i, j)` lies in the patch around the midpoint of the dart's own edge. -/
def inE (i j : Fin 4) : Prop := 2 ≤ i.1 ∧ j.1 < 2
/-- The square `(i, j)` lies in the patch around the midpoint of the previous edge. -/
def inE' (i j : Fin 4) : Prop := 2 ≤ j.1 ∧ i.1 < 2

instance (i j : Fin 4) : Decidable (inN i j) := inferInstanceAs (Decidable (_ ∧ _))
instance (i j : Fin 4) : Decidable (inF i j) := inferInstanceAs (Decidable (_ ∧ _))
instance (i j : Fin 4) : Decidable (inE i j) := inferInstanceAs (Decidable (_ ∧ _))
instance (i j : Fin 4) : Decidable (inE' i j) := inferInstanceAs (Decidable (_ ∧ _))

/-- The square `(i, j)` lies in a patch of the family. -/
def Fam3.mem : Fam3 → Fin 4 → Fin 4 → Prop
  | .node, i, j => inN i j
  | .edge, i, j => inE i j ∨ inE' i j
  | .face, i, j => inF i j

instance (f : Fam3) (i j : Fin 4) : Decidable (f.mem i j) := by
  cases f <;> unfold Fam3.mem <;> infer_instance

/-- The family owning the grid point `(x, y)`, `x, y ≤ 4`. The cutoff of a family is the
sum of the bilinear hats of the grid points it owns. -/
def owner (x y : ℕ) : Fam3 :=
  if max x y ≤ 2 then .node else if min x y ≤ 1 then .edge else .face

/-- The family owning corner `a` of the square `(i, j)`. -/
def ownerAt (i j a : Fin 4) : Fam3 := owner (i.1 + corX a) (j.1 + corY a)

/-- Kinds of patches: the three families and the components of their intersections. -/
inductive Kind : Type
  | N | E | F | NE | EF | NF | T | U
  deriving DecidableEq

namespace RSys

variable {D : Type} (R : RSys D)

/-- Rotation around the initial vertex. -/
def rot (d : D) : D := R.next (R.twin d)

/-- Inverse rotation. -/
def rotInv (d : D) : D := R.twin (R.prev d)

/-- The square and side glued to side `s` of `c`. -/
def nbr : Cell D → Fin 4 → Cell D × Fin 4
  | (d, i, j), s =>
    if s = 0 then (if j = 0 then ((R.rot d, 0, i), 3) else ((d, i, j - 1), 2))
    else if s = 1 then (if i = 3 then ((R.next d, j, 3), 2) else ((d, i + 1, j), 3))
    else if s = 2 then (if j = 3 then ((R.prev d, 3, i), 1) else ((d, i, j + 1), 0))
    else (if i = 0 then ((R.rotInv d, j, 0), 0) else ((d, i - 1, j), 1))

/-- Membership of the square `c` in the patch of the given kind based at `d`. -/
def Mem : Kind → D → Cell D → Prop
  | .N, d, (e, i, j) => (∃ n, R.rot^[n] d = e) ∧ inN i j
  | .F, d, (e, i, j) => (∃ n, R.next^[n] d = e) ∧ inF i j
  | .E, d, (e, i, j) => ((e = d ∨ e = R.twin d) ∧ inE i j) ∨
      ((e = R.next d ∨ e = R.next (R.twin d)) ∧ inE' i j)
  | .NE, d, (e, i, j) => inN i j ∧ ((e = d ∧ inE i j) ∨ (e = R.rot d ∧ inE' i j))
  | .EF, d, (e, i, j) => inF i j ∧ ((e = d ∧ inE i j) ∨ (e = R.next d ∧ inE' i j))
  | .NF, d, (e, i, j) => e = d ∧ inN i j ∧ inF i j
  | .T, d, (e, i, j) => e = d ∧ inN i j ∧ inF i j ∧ inE i j
  | .U, d, (e, i, j) => e = d ∧ inN i j ∧ inF i j ∧ inE' i j

end RSys

end GapLabelling.Shared
end
