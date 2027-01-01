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

public import GapLabelling.Shared.Model

@[expose] public section

section
/-!
# Combinatorial properties of a patch of glued squares

`Good nb P` collects everything about the gluing of the squares of `P` that is used to prove
`Sq.Exact`. The statement `PatchesGood` says that every patch of the mesh is good.
-/

namespace GapLabelling.Sobolev

open GapLabelling.Shared

/-- Orientation sign of a side: `+1` on sides `0, 1` and `-1` on sides `2, 3`. -/
def sgn (s : Fin 4) : ℂ := if s.1 < 2 then 1 else -1

section
variable {C : Type} (nb : Nbr C) (P : Finset C)

/-- Corner values that agree across every interior side of `P`. -/
def VMatch (v : C → Fin 4 → ℂ) : Prop :=
  ∀ c ∈ P, ∀ s, (nb c s).1 ∈ P →
    v c (sideLo s) = v (nb c s).1 (sideLo (nb c s).2) ∧
    v c (sideHi s) = v (nb c s).1 (sideHi (nb c s).2)

/-- Corner values that agree across interior sides and vanish on boundary sides. -/
def VMatch0 (v : C → Fin 4 → ℂ) : Prop :=
  VMatch nb P v ∧ ∀ c ∈ P, ∀ s, (nb c s).1 ∉ P → v c (sideLo s) = 0 ∧ v c (sideHi s) = 0

/-- The circulation form pairing jumps `κ` across sides with corner values `v`. -/
def circ (κ v : C → Fin 4 → ℂ) : ℂ :=
  ∑ c ∈ P, ∑ s, sgn s * κ c s * (v c (sideHi s) - v c (sideLo s))

/-- The combinatorial hypotheses on a patch. -/
structure Good : Prop where
  /-- Gluing is an involution. -/
  inv : ∀ c ∈ P, ∀ s, (nb c s).1 ∈ P → nb (nb c s).1 (nb c s).2 = (c, s)
  /-- Every gluing joins a side in `{0, 1}` to a side in `{2, 3}`. -/
  orient : ∀ c ∈ P, ∀ s, (nb c s).1 ∈ P → (s.1 < 2 ↔ ¬ (nb c s).2.1 < 2)
  /-- The dual graph is connected. -/
  conn : ∀ z : C → ℂ, (∀ c ∈ P, ∀ s, (nb c s).1 ∈ P → z c = z (nb c s).1) →
    ∀ c ∈ P, ∀ c' ∈ P, z c = z c'
  /-- Every square is joined to the boundary. -/
  bdry : ∀ Q : C → Prop, (∀ c ∈ P, ∀ s, (nb c s).1 ∉ P → Q c) →
    (∀ c ∈ P, ∀ s, (nb c s).1 ∈ P → Q c → Q (nb c s).1) → ∀ c ∈ P, Q c
  /-- Antisymmetric jumps with vanishing circulation around interior vertices are
  differences of constants on squares. -/
  flat : ∀ κ : C → Fin 4 → ℂ,
    (∀ c ∈ P, ∀ s, (nb c s).1 ∈ P → κ (nb c s).1 (nb c s).2 = -κ c s) →
    (∀ v, VMatch0 nb P v → circ P κ v = 0) →
    ∃ z : C → ℂ, ∀ c ∈ P, ∀ s, (nb c s).1 ∈ P → κ c s = z c - z (nb c s).1

end

/-- Every patch of the mesh is good. -/
def PatchesGood : Prop :=
  ∀ (D : Type) (R : RSys D) (k : Kind) (d : D) (P : Finset (Cell D)),
    (∀ c, c ∈ P ↔ R.Mem k d c) → Good R.nbr P

end GapLabelling.Sobolev
end
