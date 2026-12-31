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

public import Fried.Geometry

/-! The interface between the two halves of the proof of `StretchLeGrowth`: a decomposition of
a flat structure into finitely many embedded axis-parallel rectangles. the modules in
`Fried.Stretch` build one; modules in `Fried.Final` derive `FlatGrowth` from it. -/

@[expose] public section

namespace Fried.Final

open Set Filter Topology

/-- The closed rectangle `[0, w.1] × [0, w.2]`. -/
def rect (w : Plane) : Set Plane := Icc 0 w.1 ×ˢ Icc 0 w.2

/-- The open rectangle `(0, w.1) × (0, w.2)`. -/
def orect (w : Plane) : Set Plane := Ioo 0 w.1 ×ˢ Ioo 0 w.2

/-- `p` is a corner of `rect w`. -/
def IsCorner (w p : Plane) : Prop := (p.1 = 0 ∨ p.1 = w.1) ∧ (p.2 = 0 ∨ p.2 = w.2)

/-- A decomposition of `S` into finitely many embedded rectangles, axis-parallel for `F`.
Tile `i` is the image of `rect (sz i)` under `g i`. T-junctions are allowed. -/
structure Tiling {S : Surface} (F : FlatStructure S) (ι : Type) where
  finite : Finite ι
  sz : ι → Plane
  pos : ∀ i, 0 < (sz i).1 ∧ 0 < (sz i).2
  g : ι → Plane → S
  cont : ∀ i, ContinuousOn (g i) (rect (sz i))
  inj : ∀ i, InjOn (g i) (rect (sz i))
  cover : ∀ x : S, ∃ i, ∃ p ∈ rect (sz i), g i p = x
  /-- The interior of a tile meets no other tile. -/
  disj : ∀ i j, ∀ p ∈ orect (sz i), ∀ q ∈ rect (sz j), g i p = g j q → i = j
  /-- Cone points occur only at corners. -/
  sing : ∀ i, ∀ p ∈ rect (sz i), g i p ∈ F.sing → IsCorner (sz i) p
  /-- Away from cone points, `g i` is `±id + t` in some flat chart. -/
  flat : ∀ i, ∀ p ∈ rect (sz i), g i p ∉ F.sing → ∃ c ∈ F.atlas, g i p ∈ c.source ∧
    ∃ (ε : ℝ) (t : Plane), (ε = 1 ∨ ε = -1) ∧
      ∀ᶠ q in 𝓝[rect (sz i)] p, c (g i q) = ε • q + t
  /-- Every cone point lies in at least three tiles. This excludes bigons. -/
  three : ∀ s ∈ F.sing, ∃ i j k : ι, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    s ∈ g i '' rect (sz i) ∧ s ∈ g j '' rect (sz j) ∧ s ∈ g k '' rect (sz k)

/-- Every flat structure carrying a pseudo-Anosov map has a tiling. -/
def HasTiling : Prop :=
  ∀ (S : Surface) (F : FlatStructure S) (f : S ≃ₜ S) (lam : ℝ), 1 < lam →
    F.IsAffine f (stretch lam) → ∃ ι : Type, Nonempty (Tiling F ι)

end Fried.Final
