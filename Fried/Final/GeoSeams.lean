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

public import Fried.Final.Grid
public import Fried.Final.Tiling

/-! The seams of a tiling. Coordinates of seams are those of the tiling with the axes swapped,
so that axis `true` is the horizontal direction of `F`. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Final

open Set

noncomputable section

/-- The coordinate of side `s` of an interval `[0, l]`. -/
def sc (l : ℝ) (s : Bool) : ℝ := if s then l else 0

/-- The point at `t` along side `σ`. -/
def spt {ι : Type} (len : ι → Bool → ℝ) (σ : Side ι) (t : ℝ) : Plane :=
  mk2 σ.2.1 (sc (len σ.1 σ.2.1) σ.2.2) t

namespace Seams
variable {ι E : Type} [Fintype E] (Z : Seams ι E)

/-- The point at `t` along piece `e`. -/
def pt (e : E) (t : ℝ) : Plane := spt Z.len (Z.side e) t

/-- The matching coordinate on the mate of `e`. -/
def cm (e : E) (t : ℝ) : ℝ :=
  if Z.fl e then Z.hi (Z.mt e) - (t - Z.lo e) else Z.lo (Z.mt e) + (t - Z.lo e)

/-- The coordinate of the end `b` of `e`. -/
def en (e : E) (b : Bool) : ℝ := if b then Z.hi e else Z.lo e

end Seams

variable {S : Surface} {F : FlatStructure S} {ι : Type}

namespace Tiling
variable (T : Tiling F ι)

/-- Size of tile `i` along seam axis `d`. -/
def len (i : ι) (d : Bool) : ℝ := co (!d) (T.sz i)

/-- Tile `i` in seam coordinates. -/
def gp (i : ι) (p : Plane) : S := T.g i p.swap

/-- The rectangle of tile `i` in seam coordinates. -/
def box (i : ι) : Set Plane := rect (T.sz i).swap

end Tiling

/-- The seams of the tiling `T`. -/
structure GeoSeams (T : Tiling F ι) (E : Type) [Fintype E] where
  Z : Seams ι E
  len_eq : Z.len = T.len
  noBigon : Z.NoBigon
  lo_nonneg : ∀ e, 0 ≤ Z.lo e
  hi_le : ∀ e, Z.hi e ≤ Z.len (Z.side e).1 (!(Z.side e).2.1)
  /-- The pieces cover every side. -/
  covers : ∀ σ : Side ι, ∀ t ∈ Icc 0 (Z.len σ.1 (!σ.2.1)),
    ∃ e, Z.side e = σ ∧ t ∈ Icc (Z.lo e) (Z.hi e)
  /-- Mated pieces are glued. -/
  glue : ∀ e, ∀ t ∈ Icc (Z.lo e) (Z.hi e),
    T.gp (Z.side e).1 (Z.pt e t) = T.gp (Z.side (Z.mt e)).1 (Z.pt (Z.mt e) (Z.cm e t))
  /-- An interior point of a piece lies in its two tiles only. -/
  only : ∀ e, ∀ t ∈ Ioo (Z.lo e) (Z.hi e), ∀ k, ∀ q ∈ T.box k,
    T.gp k q = T.gp (Z.side e).1 (Z.pt e t) → k = (Z.side e).1 ∨ k = (Z.side (Z.mt e)).1

end
end Fried.Final
