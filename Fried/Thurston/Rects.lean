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

public import Fried.Thurston.Layout
public import Fried.Thurston.Twist
public import Fried.Thurston.CellFlat

/-! A gluing of rectangles whose cylinders all have modulus `r`, presented by rectangles,
and the cellwise affineness of its multitwists. -/

@[expose] public section

namespace Fried.Thurston

open Set Filter Topology
open Fried.Surface (Space succIn cycPerm lab_succIn)

noncomputable section
set_option linter.unusedSectionVars false

theorem div_mem {w x : ℝ} (hw : 0 < w) (hx : x ∈ Icc 0 w) : x / w ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hx.1 hw.le, (div_le_one hw).2 hx.2⟩

theorem mul_mem {w x : ℝ} (hw : 0 < w) (hx : x ∈ Icc (0 : ℝ) 1) : x * w ∈ Icc 0 w :=
  ⟨mul_nonneg hx.1 hw.le, mul_le_of_le_one_left hw.le hx.2⟩

theorem mul_mem' {w x : ℝ} (hw : 0 < w) (hx : x ∈ Ioo (0 : ℝ) 1) : x * w ∈ Ioo 0 w :=
  ⟨mul_pos hx.1 hw, mul_lt_of_lt_one_left hw hx.2⟩

theorem div_mem' {w x : ℝ} (hw : 0 < w) (hx : x ∈ Ioo 0 w) : x / w ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos hx.1 hw, (div_lt_one hw).2 hx.2⟩

variable {A B Q : Type} [Fintype Q] [DecidableEq Q] [DecidableEq A] [DecidableEq B]

/-- Rectangular cells whose cylinders all have circumference `r` times their thickness. -/
structure Rects (G : Gluing A B Q) where
  w : B → ℝ
  h : A → ℝ
  r : ℝ
  key : Q → ℕ
  injR : ∀ q p, G.row q = G.row p → key q = key p → q = p
  injC : ∀ q p, G.col q = G.col p → key q = key p → q = p
  right_eq : ∀ q, G.right q = succIn G.row key q
  up_eq : ∀ q, G.up q = succIn G.col key q
  w_pos : ∀ b, 0 < w b
  h_pos : ∀ a, 0 < h a
  row_circ : ∀ q, total G.row (fun p => w (G.col p)) q = r * h (G.row q)
  col_circ : ∀ q, total G.col (fun p => h (G.row p)) q = r * w (G.col q)

namespace Rects
variable {G : Gluing A B Q} {S : Surface} (T : Rects G) (R : Realization G S)

def W (q : Q) : ℝ := T.w (G.col q)
def H (q : Q) : ℝ := T.h (G.row q)
def ox (q : Q) : ℝ := offs G.row T.key T.W q
def oy (q : Q) : ℝ := offs G.col T.key T.H q

theorem W_pos (q : Q) : 0 < T.W q := T.w_pos _
theorem H_pos (q : Q) : 0 < T.H q := T.h_pos _

def shape : Gluing.Shape A B := Gluing.Shape.rect T.w T.h

theorem valid : Gluing.Shape.Valid G T.shape := fun q => by
  simpa [shape, Gluing.Shape.rect] using mul_pos (T.w_pos (G.col q)) (T.h_pos (G.row q))

theorem coord (q : Q) (p : Plane) : G.coord T.shape q p = (p.1 * T.W q, p.2 * T.H q) := by
  ext <;> simp [Gluing.coord, shape, Gluing.Shape.rect, W, H]


/-- The point of the surface at rectangle coordinates `z`. -/
def pt (q : Q) (z : Plane) : S := R.cell q (z.1 / T.W q, z.2 / T.H q)

theorem pt_coord (q : Q) (p : Plane) : T.pt R q (G.coord T.shape q p) = R.cell q p := by
  rw [coord, pt]
  simp [(T.W_pos q).ne', (T.H_pos q).ne']

theorem coord_div (q : Q) (z : Plane) :
    G.coord T.shape q (z.1 / T.W q, z.2 / T.H q) = z := by
  rw [coord]
  simp [(T.W_pos q).ne', (T.H_pos q).ne']

theorem coord_mem {q : Q} {p : Plane} (hp : p ∈ unitSq) :
    G.coord T.shape q p ∈ Icc 0 (T.W q) ×ˢ Icc 0 (T.H q) := by
  rw [coord]; exact ⟨mul_mem (T.W_pos q) hp.1, mul_mem (T.H_pos q) hp.2⟩

theorem div_mem2 {q : Q} {z : Plane} (hz : z ∈ Icc 0 (T.W q) ×ˢ Icc 0 (T.H q)) :
    (z.1 / T.W q, z.2 / T.H q) ∈ unitSq :=
  ⟨div_mem (T.W_pos q) hz.1, div_mem (T.H_pos q) hz.2⟩

/-- The presentation of a realization by rectangles. -/
def pres : Pres Q A B S where
  row := G.row
  col := G.col
  W := T.W
  H := T.H
  ox := T.ox
  oy := T.oy
  r := T.r
  right := G.right
  up := G.up
  pt := T.pt R
  W_pos := T.W_pos
  H_pos := T.H_pos
  ox_nonneg := offs_nonneg T.W_pos
  oy_nonneg := offs_nonneg T.H_pos
  ox_le q := T.row_circ q ▸ offs_le T.W_pos q
  oy_le q := T.col_circ q ▸ offs_le T.H_pos q
  H_eq q p e := by rw [H, H, e]
  W_eq q p e := by rw [W, W, e]
  cover_x q t h0 h1 := offs_cover T.injR q h0 ((T.row_circ q).symm ▸ h1)
  cover_y q t h0 h1 := offs_cover T.injC q h0 ((T.col_circ q).symm ▸ h1)
  agree_x q p s t y hl hs ht hy he := by
    refine offs_agree T.injR T.W_pos (fun q s => T.pt R q (s, y)) q (fun a ha => ?_) hl hs ht
      ((T.row_circ q).symm ▸ he)
    simp only [pt, div_self (T.W_pos a).ne', zero_div]
    rw [← T.right_eq]; unfold H; rw [Fried.Surface.row_right G, ha]
    exact (compat_cell R).right a _ (div_mem (T.H_pos q) hy)
  agree_y q p s t x hl hs ht hx he := by
    refine offs_agree T.injC T.H_pos (fun q s => T.pt R q (x, s)) q (fun a ha => ?_) hl hs ht
      ((T.col_circ q).symm ▸ he)
    simp only [pt, div_self (T.H_pos a).ne', zero_div]
    rw [← T.up_eq]; unfold W; rw [Fried.Surface.col_up G, ha]
    exact (compat_cell R).up a _ (div_mem (T.W_pos q) hx)
  cont q := (R.continuousOn q).comp (by fun_prop) fun _ hz => T.div_mem2 hz
  surj x := by
    obtain ⟨q, p, hp, rfl⟩ := R.surj x
    exact ⟨q, _, T.coord_mem hp, T.pt_coord R q p⟩
  row_right := Fried.Surface.row_right G
  col_up := Fried.Surface.col_up G
  ox_right q := by
    rw [T.right_eq]
    obtain ⟨n, hn⟩ := offs_succ (L := T.W) T.injR q
    exact ⟨n, (T.row_circ q) ▸ hn⟩
  oy_up q := by
    rw [T.up_eq]
    obtain ⟨n, hn⟩ := offs_succ (L := T.H) T.injC q
    exact ⟨n, (T.col_circ q) ▸ hn⟩
  gen g hr hu q z p z' hz hz' e := by
    have hc : Space.Compat G fun q p => g q (G.coord T.shape q p) := by
      constructor
      · intro a y hy
        simp only [coord, one_mul, zero_mul]
        rw [show T.H (G.right a) = T.H a by rw [H, H, Fried.Surface.row_right G]]
        exact hr a _ (mul_mem (T.H_pos a) hy)
      · intro a x hx
        simp only [coord, one_mul, zero_mul]
        rw [show T.W (G.up a) = T.W a by rw [W, W, Fried.Surface.col_up G]]
        exact hu a _ (mul_mem (T.W_pos a) hx)
    have := hc.eqvGen ((R.eq_iff q p _ (T.div_mem2 hz) _ (T.div_mem2 hz')).1 e)
    simpa only [coord_div] using this

end Rects
end
end Fried.Thurston
