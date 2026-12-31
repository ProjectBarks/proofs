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

public import Fried.Thurston.Frame

/-! Flat charts off the vertices for cells shaped as parallelograms. -/

@[expose] public section


namespace Fried.Thurston

open Set Filter Topology
open Fried.Surface (Space Param mem_unitSq mem_openSq row_right col_up row_left col_down)

noncomputable section

/-- Parallelogram shapes of the cells, with matching sides. -/
structure Geom {A B Q : Type} (G : Gluing A B Q) where
  ex : Q → Plane
  ey : Q → Plane
  ey_right : ∀ q, ey (G.right q) = ey q
  ex_up : ∀ q, ex (G.up q) = ex q
  pos : ∀ q, 0 < crs (ex q) (ey q)

variable {A B Q : Type} {G : Gluing A B Q} {S : Surface}

/-- The geometry of a shape read through `L`. -/
def Geom.of (σ : Gluing.Shape A B) (hσ : Gluing.Shape.Valid G σ) (L : Mat2) (hL : 0 < L.det) :
    Geom G where
  ex q := act L (σ.ex (G.col q))
  ey q := act L (σ.ey (G.row q))
  ey_right q := by rw [row_right]
  ex_up q := by rw [col_up]
  pos q := by rw [crs_act]; exact mul_pos hL (hσ q)

theorem Geom.of_coord (σ : Gluing.Shape A B) (hσ : Gluing.Shape.Valid G σ) (L : Mat2)
    (hL : 0 < L.det) (q : Q) (p : Plane) :
    comb2 ((Geom.of σ hσ L hL).ex q) ((Geom.of σ hσ L hL).ey q) p = act L (G.coord σ q p) := by
  simp [Geom.of, comb2, Gluing.coord, act_add, act_smul]

namespace Geom
variable (Γ : Geom G) (R : Realization G S)

def co (q : Q) : Plane → Plane := comb2 (Γ.ex q) (Γ.ey q)
def inv (q : Q) : Plane → Plane := crd (Γ.ex q) (Γ.ey q)

theorem ne (q : Q) : crs (Γ.ex q) (Γ.ey q) ≠ 0 := (Γ.pos q).ne'
@[simp] theorem inv_co (q : Q) (p : Plane) : Γ.inv q (Γ.co q p) = p := crd_comb (Γ.ne q) p
@[simp] theorem co_inv (q : Q) (w : Plane) : Γ.co q (Γ.inv q w) = w := comb_crd (Γ.ne q) w
theorem continuous_co (q : Q) : Continuous (Γ.co q) := continuous_comb _ _
theorem continuous_inv (q : Q) : Continuous (Γ.inv q) := continuous_crd _ _
theorem co_inj (q : Q) : Function.Injective (Γ.co q) := comb_inj (Γ.ne q)

theorem crs_right (q : Q) : 0 < crs (Γ.ex (G.right q)) (Γ.ey q) := by
  rw [← Γ.ey_right]; exact Γ.pos _
theorem crs_up (q : Q) : crs (Γ.ey (G.up q)) (Γ.ex q) < 0 := by
  have := Γ.pos (G.up q); rw [Γ.ex_up] at this; unfold crs at *; linarith
theorem crs_swap (q : Q) : crs (Γ.ey q) (Γ.ex q) < 0 := by
  have := Γ.pos q; unfold crs at *; linarith

/-- The map from window coordinates to flat coordinates. -/
def warp (q : Q) (i : Fin 3) : Plane ≃ₜ Plane :=
  if i = 2 then (Homeomorph.prodComm ℝ ℝ).trans
    (bendH (Γ.crs_swap q).ne (mul_pos_of_neg_of_neg (Γ.crs_swap q) (Γ.crs_up q)))
  else bendH (Γ.ne q) (mul_pos (Γ.pos q) (Γ.crs_right q))

/-- Flat offset of a piece. -/
def shift (q : Q) (k : Fin 3) : Plane := Γ.co q (Space.piece G q k).2

theorem warp_piece (q : Q) {i : Fin 3} (k : Fin 3) {p : Plane} (hp : p ∈ Space.winU i)
    (hk : p - (Space.piece G q k).2 ∈ unitSq) :
    Γ.warp q i p = Γ.co (Space.piece G q k).1 (p - (Space.piece G q k).2) + Γ.shift q k := by
  obtain ⟨x, y⟩ := p
  have hb := Space.winU_bounds hp
  have hwin : (i = 2 → x < 1) ∧ (i ≠ 2 → y < 1) := by
    rcases Space.fin3 i with rfl | rfl | rfl <;> simp [Space.winU, Space.off] at hp ⊢ <;>
      linarith [hp.1.2, hp.2.2]
  rcases Space.fin3 k with rfl | rfl | rfl <;>
    simp only [Space.piece0, Space.piece1, Space.piece2, sub_zero, Prod.mk_sub_mk,
      mem_unitSq] at hk ⊢
  · unfold shift warp
    split_ifs with h
    · show bend _ _ _ (y, x) = _
      rw [bend_left _ _ _ (p := (y, x)) hk.2.2]
      ext <;> simp [co, comb2] <;> ring
    · show bend _ _ _ (x, y) = _
      rw [bend_left _ _ _ (p := (x, y)) hk.1.2]
      ext <;> simp [co, comb2]
  · have hi : i ≠ 2 := fun h => by have := hwin.1 h; linarith [hk.1.1]
    simp only [shift, warp, hi, ↓reduceIte]
    show bend _ _ _ (x, y) = _
    rw [bend_right _ _ _ (p := (x, y)) (by simp; linarith [hk.1.1])]
    ext <;> simp [co, comb2, Γ.ey_right] <;> ring
  · have hi : i = 2 := by by_contra h; have := hwin.2 h; linarith [hk.2.1]
    simp only [shift, warp, hi, ↓reduceIte]
    show bend _ _ _ (y, x) = _
    rw [bend_right _ _ _ (p := (y, x)) (by simp; linarith [hk.2.1])]
    ext <;> simp [co, comb2, Γ.ex_up] <;> ring

/-- The flat chart of window `i` at cell `q`. -/
def chart (q : Q) (i : Fin 3) : Chart S :=
  ((bridge R).symm.transOpenPartialHomeomorph (Space.chart G q i)).transHomeomorph (Γ.warp q i)

def atlas : Set (Chart S) := {c | ∃ q i, c = Γ.chart R q i}

theorem chart_symm (q : Q) (i : Fin 3) (w : Plane) :
    (Γ.chart R q i).symm w = bridge R (Space.dev G q ((Γ.warp q i).symm w)) := rfl

theorem mem_target {q : Q} {i : Fin 3} {w : Plane} :
    w ∈ (Γ.chart R q i).target ↔ (Γ.warp q i).symm w ∈ Space.winU i := Iff.rfl

/-- Points of a chart, read in the cells. -/
theorem chart_symm_eq {q r : Q} {i : Fin 3} {w z : Plane} (hw : w ∈ (Γ.chart R q i).target)
    (hz : z ∈ unitSq) (h : (Γ.chart R q i).symm w = R.cell r z) :
    ∃ k, (Space.piece G q k).1 = r ∧ w = Γ.co r z + Γ.shift q k := by
  rw [chart_symm, ← bridge_pt R r hz] at h
  obtain ⟨k, rfl, rfl⟩ := (Space.dev_eq_iff q hw hz).1 ((bridge R).injective h)
  exact ⟨k, rfl, ((Γ.warp q i).apply_symm_apply w).symm.trans (Γ.warp_piece q k hw hz)⟩


theorem chart_apply {q : Q} {i : Fin 3} {p : Plane} (hp : p ∈ Space.winU i) :
    Γ.chart R q i (bridge R (Space.dev G q p)) = Γ.warp q i p := by
  show Γ.warp q i (Space.chart G q i ((bridge R).symm (bridge R (Space.dev G q p)))) = _
  rw [Homeomorph.symm_apply_apply, Space.chart_dev q hp]

theorem mem_source {q : Q} {i : Fin 3} {x : S} :
    x ∈ (Γ.chart R q i).source ↔ (bridge R).symm x ∈ (Space.chart G q i).source := Iff.rfl

theorem cell_mem_chart (q : Q) {p : Plane} (hp : p ∈ openSq) :
    R.cell q p ∈ (Γ.chart R q 0).source := by
  rw [mem_source, ← bridge_pt R q (openSq_sub hp), Homeomorph.symm_apply_apply]
  exact Space.pt_mem_chart q hp

theorem chart_cell (q : Q) {p : Plane} (hp : p ∈ openSq) :
    Γ.chart R q 0 (R.cell q p) = Γ.co q p := by
  have hw : p ∈ Space.winU 0 := Space.winU_zero.symm ▸ hp
  rw [← bridge_pt R q (openSq_sub hp), ← Space.dev_self q (openSq_sub hp), Γ.chart_apply R hw,
    Γ.warp_piece q 0 hw (by simpa using openSq_sub hp)]
  simp [shift, co, comb2]

theorem chart_symm_zero (q : Q) {p : Plane} (hp : p ∈ openSq) :
    (Γ.chart R q 0).symm (Γ.co q p) = R.cell q p := by
  rw [← Γ.chart_cell R q hp]; exact (Γ.chart R q 0).left_inv (Γ.cell_mem_chart R q hp)

theorem chart_exists_piece (q : Q) {i : Fin 3} {w : Plane} (hw : w ∈ (Γ.chart R q i).target) :
    ∃ k z, z ∈ unitSq ∧ (Γ.chart R q i).symm w = R.cell (Space.piece G q k).1 z ∧
      w = Γ.co (Space.piece G q k).1 z + Γ.shift q k := by
  have hw' := (Γ.mem_target R).1 hw
  obtain ⟨k, hk⟩ := Space.exists_piece (G := G) q (Space.winU_sub i hw')
  refine ⟨k, _, hk, ?_, ((Γ.warp q i).apply_symm_apply w).symm.trans (Γ.warp_piece q k hw' hk)⟩
  rw [chart_symm, Space.dev_piece q k (Space.winU_sub i hw') hk, bridge_pt R _ hk]

/-- The vertices of the realization. -/
def _root_.Fried.Thurston.verts (R : Realization G S) : Set S := bridge R '' Space.verts G

theorem _root_.Fried.Thurston.verts_eq (R : Realization G S) : verts R = R.vertices := by
  ext x
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨q, (bridge_pt R q ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩).symm⟩
  · rintro ⟨q, rfl⟩
    exact ⟨_, ⟨q, rfl⟩, bridge_pt R q ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩

theorem _root_.Fried.Thurston.verts_finite (R : Realization G S) : (verts R).Finite := by
  have := G.finite
  exact (finite_range _).image _

theorem not_mem_verts {q : Q} {i : Fin 3} {x : S} (hx : x ∈ (Γ.chart R q i).source) :
    x ∉ verts R := by
  rintro ⟨y, hy, rfl⟩
  rw [mem_source, Homeomorph.symm_apply_apply] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨k, hk⟩ := Space.exists_piece (G := G) q (Space.winU_sub i hp)
  change Space.dev G q p ∈ _ at hy
  rw [Space.dev_piece q k (Space.winU_sub i hp) hk, Space.pt_mem_verts hk] at hy
  rcases Space.inner_piece q k hp hk with h | h
  · exact hy.1 h
  · exact hy.2 h

theorem exists_chart {x : S} (hx : x ∉ verts R) : ∃ q i, x ∈ (Γ.chart R q i).source :=
  Space.exists_chart (G := G) (x := (bridge R).symm x) fun h => hx ⟨_, h, by simp⟩

/-- The window point of a cell point. -/
theorem chart_symm_eq' {q r : Q} {i : Fin 3} {w z : Plane} (hw : w ∈ (Γ.chart R q i).target)
    (hz : z ∈ unitSq) (h : (Γ.chart R q i).symm w = R.cell r z) :
    ∃ k, (Space.piece G q k).1 = r ∧ (Γ.warp q i).symm w = z + (Space.piece G q k).2 := by
  rw [chart_symm, ← bridge_pt R r hz] at h
  obtain ⟨k, rfl, rfl⟩ := (Space.dev_eq_iff q hw hz).1 ((bridge R).injective h)
  exact ⟨k, rfl, by simp⟩

theorem warp_add (q : Q) {i : Fin 3} (k : Fin 3) {z : Plane} (hz : z ∈ unitSq)
    (hp : z + (Space.piece G q k).2 ∈ Space.winU i) :
    Γ.warp q i (z + (Space.piece G q k).2) = Γ.co (Space.piece G q k).1 z + Γ.shift q k := by
  simpa using Γ.warp_piece q k hp (by simpa using hz)

theorem dev_add (q : Q) {i : Fin 3} (k : Fin 3) {z : Plane} (hz : z ∈ unitSq)
    (hp : z + (Space.piece G q k).2 ∈ Space.winU i) :
    bridge R (Space.dev G q (z + (Space.piece G q k).2)) = R.cell (Space.piece G q k).1 z := by
  rw [Space.dev_piece q k (Space.winU_sub i hp) (by simpa using hz), add_sub_cancel_right,
    bridge_pt R _ hz]

/-- Near an interior point, a chart is a translate of the cell coordinates. -/
theorem chart_near {q r : Q} {i : Fin 3} {z : Plane} (hz : z ∈ openSq)
    (hx : R.cell r z ∈ (Γ.chart R q i).source) :
    ∃ t, ∀ᶠ z' in 𝓝 z, Γ.chart R q i (R.cell r z') = Γ.co r z' + t := by
  set c := Γ.chart R q i
  obtain ⟨k, rfl, hk⟩ := Γ.chart_symm_eq' R (c.map_source hx) (openSq_sub hz) (c.left_inv hx)
  have hw := (Γ.mem_target R).1 (c.map_source hx)
  rw [hk] at hw
  refine ⟨Γ.shift q k, ?_⟩
  have hc : Continuous fun z' => z' + (Space.piece G q k).2 := by fun_prop
  filter_upwards [isOpen_openSq'.mem_nhds hz,
    hc.continuousAt.eventually ((Space.isOpen_winU i).mem_nhds hw)] with z' h1 h2
  rw [← dev_add R q k (openSq_sub h1) h2, Γ.chart_apply R h2, Γ.warp_add q k (openSq_sub h1) h2]

/-- The same, read backwards. -/
theorem chart_symm_near {q r : Q} {i : Fin 3} {w z : Plane} (hw : w ∈ (Γ.chart R q i).target)
    (hz : z ∈ openSq) (h : (Γ.chart R q i).symm w = R.cell r z) :
    ∃ t, w = Γ.co r z + t ∧ ∀ᶠ w' in 𝓝 w, Γ.inv r (w' - t) ∈ openSq ∧
      (Γ.chart R q i).symm w' = R.cell r (Γ.inv r (w' - t)) := by
  obtain ⟨k, rfl, hk⟩ := Γ.chart_symm_eq' R hw (openSq_sub hz) h
  have hw' := (Γ.mem_target R).1 hw
  rw [hk] at hw'
  have e : w = Γ.co (Space.piece G q k).1 z + Γ.shift q k := by
    rw [← Γ.warp_add q k (openSq_sub hz) hw', ← hk, Homeomorph.apply_symm_apply]
  refine ⟨Γ.shift q k, e, ?_⟩
  have e0 : Γ.inv (Space.piece G q k).1 (w - Γ.shift q k) = z := by rw [e]; simp
  have hc : Continuous fun w' => Γ.inv (Space.piece G q k).1 (w' - Γ.shift q k) :=
    (Γ.continuous_inv _).comp (by fun_prop)
  have hc2 : Continuous fun w' =>
      Γ.inv (Space.piece G q k).1 (w' - Γ.shift q k) + (Space.piece G q k).2 := by fun_prop
  have h1 := hc.tendsto w
  have h2 := hc2.tendsto w
  simp only [e0] at h1 h2
  filter_upwards [h1.eventually (isOpen_openSq'.mem_nhds hz),
    h2.eventually ((Space.isOpen_winU i).mem_nhds hw')] with w' a b
  refine ⟨a, ?_⟩
  rw [chart_symm, ← dev_add R q k (openSq_sub a) b]
  congr 2
  rw [Homeomorph.symm_apply_eq, Γ.warp_add q k (openSq_sub a) b]
  simp

/-- The line through `o` in direction `v`. -/
def _root_.Fried.Thurston.lineThrough (o v : Plane) : Line := ((-v.2, v.1), dot (-v.2, v.1) o)

theorem _root_.Fried.Thurston.lineThrough_mem (o v : Plane) (t : ℝ) :
    dot (lineThrough o v).1 (t • v + o) = (lineThrough o v).2 := by
  simp [lineThrough, dot]; ring

/-- The lines carrying the edges in a chart. -/
def lines (q : Q) : List Line :=
  [0, 1, 2].flatMap fun k : Fin 3 =>
    let r := (Space.piece G q k).1
    [lineThrough (Γ.shift q k) (Γ.ex r), lineThrough (Γ.shift q k) (Γ.ey r),
      lineThrough (Γ.ey r + Γ.shift q k) (Γ.ex r), lineThrough (Γ.ex r + Γ.shift q k) (Γ.ey r)]

theorem ex_ne (q : Q) : Γ.ex q ≠ 0 := fun e => by have := Γ.pos q; simp [e, crs] at this
theorem ey_ne (q : Q) : Γ.ey q ≠ 0 := fun e => by have := Γ.pos q; simp [e, crs] at this

theorem _root_.Fried.Thurston.lineThrough_ne (o : Plane) {v : Plane} (h : v ≠ 0) :
    (lineThrough o v).1 ≠ 0 := fun e => h (by
  simp only [lineThrough, Prod.mk_eq_zero, neg_eq_zero] at e
  exact Prod.ext e.2 e.1)

theorem lines_ne (q : Q) : ∀ l ∈ Γ.lines q, l.1 ≠ 0 := by
  intro l hl
  simp only [lines, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hl
  obtain ⟨k, -, rfl | rfl | rfl | rfl⟩ := hl <;>
    exact lineThrough_ne _ (by first | exact Γ.ex_ne _ | exact Γ.ey_ne _)

theorem inner_of_off {q : Q} {i : Fin 3} {w : Plane} (hw : w ∈ (Γ.chart R q i).target)
    (hoff : ¬ OnLines (Γ.lines q) w) :
    ∃ r z, z ∈ openSq ∧ (Γ.chart R q i).symm w = R.cell r z := by
  obtain ⟨k, ⟨x, y⟩, hz, e, rfl⟩ := Γ.chart_exists_piece R q hw
  refine ⟨_, _, ?_, e⟩
  have hk : k ∈ ([0, 1, 2] : List (Fin 3)) := by rcases Space.fin3 k with rfl | rfl | rfl <;> simp
  have bad : ∀ o v t, lineThrough o v ∈ [lineThrough (Γ.shift q k) (Γ.ex (Space.piece G q k).1),
      lineThrough (Γ.shift q k) (Γ.ey (Space.piece G q k).1),
      lineThrough (Γ.ey (Space.piece G q k).1 + Γ.shift q k) (Γ.ex (Space.piece G q k).1),
      lineThrough (Γ.ex (Space.piece G q k).1 + Γ.shift q k) (Γ.ey (Space.piece G q k).1)] →
      Γ.co (Space.piece G q k).1 (x, y) + Γ.shift q k = t • v + o → False :=
    fun o v t hm he => hoff ⟨_, List.mem_flatMap.2 ⟨k, hk, hm⟩, he ▸ lineThrough_mem o v t⟩
  rw [mem_unitSq] at hz
  simp only at hz
  refine ⟨⟨lt_of_le_of_ne hz.1.1 fun h => ?_, lt_of_le_of_ne hz.1.2 fun h => ?_⟩,
    ⟨lt_of_le_of_ne hz.2.1 fun h => ?_, lt_of_le_of_ne hz.2.2 fun h => ?_⟩⟩
  · subst h; exact bad (Γ.shift q k) _ y (List.mem_cons_of_mem _ List.mem_cons_self) (by simp [co, comb2])
  · subst h; exact bad (Γ.ex _ + _) _ y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))) (by ext <;> simp [co, comb2] <;> ring)
  · subst h; exact bad (Γ.shift q k) _ x List.mem_cons_self (by simp [co, comb2])
  · subst h; exact bad (Γ.ey _ + _) _ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)) (by ext <;> simp [co, comb2] <;> ring)

end Geom
end
end Fried.Thurston
