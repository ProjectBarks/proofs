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

public import Fried.Thurston.Extend
public import Fried.Surface.Atlas

/-! Linear frames of cells, the bent map across an edge, and the homeomorphism between a
realization and the glued space. -/

@[expose] public section


namespace Fried.Thurston

open Set Filter Topology
open Fried.Surface (Space Param mem_unitSq mem_openSq row_right col_up row_left col_down)

noncomputable section

/-- The cross product. -/
def crs (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

/-- The combination `p.1 • u + p.2 • v`. -/
def comb2 (u v p : Plane) : Plane := p.1 • u + p.2 • v

/-- Coordinates of `w` in the frame `(u, v)`. -/
def crd (u v w : Plane) : Plane := (crs w v / crs u v, crs u w / crs u v)

theorem crs_comb_left (u v p : Plane) : crs (comb2 u v p) v = p.1 * crs u v := by
  simp [crs, comb2]; ring
theorem crs_comb_right (u v p : Plane) : crs u (comb2 u v p) = p.2 * crs u v := by
  simp [crs, comb2]; ring

theorem crd_comb {u v : Plane} (h : crs u v ≠ 0) (p : Plane) : crd u v (comb2 u v p) = p := by
  simp [crd, crs_comb_left, crs_comb_right, h]

theorem comb_crd {u v : Plane} (h : crs u v ≠ 0) (w : Plane) : comb2 u v (crd u v w) = w := by
  have e := mul_inv_cancel₀ h
  ext <;> simp only [comb2, crd, crs, div_eq_mul_inv, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at e ⊢
  · linear_combination w.1 * e
  · linear_combination w.2 * e

theorem continuous_comb (u v : Plane) : Continuous (comb2 u v) := by unfold comb2; fun_prop
theorem continuous_crd (u v : Plane) : Continuous (crd u v) := by unfold crd crs; fun_prop

theorem comb_add (u v p q : Plane) : comb2 u v (p + q) = comb2 u v p + comb2 u v q := by
  ext <;> simp [comb2] <;> ring
theorem comb_sub (u v p q : Plane) : comb2 u v (p - q) = comb2 u v p - comb2 u v q := by
  ext <;> simp [comb2] <;> ring

theorem crd_sub (u v p q : Plane) : crd u v (p - q) = crd u v p - crd u v q := by
  ext <;> simp [crd, crs] <;> ring

theorem comb_inj {u v : Plane} (h : crs u v ≠ 0) : Function.Injective (comb2 u v) :=
  Function.LeftInverse.injective (crd_comb h)

/-- The matrix with columns `u`, `v`. -/
def frm (u v : Plane) : Mat2 := !![u.1, v.1; u.2, v.2]

theorem act_frm (u v p : Plane) : act (frm u v) p = comb2 u v p := by
  ext <;> simp [act, frm, comb2] <;> ring

theorem det_frm (u v : Plane) : (frm u v).det = crs u v := by
  rw [det_mat2]; simp [frm, crs, mul_comm]

theorem crs_act (M : Mat2) (u v : Plane) : crs (act M u) (act M v) = M.det * crs u v := by
  simp [crs, act, det_mat2]; ring

theorem act_comb (M : Mat2) (u v p : Plane) : act M (comb2 u v p) = comb2 (act M u) (act M v) p := by
  simp [comb2, act_add, act_smul]

theorem act_inv_act {M : Mat2} (h : M.det ≠ 0) (p : Plane) : act M⁻¹ (act M p) = p := by
  rw [← act_mul, Matrix.nonsing_inv_mul _ (Ne.isUnit h), act_one]

theorem act_act_inv {M : Mat2} (h : M.det ≠ 0) (p : Plane) : act M (act M⁻¹ p) = p := by
  rw [← act_mul, Matrix.mul_nonsing_inv _ (Ne.isUnit h), act_one]

theorem det_inv_pos {M : Mat2} (h : 0 < M.det) : 0 < M⁻¹.det := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_pos.2 h

/-! ### The bent map -/

/-- Linear with columns `a, c` for `x ≤ 1` and `b, c` for `x ≥ 1`. -/
def bend (a b c p : Plane) : Plane :=
  a + min (p.1 - 1) 0 • a + max (p.1 - 1) 0 • b + p.2 • c

theorem bend_left (a b c : Plane) {p : Plane} (h : p.1 ≤ 1) : bend a b c p = comb2 a c p := by
  rw [bend, min_eq_left (by linarith), max_eq_right (by linarith)]
  ext <;> simp [comb2] <;> ring

theorem bend_right (a b c : Plane) {p : Plane} (h : 1 ≤ p.1) :
    bend a b c p = a + comb2 b c (p.1 - 1, p.2) := by
  rw [bend, min_eq_right (by linarith), max_eq_left (by linarith)]
  ext <;> simp [comb2] <;> ring

theorem continuous_bend (a b c : Plane) : Continuous (bend a b c) := by unfold bend; fun_prop

def unbend (a b c w : Plane) : Plane :=
  (1 + min (crd a c (w - a)).1 0 + max (crd b c (w - a)).1 0,
    if (crd a c (w - a)).1 ≤ 0 then (crd a c (w - a)).2 else (crd b c (w - a)).2)

section bend
variable {a b c : Plane} (ha : crs a c ≠ 0) (hab : 0 < crs a c * crs b c)
include ha hab

omit ha in
theorem bend_hb : crs b c ≠ 0 := fun e => by simp [e] at hab

theorem unbend_side (w : Plane) :
    ((crd a c (w - a)).1 ≤ 0 ∧ (crd b c (w - a)).1 ≤ 0) ∨
      (0 < (crd a c (w - a)).1 ∧ 0 < (crd b c (w - a)).1) := by
  have hb := bend_hb hab
  have e : (crd b c (w - a)).1 = (crd a c (w - a)).1 * (crs a c * crs b c) / (crs b c * crs b c) := by
    simp only [crd]; field_simp
  rw [e]
  have hq : 0 < crs b c * crs b c := mul_self_pos.2 hb
  rcases le_or_gt (crd a c (w - a)).1 0 with h | h
  · exact Or.inl ⟨h, div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hab.le) hq.le⟩
  · exact Or.inr ⟨h, div_pos (mul_pos h hab) hq⟩

theorem unbend_bend (p : Plane) : unbend a b c (bend a b c p) = p := by
  have hb := bend_hb hab
  obtain ⟨x, y⟩ := p
  rcases le_or_gt x 1 with h | h
  · have e : bend a b c (x, y) - a = comb2 a c (x - 1, y) := by
      rw [bend_left a b c h]; ext <;> simp [comb2] <;> ring
    have hs := unbend_side ha hab (bend a b c (x, y))
    unfold unbend
    rw [e, crd_comb ha] at hs ⊢
    have hs' : (crd b c (comb2 a c (x - 1, y))).1 ≤ 0 := by
      rcases hs with hs | hs
      · exact hs.2
      · simp at hs; linarith
    simp [h, max_eq_right hs']
  · have e : bend a b c (x, y) - a = comb2 b c (x - 1, y) := by
      rw [bend_right a b c h.le]; simp
    have hs := unbend_side ha hab (bend a b c (x, y))
    unfold unbend
    rw [e, crd_comb hb] at hs ⊢
    have hs' : 0 < (crd a c (comb2 b c (x - 1, y))).1 := by
      rcases hs with hs | hs
      · simp at hs; linarith
      · exact hs.1
    simp [h.le, min_eq_right hs'.le, not_le.2 hs']

theorem bend_unbend (w : Plane) : bend a b c (unbend a b c w) = w := by
  have hb := bend_hb hab
  rcases unbend_side ha hab w with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e : unbend a b c w = (1 + (crd a c (w - a)).1, (crd a c (w - a)).2) := by
      simp [unbend, h1, max_eq_right h2]
    rw [e, bend_left a b c (by simp [h1])]
    have : comb2 a c (1 + (crd a c (w - a)).1, (crd a c (w - a)).2) =
        a + comb2 a c (crd a c (w - a)) := by ext <;> simp [comb2] <;> ring
    rw [this, comb_crd ha]; simp
  · have e : unbend a b c w = (1 + (crd b c (w - a)).1, (crd b c (w - a)).2) := by
      simp [unbend, h2.le, min_eq_right h1.le, not_le.2 h1]
    rw [e, bend_right a b c (by simp [h2.le])]
    simp [comb_crd hb]

theorem continuous_unbend : Continuous (unbend a b c) := by
  have hb := bend_hb hab
  have c1 : Continuous fun w => crd a c (w - a) := (continuous_crd a c).comp (by fun_prop)
  have c2 : Continuous fun w => crd b c (w - a) := (continuous_crd b c).comp (by fun_prop)
  refine Continuous.prodMk (by fun_prop) (Continuous.if_le c1.snd c2.snd c1.fst continuous_const ?_)
  intro w hw
  have e : w - a = comb2 b c (0, (crd a c (w - a)).2) := by
    conv_lhs => rw [← comb_crd ha (w - a)]
    simp [comb2, hw]
  conv_rhs => rw [e, crd_comb hb]

/-- The bent map as a homeomorphism of the plane. -/
def bendH : Plane ≃ₜ Plane where
  toFun := bend a b c
  invFun := unbend a b c
  left_inv := unbend_bend ha hab
  right_inv := bend_unbend ha hab
  continuous_toFun := continuous_bend a b c
  continuous_invFun := continuous_unbend ha hab

end bend

/-! ### Bridge to the glued space -/

variable {A B Q : Type} {G : Gluing A B Q} {S : Surface}

theorem compat_cell (R : Realization G S) : Space.Compat G R.cell where
  right q y hy := (R.eq_iff _ _ _ ⟨⟨zero_le_one, le_rfl⟩, hy⟩ _ ⟨⟨le_rfl, zero_le_one⟩, hy⟩).2
    (.rel _ _ (.right q y hy))
  up q x hx := (R.eq_iff _ _ _ ⟨hx, ⟨zero_le_one, le_rfl⟩⟩ _ ⟨hx, ⟨le_rfl, zero_le_one⟩⟩).2
    (.rel _ _ (.up q x hx))

/-- The homeomorphism from the glued space onto a realization. -/
def bridge (R : Realization G S) : Space G ≃ₜ S :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (Space.lift R.cell (compat_cell R))
    ⟨fun x y e => by
      rw [← Space.pt_norm x, ← Space.pt_norm y] at e ⊢
      rw [Space.lift_pt _ _ (Space.norm_mem' x), Space.lift_pt _ _ (Space.norm_mem' y)] at e
      exact (Space.pt_eq_iff_glue (Space.norm_mem' x) (Space.norm_mem' y)).2
        ((R.eq_iff _ _ _ (Space.norm_mem' x) _ (Space.norm_mem' y)).1 e),
     fun x => by
      obtain ⟨q, p, hp, rfl⟩ := R.surj x
      exact ⟨Space.pt G q p, Space.lift_pt (compat_cell R) q hp⟩⟩)
    (Space.continuous_lift (compat_cell R) R.continuousOn)

theorem bridge_pt (R : Realization G S) (q : Q) {p : Plane} (hp : p ∈ unitSq) :
    bridge R (Space.pt G q p) = R.cell q p := Space.lift_pt (compat_cell R) q hp

theorem openSq_sub : openSq ⊆ unitSq := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

theorem isOpen_openSq' : IsOpen openSq := isOpen_Ioo.prod isOpen_Ioo

/-- The cells of a realization, extended continuously. -/
def cl' (R : Realization G S) (q : Q) (p : Plane) : S := bridge R (Space.pt G q p)

theorem continuous_cl' (R : Realization G S) (q : Q) : Continuous (cl' R q) :=
  (bridge R).continuous.comp (Space.continuous_pt q)

theorem cl'_eq (R : Realization G S) (q : Q) {p : Plane} (hp : p ∈ unitSq) :
    cl' R q p = R.cell q p := bridge_pt R q hp

theorem cl'_eventually (R : Realization G S) (q : Q) {p : Plane} (hp : p ∈ openSq) :
    ∀ᶠ p' in 𝓝 p, cl' R q p' = R.cell q p' := by
  filter_upwards [isOpen_openSq'.mem_nhds hp] with p' h
  exact cl'_eq R q (openSq_sub h)

/-- Interior points of a realization have a unique representation. -/
theorem cell_eq_open (R : Realization G S) {q q' : Q} {p p' : Plane} (hp : p ∈ openSq)
    (hp' : p' ∈ unitSq) (h : R.cell q p = R.cell q' p') : q = q' ∧ p = p' :=
  Space.eq_of_pt_eq_open (G := G) hp hp'
    ((bridge R).injective (by rwa [bridge_pt R q (openSq_sub hp), bridge_pt R q' hp']))

/-- The union of the cell interiors. -/
def inner (R : Realization G S) : Set S := ⋃ q, R.cell q '' openSq

theorem mem_inner (R : Realization G S) {q : Q} {p : Plane} (hp : p ∈ openSq) :
    R.cell q p ∈ inner R := mem_iUnion.2 ⟨q, p, hp, rfl⟩

theorem cell_mem_inner (R : Realization G S) {q : Q} {p : Plane} (hp : p ∈ unitSq) :
    R.cell q p ∈ inner R ↔ p ∈ openSq := by
  refine ⟨fun h => ?_, mem_inner R⟩
  obtain ⟨r, z, hz, e⟩ := mem_iUnion.1 h
  exact (cell_eq_open R hz hp e).2 ▸ hz

theorem isOpen_cell (R : Realization G S) (q : Q) : IsOpen (R.cell q '' openSq) := by
  have : R.cell q '' openSq = bridge R '' (Space.chart G q 0).source := by
    rw [Space.chart_source, Space.winU_zero, image_image]
    exact image_congr fun p hp => by
      rw [Space.dev_self q (openSq_sub hp), bridge_pt R q (openSq_sub hp)]
  rw [this]
  exact (bridge R).isOpenMap _ (Space.chart G q 0).open_source

theorem isOpen_inner (R : Realization G S) : IsOpen (inner R) := isOpen_iUnion (isOpen_cell R)

theorem dense_inner (R : Realization G S) : Dense (inner R) := by
  intro x
  obtain ⟨q, p, hp, rfl⟩ := R.surj x
  have hcl : p ∈ closure openSq := by
    rw [openSq, closure_prod_eq, closure_Ioo zero_ne_one]; exact hp
  rw [← cl'_eq R q hp]
  refine closure_mono ?_ (image_closure_subset_closure_image (continuous_cl' R q) ⟨p, hcl, rfl⟩)
  rintro _ ⟨z, hz, rfl⟩
  rw [cl'_eq R q (openSq_sub hz)]
  exact mem_inner R hz

end
end Fried.Thurston
