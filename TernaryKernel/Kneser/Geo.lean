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

public import TernaryKernel.Kneser.Topo

/-! # The geometry of Kneser's induction -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace TorusLib.Kn

noncomputable section

open TernaryKernel CoreLib OrbitLib
open scoped Matrix

variable {Z : Setup}

abbrev Fz (Z : Setup) : Form Z.K := frm ℚ Z.δ Z.b₁ Z.b₂
abbrev Vec (Z : Setup) := Fin 3 → Z.K

abbrev hh (x y : Vec Z) : Z.K := (Fz Z).h x y

def e0 : Vec Z := ![1, 0, 0]
def e2 : Vec Z := ![0, 0, 1]

/-- The value of the form. -/
def nv (x : Vec Z) : ℚ := nq (x 0) + Z.b₁ * nq (x 1) + Z.b₂ * nq (x 2)

/-- The value of the form on `⟨e₁, e₂⟩`. -/
def np (x : Vec Z) : ℚ := Z.b₁ * nq (x 1) + Z.b₂ * nq (x 2)

theorem sc_add' (r s : ℚ) : (sc (r + s) : Z.K) = sc r + sc s := by ext <;> simp
theorem sc_inj' {r s : ℚ} (h : (sc r : Z.K) = sc s) : r = s := congrArg QuadraticAlgebra.re h

theorem n2_eq (x : Vec Z) : (Fz Z).n2 (x 1) (x 2) = sc (np x) := by
  simp only [Form.n2, nm_eq, frm_b₁, frm_b₂, np, sc_add', sc_mul, sc_natCast]

theorem hh_self (x : Vec Z) : hh x x = sc (nv x) := by
  rw [hh, Form.h_self, n2_eq, nm_eq, ← sc_add', nv, np, add_assoc]

theorem hh_swap (x y : Vec Z) : hh y x = cjQ (hh x y) := by
  simp only [hh, Form.h, frm_τ, frm_b₁, frm_b₂, map_add, map_mul, cjQ_cjQ, map_natCast]; ring

theorem hh_add_l (x x' y : Vec Z) : hh (x + x') y = hh x y + hh x' y := by
  simp only [hh, Form.h, Pi.add_apply]; ring
theorem hh_sub_l (x x' y : Vec Z) : hh (x - x') y = hh x y - hh x' y := by
  simp only [hh, Form.h, Pi.sub_apply]; ring
theorem hh_smul_l (c : Z.K) (x y : Vec Z) : hh (c • x) y = c * hh x y := by
  simp only [hh, Form.h, Pi.smul_apply, smul_eq_mul]; ring
theorem hh_add_r (x y y' : Vec Z) : hh x (y + y') = hh x y + hh x y' := by
  rw [hh_swap, hh_add_l, map_add, ← hh_swap, ← hh_swap]
theorem hh_sub_r (x y y' : Vec Z) : hh x (y - y') = hh x y - hh x y' := by
  rw [hh_swap, hh_sub_l, map_sub, ← hh_swap, ← hh_swap]
theorem hh_smul_r (c : Z.K) (x y : Vec Z) : hh x (c • y) = cjQ c * hh x y := by
  rw [hh_swap, hh_smul_l, map_mul, ← hh_swap]

theorem hh_zero_r {x y : Vec Z} (h : hh y x = 0) : hh x y = 0 := by rw [hh_swap, h, map_zero]

theorem b₁_pos : (0 : ℚ) < Z.b₁ := Nat.cast_pos.2 Z.pos.2.1
theorem b₂_pos : (0 : ℚ) < Z.b₂ := Nat.cast_pos.2 Z.pos.2.2
theorem δ_pos : (0 : ℚ) < Z.δ := Nat.cast_pos.2 Z.pos.1

theorem np_nonneg (x : Vec Z) : 0 ≤ np x := by
  have := nq_nonneg (x 1); have := nq_nonneg (x 2); unfold np; positivity
theorem nv_nonneg (x : Vec Z) : 0 ≤ nv x := by
  have := nq_nonneg (x 0); have := nq_nonneg (x 1); have := nq_nonneg (x 2)
  unfold nv; positivity

theorem eq_zero_of_nq {x : Z.K} (h : nq x = 0) : x = 0 := by_contra fun h' ↦ nq_ne h' h

theorem np_pos {x : Vec Z} (h : x 1 ≠ 0) : 0 < np x := by
  have h1 : 0 < nq (x 1) := (nq_nonneg _).lt_of_ne (nq_ne h).symm
  have := nq_nonneg (x 2); have := b₁_pos (Z := Z); unfold np; positivity

theorem nv_pos {x : Vec Z} (h : x ≠ 0) : 0 < nv x := by
  refine (nv_nonneg x).lt_of_ne fun h0 ↦ h ?_
  have a0 := nq_nonneg (x 0)
  have a1 : 0 ≤ Z.b₁ * nq (x 1) := mul_nonneg b₁_pos.le (nq_nonneg _)
  have a2 : 0 ≤ Z.b₂ * nq (x 2) := mul_nonneg b₂_pos.le (nq_nonneg _)
  unfold nv at h0
  have f0 : nq (x 0) = 0 := by linarith
  have f1 : (Z.b₁ : ℚ) * nq (x 1) = 0 := by linarith
  have f2 : (Z.b₂ : ℚ) * nq (x 2) = 0 := by linarith
  ext1 i; fin_cases i
  · exact eq_zero_of_nq f0
  · exact eq_zero_of_nq ((mul_eq_zero.1 f1).resolve_left b₁_pos.ne')
  · exact eq_zero_of_nq ((mul_eq_zero.1 f2).resolve_left b₂_pos.ne')

/-! ### Group elements -/

def av (g : Z.G) (x : Vec Z) : Vec Z := mat g *ᵥ x

theorem av_mul (g k : Z.G) (x : Vec Z) : av (g * k) x = av g (av k x) :=
  (Matrix.mulVec_mulVec _ _ _).symm
theorem av_inv (g : Z.G) (x : Vec Z) : av g⁻¹ (av g x) = x := by
  rw [← av_mul, inv_mul_cancel, av, mat_one, Matrix.one_mulVec]
theorem av_inv' (g : Z.G) (x : Vec Z) : av g (av g⁻¹ x) = x := by
  simpa using av_inv g⁻¹ x
theorem hh_av (g : Z.G) (x y : Vec Z) : hh (av g x) (av g y) = hh x y :=
  (inSU_mat g).2.h_mulVec x y
theorem hh_av_inv (g : Z.G) (x y : Vec Z) : hh (av g⁻¹ x) y = hh x (av g y) := by
  rw [← hh_av g, av_inv']
theorem nv_av (g : Z.G) (x : Vec Z) : nv (av g x) = nv x :=
  sc_inj' (Z := Z) (by rw [← hh_self, ← hh_self, hh_av])
theorem hh_e0 (x : Vec Z) : hh x e0 = x 0 := by simp [hh, Form.h, e0]
theorem nv_e0 : nv (e0 : Vec Z) = 1 := by
  simp [nv, e0, nq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
theorem av_e0 (g : Z.G) : av g e0 = col (mat g) := by
  ext1 i; simp [av, e0, col, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
theorem inH_of_av {g : Z.G} (h : av g e0 = e0) : InH (mat g) := by
  rw [av_e0] at h; exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
theorem av_of_inH {g : Z.G} (h : InH (mat g)) : av g e0 = e0 := by
  rw [av_e0, ← Form.vec_eta (col (mat g))]; simp only [col, h.1, h.2.1, h.2.2]; rfl

theorem np_eq (x : Vec Z) : np x = nv x - nq (x 0) := by unfold np nv; ring

/-! ### `lift` and `move` -/

/-- `1 / np z`. -/
def im (z : Vec Z) : Z.K := ((Fz Z).n2 (z 1) (z 2))⁻¹

theorem im_mul {z : Vec Z} (h : np z ≠ 0) : im z * (Fz Z).n2 (z 1) (z 2) = 1 :=
  inv_mul_cancel₀ (by rw [n2_eq]; exact fun h0 ↦ h (sc_inj' (Z := Z) h0))

def lf (m : Z.K) (z : Vec Z) : M3 Z.K := (Fz Z).lift m (z 0) (z 1) (z 2)

theorem n2_of_nv {z : Vec Z} (hz : nv z = 1) : (Fz Z).n2 (z 1) (z 2) = 1 - (Fz Z).nm (z 0) := by
  rw [n2_eq, nm_eq, np_eq, hz, sc_sub, sc_one]

theorem inSU_lf {z : Vec Z} (hz : nv z = 1) (h : np z ≠ 0) : (Fz Z).InSU (lf (im z) z) :=
  Form.inSU_lift (n2_of_nv hz) (im_mul h)

theorem lf_e0 (m : Z.K) (z : Vec Z) : lf m z *ᵥ e0 = z := by
  have : lf m z *ᵥ e0 = col (lf m z) := by
    ext1 i; simp [e0, col, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [this, lf, Form.col_lift, Form.vec_eta]

def mv (m : Z.K) (x y : Vec Z) : M3 Z.K := (Fz Z).move m (x 1) (x 2) (y 1) (y 2)

theorem mv_spec {x y : Vec Z} (h : np x ≠ 0) (h0 : x 0 = y 0) (hn : nv x = nv y) :
    (Fz Z).IsH (mv (im x) x y) ∧ mv (im x) x y *ᵥ x = y := by
  refine ⟨Form.inH_move (im_mul h) (by rw [n2_eq, n2_eq, np_eq, np_eq, h0, hn]), ?_⟩
  have := Form.move_mulVec (im_mul h) (y 1) (y 2) (x 0)
  rw [Form.vec_eta] at this
  rw [mv, this, h0, Form.vec_eta]

/-! ### An adapted basis of `d⊥` -/

/-- A multiple of the projection of `x` to `d⊥`. -/
def pr (d x : Vec Z) : Vec Z := hh d d • x - hh x d • d

theorem hh_pr (d x : Vec Z) : hh (pr d x) d = 0 := by
  rw [pr, hh_sub_l, hh_smul_l, hh_smul_l]; ring

theorem pr_of_orth {d x : Vec Z} (h : hh x d = 0) : pr d x = hh d d • x := by
  rw [pr, h, zero_smul, sub_zero]

theorem hh_pr_r {d x y : Vec Z} (h : hh y d = 0) : hh (pr d x) y = hh d d * hh x y := by
  rw [pr, hh_sub_l, hh_smul_l, hh_smul_l, hh_zero_r h]; ring

/-- First basis vector of `d⊥`, equal to `z₀` at `d = d₀`. -/
def f1 (d₀ z₀ d : Vec Z) : Vec Z := (hh d₀ d₀)⁻¹ • pr d z₀

/-- Second basis vector of `d⊥`, equal to `w₀` at `d = d₀`. -/
def f2 (d₀ z₀ w₀ d : Vec Z) : Vec Z := (hh d₀ d₀)⁻¹ • pr (f1 d₀ z₀ d) (pr d w₀)

theorem hh_f1 (d₀ z₀ d : Vec Z) : hh (f1 d₀ z₀ d) d = 0 := by rw [f1, hh_smul_l, hh_pr, mul_zero]
theorem hh_f2_f1 (d₀ z₀ w₀ d : Vec Z) : hh (f2 d₀ z₀ w₀ d) (f1 d₀ z₀ d) = 0 := by
  rw [f2, hh_smul_l, hh_pr, mul_zero]
theorem hh_f2 (d₀ z₀ w₀ d : Vec Z) : hh (f2 d₀ z₀ w₀ d) d = 0 := by
  rw [f2, hh_smul_l, hh_pr_r (hh_zero_r (hh_f1 d₀ z₀ d)), hh_pr, mul_zero, mul_zero]

theorem hh_ne {d : Vec Z} (h : d ≠ 0) : hh d d ≠ 0 := by
  rw [hh_self]; exact fun h0 ↦ (nv_pos h).ne' (sc_inj' (Z := Z) h0)

theorem f1_self {d₀ z₀ : Vec Z} (hd : d₀ ≠ 0) (h : hh z₀ d₀ = 0) : f1 d₀ z₀ d₀ = z₀ := by
  rw [f1, pr_of_orth h, smul_smul, inv_mul_cancel₀ (hh_ne hd), one_smul]

theorem f2_self {d₀ z₀ w₀ : Vec Z} (hd : d₀ ≠ 0) (h : hh z₀ d₀ = 0) (hz : nv z₀ = 1)
    (h1 : hh w₀ d₀ = 0) (h2 : hh w₀ z₀ = 0) : f2 d₀ z₀ w₀ d₀ = w₀ := by
  rw [f2, f1_self hd h, pr_of_orth h1, pr_of_orth (by rw [hh_smul_l, h2, mul_zero]), hh_self z₀,
    hz, sc_one, one_smul, smul_smul, inv_mul_cancel₀ (hh_ne hd), one_smul]

def ca (x : V4 ℚ) : Z.K := ⟨x 0, x 1⟩
def cb (x : V4 ℚ) : Z.K := ⟨x 2, x 3⟩

/-- The vector with coordinates `x` in the basis `a, b`. -/
def cmb (a b : Vec Z) (x : Z.K × Z.K) : Vec Z := x.1 • a + x.2 • b

theorem nv_cmb {a b : Vec Z} (h : hh b a = 0) (x : V4 ℚ) :
    nv (cmb a b (ca x, cb x)) = bil (Z.δ : ℚ) (nv a) (nv b) x x := by
  apply sc_inj' (Z := Z)
  rw [← hh_self]
  simp only [cmb, hh_add_l, hh_add_r, hh_smul_l, hh_smul_r, h, hh_zero_r h, hh_self a, hh_self b]
  have : (bil (Z.δ : ℚ) (nv a) (nv b) x x) = nv a * nq (ca x : Z.K) + nv b * nq (cb x : Z.K) := by
    simp only [bil, nq, ca, cb]; ring
  rw [this]; simp only [sc_add', sc_mul, ← mul_cj]; ring

theorem hh_cmb {a b d : Vec Z} (ha : hh a d = 0) (hb : hh b d = 0) (x : Z.K × Z.K) :
    hh (cmb a b x) d = 0 := by
  rw [cmb, hh_add_l, hh_smul_l, hh_smul_l, ha, hb]; ring

end

end TorusLib.Kn
