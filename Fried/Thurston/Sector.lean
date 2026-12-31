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

public import Fried.Thurston.AffOn
public import Fried.Thurston.Orient
public import Fried.Surface.Realize

/-! Flat polar coordinates in one corner sector. -/

@[expose] public section


namespace Fried.Thurston

open Set Filter Topology Real
open Fried.Surface (Space loc unloc nxt fin4 loc0 loc1 loc2 loc3 nxt0 nxt1 nxt2 nxt3 row_left
  col_down row_right col_up)

noncomputable section

/-- The unit vector at angle `t`. -/
def dir (t : ℝ) : Plane := (cos t, sin t)

theorem continuous_dir : Continuous dir := by unfold dir; fun_prop

theorem ofC_exp_I (t : ℝ) : ofC (Complex.exp (t * Complex.I)) = dir t := by
  simp [ofC, dir, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem dir_add (t : ℝ) (m : ℤ) : dir (t + m * (2 * π)) = dir t := by
  simp [dir, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- A sector spanned by `u` and `v`. -/
structure Sec where
  u : Plane
  v : Plane
  pos : 0 < crs u v

namespace Sec
variable (σ : Sec)

theorem u_ne : cplx σ.u ≠ 0 := fun e => by
  have := σ.pos; rw [cplx_eq_zero.1 e] at this; simp [crs] at this
theorem v_ne : cplx σ.v ≠ 0 := fun e => by
  have := σ.pos; rw [cplx_eq_zero.1 e] at this; simp [crs] at this

def lu : ℝ := ‖cplx σ.u‖
def lv : ℝ := ‖cplx σ.v‖
def t0 : ℝ := Complex.arg (cplx σ.u)
def α : ℝ := Complex.arg (cplx σ.v / cplx σ.u)

theorem lu_pos : 0 < σ.lu := norm_pos_iff.2 σ.u_ne
theorem lv_pos : 0 < σ.lv := norm_pos_iff.2 σ.v_ne

theorem im_div_pos : 0 < (cplx σ.v / cplx σ.u).im := by
  rw [Complex.div_im, ← sub_div]
  refine div_pos ?_ (Complex.normSq_pos.2 σ.u_ne)
  have := σ.pos; simp only [crs] at this; simp only [cplx]; linarith

theorem α_pos : 0 < σ.α :=
  lt_of_le_of_ne (Complex.arg_nonneg_iff.2 σ.im_div_pos.le)
    fun e => σ.im_div_pos.ne' (Complex.arg_eq_zero_iff.1 e.symm).2

theorem α_lt : σ.α < π := Complex.arg_lt_pi_iff.2 (Or.inr σ.im_div_pos.ne')

theorem sin_pos : 0 < sin σ.α := sin_pos_of_pos_of_lt_pi σ.α_pos σ.α_lt

theorem _root_.Fried.Thurston.norm_smul_dir (w : Plane) :
    ‖cplx w‖ • dir (Complex.arg (cplx w)) = w := by
  ext
  · exact Complex.norm_mul_cos_arg (cplx w)
  · exact Complex.norm_mul_sin_arg (cplx w)

theorem u_eq : σ.lu • dir σ.t0 = σ.u := norm_smul_dir _

theorem dir_end : dir (σ.t0 + σ.α) = dir (Complex.arg (cplx σ.v)) := by
  have h : ((σ.t0 + σ.α : ℝ) : Real.Angle) = (Complex.arg (cplx σ.v) : Real.Angle) := by
    rw [Real.Angle.coe_add, α, Complex.arg_div_coe_angle σ.v_ne σ.u_ne, t0]; abel
  rw [← ofC_exp_I, ← ofC_exp_I]
  congr 1
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩
  rw [show σ.t0 + σ.α = Complex.arg (cplx σ.v) + 2 * π * m by linarith]
  push_cast; ring

theorem v_eq : σ.lv • dir (σ.t0 + σ.α) = σ.v := by rw [dir_end]; exact norm_smul_dir _

/-- Coordinates of the point at radius `ρ` and relative angle `s`. -/
def ab (ρ s : ℝ) : ℝ × ℝ :=
  (ρ * sin (σ.α - s) / (σ.lu * sin σ.α), ρ * sin s / (σ.lv * sin σ.α))

theorem continuous_ab : Continuous fun p : ℝ × ℝ => σ.ab p.1 p.2 := by unfold ab; fun_prop

theorem comb_ab (ρ s : ℝ) : comb2 σ.u σ.v (σ.ab ρ s) = ρ • dir (σ.t0 + s) := by
  have h1 := σ.lu_pos.ne'; have h2 := σ.lv_pos.ne'; have h3 := σ.sin_pos.ne'
  have e1 : (σ.ab ρ s).1 * σ.lu = ρ * sin (σ.α - s) / sin σ.α := by simp only [ab]; field_simp
  have e2 : (σ.ab ρ s).2 * σ.lv = ρ * sin s / sin σ.α := by simp only [ab]; field_simp
  have : comb2 σ.u σ.v (σ.ab ρ s) = ((σ.ab ρ s).1 * σ.lu) • dir σ.t0 +
      ((σ.ab ρ s).2 * σ.lv) • dir (σ.t0 + σ.α) := by
    rw [mul_smul, mul_smul, u_eq, v_eq]; rfl
  rw [this, e1, e2]
  ext <;> simp only [dir, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    cos_add, sin_add, sin_sub] <;> field_simp <;> ring

theorem ab_zero (ρ : ℝ) : σ.ab ρ 0 = (ρ / σ.lu, 0) := by
  have := σ.sin_pos.ne'; have := σ.lu_pos.ne'
  ext <;> simp [ab]; field_simp

theorem ab_α (ρ : ℝ) : σ.ab ρ σ.α = (0, ρ / σ.lv) := by
  have := σ.sin_pos.ne'; have := σ.lv_pos.ne'
  ext <;> simp [ab]; field_simp

theorem ab_r0 (s : ℝ) : σ.ab 0 s = (0, 0) := by simp [ab]

variable {σ} {ρ s : ℝ}

theorem ab_nonneg (hρ : 0 ≤ ρ) (hs : s ∈ Icc 0 σ.α) : 0 ≤ (σ.ab ρ s).1 ∧ 0 ≤ (σ.ab ρ s).2 := by
  have := σ.lu_pos; have := σ.lv_pos; have := σ.sin_pos
  have a1 : 0 ≤ sin (σ.α - s) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.2])
    (by linarith [hs.1, σ.α_lt])
  have a2 : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, σ.α_lt])
  constructor <;> simp only [ab] <;> positivity

theorem ab_fst_pos (hρ : 0 < ρ) (hs : s ∈ Ico 0 σ.α) : 0 < (σ.ab ρ s).1 := by
  have := σ.lu_pos; have := σ.sin_pos
  have : 0 < sin (σ.α - s) := sin_pos_of_pos_of_lt_pi (by linarith [hs.2])
    (by linarith [hs.1, σ.α_lt])
  simp only [ab]; positivity

theorem ab_snd_pos (hρ : 0 < ρ) (hs : s ∈ Ioo 0 σ.α) : 0 < (σ.ab ρ s).2 := by
  have := σ.lv_pos; have := σ.sin_pos
  have : 0 < sin s := sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, σ.α_lt])
  simp only [ab]; positivity

theorem _root_.Fried.Thurston.norm_smul_dir' {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℝ) :
    ‖cplx (ρ • dir t)‖ = ρ := by
  have : cplx (ρ • dir t) = ρ * Complex.exp (t * Complex.I) := by
    apply Complex.ext <;> simp [cplx, dir, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hρ]

theorem norm_ab (hρ : 0 ≤ ρ) (s : ℝ) : ‖cplx (comb2 σ.u σ.v (σ.ab ρ s))‖ = ρ := by
  rw [comb_ab, norm_smul_dir' hρ]

theorem ab_inj {ρ' s' : ℝ} (hρ : 0 < ρ) (hρ' : 0 ≤ ρ') (hs : s ∈ Icc 0 σ.α)
    (hs' : s' ∈ Icc 0 σ.α) (h : σ.ab ρ s = σ.ab ρ' s') : ρ = ρ' ∧ s = s' := by
  obtain rfl : ρ = ρ' := by rw [← norm_ab (σ := σ) hρ.le s, h, norm_ab hρ']
  refine ⟨rfl, ?_⟩
  have h2 := congrArg Prod.snd h
  have h1 := congrArg Prod.fst h
  simp only [ab] at h1 h2
  have n1 : σ.lu * sin σ.α ≠ 0 := (mul_pos σ.lu_pos σ.sin_pos).ne'
  have n2 : σ.lv * sin σ.α ≠ 0 := (mul_pos σ.lv_pos σ.sin_pos).ne'
  rw [div_left_inj₀ n1] at h1; rw [div_left_inj₀ n2] at h2
  have e1 := mul_left_cancel₀ hρ.ne' h1
  have e2 := mul_left_cancel₀ hρ.ne' h2
  rw [sin_sub, sin_sub, e2] at e1
  have e3 : cos s = cos s' := mul_left_cancel₀ σ.sin_pos.ne' (by linarith)
  exact injOn_cos ⟨hs.1, hs.2.trans σ.α_lt.le⟩ ⟨hs'.1, hs'.2.trans σ.α_lt.le⟩ e3

/-- Every point of the sector has polar coordinates. -/
theorem exists_ab {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ s ∈ Icc 0 σ.α, σ.ab ‖cplx (comb2 σ.u σ.v (a, b))‖ s = (a, b) := by
  set w := comb2 σ.u σ.v (a, b)
  set ρ := ‖cplx w‖
  rcases (norm_nonneg (cplx w)).eq_or_lt with h0 | hρ
  · have hw : w = 0 := cplx_eq_zero.1 (norm_eq_zero.1 h0.symm)
    refine ⟨0, ⟨le_rfl, σ.α_pos.le⟩, ?_⟩
    show σ.ab ρ 0 = _
    rw [show ρ = 0 from h0.symm, ab_r0]
    exact comb_inj σ.pos.ne' (by rw [show comb2 σ.u σ.v (a, b) = 0 from hw]; simp [comb2])
  -- relative complex number
  set z : ℂ := ((a * σ.lu : ℝ) : ℂ) + ((b * σ.lv : ℝ) : ℂ) * Complex.exp (σ.α * Complex.I)
  have hz : ∀ s, ρ • dir (σ.t0 + s) = w ↔ (ρ : ℂ) * Complex.exp (s * Complex.I) = z := by
    intro s
    have e : comb2 σ.u σ.v (a, b) = (a * σ.lu) • dir σ.t0 + (b * σ.lv) • dir (σ.t0 + σ.α) := by
      rw [mul_smul, mul_smul, u_eq, v_eq]; rfl
    rw [show w = _ from e]
    constructor
    · intro h
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      simp only [dir, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        cos_add, sin_add] at h1 h2
      apply Complex.ext <;> simp only [z, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      · linear_combination cos σ.t0 * h1 + sin σ.t0 * h2 -
          (ρ * cos s - a * σ.lu - b * σ.lv * cos σ.α) * sin_sq_add_cos_sq σ.t0
      · linear_combination -sin σ.t0 * h1 + cos σ.t0 * h2 -
          (ρ * sin s - b * σ.lv * sin σ.α) * sin_sq_add_cos_sq σ.t0
    · intro h
      have h1 := congrArg Complex.re h; have h2 := congrArg Complex.im h
      simp only [z, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.ofReal_re, Complex.ofReal_im] at h1 h2
      ext <;> simp only [dir, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, cos_add, sin_add]
      · linear_combination cos σ.t0 * h1 - sin σ.t0 * h2
      · linear_combination sin σ.t0 * h1 + cos σ.t0 * h2
  have hρz : (ρ : ℂ) * Complex.exp (Complex.arg z * Complex.I) = z := by
    have hn : ‖z‖ = ρ := by
      have e : cplx w = Complex.exp (σ.t0 * Complex.I) * z := by
        have e : comb2 σ.u σ.v (a, b) = (a * σ.lu) • dir σ.t0 + (b * σ.lv) • dir (σ.t0 + σ.α) := by
          rw [mul_smul, mul_smul, u_eq, v_eq]; rfl
        rw [show w = _ from e]
        apply Complex.ext <;> simp only [z, cplx, dir, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, cos_add, sin_add, Complex.mul_re, Complex.mul_im,
          Complex.add_re, Complex.add_im, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
      show _ = ‖cplx w‖
      rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [← hn]; exact Complex.norm_mul_exp_arg_mul_I z
  have him : z.im = b * σ.lv * sin σ.α := by
    simp [z, Complex.exp_ofReal_mul_I_im]
  have hre : z.re = a * σ.lu + b * σ.lv * cos σ.α := by
    simp [z, Complex.exp_ofReal_mul_I_re]
  have := σ.lu_pos; have := σ.lv_pos; have := σ.sin_pos
  have him0 : 0 ≤ z.im := by rw [him]; positivity
  refine ⟨Complex.arg z, ⟨Complex.arg_nonneg_iff.2 him0, ?_⟩, ?_⟩
  · -- sin (α - arg z) ≥ 0
    have hnz : 0 < ‖z‖ := by
      by_contra hc
      have : z = 0 := norm_le_zero_iff.1 (not_lt.1 hc)
      rw [this] at hρz
      have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
      exact mul_ne_zero this (Complex.exp_ne_zero _) hρz
    have key : 0 ≤ sin (σ.α - Complex.arg z) := by
      have : ‖z‖ * sin (σ.α - Complex.arg z) = a * σ.lu * sin σ.α := by
        rw [sin_sub]
        linear_combination sin σ.α * Complex.norm_mul_cos_arg z -
          cos σ.α * Complex.norm_mul_sin_arg z + sin σ.α * hre - cos σ.α * him
      have : 0 ≤ ‖z‖ * sin (σ.α - Complex.arg z) := by rw [this]; positivity
      exact nonneg_of_mul_nonneg_right this hnz
    by_contra hc
    have := sin_neg_of_neg_of_neg_pi_lt (x := σ.α - Complex.arg z) (by linarith)
      (by linarith [Complex.arg_le_pi z, σ.α_pos])
    linarith
  · exact comb_inj σ.pos.ne' ((σ.comb_ab _ _).trans ((hz _).2 hρz))

end Sec
end
end Fried.Thurston
