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

public import QuaternionKernel.Hyperbolic.Coords

/-!
# The axis of the diagonal torus and tubes around it

The standard axis is `{transl s • o | s : ℝ}`. `along g` is the parameter of the point of the
axis nearest to `g • o` and `axisDist g` is the distance to it. For a general axis, conjugate
by a fixed `h` and use `axisPt h s`.
-/

@[expose] public section

namespace QuaternionKernel.Hyperbolic

open RCLike Real
open scoped ComplexConjugate

noncomputable section

variable {𝕜 : Type} [RCLike 𝕜]

/-- `cosh` of the distance from `g • o` to the standard axis. -/
def rad (g : SL2 𝕜) : ℝ := √(rowA g * rowC g)

/-- Signed position along the standard axis of the point nearest to `g • o`. -/
def along (g : SL2 𝕜) : ℝ := (log (rowA g) - log (rowC g)) / 2

/-- Distance from `g • o` to the standard axis. -/
def axisDist (g : SL2 𝕜) : ℝ := arcosh (rad g)

theorem rad_sq (g : SL2 𝕜) : rad g ^ 2 = rowA g * rowC g :=
  sq_sqrt (mul_pos (rowA_pos g) (rowC_pos g)).le

theorem one_le_rad (g : SL2 𝕜) : 1 ≤ rad g := one_le_sqrt.2 (one_le_rowA_mul_rowC g)

theorem rad_pos (g : SL2 𝕜) : 0 < rad g := one_pos.trans_le (one_le_rad g)

theorem norm_rowB_sq (g : SL2 𝕜) : ‖rowB g‖ ^ 2 = rad g ^ 2 - 1 := by
  rw [rad_sq, rowA_mul_rowC, ← normSq_eq_def']; ring

theorem exp_along (g : SL2 𝕜) : exp (along g) = rad g / rowC g := by
  have hC := rowC_pos g
  have hA := rowA_pos g
  rw [← sq_eq_sq₀ (exp_pos _).le (div_pos (rad_pos g) hC).le, ← exp_nat_mul, div_pow, rad_sq]
  have : ((2 : ℕ) : ℝ) * along g = log (rowA g) - log (rowC g) := by unfold along; push_cast; ring
  rw [this, exp_sub, exp_log hA, exp_log hC]
  field_simp

theorem rowA_eq_along (g : SL2 𝕜) : rowA g = rad g * exp (along g) := by
  rw [exp_along, mul_div_assoc', ← sq, rad_sq, mul_div_cancel_right₀ _ (rowC_pos g).ne']

theorem rowC_eq_along (g : SL2 𝕜) : rowC g = rad g * exp (-along g) := by
  rw [exp_neg, exp_along, inv_div, mul_div_cancel₀ _ (rad_pos g).ne']

theorem axisDist_nonneg (g : SL2 𝕜) : 0 ≤ axisDist g := arcosh_nonneg (one_le_rad g)

@[simp] theorem cosh_axisDist (g : SL2 𝕜) : cosh (axisDist g) = rad g :=
  cosh_arcosh (one_le_rad g)

@[simp] theorem sinh_axisDist (g : SL2 𝕜) : sinh (axisDist g) = ‖rowB g‖ := by
  rw [axisDist, sinh_arcosh (one_le_rad g), ← norm_rowB_sq, sqrt_sq (norm_nonneg _)]

@[simp] theorem rad_transl (s : ℝ) : rad (transl (𝕜 := 𝕜) s) = 1 := by
  rw [rad, rowA_transl, rowC_transl, ← exp_add]; simp

@[simp] theorem along_transl (s : ℝ) : along (transl (𝕜 := 𝕜) s) = s := by
  rw [along, rowA_transl, rowC_transl, log_exp, log_exp]; ring

@[simp] theorem axisDist_transl (s : ℝ) : axisDist (transl (𝕜 := 𝕜) s) = 0 := by
  simp [axisDist]

@[simp] theorem along_one : along (1 : SL2 𝕜) = 0 := by simp [along]
@[simp] theorem axisDist_one : axisDist (1 : SL2 𝕜) = 0 := by simp [axisDist, rad]

/-- Hyperbolic Pythagoras. -/
theorem cosh_hdist_transl (g : SL2 𝕜) (s : ℝ) :
    cosh (hdist g (transl s)) = rad g * cosh (along g - s) := by
  rw [cosh_hdist, rowA_transl, rowC_transl, rowB_transl, rowA_eq_along g, rowC_eq_along g,
    cosh_eq (along g - s)]
  have e1 : exp (along g - s) = exp (along g) * exp (-s) := by rw [← exp_add, sub_eq_add_neg]
  have e2 : exp (-(along g - s)) = exp (-along g) * exp s := by rw [← exp_add]; ring_nf
  rw [e1, e2]; simp; ring

@[simp] theorem hdist_transl_along (g : SL2 𝕜) : hdist g (transl (along g)) = axisDist g := by
  apply cosh_injOn (hdist_nonneg _ _) (axisDist_nonneg g)
  rw [cosh_hdist_transl, sub_self, cosh_zero, mul_one, cosh_axisDist]

theorem axisDist_le_hdist_transl (g : SL2 𝕜) (s : ℝ) : axisDist g ≤ hdist g (transl s) := by
  rw [← abs_of_nonneg (axisDist_nonneg g), abs_le_hdist_iff_cosh, cosh_axisDist,
    cosh_hdist_transl]
  exact le_mul_of_one_le_right (rad_pos g).le (one_le_cosh _)

theorem cosh_hdist_along (g h : SL2 𝕜) :
    cosh (hdist g h) = rad g * rad h * cosh (along g - along h) - re (rowB g * conj (rowB h)) := by
  rw [cosh_hdist, rowA_eq_along g, rowC_eq_along g, rowA_eq_along h, rowC_eq_along h,
    cosh_eq (along g - along h)]
  have e1 : exp (along g - along h) = exp (along g) * exp (-along h) := by
    rw [← exp_add, sub_eq_add_neg]
  have e2 : exp (-(along g - along h)) = exp (-along g) * exp (along h) := by
    rw [← exp_add]; ring_nf
  rw [e1, e2]; ring

/-- The projection to the axis is `1`-Lipschitz. -/
theorem abs_along_sub_le (g h : SL2 𝕜) : |along g - along h| ≤ hdist g h := by
  rw [abs_le_hdist_iff_cosh, cosh_hdist_along]
  have h1 := (abs_le.1 (abs_re_rowB_le g h)).2
  have hg := one_le_rad g
  have hh := one_le_rad h
  have hc := one_le_cosh (along g - along h)
  have h2 : ‖rowB g‖ * ‖rowB h‖ ≤ rad g * rad h - 1 := by
    have hpos : 0 ≤ rad g * rad h - 1 := by nlinarith
    refine (abs_le_of_sq_le_sq' ?_ hpos).2
    rw [mul_pow, norm_rowB_sq, norm_rowB_sq]
    nlinarith [sq_nonneg (rad g - rad h)]
  have h3 : 1 ≤ rad g * rad h := by nlinarith
  nlinarith

/-! ## Action of the diagonal torus -/

theorem rad_dg_mul {u : 𝕜} (hu : u ≠ 0) (g : SL2 𝕜) : rad (dg u * g) = rad g := by
  have := (normSq_pos.2 hu).ne'
  rw [rad, rad, rowA_dg_mul hu, rowC_dg_mul hu]
  congr 1; field_simp

@[simp] theorem axisDist_dg_mul (u : 𝕜) (g : SL2 𝕜) : axisDist (dg u * g) = axisDist g := by
  by_cases hu : u = 0
  · simp [dg, hu]
  · rw [axisDist, axisDist, rad_dg_mul hu]

theorem along_dg_mul {u : 𝕜} (hu : u ≠ 0) (g : SL2 𝕜) : along (dg u * g) = along g + tlen u := by
  have hn := (normSq_pos.2 hu).ne'
  rw [along, along, rowA_dg_mul hu, rowC_dg_mul hu, log_mul hn (rowA_pos g).ne',
    log_mul (inv_ne_zero hn) (rowC_pos g).ne', log_inv, ← exp_tlen hu, log_exp]
  ring

@[simp] theorem along_transl_mul (s : ℝ) (g : SL2 𝕜) : along (transl s * g) = along g + s := by
  rw [transl, along_dg_mul (ofReal_exp_ne_zero _), tlen_exp]

@[simp] theorem axisDist_transl_mul (s : ℝ) (g : SL2 𝕜) :
    axisDist (transl s * g) = axisDist g := axisDist_dg_mul _ _

theorem hdist_dg_mul_transl {u : 𝕜} (hu : u ≠ 0) (s : ℝ) :
    hdist (dg u * transl s) (transl (s + tlen u)) = 0 := by
  apply hdist_eq_zero_of_rows
  · rw [rowA_dg_mul hu, rowA_transl, rowA_transl, exp_add, exp_tlen hu, mul_comm]
  · rw [rowC_dg_mul hu, rowC_transl, rowC_transl, neg_add, exp_add, exp_neg (tlen u),
      exp_tlen hu, mul_comm]
  · rw [rowB_dg_mul hu]; simp

/-- A translation along the axis moves every point by at least its length. -/
theorem abs_tlen_le_hdist {u : 𝕜} (hu : u ≠ 0) (g : SL2 𝕜) : |tlen u| ≤ hdist g (dg u * g) := by
  have := abs_along_sub_le (dg u * g) g
  rwa [along_dg_mul hu, add_sub_cancel_left, hdist_comm] at this

theorem hdist_dg_mul_le {u : 𝕜} (hu : u ≠ 0) (g : SL2 𝕜) :
    hdist g (dg u * g) ≤ |tlen u| + 2 * axisDist g := by
  have h1 := hdist_triangle g (transl (along g)) (dg u * g)
  have h2 := hdist_triangle (transl (along g)) (transl (along g + tlen u)) (dg u * g)
  have h3 : hdist (transl (along g + tlen u)) (dg u * g) = axisDist g := by
    rw [hdist_comm, ← along_dg_mul hu, hdist_transl_along, axisDist_dg_mul]
  rw [hdist_transl_along] at h1
  rw [h3, hdist_transl, add_sub_cancel_left] at h2
  linarith

/-! ## General axes -/

/-- The point with parameter `s` on the axis `h • standard axis`. -/
def axisPt (h : SL2 𝕜) (s : ℝ) : SL2 𝕜 := h * transl s

@[simp] theorem hdist_axisPt (h : SL2 𝕜) (s t : ℝ) :
    hdist (axisPt h s) (axisPt h t) = |t - s| := by
  rw [axisPt, axisPt, hdist_mul_left, hdist_transl]

theorem conj_mul_axisPt {g h : SL2 𝕜} {u : 𝕜} (hg : g = h * dg u * h⁻¹) (x : SL2 𝕜) :
    g * x = h * (dg u * (h⁻¹ * x)) := by
  rw [hg]; simp [mul_assoc]

/-- `h diag(u, u⁻¹) h⁻¹` translates the axis through `h` by `tlen u`. -/
theorem hdist_conj_axisPt {g h : SL2 𝕜} {u : 𝕜} (hu : u ≠ 0) (hg : g = h * dg u * h⁻¹)
    (s : ℝ) : hdist (g * axisPt h s) (axisPt h (s + tlen u)) = 0 := by
  rw [conj_mul_axisPt hg, axisPt, axisPt, inv_mul_cancel_left, hdist_mul_left]
  exact hdist_dg_mul_transl hu s

theorem abs_tlen_le_hdist_conj {g h : SL2 𝕜} {u : 𝕜} (hu : u ≠ 0) (hg : g = h * dg u * h⁻¹)
    (x : SL2 𝕜) : |tlen u| ≤ hdist x (g * x) := by
  rw [conj_mul_axisPt hg, ← hdist_mul_left h⁻¹, inv_mul_cancel_left]
  exact abs_tlen_le_hdist hu _

/-- Displacement of a point within `ρ` of the axis. -/
theorem hdist_conj_le {g h x : SL2 𝕜} {u : 𝕜} {s ρ : ℝ} (hu : u ≠ 0)
    (hg : g = h * dg u * h⁻¹) (hx : hdist x (axisPt h s) ≤ ρ) :
    hdist x (g * x) ≤ |tlen u| + 2 * ρ := by
  have h1 := hdist_triangle x (axisPt h s) (g * x)
  have h2 := hdist_triangle (axisPt h s) (axisPt h (s + tlen u)) (g * x)
  have h3 : hdist (axisPt h (s + tlen u)) (g * x) = hdist x (axisPt h s) := by
    rw [← hdist_congr_left (hdist_conj_axisPt hu hg s), hdist_mul_left, hdist_comm]
  rw [h3, hdist_axisPt, add_sub_cancel_left] at h2
  linarith

/-- The tube of radius `ρ` around the axis through `h`. -/
def tube (h : SL2 𝕜) (ρ : ℝ) : Set (SL2 𝕜) := {x | axisDist (h⁻¹ * x) ≤ ρ}

theorem mem_tube_iff {h x : SL2 𝕜} {ρ : ℝ} :
    x ∈ tube h ρ ↔ ∃ s, hdist x (axisPt h s) ≤ ρ := by
  have e : ∀ s, hdist x (axisPt h s) = hdist (h⁻¹ * x) (transl s) := fun s => by
    rw [axisPt, ← hdist_mul_left h⁻¹, inv_mul_cancel_left]
  simp only [e, tube, Set.mem_ofPred_eq]
  exact ⟨fun H => ⟨_, by rwa [hdist_transl_along]⟩,
    fun ⟨s, H⟩ => (axisDist_le_hdist_transl _ s).trans H⟩

theorem hdist_conj_mem_Icc {g h x : SL2 𝕜} {u : 𝕜} {ρ : ℝ} (hu : u ≠ 0)
    (hg : g = h * dg u * h⁻¹) (hx : x ∈ tube h ρ) :
    hdist x (g * x) ∈ Set.Icc |tlen u| (|tlen u| + 2 * ρ) := by
  obtain ⟨s, hs⟩ := mem_tube_iff.1 hx
  exact ⟨abs_tlen_le_hdist_conj hu hg x, hdist_conj_le hu hg hs⟩

end

end QuaternionKernel.Hyperbolic
