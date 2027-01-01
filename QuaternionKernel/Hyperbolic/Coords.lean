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

public import QuaternionKernel.Hyperbolic.Basic

/-!
# Coordinates, diagonal matrices and the action on Hermitian coordinates
-/

@[expose] public section

namespace QuaternionKernel.Hyperbolic

open RCLike Real
open scoped ComplexConjugate

noncomputable section

/-! ## Special matrices -/

section Special

variable {𝕜 : Type} [Field 𝕜]

/-- `diag(u, u⁻¹)`, or `1` when `u = 0`. -/
def dg (u : 𝕜) : SL2 𝕜 :=
  open Classical in if h : u = 0 then 1 else mk2 u 0 0 u⁻¹ (by simp [h])

theorem dg_entries {u : 𝕜} (hu : u ≠ 0) :
    dg u 0 0 = u ∧ dg u 0 1 = 0 ∧ dg u 1 0 = 0 ∧ dg u 1 1 = u⁻¹ := by
  simp [dg, hu]

@[simp] theorem dg_01 (u : 𝕜) : dg u 0 1 = 0 := by
  by_cases hu : u = 0 <;> simp [dg, hu]
@[simp] theorem dg_10 (u : 𝕜) : dg u 1 0 = 0 := by
  by_cases hu : u = 0 <;> simp [dg, hu]
theorem dg_00 {u : 𝕜} (hu : u ≠ 0) : dg u 0 0 = u := (dg_entries hu).1
theorem dg_11 {u : 𝕜} (hu : u ≠ 0) : dg u 1 1 = u⁻¹ := (dg_entries hu).2.2.2

@[simp] theorem dg_one : dg (1 : 𝕜) = 1 := ext2 (by simp [dg_00]) (by simp) (by simp) (by simp [dg_11])

theorem dg_mul {u v : 𝕜} (hu : u ≠ 0) (hv : v ≠ 0) : dg (u * v) = dg u * dg v := by
  have := mul_ne_zero hu hv
  apply ext2 <;> simp [mul_apply, dg_00, dg_11, hu, hv, this, mul_comm]

theorem dg_inv (u : 𝕜) : dg u⁻¹ = (dg u)⁻¹ := by
  by_cases hu : u = 0
  · simp [dg, hu]
  · apply ext2 <;> simp [dg_00, dg_11, hu]

/-- `g` is diagonal. -/
def IsDiag (g : SL2 𝕜) : Prop := g 0 1 = 0 ∧ g 1 0 = 0

theorem isDiag_dg (u : 𝕜) : IsDiag (dg u) := ⟨dg_01 u, dg_10 u⟩

theorem IsDiag.ne_zero {g : SL2 𝕜} (hg : IsDiag g) : g 0 0 ≠ 0 := by
  intro h
  have := det2 g
  rw [h, hg.1] at this; simp at this

theorem IsDiag.eq_dg {g : SL2 𝕜} (hg : IsDiag g) : g = dg (g 0 0) := by
  have h := det2 g
  rw [hg.1, zero_mul, sub_zero] at h
  exact ext2 (dg_00 hg.ne_zero).symm (by simp [hg.1]) (by simp [hg.2])
    (by rw [dg_11 hg.ne_zero]; exact eq_inv_of_mul_eq_one_right h)

/-- The unipotent matrix `[[1, z], [0, 1]]`. -/
def unip (z : 𝕜) : SL2 𝕜 := mk2 1 z 0 1 (by simp)

/-- The Weyl element `[[0, -1], [1, 0]]`. -/
def weyl : SL2 𝕜 := mk2 0 (-1) 1 0 (by simp)

end Special

variable {𝕜 : Type} [RCLike 𝕜]

/-! ## Action on Hermitian coordinates -/

theorem rowA_mul (g h : SL2 𝕜) : rowA (g * h) =
    normSq (g 0 0) * rowA h + normSq (g 0 1) * rowC h +
      2 * re (g 0 0 * conj (g 0 1) * rowB h) := by
  simp only [rowA, rowB, rowC, mul_apply, normSq_apply, mul_re, mul_im, map_add, conj_re, conj_im]
  ring

theorem rowC_mul (g h : SL2 𝕜) : rowC (g * h) =
    normSq (g 1 0) * rowA h + normSq (g 1 1) * rowC h +
      2 * re (g 1 0 * conj (g 1 1) * rowB h) := by
  simp only [rowA, rowB, rowC, mul_apply, normSq_apply, mul_re, mul_im, map_add, conj_re, conj_im]
  ring

theorem rowB_mul (g h : SL2 𝕜) : rowB (g * h) =
    g 0 0 * conj (g 1 0) * rowA h + g 0 1 * conj (g 1 1) * rowC h +
      g 0 0 * conj (g 1 1) * rowB h + g 0 1 * conj (g 1 0) * conj (rowB h) := by
  have key : ∀ z : 𝕜, ((normSq z : ℝ) : 𝕜) = z * conj z := fun z => by
    rw [mul_conj, normSq_eq_def']; push_cast; rfl
  simp only [rowA, rowB, rowC, mul_apply, key, map_add, map_mul,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

/-- Matrices with the same Hermitian coordinates are interchangeable on the right. -/
theorem rows_mul_congr (g : SL2 𝕜) {h h' : SL2 𝕜}
    (e : rowA h = rowA h' ∧ rowC h = rowC h' ∧ rowB h = rowB h') :
    rowA (g * h) = rowA (g * h') ∧ rowC (g * h) = rowC (g * h') ∧ rowB (g * h) = rowB (g * h') := by
  simp only [rowA_mul, rowC_mul, rowB_mul, e.1, e.2.1, e.2.2, and_self]

theorem IsK.rows_mul {k : SL2 𝕜} (hk : IsK k) (g : SL2 𝕜) :
    rowA (g * k) = rowA g ∧ rowC (g * k) = rowC g ∧ rowB (g * k) = rowB g := by
  obtain ⟨hA, hC, hB⟩ := rows_of_isK hk
  simpa using rows_mul_congr g (h := k) (h' := 1) (by simp [hA, hC, hB])

theorem rows_of_hdist_eq_zero {g h : SL2 𝕜} (e : hdist g h = 0) :
    rowA g = rowA h ∧ rowC g = rowC h ∧ rowB g = rowB h := by
  have := (hdist_eq_zero_iff.1 e).rows_mul g
  rw [mul_inv_cancel_left] at this
  exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩

theorem hdist_congr_right {h h' : SL2 𝕜} (e : hdist h h' = 0) (g : SL2 𝕜) :
    hdist g h = hdist g h' := by
  have := (hdist_eq_zero_iff.1 e).hdist_mul_right g h
  rw [mul_inv_cancel_left] at this; exact this.symm

theorem hdist_congr_left {h h' : SL2 𝕜} (e : hdist h h' = 0) (g : SL2 𝕜) :
    hdist h g = hdist h' g := by
  rw [hdist_comm, hdist_congr_right e, hdist_comm]

/-! ## Diagonal matrices -/

theorem rowA_dg_mul {u : 𝕜} (hu : u ≠ 0) (g : SL2 𝕜) : rowA (dg u * g) = normSq u * rowA g := by
  simp [rowA_mul, dg_00 hu]

theorem rowC_dg_mul {u : 𝕜} (hu : u ≠ 0) (g : SL2 𝕜) :
    rowC (dg u * g) = (normSq u)⁻¹ * rowC g := by
  simp [rowC_mul, dg_11 hu]

theorem rowB_dg_mul {u : 𝕜} (hu : u ≠ 0) (g : SL2 𝕜) :
    rowB (dg u * g) = u * conj u⁻¹ * rowB g := by
  simp [rowB_mul, dg_00 hu, dg_11 hu]

theorem frob_dg {u : 𝕜} (hu : u ≠ 0) : frob (dg u) = normSq u + (normSq u)⁻¹ := by
  simp [frob, rowA, rowC, dg_00 hu, dg_11 hu]

/-- The translation length `2 log |u|` of `diag(u, u⁻¹)`. -/
def tlen (u : 𝕜) : ℝ := 2 * log ‖u‖

theorem exp_tlen {u : 𝕜} (hu : u ≠ 0) : exp (tlen u) = normSq u := by
  rw [tlen, two_mul, exp_add, exp_log (norm_pos_iff.2 hu), mul_self_norm]

theorem disp_dg {u : 𝕜} (hu : u ≠ 0) : disp (dg u) = |tlen u| := by
  rw [disp_eq_iff (abs_nonneg _), frob_dg hu, cosh_abs, cosh_eq, exp_neg, exp_tlen hu]; ring

/-- Translation by `s` along the standard axis. -/
def transl (s : ℝ) : SL2 𝕜 := dg ((exp (s / 2) : ℝ) : 𝕜)

theorem ofReal_exp_ne_zero (s : ℝ) : ((exp s : ℝ) : 𝕜) ≠ 0 :=
  ofReal_ne_zero.2 (exp_pos s).ne'

@[simp] theorem tlen_exp (s : ℝ) : tlen ((exp (s / 2) : ℝ) : 𝕜) = s := by
  rw [tlen, norm_ofReal, abs_of_pos (exp_pos _), log_exp]; ring

theorem normSq_exp_half (s : ℝ) : normSq ((exp (s / 2) : ℝ) : 𝕜) = exp s := by
  rw [← exp_tlen (ofReal_exp_ne_zero _), tlen_exp]

@[simp] theorem transl_zero : transl (𝕜 := 𝕜) 0 = 1 := by simp [transl]

theorem transl_add (s t : ℝ) : transl (𝕜 := 𝕜) (s + t) = transl s * transl t := by
  rw [transl, transl, transl, ← dg_mul (ofReal_exp_ne_zero _) (ofReal_exp_ne_zero _),
    ← ofReal_mul, ← exp_add, add_div]

theorem transl_neg (s : ℝ) : transl (𝕜 := 𝕜) (-s) = (transl s)⁻¹ := by
  rw [transl, transl, ← dg_inv, ← ofReal_inv, ← exp_neg, neg_div]

@[simp] theorem disp_transl (s : ℝ) : disp (transl (𝕜 := 𝕜) s) = |s| := by
  rw [transl, disp_dg (ofReal_exp_ne_zero _), tlen_exp]

@[simp] theorem hdist_transl (s t : ℝ) :
    hdist (transl (𝕜 := 𝕜) s) (transl t) = |t - s| := by
  rw [hdist, ← transl_neg, ← transl_add, disp_transl, neg_add_eq_sub]

@[simp] theorem rowA_transl (s : ℝ) : rowA (transl (𝕜 := 𝕜) s) = exp s := by
  rw [← mul_one (transl s), transl, rowA_dg_mul (ofReal_exp_ne_zero _), normSq_exp_half]; simp

@[simp] theorem rowC_transl (s : ℝ) : rowC (transl (𝕜 := 𝕜) s) = exp (-s) := by
  rw [← mul_one (transl s), transl, rowC_dg_mul (ofReal_exp_ne_zero _), normSq_exp_half,
    exp_neg]; simp

@[simp] theorem rowB_transl (s : ℝ) : rowB (transl (𝕜 := 𝕜) s) = 0 := by
  rw [← mul_one (transl s), transl, rowB_dg_mul (ofReal_exp_ne_zero _)]; simp

/-! ## Upper half-space coordinates -/

/-- Height of `g • o` in the upper half-space model. -/
def ht (g : SL2 𝕜) : ℝ := (rowC g)⁻¹

/-- Horizontal coordinate of `g • o` in the upper half-space model. -/
def hor (g : SL2 𝕜) : 𝕜 := rowB g * (ht g : 𝕜)

theorem ht_pos (g : SL2 𝕜) : 0 < ht g := inv_pos.2 (rowC_pos g)

theorem rowC_eq_ht (g : SL2 𝕜) : rowC g = (ht g)⁻¹ := by rw [ht, inv_inv]

theorem rowB_eq_hor (g : SL2 𝕜) : rowB g = hor g * (rowC g : 𝕜) := by
  rw [hor, mul_assoc, ← ofReal_mul, ht, inv_mul_cancel₀ (rowC_pos g).ne']; simp

theorem rowA_eq_ht (g : SL2 𝕜) : rowA g = ht g + normSq (hor g) / ht g := by
  have h := rowA_mul_rowC g
  rw [rowB_eq_hor, normSq_mul] at h
  have hc : normSq ((rowC g : ℝ) : 𝕜) = rowC g ^ 2 := by
    rw [normSq_eq_def', norm_ofReal, sq_abs]
  rw [hc] at h
  have := (rowC_pos g).ne'
  rw [ht]; field_simp
  linear_combination h

@[simp] theorem ht_one : ht (1 : SL2 𝕜) = 1 := by simp [ht]
@[simp] theorem hor_one : hor (1 : SL2 𝕜) = 0 := by simp [hor]

/-- `cosh` of the distance in upper half-space coordinates. -/
theorem cosh_hdist_coords (g h : SL2 𝕜) :
    cosh (hdist g h) = (normSq (hor g - hor h) + ht g ^ 2 + ht h ^ 2) / (2 * ht g * ht h) := by
  rw [cosh_hdist, rowA_eq_ht, rowA_eq_ht, rowB_eq_hor g, rowB_eq_hor h, rowC_eq_ht, rowC_eq_ht,
    normSq_sub]
  have : hor g * (((ht g)⁻¹ : ℝ) : 𝕜) * conj (hor h * (((ht h)⁻¹ : ℝ) : 𝕜)) =
      (((ht g)⁻¹ * (ht h)⁻¹ : ℝ) : 𝕜) * (hor g * conj (hor h)) := by
    rw [map_mul, conj_ofReal, ofReal_mul]; ring
  rw [this, re_ofReal_mul]
  have := (ht_pos g).ne'
  have := (ht_pos h).ne'
  field_simp
  ring

/-- The affine matrix sending `o` to the point with horizontal coordinate `z` and
height `exp s`. -/
def aff (z : 𝕜) (s : ℝ) : SL2 𝕜 := unip z * transl s

@[simp] theorem rowC_aff (z : 𝕜) (s : ℝ) : rowC (aff z s) = exp (-s) := by
  rw [aff, rowC_mul]; simp [unip]

@[simp] theorem ht_aff (z : 𝕜) (s : ℝ) : ht (aff z s) = exp s := by
  rw [ht, rowC_aff, exp_neg, inv_inv]

theorem rowB_aff (z : 𝕜) (s : ℝ) : rowB (aff z s) = z * ((exp (-s) : ℝ) : 𝕜) := by
  rw [aff, rowB_mul]; simp [unip]

@[simp] theorem hor_aff (z : 𝕜) (s : ℝ) : hor (aff z s) = z := by
  rw [hor, rowB_aff, ht_aff, mul_assoc, ← ofReal_mul, ← exp_add]; simp

theorem hdist_eq_zero_of_coords {g h : SL2 𝕜} (h1 : ht g = ht h) (h2 : hor g = hor h) :
    hdist g h = 0 :=
  hdist_eq_zero_of_rows (by rw [rowA_eq_ht, rowA_eq_ht, h1, h2])
    (by rw [rowC_eq_ht, rowC_eq_ht, h1]) (by rw [rowB_eq_hor g, rowB_eq_hor h, h2, rowC_eq_ht,
      rowC_eq_ht, h1])

/-- Iwasawa decomposition: every point is `aff z s • o`. -/
theorem hdist_aff_self (g : SL2 𝕜) : hdist g (aff (hor g) (log (ht g))) = 0 :=
  hdist_eq_zero_of_coords (by rw [ht_aff, exp_log (ht_pos g)]) (by rw [hor_aff])

theorem coords_dg_mul {u : 𝕜} (hu : u ≠ 0) (g : SL2 𝕜) :
    ht (dg u * g) = normSq u * ht g ∧ hor (dg u * g) = u ^ 2 * hor g := by
  have h1 : ht (dg u * g) = normSq u * ht g := by
    rw [ht, rowC_dg_mul hu, mul_inv, inv_inv, ht]
  refine ⟨h1, ?_⟩
  have key : ((normSq u : ℝ) : 𝕜) = u * conj u := by
    rw [mul_conj, normSq_eq_def']; push_cast; rfl
  have hc : conj u ≠ 0 := by simpa using hu
  rw [hor, h1, rowB_dg_mul hu, ofReal_mul, key, RCLike.conj_inv, hor]
  field_simp

theorem coords_unip_mul (z : 𝕜) (g : SL2 𝕜) :
    ht (unip z * g) = ht g ∧ hor (unip z * g) = z + hor g := by
  have hC : rowC (unip z * g) = rowC g := by rw [rowC_mul]; simp [unip]
  have h1 : ht (unip z * g) = ht g := by rw [ht, hC, ht]
  refine ⟨h1, ?_⟩
  have hB : rowB (unip z * g) = z * rowC g + rowB g := by rw [rowB_mul]; simp [unip]
  rw [hor, hB, h1, add_mul, mul_assoc, ← ofReal_mul, ht, mul_inv_cancel₀ (rowC_pos g).ne', hor, ht]
  simp

theorem hdist_le_iff_cosh {g h : SL2 𝕜} {r : ℝ} (hr : 0 ≤ r) :
    hdist g h ≤ r ↔ cosh (hdist g h) ≤ cosh r := by
  rw [cosh_le_cosh, abs_of_nonneg (hdist_nonneg g h), abs_of_nonneg hr]

theorem abs_le_hdist_iff_cosh {g h : SL2 𝕜} {r : ℝ} :
    |r| ≤ hdist g h ↔ cosh r ≤ cosh (hdist g h) := by
  rw [cosh_le_cosh, abs_of_nonneg (hdist_nonneg g h)]

/-- A convenient criterion for closeness in coordinates. -/
theorem hdist_le_of_coords {g h : SL2 𝕜} {r : ℝ} (hr : 0 ≤ r)
    (H : normSq (hor g - hor h) + ht g ^ 2 + ht h ^ 2 ≤ 2 * cosh r * (ht g * ht h)) :
    hdist g h ≤ r := by
  rw [hdist_le_iff_cosh hr, cosh_hdist_coords,
    div_le_iff₀ (by have := ht_pos g; have := ht_pos h; positivity)]
  linarith

theorem coords_of_hdist_le {g h : SL2 𝕜} {r : ℝ} (H : hdist g h ≤ r) :
    normSq (hor g - hor h) + ht g ^ 2 + ht h ^ 2 ≤ 2 * cosh r * (ht g * ht h) := by
  have hr := (hdist_nonneg g h).trans H
  rw [hdist_le_iff_cosh hr, cosh_hdist_coords,
    div_le_iff₀ (by have := ht_pos g; have := ht_pos h; positivity)] at H
  linarith

theorem abs_log_ht_sub_le (g h : SL2 𝕜) : |log (ht g) - log (ht h)| ≤ hdist g h := by
  rw [abs_le_hdist_iff_cosh, cosh_hdist_coords, cosh_eq, exp_neg, exp_sub, exp_log (ht_pos g), exp_log (ht_pos h)]
  have := ht_pos g
  have := ht_pos h
  rw [le_div_iff₀ (by positivity)]
  have e : (ht g / ht h + (ht g / ht h)⁻¹) / 2 * (2 * ht g * ht h) = ht g ^ 2 + ht h ^ 2 := by
    field_simp
  rw [e]; linarith [normSq_nonneg (hor g - hor h)]

end

end QuaternionKernel.Hyperbolic
