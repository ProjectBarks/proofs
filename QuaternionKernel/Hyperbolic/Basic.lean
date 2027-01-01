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

public import Mathlib

/-!
# Hyperbolic space as a homogeneous space of `SL(2, 𝕜)`

`𝕜` is `ℝ` or `ℂ`. A matrix `g` stands for the point `g • o = g gᴴ` of the hyperbolic plane
or of hyperbolic 3-space, with curvature `-1`. The Hermitian matrix `g gᴴ` has entries
`[[rowA g, rowB g], [conj (rowB g), rowC g]]`.
-/

@[expose] public section

namespace QuaternionKernel.Hyperbolic

open RCLike Real
open scoped ComplexConjugate

noncomputable section

/-- The group `SL(2, 𝕜)`. -/
abbrev SL2 (𝕜 : Type) [CommRing 𝕜] : Type := Matrix.SpecialLinearGroup (Fin 2) 𝕜

/-- The element `[[a, b], [c, d]]` of `SL(2, 𝕜)`. -/
def mk2 {𝕜 : Type} [CommRing 𝕜] (a b c d : 𝕜) (h : a * d - b * c = 1) : SL2 𝕜 :=
  ⟨!![a, b; c, d], by rwa [Matrix.det_fin_two_of]⟩

section Entries

variable {𝕜 : Type} [CommRing 𝕜]

@[simp] theorem mk2_00 (a b c d : 𝕜) (h) : mk2 a b c d h 0 0 = a := rfl
@[simp] theorem mk2_01 (a b c d : 𝕜) (h) : mk2 a b c d h 0 1 = b := rfl
@[simp] theorem mk2_10 (a b c d : 𝕜) (h) : mk2 a b c d h 1 0 = c := rfl
@[simp] theorem mk2_11 (a b c d : 𝕜) (h) : mk2 a b c d h 1 1 = d := rfl

theorem det2 (g : SL2 𝕜) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  rw [← Matrix.det_fin_two]; exact g.2

theorem mul_apply (g h : SL2 𝕜) (i j : Fin 2) :
    (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
  change ((g : Matrix (Fin 2) (Fin 2) 𝕜) * h) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem inv_00 (g : SL2 𝕜) : g⁻¹ 0 0 = g 1 1 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
@[simp] theorem inv_01 (g : SL2 𝕜) : g⁻¹ 0 1 = -g 0 1 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
@[simp] theorem inv_10 (g : SL2 𝕜) : g⁻¹ 1 0 = -g 1 0 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
@[simp] theorem inv_11 (g : SL2 𝕜) : g⁻¹ 1 1 = g 0 0 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl

@[simp] theorem one_00 : (1 : SL2 𝕜) 0 0 = 1 := rfl
@[simp] theorem one_01 : (1 : SL2 𝕜) 0 1 = 0 := rfl
@[simp] theorem one_10 : (1 : SL2 𝕜) 1 0 = 0 := rfl
@[simp] theorem one_11 : (1 : SL2 𝕜) 1 1 = 1 := rfl

theorem ext2 {g h : SL2 𝕜} (h00 : g 0 0 = h 0 0) (h01 : g 0 1 = h 0 1) (h10 : g 1 0 = h 1 0)
    (h11 : g 1 1 = h 1 1) : g = h := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

end Entries

variable {𝕜 : Type} [RCLike 𝕜]

/-- The volume growth exponent `e = [𝕜 : ℝ]`: balls of radius `r` have volume about `exp (e r)`. -/
def growth (𝕜 : Type) [RCLike 𝕜] : ℕ := Module.finrank ℝ 𝕜

@[simp] theorem growth_real : growth ℝ = 1 := by simp [growth]
@[simp] theorem growth_complex : growth ℂ = 2 := by simp [growth, Complex.finrank_real_complex]

theorem growth_cases : growth 𝕜 = 1 ∨ growth 𝕜 = 2 := by
  have h1 : 0 < growth 𝕜 := Module.finrank_pos
  have h2 : growth 𝕜 ≤ 2 := RCLike.finrank_le_two 𝕜
  omega

/-! ## Hermitian coordinates -/

/-- Upper left entry of `g gᴴ`. -/
def rowA (g : SL2 𝕜) : ℝ := normSq (g 0 0) + normSq (g 0 1)

/-- Lower right entry of `g gᴴ`. -/
def rowC (g : SL2 𝕜) : ℝ := normSq (g 1 0) + normSq (g 1 1)

/-- Upper right entry of `g gᴴ`. -/
def rowB (g : SL2 𝕜) : 𝕜 := g 0 0 * conj (g 1 0) + g 0 1 * conj (g 1 1)

/-- Squared Frobenius norm. -/
def frob (g : SL2 𝕜) : ℝ := rowA g + rowC g

theorem rowA_mul_rowC (g : SL2 𝕜) : rowA g * rowC g = 1 + normSq (rowB g) := by
  have h : normSq (g 0 0 * g 1 1 - g 0 1 * g 1 0) = 1 := by rw [det2, normSq_one]
  simp only [rowA, rowB, rowC, normSq_apply, mul_re, mul_im, map_add, map_sub, conj_re,
    conj_im] at h ⊢
  linear_combination h

theorem rowA_nonneg (g : SL2 𝕜) : 0 ≤ rowA g := add_nonneg (normSq_nonneg _) (normSq_nonneg _)
theorem rowC_nonneg (g : SL2 𝕜) : 0 ≤ rowC g := add_nonneg (normSq_nonneg _) (normSq_nonneg _)

theorem one_le_rowA_mul_rowC (g : SL2 𝕜) : 1 ≤ rowA g * rowC g := by
  rw [rowA_mul_rowC]; linarith [normSq_nonneg (rowB g)]

theorem rowA_pos (g : SL2 𝕜) : 0 < rowA g := by
  refine (rowA_nonneg g).lt_of_ne fun h => ?_
  have := one_le_rowA_mul_rowC g
  rw [← h] at this; norm_num at this

theorem rowC_pos (g : SL2 𝕜) : 0 < rowC g := by
  refine (rowC_nonneg g).lt_of_ne fun h => ?_
  have := one_le_rowA_mul_rowC g
  rw [← h] at this; norm_num at this

theorem two_le_frob (g : SL2 𝕜) : 2 ≤ frob g := by
  unfold frob
  nlinarith [one_le_rowA_mul_rowC g, rowA_pos g, rowC_pos g, sq_nonneg (rowA g - rowC g)]

@[simp] theorem rowA_one : rowA (1 : SL2 𝕜) = 1 := by simp [rowA]
@[simp] theorem rowC_one : rowC (1 : SL2 𝕜) = 1 := by simp [rowC]
@[simp] theorem rowB_one : rowB (1 : SL2 𝕜) = 0 := by simp [rowB]
@[simp] theorem frob_one : frob (1 : SL2 𝕜) = 2 := by norm_num [frob]

@[simp] theorem frob_inv (g : SL2 𝕜) : frob g⁻¹ = frob g := by
  simp only [frob, rowA, rowC, inv_00, inv_01, inv_10, inv_11, normSq_neg]; ring

/-- `frob (g⁻¹ h)` in Hermitian coordinates. -/
theorem frob_inv_mul (g h : SL2 𝕜) :
    frob (g⁻¹ * h) = rowA g * rowC h + rowC g * rowA h - 2 * re (rowB g * conj (rowB h)) := by
  simp only [frob, rowA, rowB, rowC, mul_apply, inv_00, inv_01, inv_10, inv_11, normSq_apply,
    mul_re, mul_im, map_add, map_neg, conj_re, conj_im]
  ring

/-- Cauchy-Schwarz for the off-diagonal entries. -/
theorem abs_re_rowB_le (g h : SL2 𝕜) :
    |re (rowB g * conj (rowB h))| ≤ ‖rowB g‖ * ‖rowB h‖ := by
  simpa using abs_re_le_norm (rowB g * conj (rowB h))

/-! ## Distance -/

/-- The distance from `o` to `g • o`. -/
def disp (g : SL2 𝕜) : ℝ := arcosh (frob g / 2)

/-- The hyperbolic distance between `g • o` and `h • o`. -/
def hdist (g h : SL2 𝕜) : ℝ := disp (g⁻¹ * h)

theorem one_le_frob_half (g : SL2 𝕜) : 1 ≤ frob g / 2 := by linarith [two_le_frob g]

theorem disp_nonneg (g : SL2 𝕜) : 0 ≤ disp g := arcosh_nonneg (one_le_frob_half g)

@[simp] theorem cosh_disp (g : SL2 𝕜) : cosh (disp g) = frob g / 2 :=
  cosh_arcosh (one_le_frob_half g)

@[simp] theorem sinh_disp (g : SL2 𝕜) : sinh (disp g) = √((frob g / 2) ^ 2 - 1) :=
  sinh_arcosh (one_le_frob_half g)

@[simp] theorem disp_one : disp (1 : SL2 𝕜) = 0 := by simp [disp]

@[simp] theorem disp_inv (g : SL2 𝕜) : disp g⁻¹ = disp g := by simp [disp]

theorem disp_le_iff {g : SL2 𝕜} {r : ℝ} (hr : 0 ≤ r) : disp g ≤ r ↔ frob g ≤ 2 * cosh r := by
  rw [← abs_of_nonneg (disp_nonneg g), ← abs_of_nonneg hr, ← cosh_le_cosh, cosh_disp,
    abs_of_nonneg hr]
  constructor <;> intro h <;> linarith

theorem le_disp_iff {g : SL2 𝕜} {r : ℝ} (hr : 0 ≤ r) : r ≤ disp g ↔ 2 * cosh r ≤ frob g := by
  rw [← abs_of_nonneg (disp_nonneg g), ← abs_of_nonneg hr, ← cosh_le_cosh, cosh_disp,
    abs_of_nonneg hr]
  constructor <;> intro h <;> linarith

theorem disp_eq_iff {g : SL2 𝕜} {r : ℝ} (hr : 0 ≤ r) : disp g = r ↔ frob g = 2 * cosh r := by
  rw [le_antisymm_iff, disp_le_iff hr, le_disp_iff hr]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro h; constructor <;> linarith

/-- `exp (disp g)` is comparable to `frob g`. -/
theorem frob_half_le_exp_disp (g : SL2 𝕜) : frob g / 2 ≤ exp (disp g) := by
  rw [disp, exp_arcosh (one_le_frob_half g)]; linarith [sqrt_nonneg ((frob g / 2) ^ 2 - 1)]

theorem exp_disp_le_frob (g : SL2 𝕜) : exp (disp g) ≤ frob g := by
  have := cosh_disp g
  rw [cosh_eq] at this
  linarith [exp_pos (-disp g)]

theorem hdist_nonneg (g h : SL2 𝕜) : 0 ≤ hdist g h := disp_nonneg _

@[simp] theorem hdist_self (g : SL2 𝕜) : hdist g g = 0 := by simp [hdist]

@[simp] theorem hdist_one_left (g : SL2 𝕜) : hdist 1 g = disp g := by simp [hdist]

@[simp] theorem hdist_mul_left (k g h : SL2 𝕜) : hdist (k * g) (k * h) = hdist g h := by
  simp [hdist, mul_assoc]

theorem hdist_comm (g h : SL2 𝕜) : hdist g h = hdist h g := by
  rw [hdist, hdist, ← disp_inv]; simp

@[simp] theorem hdist_one_right (g : SL2 𝕜) : hdist g 1 = disp g := by simp [hdist]

theorem cosh_hdist (g h : SL2 𝕜) :
    cosh (hdist g h) = (rowA g * rowC h + rowC g * rowA h) / 2 - re (rowB g * conj (rowB h)) := by
  rw [hdist, cosh_disp, frob_inv_mul]; ring

theorem hdist_le_iff {g h : SL2 𝕜} {r : ℝ} (hr : 0 ≤ r) :
    hdist g h ≤ r ↔ frob (g⁻¹ * h) ≤ 2 * cosh r := disp_le_iff hr

theorem disp_mul_le_aux (g h : SL2 𝕜) : hdist g h ≤ disp g + disp h := by
  have key : ∀ k : SL2 𝕜, ((rowA k - rowC k) / 2) ^ 2 + ‖rowB k‖ ^ 2 = sinh (disp k) ^ 2 := by
    intro k
    rw [sinh_sq, cosh_disp, frob, (normSq_eq_def' _).symm]
    linear_combination (-1 : ℝ) * rowA_mul_rowC k
  have hcs : -((rowA g - rowC g) / 2 * ((rowA h - rowC h) / 2) + re (rowB g * conj (rowB h)))
      ≤ sinh (disp g) * sinh (disp h) := by
    have h1 := key g
    have h2 := key h
    have h3 := (abs_le.1 (abs_re_rowB_le g h)).1
    have s1 : 0 ≤ sinh (disp g) := sinh_nonneg_iff.2 (disp_nonneg g)
    have s2 : 0 ≤ sinh (disp h) := sinh_nonneg_iff.2 (disp_nonneg h)
    set x := (rowA g - rowC g) / 2
    set y := (rowA h - rowC h) / 2
    have : -(x * y) + ‖rowB g‖ * ‖rowB h‖ ≤ sinh (disp g) * sinh (disp h) := by
      apply abs_le_of_sq_le_sq' _ (mul_nonneg s1 s2) |>.2
      rw [mul_pow, ← h1, ← h2]
      nlinarith [sq_nonneg (x * ‖rowB h‖ + y * ‖rowB g‖)]
    linarith
  rw [← abs_of_nonneg (hdist_nonneg g h),
    ← abs_of_nonneg (add_nonneg (disp_nonneg g) (disp_nonneg h)), ← cosh_le_cosh, cosh_hdist,
    cosh_add, cosh_disp, cosh_disp, frob, frob]
  linarith

theorem disp_mul_le (g h : SL2 𝕜) : disp (g * h) ≤ disp g + disp h := by
  simpa [hdist] using disp_mul_le_aux g⁻¹ h

theorem hdist_triangle (g h k : SL2 𝕜) : hdist g k ≤ hdist g h + hdist h k := by
  have := disp_mul_le (g⁻¹ * h) (h⁻¹ * k)
  simpa [hdist, mul_assoc] using this

theorem abs_disp_sub_disp_le (g h : SL2 𝕜) : |disp g - disp h| ≤ hdist g h := by
  rw [abs_sub_le_iff]
  constructor
  · have := hdist_triangle 1 h g
    rw [hdist_one_left, hdist_one_left, hdist_comm h] at this; linarith
  · have := hdist_triangle 1 g h
    rw [hdist_one_left, hdist_one_left] at this; linarith

/-! ## The stabilizer of the origin -/

/-- `g` fixes the origin: `g ∈ SO(2)` or `g ∈ SU(2)`. -/
def IsK (g : SL2 𝕜) : Prop := frob g = 2

theorem rows_of_isK {g : SL2 𝕜} (hg : IsK g) : rowA g = 1 ∧ rowC g = 1 ∧ rowB g = 0 := by
  unfold IsK frob at hg
  have h1 := rowA_mul_rowC g
  have h2 := normSq_nonneg (rowB g)
  have h3 : (rowA g - 1) ^ 2 + normSq (rowB g) = 0 := by
    have : rowC g = 2 - rowA g := by linarith
    rw [this] at h1; linear_combination (-1 : ℝ) * h1
  have h4 : normSq (rowB g) = 0 := by nlinarith [sq_nonneg (rowA g - 1)]
  have h5 : rowA g = 1 := by nlinarith [sq_nonneg (rowA g - 1)]
  exact ⟨h5, by linarith, normSq_eq_zero.1 h4⟩

theorem isK_of_rows {g : SL2 𝕜} (hA : rowA g = 1) (hC : rowC g = 1) : IsK g := by
  unfold IsK frob; rw [hA, hC]; norm_num

theorem disp_eq_zero_iff {g : SL2 𝕜} : disp g = 0 ↔ IsK g := by
  rw [disp_eq_iff le_rfl, cosh_zero, IsK, mul_one]

theorem isK_one : IsK (1 : SL2 𝕜) := frob_one

theorem IsK.inv {g : SL2 𝕜} (hg : IsK g) : IsK g⁻¹ := by unfold IsK at *; rwa [frob_inv]

theorem IsK.mul {g h : SL2 𝕜} (hg : IsK g) (hh : IsK h) : IsK (g * h) := by
  rw [← disp_eq_zero_iff] at *
  exact le_antisymm (by simpa [hg, hh] using disp_mul_le g h) (disp_nonneg _)

theorem IsK.disp_mul_left {k : SL2 𝕜} (hk : IsK k) (g : SL2 𝕜) : disp (k * g) = disp g := by
  obtain ⟨hA, hC, hB⟩ := rows_of_isK hk.inv
  have : frob (k * g) = frob g := by
    have := frob_inv_mul k⁻¹ g
    rw [inv_inv, hA, hC, hB] at this
    rw [this]; simp [frob, add_comm]
  simp [disp, this]

theorem IsK.disp_mul_right {k : SL2 𝕜} (hk : IsK k) (g : SL2 𝕜) : disp (g * k) = disp g := by
  rw [← disp_inv, _root_.mul_inv_rev, hk.inv.disp_mul_left, disp_inv]

theorem IsK.hdist_mul_right {k : SL2 𝕜} (hk : IsK k) (g h : SL2 𝕜) :
    hdist g (h * k) = hdist g h := by
  rw [hdist, hdist, ← mul_assoc, hk.disp_mul_right]

theorem IsK.hdist_mul_right' {k : SL2 𝕜} (hk : IsK k) (g h : SL2 𝕜) :
    hdist (g * k) h = hdist g h := by
  rw [hdist_comm, hk.hdist_mul_right, hdist_comm]

/-- The maximal compact subgroup `SO(2)` or `SU(2)`. -/
def K (𝕜 : Type) [RCLike 𝕜] : Subgroup (SL2 𝕜) where
  carrier := {g | IsK g}
  mul_mem' := IsK.mul
  one_mem' := isK_one
  inv_mem' := IsK.inv

theorem hdist_eq_zero_iff {g h : SL2 𝕜} : hdist g h = 0 ↔ IsK (g⁻¹ * h) := disp_eq_zero_iff

theorem re_mul_conj_self (z : 𝕜) : re (z * conj z) = normSq z := by
  simp [normSq_apply]

/-- Two matrices give the same point iff their Hermitian coordinates agree. -/
theorem hdist_eq_zero_of_rows {g h : SL2 𝕜} (hA : rowA g = rowA h) (hC : rowC g = rowC h)
    (hB : rowB g = rowB h) : hdist g h = 0 := by
  have := rowA_mul_rowC h
  rw [hdist_eq_zero_iff, IsK, frob_inv_mul, hA, hC, hB, re_mul_conj_self]
  linear_combination 2 * this

end

end QuaternionKernel.Hyperbolic
