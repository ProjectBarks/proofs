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
public import HyperbolicWaveMap.Defs

/-!
# Sanity checks

Checks that the definitions of `Challenge.lean` mean what the sources mean. Nothing in the proof
depends on this module.
-/

@[expose] public section

namespace HyperbolicWaveMap.Sanity

open Set Complex
open scoped ContDiff

noncomputable section

/-- `H2` is Mathlib's upper half plane set. -/
theorem H2_eq : H2 = UpperHalfPlane.upperHalfPlaneSet := rfl

/-- The right side of the equation in components. -/
theorem rhs_components (y a b c : ℝ) :
    -I * ((a - c : ℝ) + 2 * b * I : ℂ) / (y : ℂ) =
      ((2 * b / y : ℝ) : ℂ) + ((c - a) / y : ℝ) * I := by
  apply Complex.ext <;> simp

/-- The component form agrees with Krieger's equations (1), (2):
`□ log y = -(∂x·∂x)/y²` and `□(x/y) = (x/y)(∂y·∂y + ∂x·∂x)/y²`. -/
theorem krieger_iff {x y a c bX bY : ℝ} (hy : 0 < y) :
    (bY / y - c / y ^ 2 = -a / y ^ 2 ↔ bY = (c - a) / y) ∧
    (∀ b, bY = (c - a) / y →
      (bX / y - x * bY / y ^ 2 - 2 * b / y ^ 2 + 2 * x * c / y ^ 3 = x / y * ((c + a) / y ^ 2) ↔
        bX = 2 * b / y)) := by
  have h := hy.ne'
  refine ⟨?_, fun b hb => ?_⟩
  · constructor <;> intro e <;> field_simp at e ⊢ <;> linarith
  · subst hb
    have key : bX / y - x * ((c - a) / y) / y ^ 2 - 2 * b / y ^ 2 + 2 * x * c / y ^ 3
        - x / y * ((c + a) / y ^ 2) = (bX - 2 * b / y) / y := by
      field_simp; ring
    rw [← sub_eq_zero, key, div_eq_zero_iff, sub_eq_zero]
    simp [h]

/-- The Euler–Lagrange equations of `(∂X·∂X + ∂Y·∂Y)/Y²`:
`2 ∂·(∂X/Y²) = 0` and `2 ∂·(∂Y/Y²) = -2 (∂X·∂X + ∂Y·∂Y)/Y³`, expanded. -/
theorem euler_lagrange_iff {y a b c bX bY : ℝ} (hy : 0 < y) :
    (bX / y ^ 2 - 2 * b / y ^ 3 = 0 ↔ bX = 2 * b / y) ∧
    (bY / y ^ 2 - 2 * c / y ^ 3 = -(a + c) / y ^ 3 ↔ bY = (c - a) / y) := by
  have h := hy.ne'
  have k1 : bX / y ^ 2 - 2 * b / y ^ 3 = (bX - 2 * b / y) / y ^ 2 := by field_simp
  have k2 : bY / y ^ 2 - 2 * c / y ^ 3 - -(a + c) / y ^ 3 = (bY - (c - a) / y) / y ^ 2 := by
    field_simp; ring
  refine ⟨?_, ?_⟩
  · rw [k1, div_eq_zero_iff, sub_eq_zero]; simp [h]
  · rw [← sub_eq_zero, k2, div_eq_zero_iff, sub_eq_zero]; simp [h]

/-- The real contraction of two real fields given by their derivatives. -/
def rdot (u v : Fin 4 → ℝ) : ℝ := -u 0 * v 0 + ∑ i : Fin 3, u i.succ * v i.succ

/-- The equation in `IsWaveMap`, written with the derivatives of `Z`, is the pair of
component equations `□X = 2 ∂X·∂Y / Y` and `□Y = (∂Y·∂Y - ∂X·∂X)/Y`. -/
theorem equation_iff (Z : Field) (p : ℝ × E3) :
    let v : Fin 4 → ℂ := Fin.cons (dt Z p) fun i => dx i Z p
    let X := fun μ => (v μ).re
    let Y := fun μ => (v μ).im
    box Z p = -I * dot Z p / ((Z p).im : ℂ) ↔
      (box Z p).re = 2 * rdot X Y / (Z p).im ∧
      (box Z p).im = (rdot Y Y - rdot X X) / (Z p).im := by
  intro v X Y
  have hd : dot Z p = ((rdot X X - rdot Y Y : ℝ) + 2 * rdot X Y * I : ℂ) := by
    apply Complex.ext <;>
      simp [dot, rdot, X, Y, v, sq, Fin.sum_univ_three] <;> ring
  rw [hd, rhs_components, Complex.ext_iff]
  simp

/-- Dilation of the half plane is an isometry of `h`. -/
theorem dilation_isometry {l : ℝ} (hl : 0 < l) (Z V : ℂ) :
    ((l : ℂ) * Z ∈ H2 ↔ Z ∈ H2) ∧ hNorm (l * Z) (l * V) = hNorm Z V := by
  simp only [H2, mem_ofPred_eq, hNorm, im_ofReal_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hl.le]
  exact ⟨by constructor <;> intro h <;> nlinarith, mul_div_mul_left _ _ hl.ne'⟩

/-- The form asserted in the cone is self-similarity up to the isometry `Z ↦ l^w Z`. -/
theorem self_similar {Z : Field} {w : ℝ} {f : ℝ → ℂ}
    (h : ∀ t ∈ Ico (-1 : ℝ) 0, ∀ x : E3, ‖x‖ ≤ -t →
      Z (t, x) = (((-t) ^ w : ℝ) : ℂ) * f (‖x‖ / (-t)))
    {l t : ℝ} (hl : 0 < l) (ht : t ∈ Ico (-1 : ℝ) 0) (hlt : l * t ∈ Ico (-1 : ℝ) 0)
    {x : E3} (hx : ‖x‖ ≤ -t) :
    Z (l * t, l • x) = ((l ^ w : ℝ) : ℂ) * Z (t, x) := by
  have hn : ‖l • x‖ = l * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hl.le]
  rw [h _ hlt _ (by rw [hn]; nlinarith), h _ ht _ hx, hn, neg_mul_eq_mul_neg,
    Real.mul_rpow hl.le (by linarith [ht.2]), mul_div_mul_left _ _ hl.ne']
  push_cast; ring

/-- The compensating maps form a one-parameter group, and each is nontrivial for `l ≠ 1`. -/
theorem one_parameter {w l m : ℝ} (hw : 0 < w) (hl : 0 < l) (hm : 0 < m) :
    (l * m) ^ w = l ^ w * m ^ w ∧ (l ≠ 1 → l ^ w ≠ 1) := by
  refine ⟨Real.mul_rpow hl.le hm.le, fun h e => h ?_⟩
  have := congrArg (· ^ w⁻¹) e
  simpa [Real.rpow_rpow_inv hl.le hw.ne'] using this

/-- Inside the cone the speed at the center is forced by the form. -/
theorem rate_from_form {Z : Field} {w : ℝ} {f : ℝ → ℂ} (hw : 0 < w) (hf : f 0 ∈ H2)
    (h : ∀ t ∈ Ico (-1 : ℝ) 0, ∀ x : E3, ‖x‖ ≤ -t →
      Z (t, x) = (((-t) ^ w : ℝ) : ℂ) * f (‖x‖ / (-t)))
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 0) :
    hNorm (Z (t, 0)) (dt Z (t, 0)) = w * ‖f 0‖ / (f 0).im / (-t) := by
  have hs : 0 < -t := by linarith [ht.2]
  have hy : 0 < (f 0).im := hf
  have hax : ∀ s ∈ Ico (-1 : ℝ) 0, Z (s, 0) = (((-s) ^ w : ℝ) : ℂ) * f 0 := fun s hs => by
    simpa using h s hs 0 (by simpa using hs.2.le)
  have d1 : HasDerivAt (fun s : ℝ => (-s) ^ w) (-1 * w * (-t) ^ (w - 1)) t :=
    (hasDerivAt_neg' t).rpow_const (Or.inl hs.ne')
  have d2 : HasDerivAt (fun s : ℝ => Z (s, 0))
      (((-1 * w * (-t) ^ (w - 1) : ℝ) : ℂ) * f 0) t :=
    (d1.ofReal_comp.mul_const (f 0)).congr_of_eventuallyEq (by
      filter_upwards [Ico_mem_nhds ht.1 ht.2] with s hs using hax s hs)
  have hdt : dt Z (t, 0) = ((-1 * w * (-t) ^ (w - 1) : ℝ) : ℂ) * f 0 := by
    unfold dt
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht.1)]
    exact d2.deriv
  have hp : 0 < (-t) ^ (w - 1) := Real.rpow_pos_of_pos hs _
  have hq : (-t) ^ w = (-t) ^ (w - 1) * (-t) := by
    rw [← Real.rpow_add_one hs.ne']; ring_nf
  rw [hdt, hax t (Ioo_subset_Ico_self ht), hNorm, norm_mul, Complex.norm_real, im_ofReal_mul,
    hq, Real.norm_eq_abs, abs_of_neg (by nlinarith [mul_pos hw hp])]
  field_simp

/-- A constant map is a global wave map, so the class of wave maps is inhabited. -/
theorem const_wave_map (T : ℝ) : IsWaveMap T fun _ => I := by
  refine ⟨contDiffOn_const, fun p _ _ => ⟨by simp [H2], ?_⟩⟩
  have h1 : dt (fun _ => I) = fun _ => 0 := by funext p; simp [dt]
  have h2 : ∀ i, dx i (fun _ => I) = fun _ => 0 := by intro i; funext p; simp [dx]
  have h3 : dt (fun _ => 0) p = 0 := by simp [dt]
  have h4 : ∀ i, dx i (fun _ => 0) p = 0 := by intro i; simp [dx]
  simp only [box, dot, h1, h2, h3, h4]; simp

/-- The speed at the center is unbounded on `[-1, 0)`. -/
theorem unbounded {g₀ : ℝ} (hg : 0 < g₀) (M : ℝ) : ∃ t ∈ Ico (-1 : ℝ) 0, M < g₀ / (-t) := by
  set K := max M 0 + 1
  have hK : 0 < K := by positivity
  set s := min 1 (g₀ / K)
  have hs : 0 < s := lt_min one_pos (div_pos hg hK)
  refine ⟨-s, ⟨by linarith [min_le_left 1 (g₀ / K)], by linarith⟩, ?_⟩
  rw [neg_neg, lt_div_iff₀ hs]
  have : s * K ≤ g₀ := (le_div_iff₀ hK).1 (min_le_right _ _)
  have : M < K := by simp only [K]; linarith [le_max_left M 0]
  nlinarith

/-- A global-in-time wave map on `[-1, ∞) × R³` restricts to every finite horizon. -/
theorem restrict_global {W : Field} (h1 : ContDiffOn ℝ ∞ W (Ici (-1) ×ˢ univ))
    (h2 : ∀ p : ℝ × E3, -1 ≤ p.1 → W p ∈ H2 ∧ box W p = -I * dot W p / ((W p).im : ℂ))
    (T : ℝ) : IsWaveMap T W :=
  ⟨h1.mono (prod_mono Ico_subset_Ici_self le_rfl), fun p hp _ => h2 p hp⟩

end

end HyperbolicWaveMap.Sanity

end
