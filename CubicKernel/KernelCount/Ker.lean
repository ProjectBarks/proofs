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

public import CubicKernel.Base
public import CubicKernel.KernelCount.Cnt
public import CubicKernel.KernelCount.Surj

@[expose] public section

/-! # The kernel count in one cell -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.BB

noncomputable section

open MeasureTheory Filter Topology Finset CubicKernel.Core.Sh

/-- An element of `SL₃(ℝ)` from its matrix. -/
def mkG (M : M3 ℝ) (h : M.det = 1) : GR := ⟨M, h⟩

theorem mt_dX {X : ℝ} (hX : 0 < √X) : mt (dX √X) = dref X := mat_dX hX

theorem cell_eq {R X : ℝ} (hX : 0 < √X) {p₁ p₂ : GR} {γ : GZ}
    (h : InCell R X (mt p₁) (mt p₂) (castM ℝ (γ : M3 ℤ))) :
    ∃ c₁ c₂ : GR, Bnd R (mt c₁) ∧ Bnd R (mt c₂) ∧ inc γ = p₁ * (c₁ * dX √X * c₂) * p₂ := by
  obtain ⟨c₁, c₂, d1, d2, b1, b2, e⟩ := h
  refine ⟨mkG c₁ d1, mkG c₂ d2, b1, b2, Subtype.ext ?_⟩
  change mt (inc γ) = mt (p₁ * (mkG c₁ d1 * dX √X * mkG c₂ d2) * p₂)
  rw [mt_inc, e, mt_mul, mt_mul, mt_mul, mt_mul, mt_dX hX]
  simp only [mul_assoc]; rfl

theorem err_arith {K t m ε : ℝ} (hK : 0 ≤ K) (ht : 1 ≤ t) (hm : t ^ 100 / 2 ≤ m)
    (hε : 2 * K ≤ ε * t) (hε0 : 0 < ε) : K * t ^ 54 / m ≤ ε := by
  have ht0 : 0 < t := by linarith
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hm)]
  have : t ^ 55 ≤ t ^ 100 := pow_le_pow_right₀ ht (by norm_num)
  calc K * t ^ 54 = 2 * K * t ^ 54 / 2 := by ring
    _ ≤ ε * t * t ^ 54 / 2 := by gcongr
    _ = ε * (t ^ 55 / 2) := by ring
    _ ≤ ε * m := by gcongr; linarith

theorem exists_tscale {t₀ : ℝ} : ∀ᶠ X : ℝ in atTop, ∃ t, max t₀ 2 ≤ t ∧ X = t ^ 400 ∧
    X ^ (1 / 400 : ℝ) = t ∧ √X = t ^ 200 ∧ t ^ 100 / 2 ≤ mX √X ∧ 16 ≤ √X := by
  filter_upwards [eventually_ge_atTop ((max t₀ 2) ^ 400)] with X hX
  have h2 : (2 : ℝ) ≤ max t₀ 2 := le_max_right _ _
  have hX0 : 0 ≤ X := le_trans (by positivity) hX
  set t := X ^ (1 / 400 : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have e : X = t ^ 400 := by
    simp only [t]; rw [one_div]; exact (Real.rpow_inv_natCast_pow hX0 (n := 400) (by norm_num)).symm
  have ht : max t₀ 2 ≤ t := (pow_le_pow_iff_left₀ (by positivity) ht0 (by norm_num)).1 (e ▸ hX)
  have hs : √X = t ^ 200 := by
    rw [e, show t ^ 400 = (t ^ 200) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h16 : 16 ≤ √X := by
    rw [hs]
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ 200 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (h2.trans ht) _
  refine ⟨t, ht, e, rfl, hs, ?_, h16⟩
  have := (mX_spec h16).2.1
  have hs2 : √(√X) = t ^ 100 := by
    rw [hs, show t ^ 200 = (t ^ 100) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rwa [← Real.sqrt_eq_rpow, hs2] at this

theorem int_plat_pos' {r : ℝ} (hr : 0 ≤ r) : 0 < ∫ g, plat r g ∂haar :=
  (cc_plat r).cont.integral_pos_of_hasCompactSupport_nonneg_nonzero (cc_plat r).hasSupp
    (plat_nonneg r) (x := 1) (by rw [plat_eq (show nrm 1 ≤ r by rwa [nrm_one])]; simp)

theorem sq6 {X : ℝ} (hX : 0 ≤ X) : √X ^ 6 = X ^ 3 := by
  rw [show 6 = 2 * 3 from rfl, pow_mul, Real.sq_sqrt hX]

/-- The kernel count in one cell. -/
theorem kerCount : KerCount := by
  intro R
  obtain ⟨r, c, hr, hc, hge⟩ := exists_bump_ge (9 * (R + 1))
  have hI := int_plat_pos' hr
  have hV := lat.vol_pos
  set I := ∫ g, plat r g ∂haar
  set V := lat.I fun _ ↦ 1
  refine ⟨(2 * I) ^ 2 / (V * c), by positivity, fun q hq Φ ↦ ⟨1 / 400, by norm_num, fun ε hε ↦ ?_⟩⟩
  have : NeZero q := ⟨hq⟩
  set K := 2 * (Fintype.card (SL3 (ZMod q)) : ℝ) * (2 * (13 * (6 * (r + 2) + 1) ^ 3) ^ 9) *
    (2 * I) / c
  have hK : 0 ≤ K := by positivity
  filter_upwards [exists_tscale (t₀ := 2 * K / ε)] with X ⟨t, ht, e, hδ, hs, hm, h16⟩
  intro p₁ p₂ d1 d2 b1 b2 S hS
  rw [hδ] at b1 b2
  have ht1 : 1 ≤ t := le_trans (by norm_num) ((le_max_right _ _).trans ht)
  have hX0 : 0 ≤ X := by rw [e]; positivity
  have hY : 0 < √X := by linarith
  have h := card_le_of_kavg (cc_bmp (mkG p₁ d1) (mkG p₂ d2) (cc_plat r))
    (bmp_nonneg _ _ (plat_nonneg r)) (red_surj hq) Φ h16
    (fun y hy ↦ per_bmp_le (p₁ := mkG p₁ d1) (p₂ := mkG p₂ d2) hr ht1 b1 b2 hy) hc
    (pow_pos hY 6) S fun γ hγ ↦ by
      obtain ⟨c₁, c₂, k1, k2, e'⟩ := cell_eq (p₁ := mkG p₁ d1) (p₂ := mkG p₂ d2) hY (hS γ hγ).2
      refine ⟨(hS γ hγ).1, ?_⟩
      rw [Lat.ι, e']
      exact (hge _ h16 c₁ k1.nrm_le c₂ k2.nrm_le).trans (kavg_bmp _ _ (cc_plat r) (plat_nonneg r) _ _)
  rw [int_bmp _ _ (cc_plat r), sq6 hX0] at h
  refine h.trans (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (by positivity))
  · rw [dens, Nat.card_eq_fintype_card (α := SL3 (ZMod q))]
  · have := err_arith hK ht1 hm ((div_le_iff₀' hε).1 ((le_max_left _ _).trans ht)) hε
    refine le_trans (le_of_eq ?_) this
    simp only [K, I]; ring

end

end CubicKernel.Core.BB
