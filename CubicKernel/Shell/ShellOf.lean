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
public import CubicKernel.Shell.Low3
public import CubicKernel.Shell.Equi

@[expose] public section

/-! # Shell from the orbital count -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.Sh

noncomputable section

open MeasureTheory Filter Finset CubicKernel.Core.MPf

variable {Z : Setup}

theorem exists_ball_of_sz (C : ℝ) : ∃ r, ∀ g : GR, sz Z g ≤ C → g ∈ ball r := by
  obtain ⟨r, h⟩ := bd_sz (Z := Z)
    (fun A : M3 ℝ ↦ ∑ i, ∑ j, |A i j - (1 : M3 ℝ) i j|)
    (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((continuous_id.matrix_elem i j).sub continuous_const).abs) C
  exact ⟨r, fun g hg ↦ (Real.le_norm_self _).trans (h g hg)⟩

theorem exists_sz_of_ball (r : ℝ) : ∃ C, ∀ g ∈ ball r, sz Z g ≤ C :=
  ((isCompact_ball r).bddAbove_image (f := fun g : GR ↦ sz Z (mt g))
    (cont_cR.comp cont_mt).norm.continuousOn).imp fun _ h g hg ↦ h ⟨g, hg, rfl⟩

theorem finite_ball (r : ℝ) : {γ : Z.Gamma | toSL Z γ ∈ ball r}.Finite := by
  obtain ⟨C', hC'⟩ := exists_sz_of_ball (Z := Z) r
  refine Set.Finite.of_finite_image (f := Z.elt) ((finite_sz (Z := Z) C').subset ?_)
    fun g _ h _ e ↦ Subtype.ext (Subtype.ext (Units.ext e))
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨(CubicKernel.Arith.mem_gamma' _).1 g.2, hC' (toSL Z g) hg⟩

theorem exists_lat (Z : Setup) : ∃ Λ : Lat Z.Gamma, Λ.ι = toSL Z := by
  obtain ⟨C, hC⟩ := exists_cobounded (Z := Z)
  obtain ⟨r, hr⟩ := exists_ball_of_sz (Z := Z) C
  have cov : ∀ x : GR, ∃ γ, toSL Z γ * x ∈ ball r := fun x ↦ by
    obtain ⟨γ, h⟩ := hC x
    exact ⟨γ, hr _ h⟩
  exact ⟨⟨toSL Z, finite_ball, r, cov⟩, rfl⟩

theorem int_plat_pos {r : ℝ} (hr : 0 ≤ r) : 0 < ∫ g, plat r g ∂haar :=
  (cc_plat r).cont.integral_pos_of_hasCompactSupport_nonneg_nonzero (cc_plat r).hasSupp
    (plat_nonneg r) (x := 1) (by rw [plat_eq (show nrm 1 ≤ r by rwa [nrm_one])]; simp)

theorem shell_arith {Γ : Type} (μ : Γ →₀ ℝ) (hμ : ∀ g, 0 ≤ μ g) {A : Set Γ} (T : Finset Γ)
    {c reg κ k X : ℝ} (hpos : 0 ≤ κ * k / X ^ 6) (hcard : c * reg ≤ T.card)
    (hA : ∀ h ∈ T, h ∈ A) (hT : ∀ h ∈ T, κ * k / X ^ 6 ≤ μ h) :
    c * (κ * k) * reg / X ^ 6 ≤ mass μ A :=
  calc _ = c * reg * (κ * k / X ^ 6) := by ring
    _ ≤ T.card * (κ * k / X ^ 6) := by gcongr
    _ = ∑ _h ∈ T, κ * k / X ^ 6 := by simp
    _ ≤ ∑ h ∈ T, μ h := sum_le_sum hT
    _ ≤ _ := sum_le_mass _ hμ T hA

theorem Lat.mu_nonneg {Γ : Type} [Group Γ] (Λ : Lat Γ) {a : GR → ℝ} (ha : Cc a)
    (ha0 : ∀ x, 0 ≤ a x) (hκ : 0 ≤ Λ.kap a) (X : ℝ) (g : Γ) : 0 ≤ Λ.mu ha X g := by
  rw [Lat.mu_apply]; exact mul_nonneg hκ (kavg_nonneg ha0 _ _)

theorem Lat.le_mu {Γ : Type} [Group Γ] (Λ : Lat Γ) {a : GR → ℝ} (ha : Cc a)
    (hκ : 0 ≤ Λ.kap a) {X k : ℝ} {g : Γ} (h : k / X ^ 6 ≤ kavg a X (Λ.ι g)) :
    Λ.kap a * k / X ^ 6 ≤ Λ.mu ha X g := by
  rw [Lat.mu_apply, mul_div_assoc]; exact mul_le_mul_of_nonneg_left h hκ

theorem Lat.kap_pos {Γ : Type} [Group Γ] (Λ : Lat Γ) {a : GR → ℝ} (hA : 0 < ∫ x, a x ∂haar) :
    0 < Λ.kap a := div_pos Λ.vol_pos (by positivity)

/-- `Shell` follows from the orbital count. -/
theorem shell_of_orb (h : OrbCount Z) : Shell Z := by
  obtain ⟨Λ, hΛ⟩ := exists_lat Z
  obtain ⟨C, c, hc, hT⟩ := h
  obtain ⟨R, hR⟩ := exists_ball_of_sz (Z := Z) C
  obtain ⟨r, k, hr, hk, hge⟩ := exists_bump_ge R
  have hA := int_plat_pos hr
  have hκ := Λ.kap_pos hA
  have h0 := Λ.mu_nonneg (cc_plat r) (plat_nonneg r) hκ.le
  refine ⟨Λ.mu (cc_plat r), c * (Λ.kap (plat r) * k), by positivity, h0,
    Λ.equidistributes (cc_plat r) (plat_nonneg r) hA, ?_⟩
  filter_upwards [hT, eventually_ge_atTop (16 : ℝ)] with X hT hX g b c' hreg hch L _ _ t hL ht
  obtain ⟨T, hcard, hT⟩ := hT g b c' hreg hch L t hL ht
  refine shell_arith (Λ.mu (cc_plat r) X) (h0 X) T (by positivity) hcard
    (fun h hh ↦ (hT h hh).1) fun h hh ↦ Λ.le_mu _ hκ.le ?_
  obtain ⟨_, c₁, c₂, h1, h2, e⟩ := hT h hh
  rw [hΛ, e]
  exact hge X hX _ (hR _ h1) _ (hR _ h2)

end

end CubicKernel.Core.Sh
