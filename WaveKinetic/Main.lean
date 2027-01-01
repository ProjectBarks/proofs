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

public import WaveKinetic.FixedPoint

/-!
# Assembly

Absolute convergence of the collision integral and assembly of the main theorem.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.style.haveILetI false

@[expose] public section

section
/-! ## Assembly -/

open MeasureTheory Set Filter

namespace WaveKinetic.Frame

/-- The collision integral converges absolutely for every measure in `X_ρ`. -/
theorem integrable_collision {ρ : ℝ} (hρ : Adm ρ) {g : Measure ℝ} (hg : InX ρ g) {φ : ℝ → ℝ}
    (hφ : IsTest φ) : Integrable (fun p : ℝ × ℝ × ℝ => kernel φ p.1 p.2.1 p.2.2) (cube g) := by
  obtain ⟨R, hm⟩ := Ramp.exists_isMix hφ
  obtain ⟨hg, A, hA⟩ := hg
  have := sfinite hg
  have : SFinite (cube g) := by unfold cube; infer_instance
  have hR := hm.pos
  have hη := hm.cont
  obtain ⟨M, -, hM⟩ := Ramp.exists_bound_Ioc hη R
  have hθ := Ramp.integrable_theta hρ hg hA (S := 2 * R) (by positivity)
  have hint : Integrable (Function.uncurry fun p u => kr3 u p * deriv (deriv φ) u)
      ((cube g).prod (volume.restrict (Ioc 0 R))) := by
    refine ((Ramp.integrable_cube hθ hθ hθ).mul_prod (integrable_const M)).mono'
      ((Ramp.measurable_kr3₂.comp measurable_swap).mul
        (hη.measurable.comp measurable_snd)).aestronglyMeasurable ?_
    have h1 : ∀ᵐ q ∂((cube g).prod (volume.restrict (Ioc (0 : ℝ) R))), q.2 ∈ Ioc 0 R :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    have h2 : ∀ᵐ q ∂((cube g).prod (volume.restrict (Ioc (0 : ℝ) R))),
        0 ≤ q.1.1 ∧ 0 ≤ q.1.2.1 ∧ 0 ≤ q.1.2.2 :=
      Measure.quasiMeasurePreserving_fst.ae (Ramp.ae_cube hg)
    filter_upwards [h1, h2] with q hq ⟨a1, a2, a3⟩
    simp only [Function.uncurry]
    rw [Ramp.kr3_eq _ a1 a2 a3, norm_mul, Real.norm_of_nonneg (Ramp.k_nonneg _ _ _ _)]
    have := Ramp.k_le_theta' hq.1 hq.2 a1 a2 a3
    exact mul_le_mul this (hM _ hq) (norm_nonneg _) ((Ramp.k_nonneg _ _ _ _).trans this)
  exact hint.integral_prod_left.congr
    ((Ramp.ae_cube hg).mono fun p hp => (Ramp.kernel_mix hm hp.1 hp.2.1 hp.2.2).symm)

theorem main :
    KernelSpec ∧ ∀ ρ : ℝ, 1 / 2 < ρ → ρ < 1 → Existence ρ ∧ Scaling ρ ∧ Profiles ρ := by
  have hU := Ramp.upperC
  have hF := Ramp.finC
  have hL := Ramp.lowerC
  have hD := Ramp.dcontC
  have hA := Laws.aprioriC hU hF
  refine ⟨kernelC, fun ρ h1 h2 => ?_⟩
  have hρ : Adm ρ := ⟨h1, h2⟩
  have r0 := fun g => Ramp.rampC ρ hρ (Ici 0) (Or.inl rfl) g
  have r1 := fun g => Ramp.rampC ρ hρ (Ioi 0) (Or.inr rfl) g
  refine ⟨⟨fun g₀ hg₀ => ?_, ?_⟩, fun κ hκ hκ1 => ?_, ?_, fun Φ hΦ => ?_⟩
  · obtain ⟨g, e, hg⟩ := existC (Laws.bootC hU) hD ρ hρ g₀ hg₀
    exact ⟨g, e, (r0 g).2 hg⟩
  · obtain ⟨C, hC, h⟩ := hA ρ hρ
    exact ⟨C, hC, fun g A hg => h g A ((r0 g).1 hg)⟩
  · obtain ⟨c, C, L, a, b, d, h⟩ := Laws.scalingC hA hF hL ρ hρ κ hκ hκ1
    exact ⟨c, C, L, a, b, d, fun g A hg => h g A ((r0 g).1 hg)⟩
  · obtain ⟨Φ, B, R, ⟨a, b⟩, c⟩ := profExistC (Laws.fixedC hU) Laws.ssC hF hD ρ hρ
    exact ⟨Φ, B, R, ⟨a, (r1 _).2 b⟩, c⟩
  · exact Laws.structC hU hF hL Ramp.domC ρ hρ Φ hΦ.1 ((r1 _).1 hΦ.2)

end WaveKinetic.Frame
end

end
