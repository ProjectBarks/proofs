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
public import CubicKernel.KernelCount.Dom

@[expose] public section

/-! # Integration over SL3(Z)\SL3(R) -/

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
open scoped ENNReal Pointwise

/-- The fundamental domain. -/
def dom : Set GR := exists_dom.choose

theorem meas_dom : MeasurableSet dom := exists_dom.choose_spec.1

theorem dom_unique (x : GR) : ∃! γ : GZ, inc γ * x ∈ dom := exists_dom.choose_spec.2 x

/-- The measure on the quotient, realized on the fundamental domain. -/
def mu0 : Measure GR := haar.restrict dom

section

/-- The action of `SL₃(ℤ)`. -/
@[reducible] def act : MulAction GZ GR := MulAction.compHom GR inc
attribute [local instance] act

theorem smul_eq (γ : GZ) (x : GR) : γ • x = inc γ * x := rfl

local instance : MeasurableConstSMul GZ GR := ⟨fun γ ↦ measurable_const_mul (inc γ)⟩
local instance : SMulInvariantMeasure GZ GR haar :=
  ⟨fun γ _ _ ↦ measure_preimage_mul haar (inc γ) _⟩

theorem fd_of {D : Set GR} (hD : MeasurableSet D) (h : ∀ x, ∃! γ : GZ, inc γ * x ∈ D) :
    IsFundamentalDomain GZ D haar := IsFundamentalDomain.mk' hD.nullMeasurableSet h

theorem fd : IsFundamentalDomain GZ dom haar := fd_of meas_dom dom_unique

theorem dom_ne_top : haar dom ≠ ∞ := by
  refine ne_top_of_le_ne_top siegS_vol ?_
  rw [fd.measure_eq_tsum siegS]
  calc haar dom = haar (⋃ γ : GZ, γ • siegS ∩ dom) := by
        congr 1; ext x
        refine ⟨fun hx ↦ ?_, fun hx ↦ (Set.mem_iUnion.1 hx).choose_spec.2⟩
        obtain ⟨γ, hγ⟩ := exists_sieg x
        exact Set.mem_iUnion.2 ⟨γ⁻¹, Set.mem_inv_smul_set_iff.2 hγ, hx⟩
    _ ≤ _ := measure_iUnion_le _

theorem dom_ne_zero : haar dom ≠ 0 := fd.measure_ne_zero (NeZero.ne _)

theorem setInt_dom_eq {f : GR → ℝ} (hf : ∀ γ x, f (inc γ * x) = f x) (g : GR) :
    ∫ x in (fun x ↦ x * g) ⁻¹' dom, f x ∂haar = ∫ x in dom, f x ∂haar :=
  (fd_of (meas_dom.preimage (measurable_mul_const g)) fun x ↦ by
    simpa only [Set.mem_preimage, mul_assoc] using dom_unique (x * g)).setIntegral_eq fd hf

theorem unfold_tsum {f : GR → ℝ} (hf : Integrable f haar) :
    ∫ x in dom, ∑' γ : GZ, f (inc γ⁻¹ * x) ∂haar = ∫ x, f x ∂haar := by
  rw [integral_tsum (f := fun γ x ↦ f (inc γ⁻¹ * x)) (fun γ ↦ (hf.1.comp_measurePreserving
    (measurePreserving_mul_left haar (inc γ⁻¹))).restrict), fd.integral_eq_tsum' f hf]
  · rfl
  · change ∑' γ : GZ, ∫⁻ x in dom, ‖f (γ⁻¹ • x)‖ₑ ∂haar ≠ ∞
    rw [← fd.lintegral_eq_tsum' fun x ↦ ‖f x‖ₑ]
    exact hf.2.ne
end

instance : IsFiniteMeasure mu0 := isFiniteMeasure_restrict.2 dom_ne_top

instance : haar.IsMulRightInvariant := ⟨fun g ↦ by
  have h := Measure.isMulLeftInvariant_eq_smul (haar.map (· * g)) haar
  have h1 : ∫ x, tent 1 x ∂(haar.map (· * g)) = ∫ x, tent 1 x ∂haar :=
    ((MeasurableEquiv.mulRight g).measurableEmbedding.integral_map _).trans (integral_right g _)
  rw [h, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    mul_eq_right₀ (integral_tent_pos one_pos).ne'] at h1
  rw [h, show Measure.haarScalarFactor (haar.map (· * g)) haar = 1 from
    NNReal.coe_injective h1, one_smul]⟩

end

end CubicKernel.Core.BB
