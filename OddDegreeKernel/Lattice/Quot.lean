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

public import OddDegreeKernel.Lattice.Vol
import all OddDegreeKernel.Lattice.Vol

/-! # Integration over SLₙ(ℤ)\SLₙ(ℝ) -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace DirectPart.K

noncomputable section

open MeasureTheory Filter Topology Finset LayerPart.Sh
variable {n : ℕ}
open scoped ENNReal Pointwise

/-- The fundamental domain. -/
def dom : Set (GR n) := exists_dom.choose

theorem meas_dom : MeasurableSet (dom (n := n)) := exists_dom.choose_spec.1

theorem dom_unique (x : (GR n)) : ∃! γ : (GZ n), inc γ * x ∈ dom := exists_dom.choose_spec.2 x

/-- The measure on the quotient, realized on the fundamental domain. -/
def mu0 : Measure (GR n) := haar.restrict dom

section

/-- The action of `SLₙ(ℤ)`. -/
@[reducible] def act : MulAction (GZ n) (GR n) := MulAction.compHom (GR n) inc
attribute [local instance] act

theorem smul_eq (γ : (GZ n)) (x : (GR n)) : γ • x = inc γ * x := rfl

local instance : MeasurableConstSMul (GZ n) (GR n) := ⟨fun γ ↦ measurable_const_mul (inc γ)⟩
local instance : SMulInvariantMeasure (GZ n) (GR n) haar :=
  ⟨fun γ _ _ ↦ measure_preimage_mul haar (inc γ) _⟩

theorem fd_of {D : Set (GR n)} (hD : MeasurableSet D) (h : ∀ x, ∃! γ : (GZ n), inc γ * x ∈ D) :
    IsFundamentalDomain (GZ n) D haar := IsFundamentalDomain.mk' hD.nullMeasurableSet h

theorem fd : IsFundamentalDomain (GZ n) (dom (n := n)) haar := fd_of meas_dom dom_unique

theorem dom_ne_top : haar (dom (n := n)) ≠ ∞ := dom_finite meas_dom dom_unique

theorem dom_ne_zero : haar (dom (n := n)) ≠ 0 := (fd (n := n)).measure_ne_zero (NeZero.ne _)

theorem setInt_dom_eq {f : (GR n) → ℝ} (hf : ∀ γ x, f (inc γ * x) = f x) (g : (GR n)) :
    ∫ x in (fun x ↦ x * g) ⁻¹' dom, f x ∂haar = ∫ x in dom, f x ∂haar :=
  (fd_of (meas_dom.preimage (measurable_mul_const g)) fun x ↦ by
    simpa only [Set.mem_preimage, mul_assoc] using dom_unique (x * g)).setIntegral_eq fd hf

theorem unfold_tsum {f : (GR n) → ℝ} (hf : Integrable f haar) :
    ∫ x in dom, ∑' γ : (GZ n), f (inc γ⁻¹ * x) ∂haar = ∫ x, f x ∂haar := by
  rw [integral_tsum (f := fun γ x ↦ f (inc γ⁻¹ * x)) (fun γ ↦ (hf.1.comp_measurePreserving
    (measurePreserving_mul_left haar (inc γ⁻¹))).restrict), fd.integral_eq_tsum' f hf]
  · rfl
  · change ∑' γ : (GZ n), ∫⁻ x in dom, ‖f (γ⁻¹ • x)‖ₑ ∂haar ≠ ∞
    rw [← fd.lintegral_eq_tsum' fun x ↦ ‖f x‖ₑ]
    exact hf.2.ne
end

instance : IsFiniteMeasure (mu0 (n := n)) := isFiniteMeasure_restrict.2 dom_ne_top

instance : (haar (G := GR n)).IsMulRightInvariant := ⟨fun g ↦ by
  have h := Measure.isMulLeftInvariant_eq_smul (haar.map (· * g)) haar
  have h1 : ∫ x, tent 1 x ∂(haar.map (· * g)) = ∫ x, tent 1 x ∂haar :=
    ((MeasurableEquiv.mulRight g).measurableEmbedding.integral_map _).trans (integral_right g _)
  rw [h, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    mul_eq_right₀ (integral_tent_pos one_pos).ne'] at h1
  rw [h, show Measure.haarScalarFactor (haar.map (· * g)) haar = 1 from
    NNReal.coe_injective h1, one_smul]⟩

end

end DirectPart.K
