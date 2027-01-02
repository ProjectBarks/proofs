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

public import ThinPart.GapTheory.Assembly

@[expose] public section

set_option linter.all false

/-!
# The assembly for extended nonnegative reals
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Real
open scoped ENNReal

/-- `power_saving_of_bounds` for measures with values in `ℝ≥0∞`.  The conclusion is stated
with the convention `M_{≤R} = T_{2R}` of the headline. -/
theorem power_saving_of_bounds' {ι : Type*} (vol : ι → ℝ≥0∞) (deg : ι → ℝ) (iso : ι → Prop)
    (thin tr : ι → ℝ → ℝ≥0∞)
    {C₁ α₀ C₂ δ C₃ c η D₀ : ℝ}
    (hC₁ : 0 ≤ C₁) (hα₀ : 0 < α₀) (hC₂ : 0 ≤ C₂) (hδ : 0 < δ) (hC₃ : 0 ≤ C₃) (hc : 0 < c)
    (hη : 0 < η) (hvol : ∀ i, vol i ≠ ∞) (hdeg : ∀ i, 0 ≤ deg i)
    (hmono : ∀ i, Monotone (thin i)) (hle : ∀ i R, thin i R ≤ vol i)
    (htr : ∀ i R, 0 ≤ R →
      tr i R ≤ ENNReal.ofReal (exp (C₁ * (R + deg i)) * (vol i).toReal ^ (1 - α₀)))
    (hred : ∀ i R L, 0 ≤ R → 1 ≤ L →
      thin i R ≤ tr i (C₂ * (R + L)) + ENNReal.ofReal (C₂ * exp (-δ * L)) * vol i)
    (hiso : ∀ i, iso i → deg i ≤ D₀)
    (haniso : ∀ i, ¬ iso i →
      thin i (η * deg i) ≤ ENNReal.ofReal (C₃ * exp (-c * deg i)) * vol i) :
    ∃ α β V₀ : ℝ, 0 < α ∧ 0 < β ∧ 0 < V₀ ∧
      ∀ i, ENNReal.ofReal V₀ ≤ vol i →
        thin i (2 * (β * log (vol i).toReal)) ≤ ENNReal.ofReal ((vol i).toReal ^ (1 - α)) := by
  have hfin : ∀ i R, thin i R ≠ ∞ := fun i R => ne_top_of_le_ne_top (hvol i) (hle i R)
  have hmul : ∀ i (a : ℝ), 0 ≤ a → ENNReal.ofReal a * vol i ≠ ∞ := fun i a _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hvol i)
  obtain ⟨α, β, V₀, hα, hβ, hV₀, h⟩ := power_saving_of_bounds (fun i => (vol i).toReal) deg iso
    (fun i R => (thin i R).toReal) (fun i R => (tr i R).toReal) (D₀ := D₀) (C₃ := C₃)
    hC₁ hα₀ hC₂ hδ hc hη hdeg (fun i a b hab => ENNReal.toReal_mono (hfin i b) (hmono i hab))
    (fun i R hR => ENNReal.toReal_le_of_le_ofReal (by positivity) (htr i R hR))
    (fun i R L hR hL => by
      have ht : tr i (C₂ * (R + L)) ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (htr i _ (by positivity))
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ht, hmul i _ (by positivity)⟩)
        (hred i R L hR hL)
      rwa [ENNReal.toReal_add ht (hmul i _ (by positivity)), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)] at this)
    hiso
    (fun i hi => by
      have := ENNReal.toReal_mono (hmul i _ (by positivity)) (haniso i hi)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this)
  refine ⟨α, β / 2, V₀, hα, by positivity, hV₀, fun i hi => ?_⟩
  have hi' : V₀ ≤ (vol i).toReal := (ENNReal.ofReal_le_iff_le_toReal (hvol i)).1 hi
  rw [show 2 * (β / 2 * log (vol i).toReal) = β * log (vol i).toReal by ring]
  exact (ENNReal.le_ofReal_iff_toReal_le (hfin i _) (by positivity)).2 (h i hi')

end GapTheory
