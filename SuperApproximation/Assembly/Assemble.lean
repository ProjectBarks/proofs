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

public import SuperApproximation.Shared.DeepGrowth
public import SuperApproximation.Gap.Profinite
public import SuperApproximation.Assembly.AffineDeep
public import SuperApproximation.Multiplicity.Main

/-!
# Assembly of the main theorem
-/

@[expose] public section

set_option linter.all false

namespace Shared

theorem openness' : OpenC := Calculus.openness StrongApprox.strong StrongApprox.layers

/-- The main theorem from exact covers at large exponents and the construction of models. -/
theorem conclude_of (hC : DeepCoverC) (hS : AffSetupC) :
        ∀ (q₀ d : ℕ) (Ω : Finset (GL (Fin d) ℚ)), 1 ≤ q₀ →
      (∀ g ∈ Ω, SuperApproximation.InGL q₀ g) → (∀ g ∈ Ω, g⁻¹ ∈ Ω) →
      (1 ≤ d → Infinite (SuperApproximation.gen Ω) →
        (SuperApproximation.SuperApprox q₀ Ω ↔ SuperApproximation.IsPerfect (SuperApproximation.G0 Ω)) ∧ (SuperApproximation.IsPerfect (SuperApproximation.G0 Ω) → SuperApproximation.SpectralGap q₀ Ω)) ∧
      (SuperApproximation.IsSemisimple (SuperApproximation.G0 Ω) → SuperApproximation.SuperApprox q₀ Ω) ∧
      (SuperApproximation.IsAbsAlmostSimple (SuperApproximation.G0 Ω) → SuperApproximation.SuperApprox q₀ Ω) :=
  ProductTheory.Chain.conclude (deep_of_cover hC) StrongApprox.mult (affDeep' hC) hS
    Expansion.ProfiniteGap.spectralGap_of_superApprox

end Shared
