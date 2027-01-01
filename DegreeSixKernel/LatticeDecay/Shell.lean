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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LatticeDecay.Rl.Over
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The measure and the mass per double coset (§7 of the written proof) -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay

open LatticeDecay.Hq LatticeDecay.Rl NumberField Filter

/-- **Lemmas 13, 14 and Proposition 15 of the written proof.** -/
theorem shell : KernelCore.Contract.Shell := fun Z _ I ↦ by
  obtain ⟨E, hE⟩ := exists_RM I
  obtain ⟨Λ, hΛ⟩ := exists_Lat E
  obtain ⟨C, hC⟩ := exists_cov hE
  obtain ⟨R₁, hP⟩ := exists_place
  obtain ⟨μ, c, hc, hμ, heq, hmass⟩ := exists_measure_dbl Λ (gz I) cenS C R₁
    (fun g hg ↦ by rw [hΛ]; exact hC g hg) kset kset_sub kset_comm
  refine ⟨μ, c / 2, 0, by positivity, hμ, heq, ?_⟩
  filter_upwards [eventually_ge_atTop (400 : ℝ)] with X hX f hf L _ _ w hw hL ψ g hg
  obtain ⟨x₀, g₀, y₀, h1, h2, h3, h4, h5⟩ := hP hE X hX f hf L w hw hL ψ g hg
  rw [← hΛ] at h1 h5
  obtain ⟨T, hT, hsum⟩ := hmass X hX g x₀ g₀ y₀ _ (half_pos (Units.regulator_pos L)) h1 h2 h3 h4 h5
  rw [pow_zero, mul_one, show c / 2 * Units.regulator L = c * (Units.regulator L / 2) by ring]
  refine hsum.trans (LatticeDecay.Sh.sum_le_mass (μ X) (hμ X) T fun x hx ↦ ?_)
  obtain ⟨γ, hγ, δ, hδ, e⟩ := hT x hx
  exact ⟨γ, δ, hγ, hδ, e.symm⟩

end LatticeDecay
end
