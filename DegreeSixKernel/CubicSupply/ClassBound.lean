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
public import DegreeSixKernel.CubicSupply.Zeta.Bound
public import DegreeSixKernel.CubicSupply.FundUnit
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Class number times regulator of complex cubic fields -/

set_option autoImplicit false

namespace CubicSupply

open NumberField

/-- `c √|d_L| / log |d_L| ≤ h_L R_L` for every complex cubic field `L`. -/
theorem classBound_complexCubic : ∃ c : ℝ, 0 < c ∧ ∀ (L : Type) [Field L] [NumberField L],
    FU.IsCC L → c * √|(discr L : ℝ)| / Real.log |(discr L : ℝ)| ≤
      classNumber L * Units.regulator L := by
  obtain ⟨c, hc, h⟩ := Zeta.bound
  exact ⟨c, hc, fun L _ _ hL => h L hL.1 hL.not_isGalois⟩

end CubicSupply
end
