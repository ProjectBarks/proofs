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
public import DegreeSixKernel.KernelCore.Defs
public import DegreeSixKernel.CubicSupply.ClassBound
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Contract `Classes` -/

set_option autoImplicit false

namespace CubicSupply

open NumberField

theorem classes : KernelCore.Contract.Classes := by
  obtain ⟨c, hc, h⟩ := classBound_complexCubic
  refine ⟨c, 1, hc, fun L _ _ hL => le_trans ?_ (h L hL)⟩
  have h3 : Module.finrank ℚ L = 3 := hL.1
  have hd : (2 : ℝ) < |(discr L : ℝ)| := by
    exact_mod_cast abs_discr_gt_two (K := L) (by rw [h3]; norm_num)
  have hl : 0 < Real.log |(discr L : ℝ)| := Real.log_pos (by linarith)
  rw [pow_one]
  gcongr
  linarith

end CubicSupply
end
