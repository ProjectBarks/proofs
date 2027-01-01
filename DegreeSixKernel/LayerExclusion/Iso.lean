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
public import DegreeSixKernel.LayerExclusion.Iso.Fin
public import DegreeSixKernel.LayerExclusion.Iso.Real
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Local structure of the quaternion algebra `(r, β)` inside `D` -/

set_option autoImplicit false

namespace LayerExclusion

theorem iso : KernelCore.Ob.IsoC where
  fin _ _ hr _ _ _ _ _ _ _ _ Q v h _ _ := Iso.fin_hs Q hr v h
  real _ _ _ _ _ _ _ _ _ _ Q σ := Iso.real_neg Q σ

end LayerExclusion
end
