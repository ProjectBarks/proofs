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
public import DegreeSixKernel.KernelCore.Asm
public import DegreeSixKernel.KernelCore.Ob.Place
public import DegreeSixKernel.KernelCore.Ob.Near
public import DegreeSixKernel.LatticeDecay.Ei.Main
public import DegreeSixKernel.LayerExclusion.Arith
public import DegreeSixKernel.LayerExclusion.Iso
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Double cosets over one cubic. -/

set_option autoImplicit false

namespace KernelCore

theorem orbits : Contract.Orbits :=
  backC LatticeDecay.Ei.eichC
    (Ob.front_of LayerExclusion.arith LayerExclusion.iso OR.baseC (Ob.placed_of Ob.nearC) Ob.nearC)

end KernelCore
end
