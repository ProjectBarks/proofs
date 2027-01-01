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
public import DegreeSixKernel.CountCover.Mt.Core
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Central quotients of the congruence kernel

Central quotients of the congruence kernel have order at most two and vanish if the extension
splits at one isotropic place.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace CountCover

/-- **The bound on central quotients of the congruence kernel.** -/
theorem metaBound : KernelCore.Contract.Meta :=
  fun _ ⟨hO, _, hG⟩ hL _ hE _ _ hS X _ hN hc => Mt.metaBound ⟨hO, hL, (hG.2 X).2, hE, hS⟩ hN hc

end CountCover
end
