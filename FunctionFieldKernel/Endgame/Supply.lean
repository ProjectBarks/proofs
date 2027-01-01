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

public import FunctionFieldKernel.Endgame.Main
public import FunctionFieldKernel.Crit.Gap.Main
public import FunctionFieldKernel.Crit.Tests.Main

/-! # Proposition 17 with the test bound of `Crit` discharged -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Layers

/-- **Proposition 17** from the supply of Proposition 16. -/
theorem noCover {Γ W L : Type} [Group Γ] [MulAction Γ W] (M : Crit.Model Γ W)
    {logSize : L → ℝ} {good : L → Set Γ} (h : AbelianLayer.ExpSupply M logSize good) :
    AbelianLayer.NoCover M logSize good :=
  AbelianLayer.noCover (Crit.Tests.tests Crit.Gap.gap) M h

end Layers
