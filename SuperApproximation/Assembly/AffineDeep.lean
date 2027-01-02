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

public import SuperApproximation.Extraction.Main
public import SuperApproximation.Assembly.Chain
public import SuperApproximation.Adjoint.OpenMain

/-!
# Exact covers in `H ⋉ V` from exact covers in the adjoint model
-/

@[expose] public section

set_option linter.all false

namespace Shared

theorem affDeep' (hD : DeepCoverC) : AffDeepC :=
  affDeep (Calculus.openness StrongApprox.strong StrongApprox.layers) hD
    (vecSelection ProductTheory.Chain.selection)

end Shared
