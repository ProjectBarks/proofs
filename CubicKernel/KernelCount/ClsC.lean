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

public import CubicKernel.Base
public import CubicKernel.KernelCount.Interface

@[expose] public section

/-! # Split of the classification -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.BB

noncomputable section

/-- Every integral unimodular ternary form that is not positive definite has a nonzero
integral isotropic vector. -/
def IsoVec : Prop := ∀ A : M3 ℤ, Unimod A → (∃ v, qf A v ≤ 0 ∧ v ≠ 0) → ∃ v, qf A v = 0 ∧ v ≠ 0

/-- The classification from the existence of isotropic vectors. -/
def ClassifyOf : Prop := IsoVec → Classify

end

end CubicKernel.Core.BB
