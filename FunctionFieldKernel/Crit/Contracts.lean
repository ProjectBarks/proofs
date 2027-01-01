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

public import FunctionFieldKernel.Crit.Defs

/-! The statements proved by the parts of `Crit`. A part may take the statements it depends on
as hypotheses. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Contract

/-- The statements on the walk. -/
def Walk : Prop := ModelBasics ∧ TreeWalk ∧ FarWeight

/-- The gap on induced representations. -/
def Gap : Prop := GapStatement

/-- The bound for tests, proved from `Gap`. -/
def Tests : Prop := TestStatement

/-- Short words in products of simple groups. -/
def Words : Prop := WordStatement ∧ WordWitness

/-- The equal-order tests. -/
def EqualOrder : Prop := EqualOrderTests

/-- The polynomial criterion, from `Tests`. -/
def Criterion : Prop := CriterionStatement ∧ Witness

end Crit.Contract
