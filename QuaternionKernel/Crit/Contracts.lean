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

public import QuaternionKernel.Crit.Defs

/-! Contracts between the parts. Each part `p` proves `theorem p : Crit.Contract.P`
in `QuaternionKernel/Crit/<Folder>/Main.lean`, taking the contracts it depends on as hypotheses. -/

@[expose] public section

namespace Crit.Contract

/-- Proved in `QuaternionKernel.Crit.Walk`. -/
def Walk : Prop := ModelBasics ∧ TreeWalk ∧ FarWeight

/-- Proved in `QuaternionKernel.Crit.Gap`. -/
def Gap : Prop := GapStatement

/-- Proved in `QuaternionKernel.Crit.Tests`, assuming `Gap`. -/
def Tests : Prop := TestStatement

/-- Proved in `QuaternionKernel.Crit.Words`. -/
def Words : Prop := WordStatement ∧ WordWitness

/-- Proved in `QuaternionKernel.Crit.Words`. -/
def EqualOrder : Prop := EqualOrderTests

/-- Proved in `QuaternionKernel.Crit.Criterion`, assuming `Tests`. -/
def Criterion : Prop := CriterionStatement ∧ Witness

end Crit.Contract
