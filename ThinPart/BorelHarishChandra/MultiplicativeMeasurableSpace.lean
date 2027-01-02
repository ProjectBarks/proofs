/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/MultiplicativeMeasurableSpace.lean, Apache License 2.0.
Copyright 2026 Brandon Barker (modifications).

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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/MultiplicativeMeasurableSpace.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Multiplicative Measurable Space -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.MultiplicativeMeasurableSpace.Construction

noncomputable section

/-! Measurable structures and translation-invariant measures for an
additive group viewed through the multiplicative type synonym. -/

open _root_.MeasureTheory _root_.MeasureTheory.Measure

instance multiplicativeMeasurableSpace {E : Type*} [MeasurableSpace E] :
    MeasurableSpace (Multiplicative E) := ‹MeasurableSpace E›

instance multiplicativeBorelSpace {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] : BorelSpace (Multiplicative E) :=
  ‹BorelSpace E›

instance multiplicativeMeasurableMul {E : Type*} [Add E] [MeasurableSpace E] [MeasurableAdd E] :
    MeasurableMul (Multiplicative E) :=
  ⟨fun x => measurable_const_add x.toAdd, fun x => measurable_add_const x.toAdd⟩

theorem additiveHaar_isMulRightInvariant_multiplicative
    {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd E]
    (μ : Measure E) [IsAddRightInvariant μ] :
    IsMulRightInvariant (show Measure (Multiplicative E) from μ) := by
  constructor
  intro x
  exact map_add_right_eq_self μ x.toAdd

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.MultiplicativeMeasurableSpace.Construction
