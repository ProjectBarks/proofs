/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/IntegralLattice.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/IntegralLattice.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Integral Lattice -/

namespace OAI

noncomputable section

namespace NumberTheory.ArithmeticGroups.Lattices

/-! Integral lattice stabilizers and actual archimedean realizations for Lattices.
An arithmetic presentation identifies the supplied groups and map with these
constructions. Only compact archimedean factors may be omitted. -/

open scoped Classical _root_.NumberField

/-- A discrete subgroup with a nonzero finite invariant quotient measure,
normalized here to be a probability measure. -/
def IntegralLattice.IsLattice {H : Type*} [Group H] [TopologicalSpace H] (Γ : Subgroup H) : Prop :=
  letI : MeasurableSpace (H ⧸ Γ) := borel (H ⧸ Γ)
  DiscreteTopology Γ ∧
    ∃ μ : MeasureTheory.Measure (H ⧸ Γ),
      MeasureTheory.IsProbabilityMeasure μ ∧
      MeasureTheory.SMulInvariantMeasure H (H ⧸ Γ) μ

end NumberTheory.ArithmeticGroups.Lattices

end

end OAI
