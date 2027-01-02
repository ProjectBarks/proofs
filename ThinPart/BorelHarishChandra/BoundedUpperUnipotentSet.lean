/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/BoundedUpperUnipotentSet.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/BoundedUpperUnipotentSet.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.UpperUnitriangularGroup

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Bounded Upper Unipotent Set -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.BoundedUpperUnipotentSet.Construction

noncomputable section

/-! Bounded entries define a compact subset of the full upper
unitriangular matrix group. -/

def boundedUpperUnipotentSet (m : ℕ) (c : ℝ) : Set (UpperUnitriangularGroup.Construction.upperUnitriangularMatrixGroup m) :=
  {n | ∀ i j, |n.val.val i j| ≤ c}

theorem boundedUpperUnipotentSet_isCompact (m : ℕ) (c : ℝ) :
    IsCompact (boundedUpperUnipotentSet m c) := by
  have he : boundedUpperUnipotentSet m c = Subtype.val ⁻¹'
      {n : (Matrix (Fin m) (Fin m) ℝ)ˣ | UpperUnitriangularMatrices.Construction.IsUpperUnitriangular n.val ∧ ∀ i j, |n.val i j| ≤ c} := by
    ext n
    exact ⟨fun h => ⟨n.property, h⟩, fun h => h.2⟩
  rw [he]
  exact (UpperUnitriangularGroup.Construction.upperUnitriangularMatrixGroup_isClosed m).isClosedEmbedding_subtypeVal.isCompact_preimage
    (UpperUnitriangularMatrices.Construction.bounded_upper_unitriangular_isCompact m c)

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.BoundedUpperUnipotentSet.Construction
