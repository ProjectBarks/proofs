/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/UpperUnipotentBlockRetraction.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/UpperUnipotentBlockRetraction.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.UpperUnitriangularGroup
public import ThinPart.BorelHarishChandra.IdempotentGroupProduct

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Upper Unipotent Block Retraction -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.UpperUnipotentBlockRetraction.Construction

noncomputable section

/-! Projection to equal-weight blocks is a continuous retraction
of the upper unipotent group and supplies product coordinates. -/

open scoped Classical

def upperUnitriangularBlockProjection {n : ℕ} (w : Fin n → ℝ) (hw : Antitone w) :
    UpperUnitriangularGroup.Construction.upperUnitriangularMatrixGroup n →* UpperUnitriangularGroup.Construction.upperUnitriangularMatrixGroup n where
  toFun g := ⟨FilteredMatrixUnitProjection.Construction.weightBlockUnitProjection w (UpperUnitriangularGroup.Construction.upperUnitriangularFilteredHom w hw g),
    UpperUnitriangularGroup.Construction.weightBlockProjection_upper_unitriangular w g.val.val g.property⟩
  map_one' := by
    apply Subtype.ext
    exact map_one ((FilteredMatrixUnitProjection.Construction.weightBlockUnitProjection w).comp (UpperUnitriangularGroup.Construction.upperUnitriangularFilteredHom w hw))
  map_mul' g h := by
    apply Subtype.ext
    exact map_mul ((FilteredMatrixUnitProjection.Construction.weightBlockUnitProjection w).comp (UpperUnitriangularGroup.Construction.upperUnitriangularFilteredHom w hw)) g h

theorem upperUnitriangularBlockProjection_val {n : ℕ} (w : Fin n → ℝ) (hw : Antitone w)
    (g : UpperUnitriangularGroup.Construction.upperUnitriangularMatrixGroup n) :
    (upperUnitriangularBlockProjection w hw g).val.val = Weight.BlockProjection.Construction.weightBlockProjection w g.val.val := rfl

theorem upperUnitriangularBlockProjection_continuous {n : ℕ} (w : Fin n → ℝ) (hw : Antitone w) :
    Continuous (upperUnitriangularBlockProjection w hw) := by
  have hi : Continuous (UpperUnitriangularGroup.Construction.upperUnitriangularFilteredHom w hw) := continuous_subtype_val.subtype_mk _
  exact ((FilteredMatrixUnitProjection.Construction.weightBlockUnitProjection_continuous w).comp hi).subtype_mk _

theorem upperUnitriangularBlockProjection_idempotent {n : ℕ} (w : Fin n → ℝ) (hw : Antitone w)
    (g : UpperUnitriangularGroup.Construction.upperUnitriangularMatrixGroup n) :
    upperUnitriangularBlockProjection w hw (upperUnitriangularBlockProjection w hw g) =
      upperUnitriangularBlockProjection w hw g := by
  apply Subtype.ext
  apply Units.ext
  exact Weight.BlockProjection.Construction.weightBlockProjection_idempotent w g.val.val

def upperUnitriangularBlockProductHomeomorph {n : ℕ} (w : Fin n → ℝ) (hw : Antitone w) :
    (upperUnitriangularBlockProjection w hw).range × (upperUnitriangularBlockProjection w hw).ker ≃ₜ
      UpperUnitriangularGroup.Construction.upperUnitriangularMatrixGroup n :=
  IdempotentGroupProduct.Construction.idempotentGroupProductHomeomorph (upperUnitriangularBlockProjection w hw)
    (upperUnitriangularBlockProjection_continuous w hw) (upperUnitriangularBlockProjection_idempotent w hw)

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.UpperUnipotentBlockRetraction.Construction
