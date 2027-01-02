/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/OrthogonalBracketUnitCompactness.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/OrthogonalBracketUnitCompactness.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.UnipotentBracketGroup

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Orthogonal Bracket Unit Compactness -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.OrthogonalBracketUnitCompactness.Construction

noncomputable section

/-! The compact orthogonal bracket operators form a compact subgroup
of the topological group of invertible continuous endomorphisms. -/

open _root_.ContinuousLinearMap Set

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]

theorem orthogonalBracketUnit_adjoint_eq_inv
    (B : L →L[ℝ] L →L[ℝ] L) (g : (L →L[ℝ] L)ˣ)
    (hg : (g : L →L[ℝ] L) ∈ OrthogonalBracketCompactness.Construction.orthogonalBracketOperators B) :
    adjoint (g : L →L[ℝ] L) = (↑g⁻¹ : L →L[ℝ] L) := by
  let : CompleteSpace L := FiniteDimensional.complete ℝ L
  have he : OrthogonalBracketAlgebra.Construction.orthogonalBracketEquiv B (g : L →L[ℝ] L) hg = ContinuousLinearEquiv.ofUnit g := by
    ext x
    rfl
  rw [OrthogonalBracketAlgebra.Construction.orthogonalBracketEquiv_adjoint B (g : L →L[ℝ] L) hg, he]
  rfl

def orthogonalBracketUnitGroup (B : L →L[ℝ] L →L[ℝ] L) : Subgroup (L →L[ℝ] L)ˣ where
  carrier := {g | (g : L →L[ℝ] L) ∈ OrthogonalBracketCompactness.Construction.orthogonalBracketOperators B}
  one_mem' := OrthogonalBracketAlgebra.Construction.orthogonalBracketOperators_one B
  mul_mem' := OrthogonalBracketAlgebra.Construction.orthogonalBracketOperators_mul B
  inv_mem' {g} hg := by
    let : CompleteSpace L := FiniteDimensional.complete ℝ L
    change (↑g⁻¹ : L →L[ℝ] L) ∈ OrthogonalBracketCompactness.Construction.orthogonalBracketOperators B
    rw [← orthogonalBracketUnit_adjoint_eq_inv B g hg]
    exact OrthogonalBracketAlgebra.Construction.orthogonalBracketOperators_adjoint B hg

theorem orthogonalBracketUnitGroup_isCompact (B : L →L[ℝ] L →L[ℝ] L) :
    IsCompact (orthogonalBracketUnitGroup B : Set (L →L[ℝ] L)ˣ) := by
  let : CompleteSpace L := FiniteDimensional.complete ℝ L
  let K := OrthogonalBracketCompactness.Construction.orthogonalBracketOperators B
  let : CompactSpace K := (isCompact_iff_compactSpace).mp (OrthogonalBracketCompactness.Construction.orthogonalBracketOperators_isCompact B)
  let f : K → (L →L[ℝ] L)ˣ := fun T => (OrthogonalBracketAlgebra.Construction.orthogonalBracketEquiv B T.val T.property).toUnit
  have hf : Continuous f := by
    apply Units.continuous_iff.mpr
    constructor
    · exact continuous_subtype_val
    · have he : (fun T : K => (↑(f T)⁻¹ : L →L[ℝ] L)) = fun T : K => adjoint T.val := by
        funext T
        exact (OrthogonalBracketAlgebra.Construction.orthogonalBracketEquiv_adjoint B T.val T.property).symm
      rw [he]
      exact adjoint.continuous.comp continuous_subtype_val
  have himage : f '' Set.univ = (orthogonalBracketUnitGroup B : Set (L →L[ℝ] L)ˣ) := by
    ext g
    constructor
    · rintro ⟨T, _, rfl⟩
      exact T.property
    · intro hg
      refine ⟨⟨(g : L →L[ℝ] L), hg⟩, Set.mem_univ _, ?_⟩
      apply Units.ext
      rfl
  rw [← himage]
  exact isCompact_univ.image hf

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.OrthogonalBracketUnitCompactness.Construction
