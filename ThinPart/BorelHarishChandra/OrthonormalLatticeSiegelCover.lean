/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/OrthonormalLatticeSiegelCover.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/OrthonormalLatticeSiegelCover.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.StandardSiegelRepresentatives

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Orthonormal Lattice Siegel Cover -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.OrthonormalLatticeSiegelCover.Construction

noncomputable section

/-! The standard Siegel cover for the integral span of any prescribed
orthonormal coordinate basis. -/

open _root_.Module

theorem orthonormal_lattice_standard_siegel_cover
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    ∃ γ ∈ SubmoduleOrbit.Construction.submoduleImageStabilizer (LatticeFrameAction.Construction.matrixFrameIntegralAction b.toBasis)
        (Submodule.span ℤ (Set.range b)), StandardSiegelMatrix.Construction.IsStandardSiegelMatrix (g * γ).val := by
  let : DiscreteTopology (Submodule.span ℤ (Set.range b)) :=
    inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range b.toBasis)))
  let : IsZLattice ℝ (Submodule.span ℤ (Set.range b)) :=
    inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (Set.range b.toBasis)))
  have hlin : LinearIndependent ℤ b := b.toBasis.linearIndependent.restrict_scalars' ℤ
  let B : Basis (Fin n) ℤ (Submodule.span ℤ (Set.range b)) := Basis.span hlin
  exact StandardSiegelRepresentatives.Construction.standard_siegel_lattice_representatives _ B b (Basis.coe_span_apply hlin) g

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.OrthonormalLatticeSiegelCover.Construction
