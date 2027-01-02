/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/OperatorQROrthogonalTranslation.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/OperatorQROrthogonalTranslation.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.OperatorQRDiagonalTranslation

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Operator QR Orthogonal Translation -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.OperatorQROrthogonalTranslation.Construction

noncomputable section

/-! Left orthogonal translation preserves the diagonal and unipotent
QR coordinates. -/

theorem operatorQR_left_orthogonal
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L) (k g : (L →L[ℝ] L)ˣ)
    (hk : ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis k.val ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    OperatorQRVal.Construction.operatorQRCompactMatrix b (k * g) = ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis k.val * OperatorQRVal.Construction.operatorQRCompactMatrix b g ∧
      OperatorQRBasis.Construction.operatorQRDiagonal b (k * g) = OperatorQRBasis.Construction.operatorQRDiagonal b g ∧
      OperatorQRVal.Construction.operatorQRUnipotentMatrix b (k * g) = OperatorQRVal.Construction.operatorQRUnipotentMatrix b g := by
  apply OperatorQRDiagonalTranslation.Construction.operatorQR_kan_unique b (k * g) _ _ _
    ((Matrix.orthogonalGroup (Fin m) ℝ).mul_mem hk (OperatorQRVal.Construction.operatorQRCompactMatrix_orthogonal b g))
    (OperatorQRBasis.Construction.operatorQRDiagonal_pos b g) (OperatorQRVal.Construction.operatorQRUnipotentMatrix_unitriangular b g)
  change ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis (k.val * g.val) = _
  rw [map_mul, OperatorQRVal.Construction.operatorQR_kan_factorization b g]
  simp only [mul_assoc]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.OperatorQROrthogonalTranslation.Construction
