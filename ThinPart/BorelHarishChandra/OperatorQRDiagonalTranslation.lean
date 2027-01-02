/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/OperatorQRDiagonalTranslation.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/OperatorQRDiagonalTranslation.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.OperatorQRVal
public import ThinPart.BorelHarishChandra.MatrixKANUniqueness
public import ThinPart.BorelHarishChandra.UpperDiagonalConjugation

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Operator QR Diagonal Translation -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.OperatorQRDiagonalTranslation.Construction

noncomputable section

section

/-! The Gram--Schmidt QR factors agree with every positive-diagonal
KAN factorization of the same operator. -/

theorem operatorQR_kan_unique
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L) (g : (L →L[ℝ] L)ˣ)
    (K U : Matrix (Fin m) (Fin m) ℝ) (a : Fin m → ℝ)
    (hK : K ∈ Matrix.orthogonalGroup (Fin m) ℝ) (ha : ∀ i, 0 < a i)
    (hU : UpperUnitriangularMatrices.Construction.IsUpperUnitriangular U) (he : ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis g.val = K * Matrix.diagonal a * U) :
    OperatorQRVal.Construction.operatorQRCompactMatrix b g = K ∧ OperatorQRBasis.Construction.operatorQRDiagonal b g = a ∧ OperatorQRVal.Construction.operatorQRUnipotentMatrix b g = U :=
  MatrixKANUniqueness.Construction.matrix_kan_factorization_unique _ K _ U _ a (OperatorQRVal.Construction.operatorQRCompactMatrix_orthogonal b g) hK
    (OperatorQRBasis.Construction.operatorQRDiagonal_pos b g) ha (OperatorQRVal.Construction.operatorQRUnipotentMatrix_unitriangular b g) hU
    ((OperatorQRVal.Construction.operatorQR_kan_factorization b g).symm.trans he)

end

/-! Right multiplication by a positive diagonal scales the QR
diagonal and conjugates its unipotent factor. -/

open scoped Classical

theorem operatorQR_right_diagonal
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L) (g a : (L →L[ℝ] L)ˣ)
    (d : Fin m → ℝ) (hd : ∀ i, 0 < d i)
    (ha : ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis a.val = Matrix.diagonal d) :
    OperatorQRVal.Construction.operatorQRCompactMatrix b (g * a) = OperatorQRVal.Construction.operatorQRCompactMatrix b g ∧
      OperatorQRBasis.Construction.operatorQRDiagonal b (g * a) = (fun i => OperatorQRBasis.Construction.operatorQRDiagonal b g i * d i) ∧
      OperatorQRVal.Construction.operatorQRUnipotentMatrix b (g * a) = Matrix.diagonal (fun i => (d i)⁻¹) *
        OperatorQRVal.Construction.operatorQRUnipotentMatrix b g * Matrix.diagonal d := by
  let D := Matrix.diagonal (fun i => OperatorQRBasis.Construction.operatorQRDiagonal b g i * d i)
  have hDD : D * Matrix.diagonal (fun i => (d i)⁻¹) = Matrix.diagonal (OperatorQRBasis.Construction.operatorQRDiagonal b g) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt (hd i)), mul_one]
  have hU : UpperUnitriangularMatrices.Construction.IsUpperUnitriangular (Matrix.diagonal (fun i => (d i)⁻¹) *
      OperatorQRVal.Construction.operatorQRUnipotentMatrix b g * Matrix.diagonal d) := by
    simpa only [inv_inv] using (OperatorQRVal.Construction.operatorQRUnipotentMatrix_unitriangular b g).diagonal_conjugation
      (fun i => (d i)⁻¹) (fun i => inv_ne_zero (ne_of_gt (hd i)))
  apply operatorQR_kan_unique b (g * a) (OperatorQRVal.Construction.operatorQRCompactMatrix b g) _ _
    (OperatorQRVal.Construction.operatorQRCompactMatrix_orthogonal b g)
    (fun i => mul_pos (OperatorQRBasis.Construction.operatorQRDiagonal_pos b g i) (hd i)) hU
  change ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis (g.val * a.val) = _
  rw [map_mul, ha, OperatorQRVal.Construction.operatorQR_kan_factorization b g]
  change OperatorQRVal.Construction.operatorQRCompactMatrix b g * Matrix.diagonal (OperatorQRBasis.Construction.operatorQRDiagonal b g) *
    OperatorQRVal.Construction.operatorQRUnipotentMatrix b g * Matrix.diagonal d =
    OperatorQRVal.Construction.operatorQRCompactMatrix b g * D *
      (Matrix.diagonal (fun i => (d i)⁻¹) * OperatorQRVal.Construction.operatorQRUnipotentMatrix b g * Matrix.diagonal d)
  rw [← hDD]
  simp only [mul_assoc]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.OperatorQRDiagonalTranslation.Construction
