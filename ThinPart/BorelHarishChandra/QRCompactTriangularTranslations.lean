/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/QRCompactTriangularTranslations.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/QRCompactTriangularTranslations.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.OperatorQRLogTranslation
public import ThinPart.BorelHarishChandra.OperatorQRVal

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # QR Compact Triangular Translations -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.QRCompactTriangularTranslations.Construction

noncomputable section

/-! Orthogonal left factors and upper unipotent right factors have
explicit actions on the logarithmic and unipotent QR coordinates. -/

theorem operatorQR_orthogonal_unipotent_coordinates
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L) (k g n : (L →L[ℝ] L)ˣ)
    (hk : ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis k.val ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hn : UpperUnitriangularMatrices.Construction.IsUpperUnitriangular (ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis n.val)) :
    OperatorQRVal.Construction.operatorQRLogDiagonal b (k * g * n) = OperatorQRVal.Construction.operatorQRLogDiagonal b g ∧
      OperatorQRVal.Construction.operatorQRUnipotentUnit b (k * g * n) =
        OperatorQRVal.Construction.operatorQRUnipotentUnit b g * ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv b.toBasis n := by
  constructor
  · rw [OperatorQRLogTranslation.Construction.operatorQRLogDiagonal_right_unipotent b (k * g) n hn,
      OperatorQRLogTranslation.Construction.operatorQRLogDiagonal_left_orthogonal b k g hk]
  · apply Units.ext
    change (OperatorQRVal.Construction.operatorQRUnipotentUnit b (k * g * n)).val =
      (OperatorQRVal.Construction.operatorQRUnipotentUnit b g).val * ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis n.val
    rw [OperatorQRVal.Construction.operatorQRUnipotentUnit_val, OperatorQRVal.Construction.operatorQRUnipotentUnit_val,
      (OperatorQRUnipotentTranslation.Construction.operatorQR_right_unipotent b (k * g) n hn).2.2,
      (OperatorQROrthogonalTranslation.Construction.operatorQR_left_orthogonal b k g hk).2.2]

theorem finite_tuple_difference_norm_bound {n : ℕ} (z : Fin n → ℝ) (i j : Fin n) :
    z i - z j ≤ 2 * ‖z‖ := by
  have hi := abs_le.mp (show |z i| ≤ ‖z‖ from norm_le_pi_norm z i)
  have hj := abs_le.mp (show |z j| ≤ ‖z‖ from norm_le_pi_norm z j)
  linarith

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.QRCompactTriangularTranslations.Construction
