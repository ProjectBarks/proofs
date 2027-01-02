/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/OperatorQRLogTranslation.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/OperatorQRLogTranslation.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.OperatorQRVal
public import ThinPart.BorelHarishChandra.OperatorQRDiagonalTranslation
public import ThinPart.BorelHarishChandra.OperatorQROrthogonalTranslation
public import ThinPart.BorelHarishChandra.OperatorQRUnipotentTranslation

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Operator QR Log Translation -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.OperatorQRLogTranslation.Construction

noncomputable section

/-! Additive translation laws for logarithmic QR diagonals. -/

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]

theorem operatorQRLogDiagonal_right_diagonal {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L)
    (g a : (L →L[ℝ] L)ˣ) (d : Fin m → ℝ) (hd : ∀ i, 0 < d i)
    (ha : ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis a.val = Matrix.diagonal d) (i : Fin m) :
    OperatorQRVal.Construction.operatorQRLogDiagonal b (g * a) i = OperatorQRVal.Construction.operatorQRLogDiagonal b g i + Real.log (d i) := by
  unfold OperatorQRVal.Construction.operatorQRLogDiagonal
  rw [congrFun (OperatorQRDiagonalTranslation.Construction.operatorQR_right_diagonal b g a d hd ha).2.1 i]
  exact Real.log_mul (ne_of_gt (OperatorQRBasis.Construction.operatorQRDiagonal_pos b g i)) (ne_of_gt (hd i))

theorem operatorQRLogDiagonal_left_orthogonal {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L)
    (k g : (L →L[ℝ] L)ˣ)
    (hk : ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis k.val ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    OperatorQRVal.Construction.operatorQRLogDiagonal b (k * g) = OperatorQRVal.Construction.operatorQRLogDiagonal b g := by
  funext i
  unfold OperatorQRVal.Construction.operatorQRLogDiagonal
  rw [(OperatorQROrthogonalTranslation.Construction.operatorQR_left_orthogonal b k g hk).2.1]

theorem operatorQRLogDiagonal_right_unipotent {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L)
    (g n : (L →L[ℝ] L)ˣ) (hn : UpperUnitriangularMatrices.Construction.IsUpperUnitriangular (ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis n.val)) :
    OperatorQRVal.Construction.operatorQRLogDiagonal b (g * n) = OperatorQRVal.Construction.operatorQRLogDiagonal b g := by
  funext i
  unfold OperatorQRVal.Construction.operatorQRLogDiagonal
  rw [(OperatorQRUnipotentTranslation.Construction.operatorQR_right_unipotent b g n hn).2.1]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.OperatorQRLogTranslation.Construction
