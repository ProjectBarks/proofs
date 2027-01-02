/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/PermutationIntertwining.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/PermutationIntertwining.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.PermutationFactorCentralizer
public import ThinPart.BorelHarishChandra.PermutationMatrixUnits
public import ThinPart.BorelHarishChandra.QRGramIntertwining

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Permutation Intertwining -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.PermutationIntertwining.Construction

noncomputable section

/-! The bounded core in permutation reduction intertwines the two
common chamber diagonals. Its QR unipotent factor therefore commutes
with the remaining unbounded diagonal. -/

open scoped Classical

theorem permutation_core_diagonal_intertwining {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (U : Matrix (Fin m) (Fin m) ℝ)
    (hU : ∀ i j, ¬(i < j ∧ σ j < σ i) → (U - 1) i j = 0)
    (c y : Fin m → ℝ) (hy : Monotone y) (hyσ : Monotone (y ∘ σ.symm)) :
    (Matrix.diagonal c * U * σ.permMatrix ℝ) * Matrix.diagonal (fun i => y (σ.symm i)) =
      Matrix.diagonal y * (Matrix.diagonal c * U * σ.permMatrix ℝ) := by
  have hu := (PermutationFactorCentralizer.Construction.inversion_supported_matrix_commutes_diagonal σ U hU y hy hyσ).eq
  have hp : σ.permMatrix ℝ * Matrix.diagonal (fun i => y (σ.symm i)) =
      Matrix.diagonal y * σ.permMatrix ℝ := by
    simpa only [Equiv.symm_apply_apply] using SignedPermutationMatrices.Construction.permutation_support_diagonal_intertwining
      (σ.permMatrix ℝ) σ (by intro i j hij; simp [Ne.symm hij]) (fun i => y (σ.symm i))
  have hc : Matrix.diagonal c * Matrix.diagonal y = Matrix.diagonal y * Matrix.diagonal c := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  calc
    (Matrix.diagonal c * U * σ.permMatrix ℝ) * Matrix.diagonal (fun i => y (σ.symm i)) =
        Matrix.diagonal c * (U * Matrix.diagonal y) * σ.permMatrix ℝ := by
      simp only [mul_assoc, hp]
    _ = Matrix.diagonal y * (Matrix.diagonal c * U * σ.permMatrix ℝ) := by
      rw [hu, ← mul_assoc (Matrix.diagonal c), hc]
      simp only [mul_assoc]

theorem operatorQR_permutation_core_commutes
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L) (σ : Equiv.Perm (Fin m))
    (g : (L →L[ℝ] L)ˣ) (U : Matrix (Fin m) (Fin m) ℝ)
    (hU : ∀ i j, ¬(i < j ∧ σ j < σ i) → (U - 1) i j = 0)
    (c y : Fin m → ℝ) (hy : Monotone y) (hyσ : Monotone (y ∘ σ.symm))
    (hg : ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis g.val = Matrix.diagonal c * U * σ.permMatrix ℝ) :
    Commute (OperatorQRVal.Construction.operatorQRUnipotentMatrix b g) (Matrix.diagonal (fun i => Real.exp (y (σ.symm i)))) := by
  apply QRGramIntertwining.Construction.operatorQR_unipotent_commutes_of_matrix_intertwining b g y (fun i => y (σ.symm i)) _ Real.exp
  rw [hg]
  exact permutation_core_diagonal_intertwining σ U hU c y hy hyσ

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.PermutationIntertwining.Construction
