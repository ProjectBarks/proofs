/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/QRCommutingDiagonalScaling.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/QRCommutingDiagonalScaling.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.OperatorQRDiagonalTranslation
public import ThinPart.BorelHarishChandra.OperatorQRUnipotentTranslation
public import ThinPart.BorelHarishChandra.OperatorQRVal
public import ThinPart.BorelHarishChandra.Compact.TriangularConjugates

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # QR Commuting Diagonal Scaling -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.QRCommutingDiagonalScaling.Construction

noncomputable section

section

/-! A diagonal commuting with the unipotent QR factor leaves that
factor unchanged under right scaling. -/

theorem operatorQRUnipotent_right_diagonal_of_commute
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L) (g a : (L →L[ℝ] L)ˣ)
    (d : Fin m → ℝ) (hd : ∀ i, 0 < d i)
    (ha : ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis a.val = Matrix.diagonal d)
    (hc : Commute (OperatorQRVal.Construction.operatorQRUnipotentMatrix b g) (Matrix.diagonal d)) :
    OperatorQRVal.Construction.operatorQRUnipotentMatrix b (g * a) = OperatorQRVal.Construction.operatorQRUnipotentMatrix b g := by
  rw [(OperatorQRDiagonalTranslation.Construction.operatorQR_right_diagonal b g a d hd ha).2.2, mul_assoc, hc.eq, ← mul_assoc,
    Matrix.diagonal_mul_diagonal]
  have he : Matrix.diagonal (fun i => (d i)⁻¹ * d i) = (1 : Matrix (Fin m) (Fin m) ℝ) := by
    simp only [inv_mul_cancel₀ (ne_of_gt (hd _)), Matrix.diagonal_one]
  rw [he, one_mul]

theorem operatorQRUnipotentUnit_right_diagonal_unipotent
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L) (g a n : (L →L[ℝ] L)ˣ)
    (d : Fin m → ℝ) (hd : ∀ i, 0 < d i)
    (ha : ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis a.val = Matrix.diagonal d)
    (hc : Commute (OperatorQRVal.Construction.operatorQRUnipotentMatrix b g) (Matrix.diagonal d))
    (hn : UpperUnitriangularMatrices.Construction.IsUpperUnitriangular (ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis n.val)) :
    OperatorQRVal.Construction.operatorQRUnipotentUnit b (g * a * n) =
      OperatorQRVal.Construction.operatorQRUnipotentUnit b g * ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv b.toBasis n := by
  apply Units.ext
  change (OperatorQRVal.Construction.operatorQRUnipotentUnit b (g * a * n)).val =
    (OperatorQRVal.Construction.operatorQRUnipotentUnit b g).val * ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis n.val
  rw [OperatorQRVal.Construction.operatorQRUnipotentUnit_val, OperatorQRVal.Construction.operatorQRUnipotentUnit_val,
    (OperatorQRUnipotentTranslation.Construction.operatorQR_right_unipotent b (g * a) n hn).2.2,
    operatorQRUnipotent_right_diagonal_of_commute b g a d hd ha hc]

end

/-! Compact factors give a uniform unipotent QR bound after every
positive diagonal scaling that commutes with the core QR factor. -/

open scoped Pointwise

theorem operatorQR_compact_commuting_scaling_bound
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L)
    (C N : Set (L →L[ℝ] L)ˣ) (hC : IsCompact C) (hN : IsCompact N)
    (htri : ∀ n ∈ N, UpperUnitriangularMatrices.Construction.IsUpperUnitriangular (ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis n.val)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ g ∈ C, ∀ n ∈ N, ∀ a : (L →L[ℝ] L)ˣ, ∀ d : Fin m → ℝ,
      (∀ i, 0 < d i) → ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis a.val = Matrix.diagonal d →
      Commute (OperatorQRVal.Construction.operatorQRUnipotentMatrix b g) (Matrix.diagonal d) →
      ∀ i j, |OperatorQRVal.Construction.operatorQRUnipotentMatrix b (g * a * n) i j| ≤ c := by
  let S := (OperatorQRVal.Construction.operatorQRUnipotentUnit b '' C) * (ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv b.toBasis '' N)
  have hS : IsCompact S :=
    (hC.image (OperatorQRVal.Construction.operatorQRUnipotentUnit_continuous b)).mul
      (hN.image (ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv b.toBasis).continuous)
  obtain ⟨c, hc, hb⟩ := Compact.TriangularConjugates.Construction.compact_matrix_unit_entries_bound S hS
  refine ⟨c, hc, fun g hg n hn a d hd ha hcomm i j => ?_⟩
  have hs : OperatorQRVal.Construction.operatorQRUnipotentUnit b (g * a * n) ∈ S := by
    rw [operatorQRUnipotentUnit_right_diagonal_unipotent b g a n d hd ha hcomm (htri n hn)]
    exact Set.mem_mul.mpr ⟨_, ⟨g, hg, rfl⟩, _, ⟨n, hn, rfl⟩, rfl⟩
  simpa only [OperatorQRVal.Construction.operatorQRUnipotentUnit_val] using hb _ hs i j

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.QRCommutingDiagonalScaling.Construction
