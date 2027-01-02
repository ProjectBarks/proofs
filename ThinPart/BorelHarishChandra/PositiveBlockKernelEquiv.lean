/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/PositiveBlockKernelEquiv.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/PositiveBlockKernelEquiv.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.UpperUnipotentBlockKernel
public import ThinPart.BorelHarishChandra.OrderedTriangularCompatibility

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Positive Block Kernel Equiv -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.PositiveBlockKernelEquiv.Construction

noncomputable section

/-! In an ordered orthonormal basis, the positive operator group is
continuously isomorphic to the kernel of equal-weight block projection. -/

open scoped Classical

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]

def orderedPositiveBlockKernelHom {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L)
    (w : Fin m → ℝ) (hw : Antitone w) :
    UnipotentBracketGroup.Construction.weightRaisingUnitGroup b w →* (UpperUnipotentBlockRetraction.Construction.upperUnitriangularBlockProjection w hw).ker where
  toFun g := ⟨⟨ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv b.toBasis g.val,
    OrderedTriangularCompatibility.Construction.ordered_weightRaising_unitriangular b w hw g.val g.property⟩, by
      apply (UpperUnipotentBlockKernel.Construction.upperUnitriangularBlockProjection_kernel_iff w hw _).mpr
      intro i j hij
      change (ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis g.val.val - 1) i j = 0
      have h := (OperatorWeightMatrix.Construction.weightRaising_matrix_iff b w (g.val.val - 1)).mp g.property i j hij
      simpa only [map_sub, map_one] using h⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    exact (ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv b.toBasis).map_one
  map_mul' g h := by
    apply Subtype.ext
    apply Subtype.ext
    exact (ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv b.toBasis).map_mul g.val h.val

def orderedPositiveBlockKernelInv {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L)
    (w : Fin m → ℝ) (hw : Antitone w) :
    (UpperUnipotentBlockRetraction.Construction.upperUnitriangularBlockProjection w hw).ker → UnipotentBracketGroup.Construction.weightRaisingUnitGroup b w :=
  fun h => ⟨(ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv b.toBasis).symm h.val.val, by
    apply (OperatorWeightMatrix.Construction.weightRaising_matrix_iff b w _).mpr
    intro i j hij
    rw [map_sub, map_one]
    have hm : ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis
        ((ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv b.toBasis).symm h.val.val).val = h.val.val.val :=
      congrArg Units.val ((ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv b.toBasis).apply_symm_apply h.val.val)
    rw [hm]
    exact (UpperUnipotentBlockKernel.Construction.upperUnitriangularBlockProjection_kernel_iff w hw h.val).mp h.property i j hij⟩

def orderedPositiveBlockKernelEquiv {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L)
    (w : Fin m → ℝ) (hw : Antitone w) :
    UnipotentBracketGroup.Construction.weightRaisingUnitGroup b w ≃ₜ* (UpperUnipotentBlockRetraction.Construction.upperUnitriangularBlockProjection w hw).ker where
  toFun := orderedPositiveBlockKernelHom b w hw
  invFun := orderedPositiveBlockKernelInv b w hw
  left_inv g := by
    apply Subtype.ext
    exact (ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv b.toBasis).symm_apply_apply g.val
  right_inv h := by
    apply Subtype.ext
    apply Subtype.ext
    exact (ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv b.toBasis).apply_symm_apply h.val.val
  map_mul' := (orderedPositiveBlockKernelHom b w hw).map_mul
  continuous_toFun :=
    (((ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv b.toBasis).continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv b.toBasis).symm.continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.PositiveBlockKernelEquiv.Construction
