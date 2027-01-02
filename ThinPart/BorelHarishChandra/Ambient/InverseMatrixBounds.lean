/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Ambient/InverseMatrixBounds.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Ambient/InverseMatrixBounds.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.IntrinsicMatrixKANBounds
public import ThinPart.BorelHarishChandra.Ambient.SiegelBracketFiniteness

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Inverse Matrix Bounds -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Ambient.InverseMatrixBounds.Construction

noncomputable section

/-! The inverse ambient region used by lattice reduction has the
bounded matrix KAN coordinates required for intrinsic comparison. -/

open scoped Classical Pointwise

theorem ambient_siegel_inverse_matrix_bounds
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L)
    (g : VolumePreservingOperatorUnits.Construction.volumePreservingOperatorUnits (L := L)) (hg : g ∈ (SiegelBracketFiniteness.Construction.ambientSiegelRegion b)⁻¹) :
    IntrinsicMatrixKANBounds.Construction.IsBoundedSiegelMatrix (ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis g.val.val) 1 := by
  change g⁻¹ ∈ OperatorSiegelData.Construction.ambientSiegelUnipotent b * OperatorSiegelData.Construction.ambientSiegelDiagonal b * OperatorSiegelData.Construction.ambientSiegelCompact at hg
  obtain ⟨na, hna, k, hk, he⟩ := Set.mem_mul.mp hg
  obtain ⟨n, hn, a, ha, rfl⟩ := Set.mem_mul.mp hna
  obtain ⟨d, hd, hgap, ha⟩ := ha
  have hgi : g = k⁻¹ * a⁻¹ * n⁻¹ := by
    calc
      g = (g⁻¹)⁻¹ := (inv_inv g).symm
      _ = (n * a * k)⁻¹ := by rw [← he]
      _ = k⁻¹ * a⁻¹ * n⁻¹ := by group
  let F := VolumeMatrixOperatorLift.Construction.volumeOperatorMatrixHom b
  refine ⟨(F k⁻¹).val, (F n⁻¹).val, d, ?_, hd, hgap, hn.1, hn.2, ?_⟩
  · exact OrthogonalOperatorMatrices.Construction.orthogonalBracketUnit_matrix b 0 (k.val⁻¹)
      ((OrthogonalBracketUnitCompactness.Construction.orthogonalBracketUnitGroup 0).inv_mem hk)
  · have hm := congrArg (fun x => (F x).val) hgi
    have ha' : (F a⁻¹).val = Matrix.diagonal d := ha
    change (F g).val = _
    simpa only [map_mul, Units.val_mul, ha'] using hm

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Ambient.InverseMatrixBounds.Construction
