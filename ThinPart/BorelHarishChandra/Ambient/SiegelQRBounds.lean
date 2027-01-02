/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Ambient/SiegelQRBounds.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Ambient/SiegelQRBounds.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Ambient.InverseMatrixBounds
public import ThinPart.BorelHarishChandra.OperatorQRDiagonalTranslation
public import ThinPart.BorelHarishChandra.QRChamberFiniteVolume

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Siegel QR Bounds -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Ambient.SiegelQRBounds.Construction

noncomputable section
open scoped Pointwise

/-! The standard ambient lattice-reduction region is contained in
the QR Siegel region with logarithmic cutoff log 2 and unit entry bound. -/

theorem boundedSiegelMatrix_qr_bounds
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L) (g : (L →L[ℝ] L)ˣ) (c : ℝ)
    (hg : IntrinsicMatrixKANBounds.Construction.IsBoundedSiegelMatrix (ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis g.val) c) :
    g ∈ QRChamberFiniteVolume.Construction.operatorQRSiegelRegion b (Real.log 2) c := by
  obtain ⟨K, U, a, hK, ha, hgap, hU, hb, he⟩ := hg
  obtain ⟨_, hdiag, hu⟩ := OperatorQRDiagonalTranslation.Construction.operatorQR_kan_unique b g K U a hK ha hU he
  constructor
  · intro i j hij
    change Real.log (OperatorQRBasis.Construction.operatorQRDiagonal b g i) - Real.log (OperatorQRBasis.Construction.operatorQRDiagonal b g j) ≤ Real.log 2
    rw [hdiag]
    have hlog := Real.log_le_log (ha i) (hgap i j hij)
    rw [Real.log_mul (by norm_num) (ne_of_gt (ha j))] at hlog
    linarith
  · intro i j
    rw [hu]
    exact hb i j

theorem ambient_siegel_inverse_qr_bounds
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L) (g : VolumePreservingOperatorUnits.Construction.volumePreservingOperatorUnits (L := L))
    (hg : g ∈ (SiegelBracketFiniteness.Construction.ambientSiegelRegion b)⁻¹) :
    g.val ∈ QRChamberFiniteVolume.Construction.operatorQRSiegelRegion b (Real.log 2) 1 :=
  boundedSiegelMatrix_qr_bounds b g.val 1 (InverseMatrixBounds.Construction.ambient_siegel_inverse_matrix_bounds b g hg)

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Ambient.SiegelQRBounds.Construction
