/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/QRRegionBasisCovariance.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/QRRegionBasisCovariance.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.OperatorQRVal
public import ThinPart.BorelHarishChandra.QRChamberFiniteVolume

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # QR Region Basis Covariance -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.QRRegionBasisCovariance.Construction

noncomputable section

/-! Changing the orthonormal basis of a QR Siegel region is a
fixed right translation. -/

theorem operatorQRSiegelRegion_basis_covariance
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {m : ℕ} (b b' : OrthonormalBasis (Fin m) ℝ L) (g : (L →L[ℝ] L)ˣ) (t c : ℝ) :
    g * (OperatorQRVal.Construction.orthonormalBasisChangeUnit b b')⁻¹ ∈ QRChamberFiniteVolume.Construction.operatorQRSiegelRegion b' t c ↔
      g ∈ QRChamberFiniteVolume.Construction.operatorQRSiegelRegion b t c := by
  let p := OperatorQRVal.Construction.orthonormalBasisChangeUnit b b'
  have hcoord := OperatorQRVal.Construction.operatorQR_basis_change b b' (g * p⁻¹)
  have he : g * p⁻¹ * p = g := by group
  change OperatorQRVal.Construction.operatorQRLogDiagonal b' (g * p⁻¹) = OperatorQRVal.Construction.operatorQRLogDiagonal b (g * p⁻¹ * p) ∧
    OperatorQRVal.Construction.operatorQRUnipotentMatrix b' (g * p⁻¹) = OperatorQRVal.Construction.operatorQRUnipotentMatrix b (g * p⁻¹ * p) at hcoord
  rw [he] at hcoord
  change ((∀ i j, i.val + 1 = j.val → OperatorQRVal.Construction.operatorQRLogDiagonal b' (g * p⁻¹) i -
      OperatorQRVal.Construction.operatorQRLogDiagonal b' (g * p⁻¹) j ≤ t) ∧ ∀ i j, |OperatorQRVal.Construction.operatorQRUnipotentMatrix b' (g * p⁻¹) i j| ≤ c) ↔ _
  rw [hcoord.1, hcoord.2]
  rfl

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.QRRegionBasisCovariance.Construction
