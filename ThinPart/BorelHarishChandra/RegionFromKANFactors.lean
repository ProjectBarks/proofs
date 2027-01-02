/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/RegionFromKANFactors.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/RegionFromKANFactors.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.QRChamberFiniteVolume
public import ThinPart.BorelHarishChandra.OperatorQRDiagonalTranslation

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Region From KAN Factors -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.RegionFromKANFactors.Construction

noncomputable section

/-! Explicit compact, positive diagonal, and upper unipotent
factors satisfy the corresponding ambient QR region bounds. -/

theorem operatorQRSiegelRegion_of_factors
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L) (t c : ℝ)
    (k a n : (L →L[ℝ] L)ˣ) (d : Fin m → ℝ)
    (hk : ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis k.val ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hd : ∀ i, 0 < d i) (ha : ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis a.val = Matrix.diagonal d)
    (hn : UpperUnitriangularMatrices.Construction.IsUpperUnitriangular (ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis n.val))
    (hgap : ∀ i j, i.val + 1 = j.val → Real.log (d i) - Real.log (d j) ≤ t)
    (hbound : ∀ i j, |ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis n.val i j| ≤ c) :
    k * a * n ∈ QRChamberFiniteVolume.Construction.operatorQRSiegelRegion b t c := by
  have he : ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis (k * a * n).val =
      ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis k.val * Matrix.diagonal d * ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis n.val := by
    change ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix b.toBasis (k.val * a.val * n.val) = _
    rw [map_mul, map_mul, ha]
  obtain ⟨_, hdiag, hu⟩ := OperatorQRDiagonalTranslation.Construction.operatorQR_kan_unique b (k * a * n) _ _ d hk hd hn he
  constructor
  · intro i j hij
    change Real.log (OperatorQRBasis.Construction.operatorQRDiagonal b (k * a * n) i) - Real.log (OperatorQRBasis.Construction.operatorQRDiagonal b (k * a * n) j) ≤ t
    rw [hdiag]
    exact hgap i j hij
  · intro i j
    rw [hu]
    exact hbound i j

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.RegionFromKANFactors.Construction
