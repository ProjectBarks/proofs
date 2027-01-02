/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Ambient/QRBasisComparison.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Ambient/QRBasisComparison.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.OperatorQRVal
public import ThinPart.BorelHarishChandra.Ambient.QRSiegelComparison

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # QR Basis Comparison -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Ambient.QRBasisComparison.Construction

noncomputable section

/-! Ambient translated Siegel comparison allows a different
orthonormal basis for the output chamber and unipotent coordinates. -/

theorem operatorQRSiegelRegion_right_translate_basis_comparison
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {m : ℕ} (b b' : OrthonormalBasis (Fin m) ℝ L) (x : (L →L[ℝ] L)ˣ)
    (t c s : ℝ) (ht : 0 ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : (L →L[ℝ] L)ˣ,
      g ∈ QRChamberFiniteVolume.Construction.operatorQRSiegelRegion b t c →
      (∀ i j, i.val + 1 = j.val →
        OperatorQRVal.Construction.operatorQRLogDiagonal b' (g * x) i - OperatorQRVal.Construction.operatorQRLogDiagonal b' (g * x) j ≤ s) →
      g * x ∈ QRChamberFiniteVolume.Construction.operatorQRSiegelRegion b' s C := by
  let p := OperatorQRVal.Construction.orthonormalBasisChangeUnit b b'
  obtain ⟨C, hC, hb⟩ := QRSiegelComparison.Construction.operatorQRSiegelRegion_right_translate_comparison b (x * p) t c s ht
  refine ⟨C, hC, fun g hg hs => ?_⟩
  have hcoord := OperatorQRVal.Construction.operatorQR_basis_change b b' (g * x)
  have hs' : ∀ i j, i.val + 1 = j.val →
      OperatorQRVal.Construction.operatorQRLogDiagonal b (g * (x * p)) i - OperatorQRVal.Construction.operatorQRLogDiagonal b (g * (x * p)) j ≤ s := by
    intro i j hij
    rw [← mul_assoc, ← hcoord.1]
    exact hs i j hij
  have hmem := hb g hg hs'
  refine ⟨hs, fun i j => ?_⟩
  rw [hcoord.2, mul_assoc]
  exact hmem.2 i j

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Ambient.QRBasisComparison.Construction
