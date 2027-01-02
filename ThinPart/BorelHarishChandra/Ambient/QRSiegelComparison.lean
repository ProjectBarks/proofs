/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Ambient/QRSiegelComparison.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Ambient/QRSiegelComparison.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.QRMatrixReconstruction
public import ThinPart.BorelHarishChandra.BoundedUpperUnipotentSet
public import ThinPart.BorelHarishChandra.QRChamberFiniteVolume

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # QR Siegel Comparison -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Ambient.QRSiegelComparison.Construction

noncomputable section

/-! Set-theoretic ambient Siegel comparison for an arbitrary fixed
right translate, expressed directly in continuous QR coordinates. -/

theorem operatorQRSiegelRegion_right_translate_comparison
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L) (x : (L →L[ℝ] L)ˣ)
    (t c s : ℝ) (ht : 0 ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : (L →L[ℝ] L)ˣ,
      g ∈ QRChamberFiniteVolume.Construction.operatorQRSiegelRegion b t c →
      (∀ i j, i.val + 1 = j.val →
        OperatorQRVal.Construction.operatorQRLogDiagonal b (g * x) i - OperatorQRVal.Construction.operatorQRLogDiagonal b (g * x) j ≤ s) →
      g * x ∈ QRChamberFiniteVolume.Construction.operatorQRSiegelRegion b s C := by
  let F := ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv b.toBasis
  obtain ⟨C, hC, hb⟩ := QRMatrixReconstruction.Construction.compact_upper_translated_siegel_comparison b (F x)
    (BoundedUpperUnipotentSet.Construction.boundedUpperUnipotentSet m c) (BoundedUpperUnipotentSet.Construction.boundedUpperUnipotentSet_isCompact m c) t s ht
  refine ⟨C, hC, fun g hg hs => ⟨hs, ?_⟩⟩
  let n := QRMatrixReconstruction.Construction.operatorQRUpperElement b g
  let z := QRMatrixReconstruction.Construction.translatedSiegelPoint b (F x) (OperatorQRVal.Construction.operatorQRLogDiagonal b g) n
  obtain ⟨k, hk, he⟩ := QRMatrixReconstruction.Construction.operatorQR_translated_reconstruction b g x
  have hz : g * x = k * z := he
  have hlog : OperatorQRVal.Construction.operatorQRLogDiagonal b (g * x) = OperatorQRVal.Construction.operatorQRLogDiagonal b z := by
    rw [hz, OperatorQRLogTranslation.Construction.operatorQRLogDiagonal_left_orthogonal b k z hk]
  have hU : OperatorQRVal.Construction.operatorQRUnipotentMatrix b (g * x) = OperatorQRVal.Construction.operatorQRUnipotentMatrix b z := by
    rw [hz]
    exact (OperatorQROrthogonalTranslation.Construction.operatorQR_left_orthogonal b k z hk).2.2
  have hn : n ∈ BoundedUpperUnipotentSet.Construction.boundedUpperUnipotentSet m c := by
    intro i j
    change |(OperatorQRVal.Construction.operatorQRUnipotentUnit b g).val i j| ≤ c
    rw [OperatorQRVal.Construction.operatorQRUnipotentUnit_val]
    exact hg.2 i j
  have hs' : ∀ i j, i.val + 1 = j.val → OperatorQRVal.Construction.operatorQRLogDiagonal b z i - OperatorQRVal.Construction.operatorQRLogDiagonal b z j ≤ s := by
    intro i j hij
    rw [← hlog]
    exact hs i j hij
  intro i j
  rw [hU]
  exact hb (OperatorQRVal.Construction.operatorQRLogDiagonal b g) hg.1 n hn hs' i j

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Ambient.QRSiegelComparison.Construction
