/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/NormalizedIntersectionFiniteVolume.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/NormalizedIntersectionFiniteVolume.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.NormalizedIntersectionSplitFactors
public import ThinPart.BorelHarishChandra.Finite.FromCompactSplitFactors

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Normalized Intersection Finite Volume -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices

noncomputable section

/-! The normalized translated ambient Siegel intersection has
finite intrinsic right Haar measure. -/

open _root_.ContinuousLinearMap _root_.MeasureTheory _root_.MeasureTheory.Measure

theorem KillingSplit.Construction.KillingSplitWeightData.normalized_intersection_inverseHaar_lt_top
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    [MeasurableSpace (L →L[ℝ] L)ˣ] [BorelSpace (L →L[ℝ] L)ˣ]
    {B : L →L[ℝ] L →L[ℝ] L} (d : KillingSplit.Construction.KillingSplitWeightData B) (hB : ContinuousBracketConstraints.Construction.IsContinuousLieBracket B)
    (hK : (ContinuousInnerDerivations.Construction.continuousBracketKillingForm B).Nondegenerate)
    (hd : Antitone (fun i => d.weight i d.regularElement)) (p : Ambient.UnipotentProductData.Construction.AmbientUnipotentProductData d hd)
    (hsep : ∀ i j, d.weight i d.regularElement = d.weight j d.regularElement → d.weight i = d.weight j)
    (hadj : ∀ g : L ≃L[ℝ] L, ContinuousBracketChange.Construction.continuousBracketChange g B = B →
      ∀ x y, adjoint g.toContinuousLinearMap (B x y) =
        B (adjoint g.toContinuousLinearMap x) (adjoint g.toContinuousLinearMap y))
    (hDadj : ∀ X, Lie.AutomorphismTransversal.Construction.continuousBilinearDerivationDefect B X = 0 →
      Lie.AutomorphismTransversal.Construction.continuousBilinearDerivationDefect B (adjoint X) = 0)
    (μ : Measure (UnipotentBracketGroup.Construction.continuousBracketUnitGroup B)) [IsHaarMeasure μ]
    (C : Set (UpperUnitriangularGroup.Construction.upperUnitriangularMatrixGroup (Module.finrank ℝ L))) (hC : IsCompact C)
    (t : ℝ) (ht : 0 ≤ t) (σ : Equiv.Perm (Fin (Module.finrank ℝ L)))
    (v : UpperUnitriangularGroup.Construction.upperUnitriangularMatrixGroup (Module.finrank ℝ L)) (hv : p.intrinsicProjection v = 1) :
    μ.inv {g : UnipotentBracketGroup.Construction.continuousBracketUnitGroup B | g.val ∈
      OrthogonalSiegelBruhatReduction.Construction.orthogonalTranslatedSiegelSet d.basis (PermutationMatrixUnits.Construction.permutationMatrixUnit σ * v.val) t C} < ⊤ := by
  obtain ⟨Q, hQ, hfactor⟩ := d.normalized_intersection_compact_split_factors hd p hsep hadj hDadj C hC t ht σ v hv
  obtain ⟨c, _, hambient⟩ := OrthogonalSiegelBruhatReduction.Construction.orthogonalTranslatedSiegelSet_subset_qr_translate d.basis
    (PermutationMatrixUnits.Construction.permutationMatrixUnit σ * v.val) t C hC
  exact d.inverseHaar_lt_top_of_compact_split_factors hB hK hadj hDadj μ Q hQ
    ((ContinuousEndMatrixEquiv.Construction.continuousEndMatrixUnitsEquiv d.basis.toBasis).symm (PermutationMatrixUnits.Construction.permutationMatrixUnit σ * v.val))
    t c ht _ (fun g hg => hfactor g hg) (fun g hg => hambient g.val hg)

end

end OAI.NumberTheory.ArithmeticGroups.Lattices
