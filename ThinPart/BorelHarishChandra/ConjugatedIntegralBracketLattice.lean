/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/ConjugatedIntegralBracketLattice.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/ConjugatedIntegralBracketLattice.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Integral.BracketQRFiniteCover
public import ThinPart.BorelHarishChandra.Bracket.UnitGroupTopology
public import ThinPart.BorelHarishChandra.HaarFiniteCoverLattice

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Conjugated Integral Bracket Lattice -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.ConjugatedIntegralBracketLattice.Construction

noncomputable section

/-! Integral automorphisms of a Killing bracket form a lattice in
the self-adjoint realization, with all reduction and volume inputs derived. -/

open _root_.ContinuousLinearMap _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped OAI.NumberTheory.ArithmeticGroups.Lattices.Bracket.UnitAction.Construction.BracketAction

theorem conjugatedIntegralBracketSubgroup_isLattice
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L) (B : L →L[ℝ] L →L[ℝ] L)
    (hint : Bilinear.DiagonalCoordinates.Construction.continuousBilinearCoordinates b.toBasis B ∈ Integral.RealCoordinates.Construction.integralRealCoordinates (Fin m × Fin m × Fin m))
    (a : VolumePreservingOperatorUnits.Construction.volumePreservingOperatorUnits (L := L)) (haB : ContinuousBracketConstraints.Construction.IsContinuousLieBracket (a • B))
    (haK : (ContinuousInnerDerivations.Construction.continuousBracketKillingForm (a • B)).Nondegenerate)
    (hadj : ∀ g : L ≃L[ℝ] L, ContinuousBracketChange.Construction.continuousBracketChange g (a • B) = a • B →
      ∀ x y, adjoint g.toContinuousLinearMap ((a • B) x y) =
        (a • B) (adjoint g.toContinuousLinearMap x) (adjoint g.toContinuousLinearMap y)) :
    LieArith.Packing (Bracket.ConjugationAction.Construction.conjugatedIntegralBracketSubgroup b (a • B) haK a) := by
  let H := UnipotentBracketGroup.Construction.continuousBracketUnitGroup (a • B)
  let Γ := Bracket.ConjugationAction.Construction.conjugatedIntegralBracketSubgroup b (a • B) haK a
  let : LocallyCompactSpace H := Bracket.UnitGroupTopology.Construction.bracketUnitGroup_locallyCompact (a • B)
  let : SecondCountableTopology H := Bracket.UnitGroupTopology.Construction.bracketUnitGroup_secondCountable (a • B)
  let : DiscreteTopology Γ := Bracket.ConjugationAction.Construction.conjugatedIntegralBracketSubgroup_discrete b (a • B) haK a
  let : MeasurableSpace (L →L[ℝ] L)ˣ := borel (L →L[ℝ] L)ˣ
  let : BorelSpace (L →L[ℝ] L)ˣ := ⟨rfl⟩
  let μ := haar (G := H)
  obtain ⟨F, hF, hcover⟩ := Integral.BracketQRFiniteCover.Construction.integral_bracket_finite_qr_cover b B hint a haB haK hadj
  let D : Set H := ⋃ f ∈ F, QRTranslateClosed.Construction.qrTranslateIntersection b (a • B) (f⁻¹ * a⁻¹).val (Real.log 2) 1
  have hD : IsClosed D := hF.isClosed_biUnion (fun f _ => QRTranslateClosed.Construction.qrTranslateIntersection_isClosed b (a • B) _ _ _)
  have hDfin : μ.inv D < ⊤ := by
    apply measure_biUnion_lt_top hF
    intro f _
    exact QRTranslateClosed.Construction.qrTranslateIntersection_inverseHaar_lt_top b (a • B) haB haK hadj μ _ _ _
      (Real.log_nonneg (by norm_num))
  apply HaarFiniteCoverLattice.Construction.packing_of_inverseHaar_finite_cover Γ μ D hD.measurableSet hDfin
  intro g
  obtain ⟨f, hf, c, hc, γ, hγ, he⟩ := hcover g
  exact ⟨c, Set.mem_iUnion.mpr ⟨f, Set.mem_iUnion.mpr ⟨hf, hc⟩⟩, γ, hγ, he⟩

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.ConjugatedIntegralBracketLattice.Construction
