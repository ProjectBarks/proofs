/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Split/SiegelFiniteVolume.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Split/SiegelFiniteVolume.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Split.ExponentialHaar
public import ThinPart.BorelHarishChandra.Split.ChamberFiniteMeasure
public import ThinPart.BorelHarishChandra.HaarFiniteMeasureTransfer

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Siegel Finite Volume -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices

noncomputable section

/-! Intrinsic split Siegel sets have finite right Haar volume. -/

open _root_.MeasureTheory _root_.MeasureTheory.Measure

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
  {B : L →L[ℝ] L →L[ℝ] L}

local instance Split.SiegelFiniteVolume.Construction.siegelVolumeEnd_normed : NormedAddCommGroup (L →L[ℝ] L) := inferInstance
local instance Split.SiegelFiniteVolume.Construction.siegelVolumeEnd_space : NormedSpace ℝ (L →L[ℝ] L) := inferInstance
local instance Split.SiegelFiniteVolume.Construction.siegelVolumeEnd_finite : FiniteDimensional ℝ (L →L[ℝ] L) := inferInstance

theorem KillingSplit.Construction.KillingSplitWeightData.splitSiegelSet_isClosed (d : KillingSplit.Construction.KillingSplitWeightData B) (t : ℝ)
    (S : Set (UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement)))
    (hS : IsCompact S) : IsClosed (d.splitSiegelSet t S) :=
  d.additiveSplitProductHomeomorph.isClosedMap _ ((d.truncatedNegativeChamber_isClosed t).prod hS.isClosed)

variable (d : KillingSplit.Construction.KillingSplitWeightData B)
  [MeasurableSpace d.subspace] [BorelSpace d.subspace]
  [MeasurableSpace (DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val)]
  [BorelSpace (DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val)]
  [MeasurableSpace (UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement))]
  [BorelSpace (UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement))]
  [MeasurableSpace (Split.FilteredBracketGroup.Construction.splitFilteredBracketUnitGroup B d.basis.toBasis (fun i => d.weight i d.regularElement)
    d.subspace d.commute)]
  [BorelSpace (Split.FilteredBracketGroup.Construction.splitFilteredBracketUnitGroup B d.basis.toBasis (fun i => d.weight i d.regularElement)
    d.subspace d.commute)]

theorem KillingSplit.Construction.KillingSplitWeightData.splitSiegelSet_inverseHaar_lt_top
    (hB : ContinuousBracketConstraints.Construction.IsContinuousLieBracket B) (hK : (ContinuousInnerDerivations.Construction.continuousBracketKillingForm B).Nondegenerate)
    (ρ : Measure (Split.FilteredBracketGroup.Construction.splitFilteredBracketUnitGroup B d.basis.toBasis (fun i => d.weight i d.regularElement)
      d.subspace d.commute)) [IsHaarMeasure ρ]
    (t : ℝ) (ht : 0 ≤ t)
    (S : Set (UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B d.basis (fun i => d.weight i d.regularElement)))
    (hS : IsCompact S) : ρ.inv (d.splitSiegelSet t S) < ⊤ := by
  let : LocallyCompactSpace
      (Split.FilteredBracketGroup.Construction.splitFilteredBracketUnitGroup B d.basis.toBasis (fun i => d.weight i d.regularElement)
        d.subspace d.commute) := d.splitExponentialHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  let : SecondCountableTopology
      (Split.FilteredBracketGroup.Construction.splitFilteredBracketUnitGroup B d.basis.toBasis (fun i => d.weight i d.regularElement)
        d.subspace d.commute) := d.splitExponentialHomeomorph.symm.secondCountableTopology
  let μ := addHaar (G := d.subspace)
  let ν := addHaar (G := DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val)
  let := d.splitExponentialMeasure_inv_isHaarMeasure hB hK μ ν
  exact HaarFiniteMeasureTransfer.Construction.inverseHaar_finite_of_rightHaar_finite ρ (d.splitExponentialMeasure μ ν) _
    (d.splitSiegelSet_expMeasure_lt_top μ ν t ht S hS)

end

end OAI.NumberTheory.ArithmeticGroups.Lattices
