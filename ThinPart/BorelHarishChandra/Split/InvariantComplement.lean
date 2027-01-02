/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Split/InvariantComplement.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Split/InvariantComplement.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Split.ActionOnAmbientPositive
public import ThinPart.BorelHarishChandra.Positive.DerivationInvariantComplement

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Invariant Complement -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices

noncomputable section

/-! The intrinsic positive derivations admit one complement preserved
by every split conjugation, including the regular contracting flow. -/

open NormedSpace

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
  {B : L →L[ℝ] L →L[ℝ] L}

local instance Split.InvariantComplement.Construction.fullSplitComplementEnd_normed : NormedAddCommGroup (L →L[ℝ] L) := inferInstance
local instance Split.InvariantComplement.Construction.fullSplitComplementEnd_space : NormedSpace ℝ (L →L[ℝ] L) := inferInstance
local instance Split.InvariantComplement.Construction.fullSplitComplementEnd_finite : FiniteDimensional ℝ (L →L[ℝ] L) := inferInstance

theorem KillingSplit.Construction.KillingSplitWeightData.positiveDerivationsInWeightRaising_invariant
    (d : KillingSplit.Construction.KillingSplitWeightData B) (A : d.subspace)
    (X : Positive.DerivationNilpotence.Construction.weightRaisingOperators d.basis (fun i => d.weight i d.regularElement))
    (hX : X ∈ Positive.DerivationInvariantComplement.Construction.positiveDerivationsInWeightRaising B d.basis d.regularElement.val
      (fun i => d.weight i d.regularElement)) :
    d.ambientPositiveConjugation A X ∈ Positive.DerivationInvariantComplement.Construction.positiveDerivationsInWeightRaising B d.basis
      d.regularElement.val (fun i => d.weight i d.regularElement) := by
  change (d.ambientPositiveConjugation A X).val ∈ DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val
  rw [d.ambientPositiveConjugation_val]
  rw [← d.positiveConjugation_val A ⟨X.val, hX⟩]
  exact (d.positiveConjugation A ⟨X.val, hX⟩).property

theorem KillingSplit.Construction.KillingSplitWeightData.exists_full_split_invariant_complement (d : KillingSplit.Construction.KillingSplitWeightData B) :
    ∃ U : Submodule ℝ (Positive.DerivationNilpotence.Construction.weightRaisingOperators d.basis (fun i => d.weight i d.regularElement)),
      IsCompl U (Positive.DerivationInvariantComplement.Construction.positiveDerivationsInWeightRaising B d.basis d.regularElement.val
        (fun i => d.weight i d.regularElement)) ∧
      ∀ A X, X ∈ U → d.ambientPositiveConjugation A X ∈ U := by
  let W := Positive.DerivationNilpotence.Construction.weightRaisingOperators d.basis (fun i => d.weight i d.regularElement)
  let Φ := (EndomorphismHilbertSchmidt.Construction.continuousEndEuclideanCoordinates d.basis.toBasis).submoduleMap W
  apply TransportedInvariantComplement.Construction.exists_invariant_complement_of_transported_symmetry Φ
    (Positive.DerivationInvariantComplement.Construction.positiveDerivationsInWeightRaising B d.basis d.regularElement.val (fun i => d.weight i d.regularElement))
    (fun A => (d.ambientPositiveConjugation A).toContinuousLinearMap)
  · intro A X Y
    exact d.ambientPositiveConjugation_inner A X Y
  · exact d.positiveDerivationsInWeightRaising_invariant

theorem KillingSplit.Construction.KillingSplitWeightData.regular_flow_eq_ambientPositiveConjugation
    (d : KillingSplit.Construction.KillingSplitWeightData B) (t : ℝ)
    (X : Positive.DerivationNilpotence.Construction.weightRaisingOperators d.basis (fun i => d.weight i d.regularElement)) :
    Weight.RaisingSplitFlow.Construction.weightRaisingSplitFlow d.basis d.regularElement.val (d.le_symmetric d.regularElement.property).1
      (fun i => d.weight i d.regularElement) (fun i => d.eigenvector i d.regularElement) t X =
      d.ambientPositiveConjugation ((-t) • d.regularElement) X := by
  apply Subtype.ext
  rw [Weight.RaisingSplitFlow.Construction.weightRaisingSplitFlow_val, d.ambientPositiveConjugation_val]
  simp only [SetLike.val_smul, neg_smul, neg_neg]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices
