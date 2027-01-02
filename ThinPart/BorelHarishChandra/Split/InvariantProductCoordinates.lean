/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Split/InvariantProductCoordinates.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Split/InvariantProductCoordinates.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Split.InvariantComplement
public import ThinPart.BorelHarishChandra.Weight.RaisingProductCoordinates

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Invariant Product Coordinates -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices

noncomputable section

/-! A complement invariant under the full split group gives global
product coordinates with the intrinsic positive derivations. -/

open NormedSpace

theorem KillingSplit.Construction.KillingSplitWeightData.exists_split_invariant_product_coordinates
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {B : L →L[ℝ] L →L[ℝ] L} (d : KillingSplit.Construction.KillingSplitWeightData B) :
    ∃ U : Submodule ℝ (Positive.DerivationNilpotence.Construction.weightRaisingOperators d.basis (fun i => d.weight i d.regularElement)),
      IsCompl U (Positive.DerivationInvariantComplement.Construction.positiveDerivationsInWeightRaising B d.basis d.regularElement.val
        (fun i => d.weight i d.regularElement)) ∧
      (∀ A X, X ∈ U → d.ambientPositiveConjugation A X ∈ U) ∧
      ∃ e : U × Positive.DerivationInvariantComplement.Construction.positiveDerivationsInWeightRaising B d.basis d.regularElement.val
          (fun i => d.weight i d.regularElement) ≃ₜ
          Positive.DerivationNilpotence.Construction.weightRaisingOperators d.basis (fun i => d.weight i d.regularElement),
        ∀ p, (e p).val = exp p.1.val.val * exp p.2.val.val - 1 := by
  obtain ⟨U, hUV, hU⟩ := d.exists_full_split_invariant_complement
  have hUr : ∀ t X, X ∈ U → Weight.RaisingSplitFlow.Construction.weightRaisingSplitFlow d.basis d.regularElement.val
      (d.le_symmetric d.regularElement.property).1 (fun i => d.weight i d.regularElement)
      (fun i => d.eigenvector i d.regularElement) t X ∈ U := by
    intro t X hX
    rw [d.regular_flow_eq_ambientPositiveConjugation]
    exact hU _ X hX
  obtain ⟨e, he⟩ := Weight.RaisingProductCoordinates.Construction.weightRaising_exists_exponential_product_homeomorph d.basis d.regularElement.val
    (d.le_symmetric d.regularElement.property).1 (fun i => d.weight i d.regularElement)
    (fun i => d.eigenvector i d.regularElement) U _ hUV hUr
    (Positive.DerivationInvariantComplement.Construction.positiveDerivationsInWeightRaising_split_invariant B d.basis d.regularElement.val
      (d.le_symmetric d.regularElement.property) (fun i => d.weight i d.regularElement)
      (fun i => d.eigenvector i d.regularElement))
  exact ⟨U, hUV, hU, e, he⟩

end

end OAI.NumberTheory.ArithmeticGroups.Lattices
