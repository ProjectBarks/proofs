/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/OrderedSplitWeightData.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/OrderedSplitWeightData.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.DistinctRegularSplitWeights
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Ordered Split Weight Data -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices

noncomputable section

/-! Reindexing puts the split weights in decreasing order, while a
regular element separates every distinct weight. -/

open scoped Classical

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
  {B : L →L[ℝ] L →L[ℝ] L}

def KillingSplit.Construction.KillingSplitWeightData.reindex (d : KillingSplit.Construction.KillingSplitWeightData B)
    (σ : Equiv.Perm (Fin (Module.finrank ℝ L))) : KillingSplit.Construction.KillingSplitWeightData B where
  subspace := d.subspace
  basis := d.basis.reindex σ.symm
  weight i := d.weight (σ i)
  regularElement := d.regularElement
  le_symmetric := d.le_symmetric
  commute := d.commute
  eigenvector i A := by
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    exact d.eigenvector (σ i) A
  regular i := d.regular (σ i)
  opposite i := by
    obtain ⟨j, hj⟩ := d.opposite (σ i)
    exact ⟨σ.symm j, by simpa only [σ.apply_symm_apply] using hj⟩
  centralizer := d.centralizer

theorem OrderedSplitWeightData.Construction.exists_ordered_killing_split_weight_data
    (B : L →L[ℝ] L →L[ℝ] L) (hB : ContinuousBracketConstraints.Construction.IsContinuousLieBracket B)
    (hK : (ContinuousInnerDerivations.Construction.continuousBracketKillingForm B).Nondegenerate) :
    ∃ d : KillingSplit.Construction.KillingSplitWeightData B, Antitone (fun i => d.weight i d.regularElement) ∧
      ∀ i j, d.weight i d.regularElement = d.weight j d.regularElement ↔ d.weight i = d.weight j := by
  obtain ⟨d, hd⟩ := DistinctRegularSplitWeights.Construction.exists_killing_split_weight_data_distinct B hB hK
  let f := fun i => OrderDual.toDual (d.weight i d.regularElement)
  let σ := Tuple.sort f
  refine ⟨d.reindex σ, ?_, fun i j => hd (σ i) (σ j)⟩
  exact Tuple.monotone_sort f

end

end OAI.NumberTheory.ArithmeticGroups.Lattices
