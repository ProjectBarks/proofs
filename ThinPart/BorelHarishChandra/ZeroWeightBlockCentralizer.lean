/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/ZeroWeightBlockCentralizer.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/ZeroWeightBlockCentralizer.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.UpperUnipotentBlockRetraction
public import ThinPart.BorelHarishChandra.Weight.BlockDiagonalCommutation
public import ThinPart.BorelHarishChandra.Split.ExponentialMatrixChamber

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Zero Weight Block Centralizer -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices

noncomputable section

/-! With a regular element separating distinct weights, the
equal-weight unipotent blocks centralize every intrinsic split exponential. -/

open NormedSpace

theorem KillingSplit.Construction.KillingSplitWeightData.zeroWeightBlock_commutes_exponential
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {B : L →L[ℝ] L →L[ℝ] L} (d : KillingSplit.Construction.KillingSplitWeightData B)
    (hd : Antitone (fun i => d.weight i d.regularElement))
    (hsep : ∀ i j, d.weight i d.regularElement = d.weight j d.regularElement → d.weight i = d.weight j)
    (n : (UpperUnipotentBlockRetraction.Construction.upperUnitriangularBlockProjection (fun i => d.weight i d.regularElement) hd).range)
    (A : d.subspace) :
    Commute n.val.val.val (ContinuousOperatorExponentialDeterminant.Construction.continuousEndMatrix d.basis.toBasis (exp A.val)) := by
  rw [d.exponential_matrix]
  obtain ⟨g, hg⟩ := n.property
  rw [← hg, UpperUnipotentBlockRetraction.Construction.upperUnitriangularBlockProjection_val]
  apply Weight.BlockDiagonalCommutation.Construction.weightBlockProjection_commutes_diagonal
  intro i j hij
  exact congrArg Real.exp (DFunLike.congr_fun (hsep i j hij) A)

end

end OAI.NumberTheory.ArithmeticGroups.Lattices
