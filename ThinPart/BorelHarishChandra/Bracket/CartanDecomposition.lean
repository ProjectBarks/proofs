/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Bracket/CartanDecomposition.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Bracket/CartanDecomposition.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Bracket.PolarDecomposition
public import ThinPart.BorelHarishChandra.Positive.BracketLogarithm

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Cartan Decomposition -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Bracket.CartanDecomposition.Construction

noncomputable section

/-! An adjoint-stable bracket automorphism factors as an orthogonal
bracket automorphism times the exponential of a self-adjoint derivation. -/

open _root_.ContinuousLinearMap NormedSpace

theorem bracket_automorphism_cartan_decomposition
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    (B : L →L[ℝ] L →L[ℝ] L) (g : L ≃L[ℝ] L)
    (hg : ContinuousBracketChange.Construction.continuousBracketChange g B = B)
    (hadj : ∀ x y, adjoint g.toContinuousLinearMap (B x y) =
      B (adjoint g.toContinuousLinearMap x) (adjoint g.toContinuousLinearMap y)) :
    ∃ (k : L ≃L[ℝ] L) (D : L →L[ℝ] L),
      ContinuousBracketChange.Construction.continuousBracketChange k B = B ∧
      (∀ x y, inner ℝ (k x) (k y) = inner ℝ x y) ∧ D.toLinearMap.IsSymmetric ∧
      Lie.AutomorphismTransversal.Construction.continuousBilinearDerivationDefect B D = 0 ∧ g.toContinuousLinearMap = k.toContinuousLinearMap * exp D := by
  obtain ⟨k, s, hgs, hk, hs, hki, hsSym, hsPos⟩ :=
    PolarDecomposition.Construction.bracket_automorphism_polar_decomposition B g hg hadj
  obtain ⟨D, hDSym, hDB, hD⟩ := Positive.BracketLogarithm.Construction.positive_bilinear_preserver_logarithm B s.toContinuousLinearMap
    hsSym hsPos ((PolarDecomposition.Construction.continuousBracketChange_eq_self_iff B s).mp hs)
  refine ⟨k, D, hk, hki, hDSym, hDB, ?_⟩
  rw [hgs, hD]
  rfl

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Bracket.CartanDecomposition.Construction
