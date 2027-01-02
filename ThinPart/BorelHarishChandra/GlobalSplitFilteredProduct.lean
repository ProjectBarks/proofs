/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/GlobalSplitFilteredProduct.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/GlobalSplitFilteredProduct.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.LocalSplitFilteredProduct
public import ThinPart.BorelHarishChandra.Bracket.ExponentialComponent

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Global Split Filtered Product -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.GlobalSplitFilteredProduct.Construction

noncomputable section

/-! Cartan decomposition extends the compact/filtered product from the
identity component to every bracket automorphism. -/

open scoped Classical _root_.Matrix.Norms.Operator
open _root_.ContinuousLinearMap

theorem bracket_global_splitFiltered_product
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {m : ℕ} (B : L →L[ℝ] L →L[ℝ] L)
    (hadj : ∀ g : L ≃L[ℝ] L, ContinuousBracketChange.Construction.continuousBracketChange g B = B →
      ∀ x y, adjoint g.toContinuousLinearMap (B x y) =
        B (adjoint g.toContinuousLinearMap x) (adjoint g.toContinuousLinearMap y))
    (a : Submodule ℝ (L →L[ℝ] L)) (H : L →L[ℝ] L)
    (ha : a ≤ RegularSymmetricDerivation.Construction.symmetricDerivationSubmodule B) (hc : ∀ X ∈ a, ∀ Y ∈ a, Commute X Y) (hH : H ∈ a)
    (hsum : DerivationSpectralDecomposition.Construction.bracketDerivationSubmodule B = DerivationSpectralDecomposition.Construction.skewBracketDerivations B ⊔ a ⊔ DerivationSpectralDecomposition.Construction.positiveBracketDerivations B H)
    (b : OrthonormalBasis (Fin m) ℝ L) (w : Fin m → ℝ) (heig : ∀ i, H (b i) = w i • b i)
    (g : (L →L[ℝ] L)ˣ) (hg : g ∈ UnipotentBracketGroup.Construction.continuousBracketUnitGroup B) :
    ∃ k ∈ OrthogonalBracketUnitCompactness.Construction.orthogonalBracketUnitGroup B, ∃ p ∈ Split.FilteredBracketGroup.Construction.splitFilteredBracketUnitGroup B b.toBasis w a hc, k * p = g := by
  obtain ⟨k₀, hk₀, h, hh, hprod⟩ := Bracket.ExponentialComponent.Construction.bracket_automorphism_compact_component B hadj g hg
  obtain ⟨k₁, hk₁, p, hp, he⟩ :=
    LocalSplitFilteredProduct.Construction.bracket_identity_component_subset_splitFiltered_product B a H ha hc hH hsum b w heig hh
  refine ⟨k₀ * k₁.val, Subgroup.mul_mem _ hk₀ hk₁, p.val, hp, ?_⟩
  have he' : k₁.val * p.val = h.val := congrArg Subtype.val he
  rw [mul_assoc, he', ← hprod]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.GlobalSplitFilteredProduct.Construction
