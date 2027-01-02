/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/LocalIwasawaProduct.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/LocalIwasawaProduct.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.TripleExponentialLocalProduct
public import ThinPart.BorelHarishChandra.Weight.RaisingExponential

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Local Iwasawa Product -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.LocalIwasawaProduct.Construction

noncomputable section

/-! The linear Iwasawa decomposition gives a neighborhood of the
identity in compact/split/unipotent product form. -/

open scoped _root_.Topology
open _root_.ContinuousLinearMap NormedSpace Filter

theorem bracket_local_iwasawa_product
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
    {m : ℕ} (B : L →L[ℝ] L →L[ℝ] L) (a : Submodule ℝ (L →L[ℝ] L))
    (H : L →L[ℝ] L) (ha : a ≤ RegularSymmetricDerivation.Construction.symmetricDerivationSubmodule B) (hH : H ∈ a)
    (hsum : DerivationSpectralDecomposition.Construction.bracketDerivationSubmodule B = DerivationSpectralDecomposition.Construction.skewBracketDerivations B ⊔ a ⊔ DerivationSpectralDecomposition.Construction.positiveBracketDerivations B H)
    (b : OrthonormalBasis (Fin m) ℝ L) (w : Fin m → ℝ)
    (heig : ∀ i, H (b i) = w i • b i) :
    ∀ᶠ T in 𝓝 (1 : L →L[ℝ] L),
      (∀ x y, T (B x y) = B (T x) (T y)) →
      ∃ k ∈ OrthogonalBracketCompactness.Construction.orthogonalBracketOperators B, ∃ A ∈ a,
        ∃ n ∈ UnipotentBracketGroup.Construction.unipotentBracketUnitGroup B b w, k * exp A * (n : L →L[ℝ] L) = T := by
  let : CompleteSpace L := FiniteDimensional.complete ℝ L
  have h := TripleExponentialLocalProduct.Construction.bilinear_stabilizer_local_triple_exponential B (DerivationSpectralDecomposition.Construction.skewBracketDerivations B) a
    (DerivationSpectralDecomposition.Construction.positiveBracketDerivations B H) inf_le_left (fun _ hx => (ha hx).2)
    (InvolutionSpectralDecomposition.Construction.positiveSpectralSubmodule_le _ _) hsum.symm
  filter_upwards [h] with T hT
  intro hTB
  obtain ⟨u, hu, A, hA, v, hv, he⟩ := hT hTB
  have hskew : adjoint u = -u := by
    have hz : adjoint u + u = 0 := hu.2
    exact eq_neg_of_add_eq_zero_left hz
  have hk : exp u ∈ OrthogonalBracketCompactness.Construction.orthogonalBracketOperators B := by
    simpa only [one_smul] using OrthogonalBracketAlgebra.Construction.exp_skew_derivation_mem_orthogonal B u hu.1 hskew 1
  exact ⟨exp u, hk, A, hA, (Bracket.ExponentialEquiv.Construction.continuousLinearMapExpEquiv v).toUnit,
    Weight.RaisingExponential.Construction.positive_derivation_exp_mem_unipotent B b H (ha hH).1 w heig v hv, he⟩

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.LocalIwasawaProduct.Construction
