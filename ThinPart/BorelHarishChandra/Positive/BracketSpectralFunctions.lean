/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Positive/BracketSpectralFunctions.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Positive/BracketSpectralFunctions.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.BasisSpectralOperator
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Bracket Spectral Functions -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Positive.BracketSpectralFunctions.Construction

noncomputable section

/-! The positive spectral square root of a bracket automorphism
preserves the bracket, and its spectral logarithm is a derivation. -/

variable {L ι : Type*} [AddCommGroup L] [Module ℝ L] [Fintype ι]

theorem positive_eigenbasis_sqrt_preserves
    (B : L →ₗ[ℝ] L →ₗ[ℝ] L) (b : Module.Basis ι ℝ L) (g : L →ₗ[ℝ] L) (w : ι → ℝ)
    (hg : ∀ i, g (b i) = w i • b i) (hw : ∀ i, 0 < w i)
    (hB : ∀ x y, g (B x y) = B (g x) (g y)) :
    ∀ x y, BasisSpectralOperator.Construction.basisSpectralEnd b (fun i => Real.sqrt (w i)) (B x y) =
      B (BasisSpectralOperator.Construction.basisSpectralEnd b (fun i => Real.sqrt (w i)) x)
        (BasisSpectralOperator.Construction.basisSpectralEnd b (fun i => Real.sqrt (w i)) y) := by
  apply Bilinear.SpectralFunctions.Construction.bilinear_spectral_function_preserves B b g _ w Real.sqrt hg
    (BasisSpectralOperator.Construction.basisSpectralEnd_apply_basis b _) hB
  intro i j
  exact Real.sqrt_mul (le_of_lt (hw i)) (w j)

omit [Fintype ι] in
theorem positive_eigenbasis_sqrt_square
    (b : Module.Basis ι ℝ L) (g : L →ₗ[ℝ] L) (w : ι → ℝ)
    (hg : ∀ i, g (b i) = w i • b i) (hw : ∀ i, 0 < w i) :
    BasisSpectralOperator.Construction.basisSpectralEnd b (fun i => Real.sqrt (w i)) *
      BasisSpectralOperator.Construction.basisSpectralEnd b (fun i => Real.sqrt (w i)) = g := by
  rw [BasisSpectralOperator.Construction.basisSpectralEnd_mul]
  apply b.ext
  intro i
  rw [BasisSpectralOperator.Construction.basisSpectralEnd_apply_basis, Real.mul_self_sqrt (le_of_lt (hw i)), hg]

theorem positive_eigenbasis_log_derivation
    (B : L →ₗ[ℝ] L →ₗ[ℝ] L) (b : Module.Basis ι ℝ L) (g : L →ₗ[ℝ] L) (w : ι → ℝ)
    (hg : ∀ i, g (b i) = w i • b i) (hw : ∀ i, 0 < w i)
    (hB : ∀ x y, g (B x y) = B (g x) (g y)) :
    ∀ x y, BasisSpectralOperator.Construction.basisSpectralEnd b (fun i => Real.log (w i)) (B x y) =
      B (BasisSpectralOperator.Construction.basisSpectralEnd b (fun i => Real.log (w i)) x) y +
        B x (BasisSpectralOperator.Construction.basisSpectralEnd b (fun i => Real.log (w i)) y) := by
  apply Bilinear.SpectralFunctions.Construction.bilinear_spectral_function_derivation B b g _ w Real.log hg
    (BasisSpectralOperator.Construction.basisSpectralEnd_apply_basis b _) hB
  intro i j
  exact Real.log_mul (ne_of_gt (hw i)) (ne_of_gt (hw j))

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Positive.BracketSpectralFunctions.Construction
