/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/OrthonormalizationContinuity.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/OrthonormalizationContinuity.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.GramSchmidtContinuity

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Orthonormalization Continuity -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.OrthonormalizationContinuity.Construction

noncomputable section

/-! Normalized Gram--Schmidt vectors, and the resulting orthonormal
basis, vary continuously on independent families. -/

open InnerProductSpace

theorem gramSchmidtNormed_continuous_family
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (f : X → Fin n → E) (hf : ∀ i, Continuous (fun x => f x i))
    (hli : ∀ x, LinearIndependent ℝ (f x)) (i : Fin n) :
    Continuous (fun x => gramSchmidtNormed ℝ (f x) i) := by
  have hc := GramSchmidtContinuity.Construction.gramSchmidt_continuous_family f hf hli i
  exact (hc.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i (hli x)))).smul hc

theorem gramSchmidtOrthonormalBasis_continuous_family
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (h : Module.finrank ℝ E = Fintype.card (Fin n))
    (f : X → Fin n → E) (hf : ∀ i, Continuous (fun x => f x i))
    (hli : ∀ x, LinearIndependent ℝ (f x)) (i : Fin n) :
    Continuous (fun x => gramSchmidtOrthonormalBasis h (f x) i) := by
  have he (x : X) : gramSchmidtOrthonormalBasis h (f x) i = gramSchmidtNormed ℝ (f x) i := by
    apply gramSchmidtOrthonormalBasis_apply
    apply norm_ne_zero_iff.mp
    rw [gramSchmidtNormed_unit_length i (hli x)]
    exact one_ne_zero
  simp_rw [he]
  exact gramSchmidtNormed_continuous_family f hf hli i

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.OrthonormalizationContinuity.Construction
