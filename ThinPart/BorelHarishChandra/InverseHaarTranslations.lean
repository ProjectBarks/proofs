/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/InverseHaarTranslations.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/InverseHaarTranslations.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.FiniteDomainMeasureRigidity

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Inverse Haar Translations -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.InverseHaarTranslations.Construction

noncomputable section

/-! Inverse Haar measure is right invariant, and every left translate
is a scalar multiple. A finite fundamental domain forces those scalars
to equal one. -/

open scoped Classical ENNReal
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure

theorem map_left_inverse_measure
    {H : Type*} [Group H] [MeasurableSpace H] [MeasurableMul H] [MeasurableInv H]
    (μ : Measure H) (g : H) :
    μ.inv.map (g * ·) = (μ.map (· * g⁻¹)).inv := by
  simp only [Measure.inv, Measure.map_map (measurable_const_mul g) measurable_inv,
    Measure.map_map measurable_inv (measurable_mul_const g⁻¹)]
  congr 1
  funext x
  simp only [Function.comp_apply, mul_inv_rev, inv_inv]

theorem inverseHaar_left_translation_scalar
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [IsHaarMeasure μ] [InnerRegular μ] (g : H) :
    μ.inv.map (g * ·) = (modularCharacterFun g⁻¹ : ℝ≥0∞) • μ.inv := by
  rw [map_left_inverse_measure, map_right_mul_eq_modularCharacterFun_smul]
  simp only [Measure.inv]
  rw [Measure.map_smul _ measurable_inv.aemeasurable]
  rfl

theorem inverseHaar_left_invariant_of_finite_fundamentalDomain
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [IsHaarMeasure μ] [InnerRegular μ] (hμ0 : μ.inv ≠ 0)
    (Γ : Subgroup H) [Countable Γ]
    (F : Set H) (hFmeas : MeasurableSet F) (hF : IsFundamentalDomain Γ.op F μ.inv)
    (hFfin : μ.inv F < ⊤) : IsMulLeftInvariant μ.inv := by
  constructor
  intro g
  exact (FiniteDomainMeasureRigidity.Construction.measurePreserving_of_scalar_and_finite_fundamentalDomain μ.inv hμ0 F hFmeas hF hFfin
    (g * ·) (measurable_const_mul g) (fun γ x => (mul_assoc g x γ.val.unop).symm)
    (modularCharacterFun g⁻¹ : ℝ≥0∞) (inverseHaar_left_translation_scalar μ g)).map_eq

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.InverseHaarTranslations.Construction
