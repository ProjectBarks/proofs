/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/WeightedMeasureCovariance.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/WeightedMeasureCovariance.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Weighted Measure Covariance -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.WeightedMeasureCovariance.Construction

noncomputable section

/-! A measure-preserving transformation that multiplies a density
by a constant produces the reciprocal scaling of the weighted measure. -/

open scoped ENNReal
open _root_.MeasureTheory _root_.MeasureTheory.Measure

theorem withDensity_map_covariance
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → X)
    (hf : MeasurePreserving f μ μ) (w : X → ℝ≥0∞) (hw : Measurable w)
    (c : ℝ≥0∞) (hscale : ∀ x, w (f x) = c * w x) :
    c • (μ.withDensity w).map f = μ.withDensity w := by
  ext s hs
  rw [Measure.smul_apply, Measure.map_apply hf.measurable hs,
    withDensity_apply _ (hf.measurable hs), withDensity_apply _ hs, smul_eq_mul,
    ← lintegral_const_mul c hw]
  have he : (fun x => c * w x) = fun x => w (f x) := funext (fun x => (hscale x).symm)
  rw [he]
  exact hf.setLIntegral_comp_preimage hs hw

theorem measurePreserving_product_of_opposite_scalings
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (f : X → X) (g : Y → Y) (hf : Measurable f) (hg : Measurable g)
    (c : ℝ≥0∞) (hμ : c • μ.map f = μ) (hν : ν.map g = c • ν) :
    MeasurePreserving (Prod.map f g) (μ.prod ν) (μ.prod ν) := by
  refine ⟨hf.prodMap hg, ?_⟩
  rw [← Measure.map_prod_map μ ν hf hg, hν, Measure.prod_smul_right,
    ← Measure.prod_smul_left, hμ]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.WeightedMeasureCovariance.Construction
