/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/PolyhedralExponentialIntegrability.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/PolyhedralExponentialIntegrability.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.PolyhedralDecayBound
public import ThinPart.BorelHarishChandra.ExponentialNormIntegrability

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Polyhedral Exponential Integrability -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.PolyhedralExponentialIntegrability.Construction

noncomputable section

/-! Exponential densities defined by a separating family of linear
forms have finite mass on truncated polyhedral cones. -/

open _root_.MeasureTheory Set

theorem integrableOn_exp_neg_sum_separating_forms
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : ι → Module.Dual ℝ E) (hf : ∀ x, (∀ i, f i x = 0) → x = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    IntegrableOn (fun x => Real.exp (-(∑ i, f i x))) {x | ∀ i, -t ≤ f i x} μ := by
  obtain ⟨c, hc, hbound⟩ := PolyhedralDecayBound.Construction.separating_forms_lower_bound f hf
  have hS : IsClosed {x | ∀ i, -t ≤ f i x} := by
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    exact isClosed_le continuous_const (f i).continuous_of_finiteDimensional
  have hsum : Continuous (fun x => ∑ i, f i x) :=
    continuous_finsetSum _ (fun i _ => (f i).continuous_of_finiteDimensional)
  have hm := (Real.continuous_exp.comp hsum.neg).aestronglyMeasurable
    (μ := μ.restrict {x | ∀ i, -t ≤ f i x})
  apply ((ExponentialNormIntegrability.Construction.integrable_exp_neg_mul_norm μ c hc).const_mul
    (Real.exp (2 * Fintype.card ι * t))).integrableOn.mono' hm
  filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
  change ‖Real.exp (-(∑ i, f i x))‖ ≤ Real.exp (2 * Fintype.card ι * t) * Real.exp (-c * ‖x‖)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have he := hbound t ht x hx
  linarith

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.PolyhedralExponentialIntegrability.Construction
