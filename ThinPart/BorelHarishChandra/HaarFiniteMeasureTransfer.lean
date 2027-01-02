/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/HaarFiniteMeasureTransfer.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/HaarFiniteMeasureTransfer.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Haar Finite Measure Transfer -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.HaarFiniteMeasureTransfer.Construction

noncomputable section

/-! Finiteness for one right Haar measure implies finiteness for every
right Haar measure on a locally compact second countable group. -/

open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped ENNReal

theorem inverseHaar_finite_of_rightHaar_finite
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ ν : Measure G) [IsHaarMeasure μ] [IsHaarMeasure ν.inv]
    (S : Set G) (hS : ν S < ⊤) : μ.inv S < ⊤ := by
  have hm := isMulLeftInvariant_eq_smul μ ν.inv
  have hi : μ.inv = haarScalarFactor μ ν.inv • ν := by
    conv_lhs => rw [hm]
    rw [Measure.inv_def, Measure.map_smul _ measurable_inv.aemeasurable, ← Measure.inv_def, Measure.inv_inv]
  rw [hi, Measure.smul_apply]
  change (haarScalarFactor μ ν.inv : ℝ≥0∞) * ν S < ⊤
  exact ENNReal.mul_lt_top (by simp) hS

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.HaarFiniteMeasureTransfer.Construction
