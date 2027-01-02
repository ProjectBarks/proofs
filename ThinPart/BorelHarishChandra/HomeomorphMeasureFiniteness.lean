/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/HomeomorphMeasureFiniteness.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/HomeomorphMeasureFiniteness.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Homeomorph Measure Finiteness -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.HomeomorphMeasureFiniteness.Construction

noncomputable section

/-! A homeomorphism preserves finiteness of a measure on compact sets. -/

open _root_.MeasureTheory _root_.MeasureTheory.Measure

theorem isFiniteMeasureOnCompacts_map_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (e : X ≃ₜ Y) (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (μ.map e) := by
  constructor
  intro K hK
  have hmap : (μ.map e) K = μ (e ⁻¹' K) := e.toMeasurableEquiv.map_apply K
  have hpre : e ⁻¹' K = e.symm '' K := (e.toEquiv.symm.image_eq_preimage_symm K).symm
  rw [hmap, hpre]
  exact (hK.image e.symm.continuous).measure_lt_top

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.HomeomorphMeasureFiniteness.Construction
