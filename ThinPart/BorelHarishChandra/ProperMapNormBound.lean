/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/ProperMapNormBound.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/ProperMapNormBound.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Order.Compact

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Proper Map Norm Bound -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.ProperMapNormBound.Construction

/-! A continuous norm bound supplied by the target makes a map from a
proper normed space proper. -/

open _root_.Metric Set

theorem isProperMap_of_continuous_norm_bound
    {E Y : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [TopologicalSpace Y] [T2Space Y] [CompactlyCoherentSpace Y]
    (f : E → Y) (hf : Continuous f) (h : Y → ℝ) (hh : Continuous h)
    (hbound : ∀ x, ‖x‖ ≤ h (f x)) : IsProperMap f := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hf, fun K hK => ?_⟩
  obtain ⟨C, hC⟩ := (hK.image hh).bddAbove
  apply (isCompact_closedBall (0 : E) C).of_isClosed_subset (hK.isClosed.preimage hf)
  intro x hx
  change dist x 0 ≤ C
  rw [dist_zero_right]
  exact (hbound x).trans (hC (Set.mem_image_of_mem h hx))

end OAI.NumberTheory.ArithmeticGroups.Lattices.ProperMapNormBound.Construction
