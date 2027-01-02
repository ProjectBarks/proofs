/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/FractionalProjectionLift.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/FractionalProjectionLift.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.ProjectedLattice

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Fractional Projection Lift -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.FractionalProjectionLift.Construction

noncomputable section

/-! Integral reduction along a lattice vector makes its coefficient
lie in the interval [-1/2, 1/2], while preserving orthogonal projection. -/

theorem projection_fractional_lift
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Λ : Submodule ℤ E) {v : E} (hv : v ∈ Λ) {x : E} (hx : x ∈ Λ) :
    ∃ y ∈ Λ, ∃ c : ℝ, |c| ≤ 1 / 2 ∧
      y = (ProjectedLattice.Construction.perpendicularProjection v x).val + c • v ∧
      ProjectedLattice.Construction.perpendicularProjection v y = ProjectedLattice.Construction.perpendicularProjection v x := by
  let W : Submodule ℝ E := Submodule.span ℝ {v}
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (W.starProjection_apply_mem x)
  let m : ℤ := round t
  refine ⟨x - m • v, Λ.sub_mem hx (Λ.smul_mem m hv), t - (m : ℝ), abs_sub_round t, ?_, ?_⟩
  · change x - m • v = Wᗮ.starProjection x + (t - (m : ℝ)) • v
    rw [Submodule.starProjection_orthogonal_val, ← ht, sub_smul, Int.cast_smul_eq_zsmul]
    abel
  · simp

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.FractionalProjectionLift.Construction
