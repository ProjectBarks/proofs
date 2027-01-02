/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Integral/RealCoordinates.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Integral/RealCoordinates.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.DiagonalActionSquareBound
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Instances.Int

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Real Coordinates -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Integral.RealCoordinates.Construction

noncomputable section

/-! Integral coordinate vectors are closed and discrete, have a unit
gap in each nonzero coordinate, and meet bounded sets in finitely many points. -/

open Set

def integralRealCoordinates (ι : Type*) : Set (ι → ℝ) :=
  Set.range (fun z : ι → ℤ => fun i => (z i : ℝ))

theorem integralRealCoordinates_closed (ι : Type*) : IsClosed (integralRealCoordinates ι) :=
  (Topology.IsClosedEmbedding.piMap (fun _ : ι => Int.isClosedEmbedding_coe_real)).isClosed_range

theorem integralRealCoordinates_discrete (ι : Type*) [Finite ι] :
    IsDiscrete (integralRealCoordinates ι) :=
  (Topology.IsClosedEmbedding.piMap (fun _ : ι => Int.isClosedEmbedding_coe_real)).isEmbedding.isInducing.isDiscrete_range

theorem integralRealCoordinates_gap {ι : Type*} (x : ι → ℝ)
    (hx : x ∈ integralRealCoordinates ι) (i : ι) : x i = 0 ∨ 1 ≤ |x i| := by
  obtain ⟨z, rfl⟩ := hx
  change (z i : ℝ) = 0 ∨ 1 ≤ |(z i : ℝ)|
  by_cases hz : z i = 0
  · exact Or.inl (by rw [hz, Int.cast_zero])
  · right
    exact_mod_cast (Int.one_le_abs hz)

theorem integral_coordinates_finite_of_bounded
    {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] [Fintype ι]
    (e : V ≃L[ℝ] (ι → ℝ)) (S : Set V) (R : ℝ) (hR : ∀ x ∈ S, ‖x‖ ≤ R)
    (hint : ∀ x ∈ S, e x ∈ integralRealCoordinates ι) : S.Finite := by
  have hclosed : IsClosed (e ⁻¹' integralRealCoordinates ι) :=
    (integralRealCoordinates_closed ι).preimage e.continuous
  have hdiscrete : IsDiscrete (e ⁻¹' integralRealCoordinates ι) :=
    (integralRealCoordinates_discrete ι).preimage e.continuous.continuousOn e.injective
  apply (Metric.finite_isBounded_inter_isClosed hdiscrete
    (Metric.isBounded_closedBall (x := (0 : V)) (r := R)) hclosed).subset
  intro x hx
  exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hR x hx, hint x hx⟩

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Integral.RealCoordinates.Construction
