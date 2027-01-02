/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Compact/InvariantNeighborhood.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Compact/InvariantNeighborhood.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Algebra.Group.Subgroup.Basic

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Invariant Neighborhood -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Compact.InvariantNeighborhood.Construction

/-! A compact subgroup admits a compact neighborhood of the identity
that is invariant under all of its left translations. -/

open scoped Pointwise _root_.Topology
open Set Filter

theorem compact_subgroup_invariant_compact_neighborhood
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (K : Subgroup G) (hK : IsCompact (K : Set G)) :
    ∃ D : Set G, IsCompact D ∧ D ∈ 𝓝 (1 : G) ∧ ∀ g ∈ K, (g * ·) ⁻¹' D = D := by
  obtain ⟨C, hC, hC₁⟩ := exists_compact_mem_nhds (1 : G)
  refine ⟨(K : Set G) * C, hK.mul hC, ?_, ?_⟩
  · exact Filter.mem_of_superset hC₁ (fun x hx => ⟨1, K.one_mem, x, hx, one_mul x⟩)
  · intro g hg
    ext x
    constructor
    · rintro ⟨k, hk, c, hc, h⟩
      refine ⟨g⁻¹ * k, K.mul_mem (K.inv_mem hg) hk, c, hc, ?_⟩
      change k * c = g * x at h
      change (g⁻¹ * k) * c = x
      rw [mul_assoc, h, inv_mul_cancel_left]
    · rintro ⟨k, hk, c, hc, rfl⟩
      exact ⟨g * k, K.mul_mem hg hk, c, hc, mul_assoc g k c⟩

end OAI.NumberTheory.ArithmeticGroups.Lattices.Compact.InvariantNeighborhood.Construction
