/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/RelativeSubgroupProductCoordinates.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/RelativeSubgroupProductCoordinates.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.Topology.Algebra.Group.Subgroup
public import ThinPart.BorelHarishChandra.Compact.ClosedSubgroupCoordinates

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Relative Subgroup Product Coordinates -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.RelativeSubgroupProductCoordinates.Construction

noncomputable section

/-! Compact/closed product coordinates restricted to a closed
ambient subgroup. -/

open Set

theorem relative_compact_closed_product_isHomeomorph
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (G₀ K P : Subgroup G) (hG₀ : IsClosed (G₀ : Set G))
    (hK : IsCompact (K : Set G)) (hP : IsClosed (P : Set G))
    (hKG : K ≤ G₀) (hPG : P ≤ G₀) (hKP : K ⊓ P = ⊥)
    (hcover : ∀ g ∈ G₀, ∃ k ∈ K, ∃ p ∈ P, k * p = g) :
    IsHomeomorph (fun x : (K.comap G₀.subtype) × (P.comap G₀.subtype) => x.1.val * x.2.val) := by
  have hK' : IsCompact (K.comap G₀.subtype : Set G₀) :=
    hG₀.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage hK
  have hP' : IsClosed (P.comap G₀.subtype : Set G₀) := hP.preimage continuous_subtype_val
  have hKP' : K.comap G₀.subtype ⊓ P.comap G₀.subtype = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hx' : x.val ∈ K ⊓ P := hx
    rw [hKP] at hx'
    change x = 1
    exact Subtype.ext hx'
  apply Compact.ClosedSubgroupCoordinates.Construction.compact_closed_subgroup_product_isHomeomorph (K.comap G₀.subtype) (P.comap G₀.subtype) hK' hP' hKP'
  intro g
  obtain ⟨k, hk, p, hp, he⟩ := hcover g.val g.property
  refine ⟨⟨⟨k, hKG hk⟩, hk⟩, ⟨⟨p, hPG hp⟩, hp⟩, ?_⟩
  exact Subtype.ext he

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.RelativeSubgroupProductCoordinates.Construction
