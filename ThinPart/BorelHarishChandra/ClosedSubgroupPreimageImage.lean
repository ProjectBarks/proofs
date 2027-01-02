/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/ClosedSubgroupPreimageImage.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/ClosedSubgroupPreimageImage.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Subgroup.Map

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Closed Subgroup Preimage Image -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.ClosedSubgroupPreimageImage.Construction

/-! A closed homomorphism preimage inside a closed subgroup is closed
when viewed in the ambient group. -/

theorem closed_subgroup_preimage_image
    {G D : Type*} [Group G] [TopologicalSpace G] [Group D] [TopologicalSpace D]
    (F : Subgroup G) (hF : IsClosed (F : Set G)) (π : F →* D) (hπ : Continuous π)
    (A : Subgroup D) (hA : IsClosed (A : Set D)) :
    IsClosed ((A.comap π).map F.subtype : Set G) := by
  have hc : IsClosed (A.comap π : Set F) := hA.preimage hπ
  exact hF.isClosedMap_subtype_val _ hc

end OAI.NumberTheory.ArithmeticGroups.Lattices.ClosedSubgroupPreimageImage.Construction
