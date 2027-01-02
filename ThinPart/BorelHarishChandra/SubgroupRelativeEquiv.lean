/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/SubgroupRelativeEquiv.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/SubgroupRelativeEquiv.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.RelativeSubgroupProductCoordinates
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Subgroup Relative Equiv -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.SubgroupRelativeEquiv.Construction

noncomputable section

/-! A subgroup contained in an ambient subgroup is continuously
isomorphic to its relative presentation inside that subgroup. -/

def subgroupRelativeEquiv
    {G : Type*} [Group G] [TopologicalSpace G]
    (H P : Subgroup G) (hP : P ≤ H) : P ≃ₜ* P.comap H.subtype where
  toFun p := ⟨⟨p.val, hP p.property⟩, p.property⟩
  invFun p := ⟨p.val.val, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.SubgroupRelativeEquiv.Construction
