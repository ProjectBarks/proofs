/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/IdempotentGroupProduct.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/IdempotentGroupProduct.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Idempotent Group Product -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.IdempotentGroupProduct.Construction

noncomputable section

/-! An idempotent continuous group homomorphism splits its group
homeomorphically into its image and its kernel. -/

def idempotentGroupProductHomeomorph
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (q : G →* G) (hq : Continuous q) (hqq : ∀ g, q (q g) = q g) : q.range × q.ker ≃ₜ G where
  toFun x := x.1.val * x.2.val
  invFun g := (⟨q g, ⟨g, rfl⟩⟩, ⟨(q g)⁻¹ * g, by
    change q ((q g)⁻¹ * g) = 1
    rw [map_mul, map_inv, hqq, inv_mul_cancel]⟩)
  left_inv x := by
    have hx : q x.1.val = x.1.val := by
      obtain ⟨g, hg⟩ := x.1.property
      rw [← hg, hqq]
    have he : q (x.1.val * x.2.val) = x.1.val := by
      rw [map_mul, hx, show q x.2.val = 1 from x.2.property, mul_one]
    apply Prod.ext
    · exact Subtype.ext he
    · apply Subtype.ext
      change (q (x.1.val * x.2.val))⁻¹ * (x.1.val * x.2.val) = x.2.val
      rw [he, inv_mul_cancel_left]
  right_inv g := mul_inv_cancel_left (q g) g
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := (hq.subtype_mk _).prodMk ((hq.inv.mul continuous_id).subtype_mk _)

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.IdempotentGroupProduct.Construction
