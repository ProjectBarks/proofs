/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Split/ExtensionCoordinates.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Split/ExtensionCoordinates.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Extension Coordinates -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Split.ExtensionCoordinates.Construction

noncomputable section

/-! A continuous section of a surjective group homomorphism gives
topological product coordinates with its kernel. -/

def splitExtensionHomeomorph
    {A G : Type*} [Group A] [Group G] [TopologicalSpace A] [TopologicalSpace G]
    [IsTopologicalGroup A] [IsTopologicalGroup G]
    (q : G →* A) (s : A →* G) (hq : Continuous q) (hs : Continuous s)
    (hsection : ∀ a, q (s a) = a) : A × q.ker ≃ₜ G where
  toFun x := s x.1 * x.2.val
  invFun g := (q g, ⟨(s (q g))⁻¹ * g, by
    change q ((s (q g))⁻¹ * g) = 1
    rw [map_mul, map_inv, hsection, inv_mul_cancel]⟩)
  left_inv x := by
    have hx : q (s x.1 * x.2.val) = x.1 := by
      rw [map_mul, hsection, show q x.2.val = 1 from x.2.property, mul_one]
    apply Prod.ext
    · exact hx
    · apply Subtype.ext
      change (s (q (s x.1 * x.2.val)))⁻¹ * (s x.1 * x.2.val) = x.2.val
      rw [hx, inv_mul_cancel_left]
  right_inv g := mul_inv_cancel_left (s (q g)) g
  continuous_toFun := (hs.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := hq.prodMk (((hs.comp hq).inv.mul continuous_id).subtype_mk _)

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Split.ExtensionCoordinates.Construction
