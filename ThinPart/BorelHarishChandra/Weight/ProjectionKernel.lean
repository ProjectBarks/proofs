/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Weight/ProjectionKernel.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Weight/ProjectionKernel.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Weight.BlockProjection

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Projection Kernel -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Weight.ProjectionKernel.Construction

noncomputable section

/-! The kernel of diagonal-block projection on filtered units is
characterized by strict weight raising after subtracting the identity. -/

open scoped Classical

theorem matrix_filtered_projection_sub_one
    {R ι α : Type*} [CommRing R] [DecidableEq ι] [LinearOrder α]
    (w : ι → α) (M : Matrix ι ι R)
    (hM : Matrix.BlockTriangular (α := OrderDual α) M w)
    (hp : BlockProjection.Construction.weightBlockProjection w M = 1) (i j : ι) (hij : w i ≤ w j) :
    (M - 1) i j = 0 := by
  rcases lt_or_eq_of_le hij with hlt | heq
  · have hne : i ≠ j := by intro h; subst j; exact lt_irrefl _ hlt
    change M i j - (1 : Matrix ι ι R) i j = 0
    rw [hM (i := i) (j := j) hlt, Matrix.one_apply_ne hne, sub_self]
  · have he := congrArg (fun N : Matrix ι ι R => N i j) hp
    rw [BlockProjection.Construction.weightBlockProjection_apply, ite_eq_left heq] at he
    change M i j - (1 : Matrix ι ι R) i j = 0
    rw [he, sub_self]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Weight.ProjectionKernel.Construction
