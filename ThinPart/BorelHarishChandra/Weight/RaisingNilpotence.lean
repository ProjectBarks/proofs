/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Weight/RaisingNilpotence.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Weight/RaisingNilpotence.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Raising Nilpotence -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Weight.RaisingNilpotence.Construction

noncomputable section

/-! An operator whose matrix strictly raises a finite family of real
weights is nilpotent. Block triangularity and Cayley--Hamilton give the proof. -/

open scoped Classical
open _root_.Matrix _root_.Polynomial

theorem strictly_weight_raising_matrix_isNilpotent
    {R ι α : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [LinearOrder α]
    (M : Matrix ι ι R) (w : ι → α) (hM : ∀ i j, w i ≤ w j → M i j = 0) : IsNilpotent M := by
  let b : ι → OrderDual α := w
  have ht : M.BlockTriangular b := fun i j hij => hM i j (le_of_lt hij)
  have hb (r : OrderDual α) : M.toSquareBlock b r = 0 := by
    ext i j
    apply hM
    exact le_of_eq (i.property.trans j.property.symm)
  have hchar : ∃ d : ℕ, M.charpoly = X ^ d := by
    rw [ht.charpoly]
    simp only [hb, Matrix.charpoly_zero, Finset.prod_pow_eq_pow_sum]
    exact ⟨_, rfl⟩
  obtain ⟨d, hd⟩ := hchar
  refine ⟨d, ?_⟩
  have he := M.aeval_self_charpoly
  rwa [hd, map_pow, aeval_X] at he

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Weight.RaisingNilpotence.Construction
