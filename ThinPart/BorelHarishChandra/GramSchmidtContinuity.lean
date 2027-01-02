/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/GramSchmidtContinuity.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/GramSchmidtContinuity.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.Continuous

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Gram Schmidt Continuity -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.GramSchmidtContinuity.Construction

noncomputable section

/-! Gram--Schmidt varies continuously in a linearly independent
finite family of vectors. -/

open InnerProductSpace
open scoped Classical

theorem gramSchmidt_continuous_family
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (f : X → Fin n → E) (hf : ∀ i, Continuous (fun x => f x i))
    (hli : ∀ x, LinearIndependent ℝ (f x)) (i : Fin n) :
    Continuous (fun x => gramSchmidt ℝ (f x) i) := by
  induction i using (wellFounded_lt (α := Fin n)).induction with
  | h i ih =>
    have hrec (x : X) : gramSchmidt ℝ (f x) i = f x i -
        ∑ j ∈ Finset.Iio i,
          (inner ℝ (gramSchmidt ℝ (f x) j) (f x i) / ‖gramSchmidt ℝ (f x) j‖ ^ 2) •
            gramSchmidt ℝ (f x) j := by
      rw [eq_sub_iff_add_eq]
      exact (gramSchmidt_def'' ℝ (f x) i).symm
    simp_rw [hrec]
    apply (hf i).sub
    apply continuous_finsetSum
    intro j hj
    have hc := ih j (Finset.mem_Iio.mp hj)
    exact ((hc.inner (hf i)).div (hc.norm.pow 2) (fun x =>
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero j (hli x))))).smul hc

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.GramSchmidtContinuity.Construction
