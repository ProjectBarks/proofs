/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/EigenbasisSemisimple.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/EigenbasisSemisimple.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Semisimple

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Eigenbasis Semisimple -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.EigenbasisSemisimple.Construction

noncomputable section

/-! A finite eigenbasis gives a squarefree annihilating polynomial. -/

open scoped Classical

theorem isSemisimple_of_finite_eigenbasis
    {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] [Fintype ι]
    (b : Module.Basis ι k V) (f : Module.End k V) (eigenvalue : ι → k)
    (hf : ∀ i, f (b i) = eigenvalue i • b i) : f.IsSemisimple := by
  let s := Finset.univ.image eigenvalue
  let p : Polynomial k := ∏ a ∈ s, (Polynomial.X - Polynomial.C a)
  have hp : p.Separable := Polynomial.separable_prod_X_sub_C_iff'.mpr (by
    intro x _ y _ h
    exact h)
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree
  apply b.ext
  intro i
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul (hf i)]
  have hi : eigenvalue i ∈ s := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hpi : p.eval (eigenvalue i) = 0 := by
    simp only [p, Polynomial.eval_prod]
    apply Finset.prod_eq_zero hi
    simp
  simp only [hpi, zero_smul, LinearMap.zero_apply]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.EigenbasisSemisimple.Construction
