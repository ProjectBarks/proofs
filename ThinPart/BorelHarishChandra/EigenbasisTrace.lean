/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/EigenbasisTrace.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/EigenbasisTrace.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.LinearAlgebra.Trace

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Eigenbasis Trace -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.EigenbasisTrace.Construction

noncomputable section

/-! The trace of an operator diagonal in a finite basis is the sum
of its eigenvalues, counted with their basis multiplicities. -/

open scoped Classical

theorem linear_trace_eq_sum_eigenvalues
    {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] [Fintype ι]
    (b : Module.Basis ι k V) (A : V →ₗ[k] V) (w : ι → k)
    (heig : ∀ i, A (b i) = w i • b i) : LinearMap.trace k V A = ∑ i, w i := by
  rw [LinearMap.trace_eq_matrix_trace k b]
  change (∑ i, LinearMap.toMatrix b b A i i) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.toMatrix_apply, heig]
  simp only [map_smul, Finsupp.smul_apply, b.repr_self_apply, ite_true, smul_eq_mul, mul_one]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.EigenbasisTrace.Construction
