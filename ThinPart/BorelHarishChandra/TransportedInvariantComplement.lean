/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/TransportedInvariantComplement.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/TransportedInvariantComplement.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Transported Invariant Complement -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.TransportedInvariantComplement.Construction

noncomputable section

/-! A family symmetric for a transported positive inner product has
a common invariant complement to every common invariant subspace. -/

open scoped RealInnerProductSpace

theorem exists_invariant_complement_of_transported_symmetry
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (Φ : E ≃L[ℝ] F) (U : Submodule ℝ E) (T : ι → E →L[ℝ] E)
    (hT : ∀ i x y, inner ℝ (Φ (T i x)) (Φ y) = inner ℝ (Φ x) (Φ (T i y)))
    (hU : ∀ i x, x ∈ U → T i x ∈ U) :
    ∃ V : Submodule ℝ E, IsCompl V U ∧ ∀ i x, x ∈ V → T i x ∈ V := by
  let o := Submodule.orderIsoMapComap Φ.toLinearEquiv
  let Q := U.map Φ.toLinearMap
  let V := o.symm Qᗮ
  have hcompl : IsCompl U V := by
    apply o.isCompl_iff.mpr
    change IsCompl Q (o (o.symm Qᗮ))
    rw [o.apply_symm_apply]
    exact Q.isCompl_orthogonal
  refine ⟨V, hcompl.symm, ?_⟩
  intro i x hx
  change Φ x ∈ Qᗮ at hx
  change Φ (T i x) ∈ Qᗮ
  intro y hy
  obtain ⟨z, hz, rfl⟩ := hy
  change inner ℝ (Φ z) (Φ (T i x)) = 0
  rw [← hT i z x]
  exact hx (Φ (T i z)) (Submodule.mem_map_of_mem (hU i z hz))

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.TransportedInvariantComplement.Construction
