/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/InvariantSubmoduleEquivalence.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/InvariantSubmoduleEquivalence.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib.Topology.Algebra.Module.Equiv
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Invariant Submodule Equivalence -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.InvariantSubmoduleEquivalence.Construction

noncomputable section

/-! Restriction of a continuous linear equivalence to an invariant
subspace, retaining its inverse and topology. -/

def invariantSubmoduleEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] E) (P : Submodule ℝ E)
    (he : ∀ x ∈ P, e x ∈ P) (hi : ∀ x ∈ P, e.symm x ∈ P) : P ≃L[ℝ] P where
  toFun x := ⟨e x.val, he x.val x.property⟩
  invFun x := ⟨e.symm x.val, hi x.val x.property⟩
  left_inv x := by apply Subtype.ext; exact e.symm_apply_apply x.val
  right_inv x := by apply Subtype.ext; exact e.apply_symm_apply x.val
  map_add' x y := by apply Subtype.ext; exact e.map_add x.val y.val
  map_smul' c x := by apply Subtype.ext; exact e.map_smul c x.val
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem invariantSubmoduleEquiv_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] E) (P : Submodule ℝ E)
    (he : ∀ x ∈ P, e x ∈ P) (hi : ∀ x ∈ P, e.symm x ∈ P) (x : P) :
    (invariantSubmoduleEquiv e P he hi x).val = e x.val := rfl

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.InvariantSubmoduleEquivalence.Construction
