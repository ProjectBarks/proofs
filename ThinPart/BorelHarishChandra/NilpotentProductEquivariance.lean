/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/NilpotentProductEquivariance.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/NilpotentProductEquivariance.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.NilpotentProductDerivative
public import ThinPart.BorelHarishChandra.InvariantSubmoduleEquivalence
public import Mathlib.Topology.Algebra.Algebra.Equiv

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Nilpotent Product Equivariance -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.NilpotentProductEquivariance.Construction

noncomputable section

/-! Exponential product coordinates respect algebra automorphisms
preserving both complementary tangent subspaces. -/

open NormedSpace

def invariantSubmoduleProductHomeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : E ≃L[ℝ] E) (U V : Submodule ℝ E)
    (hU : ∀ x ∈ U, q x ∈ U) (hUi : ∀ x ∈ U, q.symm x ∈ U)
    (hV : ∀ x ∈ V, q x ∈ V) (hVi : ∀ x ∈ V, q.symm x ∈ V) : U × V ≃ₜ U × V :=
  (InvariantSubmoduleEquivalence.Construction.invariantSubmoduleEquiv q U hU hUi).toHomeomorph.prodCongr
    (InvariantSubmoduleEquivalence.Construction.invariantSubmoduleEquiv q V hV hVi).toHomeomorph

theorem exponentialProductCoordinates_equivariant
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (W : Submodule ℝ A) (hmul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W)
    (hexp : ∀ x ∈ W, exp x - 1 ∈ W) (U V : Submodule ℝ W)
    (R : A ≃A[ℝ] A) (q : W ≃L[ℝ] W) (hq : ∀ x : W, (q x).val = R x.val)
    (hU : ∀ x ∈ U, q x ∈ U) (hUi : ∀ x ∈ U, q.symm x ∈ U)
    (hV : ∀ x ∈ V, q x ∈ V) (hVi : ∀ x ∈ V, q.symm x ∈ V)
    (p : U × V) :
    NilpotentProductDerivative.Construction.exponentialProductCoordinates W hmul hexp U V
      (invariantSubmoduleProductHomeomorph q U V hU hUi hV hVi p) =
      q (NilpotentProductDerivative.Construction.exponentialProductCoordinates W hmul hexp U V p) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  apply Subtype.ext
  change exp (q p.1.val).val * exp (q p.2.val).val - 1 =
    (q (NilpotentProductDerivative.Construction.exponentialProductCoordinates W hmul hexp U V p)).val
  rw [hq, hq, hq]
  change exp (R p.1.val.val) * exp (R p.2.val.val) - 1 =
    R (exp p.1.val.val * exp p.2.val.val - 1)
  rw [map_sub, map_mul, map_one, map_exp R R.continuous, map_exp R R.continuous]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.NilpotentProductEquivariance.Construction
