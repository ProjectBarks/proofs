/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Lie/JacobiTangent.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Lie/JacobiTangent.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.JacobiLinearization
public import ThinPart.BorelHarishChandra.Lie.DerivationDefect

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Jacobi Tangent -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Lie.JacobiTangent.Construction

noncomputable section

/-! At a Lie algebra with nondegenerate Killing form, every
alternating solution of the linearized Jacobi equations arises
from an infinitesimal change of basis. -/

open LieModule.Cohomology

attribute [local instance] LieRing.ofAssociativeRing

theorem lieDerivationDefect_eq_negative_coboundary
    {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] (T : L →ₗ[k] L) :
    DerivationDefect.Construction.lieDerivationDefect k L T = (d₁₂ k L L (-T)).val := by
  ext x y
  change T ⁅x, y⁆ - ⁅T x, y⁆ - ⁅x, T y⁆ =
    ⁅x, -T y⁆ - ⁅y, -T x⁆ - -T ⁅x, y⁆
  rw [lie_neg, lie_neg, ← lie_skew y (T x)]
  abel

theorem lieDerivationDefect_jacobiLinearization
    {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] (T : L →ₗ[k] L) :
    JacobiLinearization.Construction.jacobiLinearization (LieAlgebra.ad k L).toLinearMap (DerivationDefect.Construction.lieDerivationDefect k L T) = 0 := by
  rw [lieDerivationDefect_eq_negative_coboundary, JacobiLinearization.Construction.jacobiLinearization_eq_coboundary]
  exact congrArg (fun f => (f : (L →ₗ[k] L) →ₗ[k] L →ₗ[k] L →ₗ[k] L →ₗ[k] L) (-T))
    (d₂₃_comp_d₁₂ k L L)

theorem killing_jacobi_tangent_is_derivationDefect
    {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
    (hK : (killingForm k L).Nondegenerate) (C : L →ₗ[k] L →ₗ[k] L)
    (hAlt : ∀ x, C x x = 0)
    (hJac : JacobiLinearization.Construction.jacobiLinearization (LieAlgebra.ad k L).toLinearMap C = 0) :
    ∃ T : L →ₗ[k] L, DerivationDefect.Construction.lieDerivationDefect k L T = C := by
  let c : twoCochain k L L := ⟨C, hAlt⟩
  have hc : c ∈ (d₂₃ k L L).ker := by
    rw [LinearMap.mem_ker, ← JacobiLinearization.Construction.jacobiLinearization_eq_coboundary]
    exact hJac
  obtain ⟨T, hT⟩ := KillingCocycleContraction.Construction.killing_twoCocycle_is_coboundary hK ⟨c, hc⟩
  refine ⟨-T, ?_⟩
  rw [lieDerivationDefect_eq_negative_coboundary, neg_neg, hT]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Lie.JacobiTangent.Construction
