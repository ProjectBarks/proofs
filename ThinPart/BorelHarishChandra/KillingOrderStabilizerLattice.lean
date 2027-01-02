/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/KillingOrderStabilizerLattice.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/KillingOrderStabilizerLattice.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Bracket.OrderStabilizer
public import ThinPart.BorelHarishChandra.Integral.EuclideanBracketRealization

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Killing Order Stabilizer Lattice -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.KillingOrderStabilizerLattice.Construction

noncomputable section

/-! The integral order stabilizer of a real Killing Lie algebra is a lattice. -/

theorem killing_order_stabilizer_isLattice
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    (Λ : Submodule ℤ L) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (B : L →L[ℝ] L →L[ℝ] L) (hB : ContinuousBracketConstraints.Construction.IsContinuousLieBracket B)
    (hK : (ContinuousInnerDerivations.Construction.continuousBracketKillingForm B).Nondegenerate)
    (hint : ∀ x ∈ Λ, ∀ y ∈ Λ, B x y ∈ Λ) : LieArith.Packing (Bracket.OrderStabilizer.Construction.bracketOrderStabilizer B Λ) := by
  obtain ⟨m, e, hmap, hcoeff⟩ := Integral.EuclideanBracketRealization.Construction.integral_lattice_bilinear_euclidean_coordinates Λ B hint
  let C := Positive.Killing.Construction.continuousBracketTransport e B
  have hC := Positive.Killing.Construction.continuousBracketTransport_isLie e B hB
  have hCK := Positive.Killing.Construction.continuousBracketTransport_killing_nondegenerate e B hK
  have hl := Integral.BracketLattice.Construction.integralBracketSubgroup_isLattice (EuclideanSpace.basisFun (Fin m) ℝ) C hC hCK hcoeff
  rw [Bracket.OrderStabilizer.Construction.integralBracketSubgroup_eq_orderStabilizer, ← hmap] at hl
  let E := Bracket.TransportGroupEquiv.Construction.bracketTransportGroupEquiv e B
  have ht := LieArith.Packing.comap E hl
  rwa [Bracket.OrderStabilizer.Construction.bracketOrderStabilizer_transport] at ht

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.KillingOrderStabilizerLattice.Construction
