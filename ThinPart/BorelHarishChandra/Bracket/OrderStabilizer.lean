/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Bracket/OrderStabilizer.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Bracket/OrderStabilizer.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Bracket.TransportGroupEquiv
public import ThinPart.BorelHarishChandra.Integral.BracketLattice

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Order Stabilizer -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Bracket.OrderStabilizer.Construction

noncomputable section

/-! Integral bracket automorphisms described without a choice of coordinates. -/

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

def bracketIntegralAction (B : L →L[ℝ] L →L[ℝ] L) :
    UnipotentBracketGroup.Construction.continuousBracketUnitGroup B →* (L ≃ₗ[ℤ] L) where
  toFun g := (ContinuousLinearEquiv.ofUnit g.val).toLinearEquiv.restrictScalars ℤ
  map_one' := by ext x; rfl
  map_mul' g h := by ext x; rfl

def bracketOrderStabilizer (B : L →L[ℝ] L →L[ℝ] L) (Λ : Submodule ℤ L) :
    Subgroup (UnipotentBracketGroup.Construction.continuousBracketUnitGroup B) := SubmoduleOrbit.Construction.submoduleImageStabilizer (bracketIntegralAction B) Λ

theorem mem_bracketOrderStabilizer_iff (B : L →L[ℝ] L →L[ℝ] L) (Λ : Submodule ℤ L)
    (g : UnipotentBracketGroup.Construction.continuousBracketUnitGroup B) :
    g ∈ bracketOrderStabilizer B Λ ↔ ∀ x, g.val.val x ∈ Λ ↔ x ∈ Λ :=
  StabilizerRestriction.Construction.submoduleImageStabilizer_mem_iff (bracketIntegralAction B) Λ g

theorem bracketOrderStabilizer_transport
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : L ≃L[ℝ] V) (B : L →L[ℝ] L →L[ℝ] L) (Λ : Submodule ℤ L) :
    (bracketOrderStabilizer (Positive.Killing.Construction.continuousBracketTransport e B)
      (Λ.map (e.toLinearMap.restrictScalars ℤ))).comap (TransportGroupEquiv.Construction.bracketTransportGroupEquiv e B).toMonoidHom =
      bracketOrderStabilizer B Λ := by
  have hm (x : L) : e x ∈ Λ.map (e.toLinearMap.restrictScalars ℤ) ↔ x ∈ Λ := by
    constructor
    · rintro ⟨y, hy, he⟩
      exact e.injective he ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  ext g
  change TransportGroupEquiv.Construction.bracketTransportGroupEquiv e B g ∈ bracketOrderStabilizer _ _ ↔ _
  rw [mem_bracketOrderStabilizer_iff, mem_bracketOrderStabilizer_iff]
  constructor
  · intro h x
    have he := h (e x)
    change e (g.val.val (e.symm (e x))) ∈ _ ↔ e x ∈ _ at he
    simpa only [ContinuousLinearEquiv.symm_apply_apply, hm] using he
  · intro h x
    obtain ⟨y, rfl⟩ := e.surjective x
    change e (g.val.val (e.symm (e y))) ∈ _ ↔ e y ∈ _
    simpa only [ContinuousLinearEquiv.symm_apply_apply, hm] using h y

theorem integralBracketSubgroup_eq_orderStabilizer
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (B : V →L[ℝ] V →L[ℝ] V)
    (hK : (ContinuousInnerDerivations.Construction.continuousBracketKillingForm B).Nondegenerate) :
    Integral.BracketLattice.Construction.integralBracketSubgroup b B hK = bracketOrderStabilizer B (Submodule.span ℤ (Set.range b)) := by
  ext g
  change VolumeMatrixOperatorLift.Construction.volumeOperatorMatrixHom b (ConjugationAction.Construction.bracketVolumeHom B hK g) ∈
    SubmoduleOrbit.Construction.submoduleImageStabilizer (LatticeFrameAction.Construction.matrixFrameIntegralAction b.toBasis) _ ↔ _
  rw [StabilizerRestriction.Construction.submoduleImageStabilizer_mem_iff, mem_bracketOrderStabilizer_iff]
  exact forall_congr' (fun x => by
    change (LatticeFrameAction.Construction.matrixFrameAction b.toBasis (VolumeMatrixOperatorLift.Construction.volumeOperatorMatrixHom b (ConjugationAction.Construction.bracketVolumeHom B hK g)) x ∈ _ ↔ _) ↔ _
    rw [Integral.OperatorBracketStability.Construction.matrixFrameAction_volumeOperator]
    rfl)

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Bracket.OrderStabilizer.Construction
