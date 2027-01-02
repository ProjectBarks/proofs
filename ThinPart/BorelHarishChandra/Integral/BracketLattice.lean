/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Integral/BracketLattice.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Integral/BracketLattice.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.ConjugatedIntegralBracketLattice
public import ThinPart.BorelHarishChandra.Bracket.UnitConjugationEquiv
public import ThinPart.BorelHarishChandra.LatticeEquivTransport
public import ThinPart.BorelHarishChandra.SelfAdjointBracketRealization

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Bracket Lattice -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Integral.BracketLattice.Construction

noncomputable section

/-! Integral automorphisms of any real Killing Lie bracket form a lattice. -/

open scoped OAI.NumberTheory.ArithmeticGroups.Lattices.Bracket.UnitAction.Construction.BracketAction

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]

def integralBracketSubgroup {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L)
    (B : L →L[ℝ] L →L[ℝ] L) (hK : (ContinuousInnerDerivations.Construction.continuousBracketKillingForm B).Nondegenerate) :
    Subgroup (UnipotentBracketGroup.Construction.continuousBracketUnitGroup B) :=
  (VolumeOperatorSiegelCover.Construction.ambientIntegralOperatorGroup b).comap (Bracket.ConjugationAction.Construction.bracketVolumeHom B hK)

theorem integralBracketSubgroup_isLattice {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L)
    (B : L →L[ℝ] L →L[ℝ] L) (hB : ContinuousBracketConstraints.Construction.IsContinuousLieBracket B)
    (hK : (ContinuousInnerDerivations.Construction.continuousBracketKillingForm B).Nondegenerate)
    (hint : Bilinear.DiagonalCoordinates.Construction.continuousBilinearCoordinates b.toBasis B ∈ RealCoordinates.Construction.integralRealCoordinates (Fin m × Fin m × Fin m)) :
    LieArith.Packing (integralBracketSubgroup b B hK) := by
  obtain ⟨a, haB, haK, hadj⟩ := SelfAdjointBracketRealization.Construction.exists_volume_selfAdjoint_bracket_realization B hB hK
  let e := Bracket.UnitConjugationEquiv.Construction.bracketUnitConjugationEquiv B a.val
  let f := e.toMonoidHom
  have hl := LieArith.Packing.comap e
    (ConjugatedIntegralBracketLattice.Construction.conjugatedIntegralBracketSubgroup_isLattice b B hint a haB haK hadj)
  have he : (Bracket.ConjugationAction.Construction.conjugatedIntegralBracketSubgroup b (a • B) haK a).comap f =
      integralBracketSubgroup b B hK := by
    ext g
    change Bracket.ConjugationAction.Construction.conjugatedBracketVolumeHom (a • B) haK a (e g) ∈ VolumeOperatorSiegelCover.Construction.ambientIntegralOperatorGroup b ↔
      Bracket.ConjugationAction.Construction.bracketVolumeHom B hK g ∈ VolumeOperatorSiegelCover.Construction.ambientIntegralOperatorGroup b
    have hv : Bracket.ConjugationAction.Construction.conjugatedBracketVolumeHom (a • B) haK a (e g) = Bracket.ConjugationAction.Construction.bracketVolumeHom B hK g := by
      apply Subtype.ext
      change a.val⁻¹ * (a.val * g.val * a.val⁻¹) * a.val = g.val
      group
    rw [hv]
  rwa [he] at hl

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Integral.BracketLattice.Construction
