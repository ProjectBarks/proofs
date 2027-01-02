/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/MinkowskiSelfAdjointRealization.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/MinkowskiSelfAdjointRealization.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Positive.Killing

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Minkowski Self Adjoint Realization -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.MinkowskiSelfAdjointRealization.Construction

noncomputable section

section

/-! Self-adjoint Euclidean realizations also apply to Killing brackets
on finite-dimensional normed spaces without a chosen inner product. -/

open _root_.ContinuousLinearMap

theorem exists_normed_killing_selfAdjoint_realization
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    (B : L →L[ℝ] L →L[ℝ] L) (hB : ContinuousBracketConstraints.Construction.IsContinuousLieBracket B)
    (hK : (ContinuousInnerDerivations.Construction.continuousBracketKillingForm B).Nondegenerate) :
    ∃ (m : ℕ) (Ψ : L ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
      ∀ g : L ≃L[ℝ] L, ContinuousBracketChange.Construction.continuousBracketChange g B = B →
        ∃ h : L ≃L[ℝ] L, ContinuousBracketChange.Construction.continuousBracketChange h B = B ∧
          adjoint (Ψ.conjContinuousAlgEquiv g.toContinuousLinearMap) =
            Ψ.conjContinuousAlgEquiv h.toContinuousLinearMap := by
  let n := Module.finrank ℝ L
  let e : L ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((Module.finBasis ℝ L).equivFun.trans
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm).toContinuousLinearEquiv
  let C := Positive.Killing.Construction.continuousBracketTransport e B
  have hC : ContinuousBracketConstraints.Construction.IsContinuousLieBracket C := Positive.Killing.Construction.continuousBracketTransport_isLie e B hB
  have hKC : (ContinuousInnerDerivations.Construction.continuousBracketKillingForm C).Nondegenerate :=
    Positive.Killing.Construction.continuousBracketTransport_killing_nondegenerate e B hK
  obtain ⟨Φ, hΦ⟩ := Positive.Killing.Construction.exists_killing_automorphism_selfAdjoint_coordinates C hC hKC
  refine ⟨Module.finrank ℝ (EuclideanSpace ℝ (Fin n)), e.trans Φ, fun g hg => ?_⟩
  let g' := (e.symm.trans g).trans e
  have hg' : ContinuousBracketChange.Construction.continuousBracketChange g' C = C := by
    change ContinuousBracketChange.Construction.continuousBracketChange ((e.symm.trans g).trans e) (Positive.Killing.Construction.continuousBracketTransport e B) = _
    rw [← Positive.Killing.Construction.continuousBracketTransport_change, hg]
  obtain ⟨h', hh', hadj⟩ := hΦ g' hg'
  let h := (e.trans h').trans e.symm
  have hconj : (e.symm.trans h).trans e = h' := by
    ext x
    simp only [h, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hh : ContinuousBracketChange.Construction.continuousBracketChange h B = B := by
    apply Positive.Killing.Construction.continuousBracketTransport_injective e
    rw [Positive.Killing.Construction.continuousBracketTransport_change, hconj]
    exact hh'
  refine ⟨h, hh, ?_⟩
  have hmap : e.conjContinuousAlgEquiv h.toContinuousLinearMap = h'.toContinuousLinearMap := by
    ext x
    simp only [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, h,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_trans]
  change adjoint (Φ.conjContinuousAlgEquiv g'.toContinuousLinearMap) =
    Φ.conjContinuousAlgEquiv (e.conjContinuousAlgEquiv h.toContinuousLinearMap)
  rw [hmap]
  exact hadj

end
end

end OAI.NumberTheory.ArithmeticGroups.Lattices.MinkowskiSelfAdjointRealization.Construction
