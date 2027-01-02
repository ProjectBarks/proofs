/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/VolumeNormalizedCoordinates.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/VolumeNormalizedCoordinates.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.VolumePreservingOperatorUnits
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Volume Normalized Coordinates -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.VolumeNormalizedCoordinates.Construction

noncomputable section

/-! A scalar multiple normalizes a real change of basis to absolute
determinant one without changing its conjugation of endomorphisms. -/

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]

def scalarCoordinateEquiv (c : ℝ) (hc : c ≠ 0) : L ≃L[ℝ] L :=
  (LinearEquiv.smulOfNeZero ℝ L c hc).toContinuousLinearEquiv

theorem scalarCoordinateEquiv_apply (c : ℝ) (hc : c ≠ 0) (x : L) :
    scalarCoordinateEquiv c hc x = c • x := rfl

theorem scalarCoordinateEquiv_symm_apply (c : ℝ) (hc : c ≠ 0) (x : L) :
    (scalarCoordinateEquiv c hc).symm x = c⁻¹ • x := rfl

theorem scalarCoordinateEquiv_conjugation (c : ℝ) (hc : c ≠ 0) (X : L →L[ℝ] L) :
    (scalarCoordinateEquiv c hc).conjContinuousAlgEquiv X = X := by
  ext x
  change c • X (c⁻¹ • x) = X x
  rw [map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

theorem exists_volume_normalized_coordinates (e : L ≃L[ℝ] L) :
    ∃ f : L ≃L[ℝ] L, |f.toLinearMap.det| = 1 ∧
      f.conjContinuousAlgEquiv = e.conjContinuousAlgEquiv := by
  by_cases hn : Module.finrank ℝ L = 0
  · let : Subsingleton L := (Module.finrank_zero_iff).mp hn
    exact ⟨e, by rw [LinearMap.det_eq_one_of_subsingleton, abs_one], rfl⟩
  · let D := |e.toLinearMap.det|
    have hD : 0 < D := abs_pos.mpr e.toLinearEquiv.isUnit_det'.ne_zero
    let c := Real.exp (-Real.log D / (Module.finrank ℝ L : ℝ))
    have hc : 0 < c := Real.exp_pos _
    have hn' : (Module.finrank ℝ L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hp : c ^ Module.finrank ℝ L = D⁻¹ := by
      rw [show c = Real.exp (-Real.log D / (Module.finrank ℝ L : ℝ)) from rfl,
        ← Real.exp_nat_mul]
      rw [show (Module.finrank ℝ L : ℝ) * (-Real.log D / (Module.finrank ℝ L : ℝ)) =
        -Real.log D by field_simp]
      rw [Real.exp_neg, Real.exp_log hD]
    let f := e.trans (scalarCoordinateEquiv c hc.ne')
    refine ⟨f, ?_, ?_⟩
    · have he : f.toLinearMap = c • e.toLinearMap := by ext x; rfl
      rw [he, LinearMap.det_smul, abs_mul, abs_pow, abs_of_pos hc, hp]
      exact inv_mul_cancel₀ hD.ne'
    · ext X x
      change ((scalarCoordinateEquiv c hc.ne').conjContinuousAlgEquiv
        (e.conjContinuousAlgEquiv X)) x = _
      rw [scalarCoordinateEquiv_conjugation]

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.VolumeNormalizedCoordinates.Construction
