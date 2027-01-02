/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/VolumePreservingOperatorUnits.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/VolumePreservingOperatorUnits.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Bracket.OrbitMinimum
public import Mathlib.Topology.Algebra.Group.Units

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Volume Preserving Operator Units -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.VolumePreservingOperatorUnits.Construction

noncomputable section

/-! The closed subgroup of continuous operator units whose determinant
has absolute value one. -/

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]

def volumePreservingOperatorUnits : Subgroup (L →L[ℝ] L)ˣ where
  carrier := {g | |g.val.toLinearMap.det| = 1}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change |(g.val.toLinearMap.comp h.val.toLinearMap).det| = 1
    rw [LinearMap.det_comp, abs_mul, hg, hh, one_mul]
  inv_mem' {g} hg := Bracket.OrbitMinimum.Construction.abs_det_one_symm (ContinuousLinearEquiv.ofUnit g) hg

omit [FiniteDimensional ℝ L] in
theorem volumePreservingOperatorUnits_isClosed :
    IsClosed (volumePreservingOperatorUnits (L := L) : Set (L →L[ℝ] L)ˣ) :=
  isClosed_eq ((ContinuousLinearMap.continuous_det.comp Units.continuous_val).abs) continuous_const

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.VolumePreservingOperatorUnits.Construction
