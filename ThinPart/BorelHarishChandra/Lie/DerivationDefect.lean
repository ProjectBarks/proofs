/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Lie/DerivationDefect.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Lie/DerivationDefect.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib
public import Mathlib.Algebra.Lie.Derivation.Killing

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Derivation Defect -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Lie.DerivationDefect.Construction

noncomputable section

/-! The linearized bracket-preservation equations have precisely the inner
derivations as their kernel for the real Minkowski Lie algebra. -/

open scoped Classical _root_.NumberField _root_.Matrix.Norms.Elementwise

attribute [local instance] LieRing.ofAssociativeRing

def lieDerivationDefect (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    Module.End R L →ₗ[R] (L →ₗ[R] L →ₗ[R] L) where
  toFun T :=
    (LieAlgebra.ad R L).toLinearMap.compr₂ T -
      (LieAlgebra.ad R L).toLinearMap.compl₁₂ T LinearMap.id -
      (LieAlgebra.ad R L).toLinearMap.compl₁₂ LinearMap.id T
  map_add' T S := by
    ext x y
    change (T + S) ⁅x, y⁆ - ⁅(T + S) x, y⁆ - ⁅x, (T + S) y⁆ =
      (T ⁅x, y⁆ - ⁅T x, y⁆ - ⁅x, T y⁆) + (S ⁅x, y⁆ - ⁅S x, y⁆ - ⁅x, S y⁆)
    simp only [LinearMap.add_apply, add_lie, lie_add]
    abel
  map_smul' c T := by
    ext x y
    change (c • T) ⁅x, y⁆ - ⁅(c • T) x, y⁆ - ⁅x, (c • T) y⁆ =
      c • (T ⁅x, y⁆ - ⁅T x, y⁆ - ⁅x, T y⁆)
    simp only [LinearMap.smul_apply, smul_lie, lie_smul, smul_sub]

theorem lieDerivationDefect_apply
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (T : Module.End R L) (x y : L) :
    lieDerivationDefect R L T x y = T ⁅x, y⁆ - ⁅T x, y⁆ - ⁅x, T y⁆ := rfl

theorem lieDerivationDefect_eq_zero_iff
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (T : Module.End R L) :
    lieDerivationDefect R L T = 0 ↔
      ∃ D : LieDerivation R L L, D.toLinearMap = T := by
  constructor
  · intro h
    refine ⟨{ toLinearMap := T, leibniz' := ?_ }, rfl⟩
    intro x y
    have he := DFunLike.congr_fun (DFunLike.congr_fun h x) y
    change T ⁅x, y⁆ - ⁅T x, y⁆ - ⁅x, T y⁆ = 0 at he
    rw [sub_eq_zero, sub_eq_iff_eq_add] at he
    rw [he, sub_eq_add_neg, lie_skew]
  · rintro ⟨D, rfl⟩
    ext x y
    change D ⁅x, y⁆ - ⁅D x, y⁆ - ⁅x, D y⁆ = 0
    rw [LieDerivation.apply_lie_eq_add]
    abel

theorem lieDerivationDefect_ad
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (A : L) :
    lieDerivationDefect R L (LieAlgebra.ad R L A) = 0 := by
  apply (lieDerivationDefect_eq_zero_iff _).mpr
  exact ⟨LieDerivation.ad R L A, LieDerivation.coe_ad_apply_eq_ad_apply A⟩

theorem lieDerivationDefect_of_bracket_preserving
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (T : Module.End R L)
    (hT : ∀ x y, (1 + T : Module.End R L) ⁅x, y⁆ =
      ⁅(1 + T : Module.End R L) x, (1 + T : Module.End R L) y⁆) (x y : L) :
    lieDerivationDefect R L T x y = ⁅T x, T y⁆ := by
  have he := hT x y
  simp only [LinearMap.add_apply, Module.End.one_apply, add_lie, lie_add] at he
  rw [lieDerivationDefect_apply]
  apply sub_eq_zero.mp
  calc
    _ = (⁅x, y⁆ + T ⁅x, y⁆) -
      (⁅x, y⁆ + ⁅T x, y⁆ + (⁅x, T y⁆ + ⁅T x, T y⁆)) := by abel
    _ = 0 := sub_eq_zero.mpr he


end

end OAI.NumberTheory.ArithmeticGroups.Lattices.Lie.DerivationDefect.Construction
