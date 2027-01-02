/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/NilpotentProductDerivative.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/NilpotentProductDerivative.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.SubmoduleStrictDerivative
public import ThinPart.BorelHarishChandra.Minkowski.LieLocalExponential
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.openClassical false

/-! # Nilpotent Product Derivative -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.NilpotentProductDerivative.Construction

noncomputable section

/-! Products of two exponential factors give local coordinates when
their tangent subspaces are complementary. -/

open NormedSpace _root_.ContinuousLinearMap

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
theorem exponential_product_sub_one_mem
    (W : Submodule ℝ A) (hmul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W)
    (hexp : ∀ x ∈ W, exp x - 1 ∈ W) (x y : W) : exp x.val * exp y.val - 1 ∈ W := by
  have he : exp x.val * exp y.val - 1 =
      (exp x.val - 1) * (exp y.val - 1) + (exp x.val - 1) + (exp y.val - 1) := by
    noncomm_ring
  rw [he]
  exact W.add_mem (W.add_mem (hmul _ (hexp x.val x.property) _ (hexp y.val y.property))
    (hexp x.val x.property)) (hexp y.val y.property)

def exponentialProductCoordinates
    (W : Submodule ℝ A) (hmul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W)
    (hexp : ∀ x ∈ W, exp x - 1 ∈ W) (U V : Submodule ℝ W) : U × V → W :=
  fun p => ⟨exp p.1.val.val * exp p.2.val.val - 1,
    exponential_product_sub_one_mem W hmul hexp p.1.val p.2.val⟩

omit [CompleteSpace A] in
theorem exponentialProductCoordinates_zero
    (W : Submodule ℝ A) (hmul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W)
    (hexp : ∀ x ∈ W, exp x - 1 ∈ W) (U V : Submodule ℝ W) :
    exponentialProductCoordinates W hmul hexp U V 0 = 0 := by
  apply Subtype.ext
  change exp (0 : A) * exp 0 - 1 = 0
  rw [exp_zero, mul_one, sub_self]

theorem exponentialProductCoordinates_continuous
    (W : Submodule ℝ A) (hmul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W)
    (hexp : ∀ x ∈ W, exp x - 1 ∈ W) (U V : Submodule ℝ W) :
    Continuous (exponentialProductCoordinates W hmul hexp U V) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have hx : Continuous (fun p : U × V => p.1.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
  have hy : Continuous (fun p : U × V => p.2.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  exact (((exp_continuous.comp hx).mul (exp_continuous.comp hy)).sub continuous_const).subtype_mk _

theorem exp_lin_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : E →L[ℝ] A) :
    HasStrictFDerivAt (fun x => exp (a x)) a 0 :=
  Minkowski.LieLocalExponential.Construction.hasStrictFDerivAt_exp_linear_zero a

theorem exp_prod_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E →L[ℝ] A) :
    HasStrictFDerivAt (fun p => exp (a p) * exp (b p) - 1) (a + b) 0 := by
  have hd : HasStrictFDerivAt (fun p => exp (a p) * exp (b p) - 1) (a + b) 0 := by
    have ha : HasStrictFDerivAt (fun p => exp (a p)) a 0 := exp_lin_aux a
    have hb : HasStrictFDerivAt (fun p => exp (b p)) b 0 := exp_lin_aux b
    have hm := HasStrictFDerivAt.mul' (𝕜 := ℝ) (x := (0 : E)) ha hb
    convert! hm.sub_const (1 : A) using 1
    apply ContinuousLinearMap.ext
    intro p
    change a p + b p = exp (a 0) * b p + a p * exp (b 0)
    simp only [map_zero, exp_zero, one_mul, mul_one]
    exact add_comm _ _
  exact hd

theorem exponentialProductCoordinates_hasStrictFDerivAt
    [FiniteDimensional ℝ A]
    (W : Submodule ℝ A) (hmul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W)
    (hexp : ∀ x ∈ W, exp x - 1 ∈ W) (U V : Submodule ℝ W) (hUV : IsCompl U V) :
    HasStrictFDerivAt (exponentialProductCoordinates W hmul hexp U V)
      (U.prodEquivOfIsCompl V hUV).toContinuousLinearEquiv.toContinuousLinearMap 0 := by
  let : NormedAddCommGroup (U × V) := inferInstance
  let : NormedSpace ℝ (U × V) := inferInstance
  let a : U × V →L[ℝ] A := W.subtypeL.comp (U.subtypeL.comp (ContinuousLinearMap.fst ℝ U V))
  let b : U × V →L[ℝ] A := W.subtypeL.comp (V.subtypeL.comp (ContinuousLinearMap.snd ℝ U V))
  have hd := exp_prod_aux (E := U × V) (A := A) a b
  apply SubmoduleStrictDerivative.Construction.hasStrictFDerivAt_submodule W (exponentialProductCoordinates W hmul hexp U V)
    (U.prodEquivOfIsCompl V hUV).toContinuousLinearEquiv.toContinuousLinearMap 0
  exact hd

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.NilpotentProductDerivative.Construction
