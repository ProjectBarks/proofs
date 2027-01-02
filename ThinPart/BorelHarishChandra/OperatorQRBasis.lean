/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/OperatorQRBasis.lean, Apache License 2.0.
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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/OperatorQRBasis.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.OrthonormalizationContinuity
public import ThinPart.BorelHarishChandra.GramSchmidtPositiveDiagonal
public import ThinPart.BorelHarishChandra.ContinuousEndMatrixEquiv

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Operator QR Basis -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.OperatorQRBasis.Construction

noncomputable section

/-! A continuous orthonormal frame and positive diagonal are attached
to every invertible operator by Gram--Schmidt. -/

open InnerProductSpace
open scoped Classical

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]

local instance qrBasisEnd_normed : NormedAddCommGroup (L →L[ℝ] L) := inferInstance
local instance qrBasisEnd_space : NormedSpace ℝ (L →L[ℝ] L) := inferInstance
local instance qrBasisEnd_finite : FiniteDimensional ℝ (L →L[ℝ] L) := inferInstance

omit [FiniteDimensional ℝ L] in
theorem operatorFrame_linearIndependent {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L)
    (g : (L →L[ℝ] L)ˣ) : LinearIndependent ℝ (fun i => g.val (b i)) :=
  b.toBasis.linearIndependent.map' (ContinuousLinearEquiv.ofUnit g).toLinearMap
    (LinearMap.ker_eq_bot.mpr (ContinuousLinearEquiv.ofUnit g).injective)

def operatorQRBasis {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L) (g : (L →L[ℝ] L)ˣ) :
    OrthonormalBasis (Fin m) ℝ L :=
  gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis b.toBasis) (fun i => g.val (b i))

def operatorQRDiagonal {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L) (g : (L →L[ℝ] L)ˣ) (i : Fin m) : ℝ :=
  ‖gramSchmidt ℝ (fun j => g.val (b j)) i‖

omit [FiniteDimensional ℝ L] in
theorem operatorQRDiagonal_pos {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L)
    (g : (L →L[ℝ] L)ˣ) (i : Fin m) : 0 < operatorQRDiagonal b g i :=
  norm_pos_iff.mpr (gramSchmidt_ne_zero i (operatorFrame_linearIndependent b g))

theorem operatorQRBasis_continuous {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L) (i : Fin m) :
    Continuous (fun g : (L →L[ℝ] L)ˣ => operatorQRBasis b g i) :=
  OrthonormalizationContinuity.Construction.gramSchmidtOrthonormalBasis_continuous_family (Module.finrank_eq_card_basis b.toBasis)
    (fun (g : (L →L[ℝ] L)ˣ) j => g.val (b j)) (fun _ => Units.continuous_val.clm_apply continuous_const)
    (operatorFrame_linearIndependent b) i

omit [FiniteDimensional ℝ L] in
theorem operatorQRDiagonal_continuous {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L) (i : Fin m) :
    Continuous (fun g : (L →L[ℝ] L)ˣ => operatorQRDiagonal b g i) :=
  (GramSchmidtContinuity.Construction.gramSchmidt_continuous_family (fun (g : (L →L[ℝ] L)ˣ) j => g.val (b j))
    (fun _ => Units.continuous_val.clm_apply continuous_const) (operatorFrame_linearIndependent b) i).norm

theorem operatorQRBasis_diagonal {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ L)
    (g : (L →L[ℝ] L)ˣ) (i : Fin m) :
    inner ℝ (operatorQRBasis b g i) (g.val (b i)) = operatorQRDiagonal b g i := by
  have hi : gramSchmidtNormed ℝ (fun j => g.val (b j)) i ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [gramSchmidtNormed_unit_length i (operatorFrame_linearIndependent b g)]
    exact one_ne_zero
  rw [operatorQRBasis, gramSchmidtOrthonormalBasis_apply _ hi]
  exact GramSchmidtPositiveDiagonal.Construction.gramSchmidtNormed_inner_original _ (operatorFrame_linearIndependent b g) i

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.OperatorQRBasis.Construction
