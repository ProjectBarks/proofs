/-
Copyright 2026 Brandon Barker.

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

public import FunctionFieldKernel.Defs.Base

/-!
# `k_∞` as a normed field

`Kinf k` carries the norm `‖x‖ = q ^ (-ord_∞ x)`, compatible with its topology. The module
also records the valuation at `∞` of polynomials and the density of `k` in `k_∞`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped WithZero

namespace KernelCore

noncomputable section

variable {k : Type} [Field k] [FFld k] [RatF k]

theorem rat_poly (f : Polynomial (Fq k)) :
    RatF.rat (k := k) (algebraMap (Polynomial (Fq k)) (RatFunc (Fq k)) f) =
      ((ofPoly f : OInt k) : k) := by
  rw [RatF.rat_eq, ofPoly, RatF.poly_eq, ← IsScalarTower.algebraMap_apply,
    OInt.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply]

@[simp] theorem toPoly_ofPoly (f : Polynomial (Fq k)) : toPoly (ofPoly f : OInt k) = f :=
  (RatF.poly (k := k)).symm_apply_apply f

@[simp] theorem ofPoly_toPoly (x : OInt k) : ofPoly (toPoly x) = x :=
  (RatF.poly (k := k)).apply_symm_apply x

@[simp] theorem ofPoly_eq_zero {f : Polynomial (Fq k)} : (ofPoly f : OInt k) = 0 ↔ f = 0 :=
  map_eq_zero_iff _ (RatF.poly (k := k)).injective

@[simp] theorem toPoly_eq_zero {x : OInt k} : toPoly x = 0 ↔ x = 0 :=
  map_eq_zero_iff _ (RatF.poly (k := k)).symm.injective

theorem vinf_ofPoly {f : Polynomial (Fq k)} (hf : f ≠ 0) :
    vinf k ((ofPoly f : OInt k) : k) = WithZero.exp (f.natDegree : ℤ) := by
  classical
  rw [← rat_poly, RatF.vinf_eq]
  exact RatFunc.inftyValuation.polynomial _ hf

theorem vinf_coe {x : OInt k} (hx : x ≠ 0) :
    vinf k (x : k) = WithZero.exp (pdeg x : ℤ) := by
  have := vinf_ofPoly (k := k) (f := toPoly x) (by simpa using hx)
  rwa [ofPoly_toPoly] at this

theorem ordInf_coe {x : OInt k} (hx : x ≠ 0) : ordInf (x : k) = -(pdeg x : ℤ) := by
  rw [ordInf, vinf_coe hx, WithZero.log_exp]

variable (k) in
/-- The variable `T`. -/
def tvar : k := ((ofPoly (Polynomial.X : Polynomial (Fq k)) : OInt k) : k)

theorem vinf_tvar : vinf k (tvar k) = WithZero.exp 1 := by
  rw [tvar, vinf_ofPoly Polynomial.X_ne_zero, Polynomial.natDegree_X]; rfl

theorem tvar_ne_zero : tvar k ≠ 0 := fun h => by
  have := vinf_tvar (k := k); rw [h, map_zero] at this; exact WithZero.exp_ne_zero this.symm

theorem vinf_surj : Function.Surjective (vinf k) := fun γ => by
  by_cases h : γ = 0
  · exact ⟨0, by rw [h, map_zero]⟩
  · exact ⟨tvar k ^ WithZero.log γ, by
      rw [map_zpow₀, vinf_tvar, ← WithZero.exp_zsmul, smul_eq_mul, mul_one, WithZero.exp_log h]⟩

theorem valued_toInf (x : k) : (Valued.v (toInf k x) : ℤᵐ⁰) = vinf k x :=
  Valued.valuedCompletion_apply _

theorem valued_kinf_surj : Function.Surjective (Valued.v : Valuation (Kinf k) ℤᵐ⁰) := fun γ => by
  obtain ⟨x, hx⟩ := vinf_surj (k := k) γ
  exact ⟨toInf k x, (valued_toInf x).trans hx⟩

instance isRankOneDiscrete_kinf : (Valued.v : Valuation (Kinf k) ℤᵐ⁰).IsRankOneDiscrete :=
  haveI : (Valued.v : Valuation (Kinf k) ℤᵐ⁰).IsNontrivial :=
    ⟨toInf k (tvar k), by rw [valued_toInf, vinf_tvar]; simp⟩
  inferInstance

variable (k) in
theorem one_lt_qcard_nnreal : (1 : NNReal) < qcard k := by
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card (Fq k))

instance rankOne_kinf : (Valued.v : Valuation (Kinf k) ℤᵐ⁰).RankOne :=
  Valuation.IsRankOneDiscrete.rankOne _ (one_lt_qcard_nnreal k)

instance normedField_kinf : NormedField (Kinf k) := Valued.toNormedField (Kinf k) ℤᵐ⁰

instance ultrametric_kinf : IsUltrametricDist (Kinf k) :=
  letI := Valued.toNormedField (Kinf k) ℤᵐ⁰
  open scoped Valued in inferInstance

theorem norm_kinf (x : Kinf k) :
    ‖x‖ = WithZeroMulInt.toNNReal (ne_zero_of_lt (one_lt_qcard_nnreal k)) (Valued.v x) := by
  rw [← Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective
      (valued_kinf_surj (k := k)) x]
  rfl

theorem norm_toInf (x : k) :
    ‖toInf k x‖ = WithZeroMulInt.toNNReal (ne_zero_of_lt (one_lt_qcard_nnreal k)) (vinf k x) := by
  rw [norm_kinf, valued_toInf]

theorem one_lt_norm_tvar : 1 < ‖toInf k (tvar k)‖ := by
  rw [Valued.toNormedField.one_lt_norm_iff, valued_toInf, vinf_tvar]; simp

theorem norm_toInf_le_iff {x y : k} : ‖toInf k x‖ ≤ ‖toInf k y‖ ↔ vinf k x ≤ vinf k y := by
  rw [Valued.toNormedField.norm_le_iff, valued_toInf, valued_toInf]

theorem norm_toInf_lt_iff {x y : k} : ‖toInf k x‖ < ‖toInf k y‖ ↔ vinf k x < vinf k y := by
  rw [Valued.toNormedField.norm_lt_iff, valued_toInf, valued_toInf]

theorem norm_toInf_le_one_iff {x : k} : ‖toInf k x‖ ≤ 1 ↔ vinf k x ≤ 1 := by
  rw [Valued.toNormedField.norm_le_one_iff, valued_toInf]

theorem norm_toInf_lt_one_iff {x : k} : ‖toInf k x‖ < 1 ↔ vinf k x < 1 := by
  rw [Valued.toNormedField.norm_lt_one_iff, valued_toInf]

variable (k) in
/-- The absolute value at `∞`. -/
def abvInf : AbsoluteValue k ℝ := (NormedField.toAbsoluteValue (Kinf k)).comp (toInf k).injective

@[simp] theorem abvInf_apply (x : k) : abvInf k x = ‖toInf k x‖ := rfl

theorem denseRange_toInf : DenseRange (toInf k) :=
  UniformSpace.Completion.denseRange_coe.comp (WithVal.equiv _).symm.surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

theorem exists_near_inf (x : Kinf k) {ε : ℝ} (hε : 0 < ε) : ∃ y : k, ‖toInf k y - x‖ < ε := by
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.1 (denseRange_toInf (k := k)) x ε hε
  exact ⟨y, by rwa [← dist_eq_norm, dist_comm]⟩

end

end KernelCore
