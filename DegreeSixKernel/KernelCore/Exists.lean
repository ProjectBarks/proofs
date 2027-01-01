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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.KernelCore.Defs
public import DegreeSixKernel.KernelCore.EM.Alg
public import DegreeSixKernel.KernelCore.Ex.Cubic
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The contract `Exists`

The example is the tensor product of a cubic division algebra and Hamilton's quaternions. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace KernelCore.Ex

open TauCeti TauCeti.BrauerGroup TensorProduct EM
open scoped Quaternion

noncomputable section
section Gen

variable {K D : Type} [Field K] [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
  [FiniteDimensional K D]

theorem crossedProductClass_pow {E : Type} [Field E] [Algebra K E] [FiniteDimensional K E]
    [IsGalois K E] (c : TwoCocycle K E) (m : ℕ) :
    crossedProductClass (c ^ m) = crossedProductClass c ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, crossedProductClass_one]
  | succ m ih => rw [pow_succ, pow_succ, crossedProductClass_mul, ih]

/-- The exponent divides the degree. -/
theorem mk_pow_eq_one {n : ℕ} [NeZero n] (hD : Module.finrank K D = n ^ 2) :
    mk (CSA.of K D) ^ n = 1 := by
  obtain ⟨E, _, _, hE⟩ := TauCeti.Algebra.exists_finiteGalois_splittingField K D
  obtain ⟨Φ⟩ := nonempty_mat hD hE
  rw [← crossedProductClass_cocycleOfSplitting Φ, ← crossedProductClass_pow]
  exact crossedProductClass_eq_one_iff.2 (pow_triv Φ)

end Gen

local instance : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
local instance : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

theorem exists_example : ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra ℚ D),
    Algebra.IsCentral ℚ D ∧ Module.finrank ℚ D = 6 ^ 2 ∧ DegreeSixKernel.Quaternionic D := by
  obtain ⟨C, _, _, _, hC⟩ := exists_cubic_division_algebra
  have : FiniteDimensional ℚ C := Module.finite_of_finrank_pos (by rw [hC]; norm_num)
  let q : BrauerGroup.{0, 0} ℚ := quaternionClass (-1) (-1)
  let c : BrauerGroup.{0, 0} ℚ := mk (CSA.of ℚ C)
  have hq : q ^ 2 = 1 := quaternionClass_sq _ _
  have hc : c ^ 3 = 1 := mk_pow_eq_one hC
  have hc1 : c ≠ 1 := fun h ↦ by
    have := (mk_eq_one_iff_finrank_eq_one ℚ C).1 h
    omega
  have hqR : baseChange ℚ ℝ q = mk (CSA.of ℝ ℍ[ℝ]) := by
    simp only [q, baseChange_quaternionClass]
    rw [show Units.map (algebraMap ℚ ℝ).toMonoidHom (-1) = (-1 : ℝˣ) by ext; simp,
      quaternionClass_def]
    rfl
  have hq1 : q ≠ 1 := fun h ↦ Quaternion.mk_ne_one (by rw [← hqR, h, map_one])
  have hcR : baseChange ℚ ℝ c = 1 := by
    rcases Quaternion.eq_one_or_eq_mk (baseChange ℚ ℝ c) with h | h
    · exact h
    · have := congrArg (baseChange ℚ ℝ) hc
      rw [map_pow, map_one, h, pow_succ, ← Quaternion.orderOf_mk_eq_two, pow_orderOf_eq_one,
        one_mul] at this
      exact absurd this Quaternion.mk_ne_one
  have hA : Module.finrank ℚ (ℍ[ℚ,((-1 : ℚˣ) : ℚ),((-1 : ℚˣ) : ℚ)] ⊗[ℚ] C) = 6 ^ 2 := by
    rw [Module.finrank_tensorProduct, hC, QuaternionAlgebra.finrank_eq_four]; rfl
  obtain ⟨r, _, D, _, _, _, _, _, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing ℚ
      (ℍ[ℚ,((-1 : ℚˣ) : ℚ),((-1 : ℚˣ) : ℚ)] ⊗[ℚ] C)
  have hD : mk (CSA.of ℚ D) = q * c := by
    rw [show q = mk (CSA.of ℚ ℍ[ℚ,((-1 : ℚˣ) : ℚ),((-1 : ℚˣ) : ℚ)]) from
      quaternionClass_def _ _, ← mk_tensorProduct,
      mk_eq_mk_of_algEquiv (A := CSA.tensorProduct (CSA.of ℚ _) (CSA.of ℚ C)) (B := CSA.matrix (CSA.of ℚ D) r) e, mk_matrix]
  have hdeg := TauCeti.Algebra.deg_eq_mul_deg_of_algEquiv_matrix e
  rw [TauCeti.Algebra.deg_eq_of_finrank_eq_sq hA] at hdeg
  have : NeZero (TauCeti.Algebra.deg ℚ D) := ⟨TauCeti.Algebra.deg_ne_zero ℚ D⟩
  have hn := mk_pow_eq_one (TauCeti.Algebra.deg_sq ℚ D).symm
  rw [hD] at hn
  have h6 : TauCeti.Algebra.deg ℚ D = 6 := by
    have hdv : TauCeti.Algebra.deg ℚ D ∣ 6 := ⟨r, by rw [hdeg, mul_comm]⟩
    have hq' : ∀ k, (q * c) ^ (3 * k) = q ^ k := fun k ↦ by
      rw [mul_pow, pow_mul, pow_mul, hc, one_pow, mul_one, pow_succ, hq, one_mul]
    have hc' : ∀ k, (q * c) ^ (4 * k) = c ^ k := fun k ↦ by
      rw [mul_pow, pow_mul, pow_mul, show q ^ 4 = 1 by rw [show 4 = 2 * 2 from rfl, pow_mul, hq,
        one_pow], one_pow, one_mul, pow_succ, hc, one_mul]
    have key : ∀ k, (q * c) ^ k = 1 → q ^ k = 1 ∧ c ^ k = 1 := fun k hk ↦
      ⟨by rw [← hq', pow_mul', hk, one_pow], by rw [← hc', pow_mul', hk, one_pow]⟩
    obtain ⟨k1, k2⟩ := key _ hn
    generalize TauCeti.Algebra.deg ℚ D = n at hdv k1 k2
    have : n ≤ 6 := Nat.le_of_dvd (by norm_num) hdv
    interval_cases n
    all_goals first
      | rfl
      | exact absurd hdv (by decide)
      | exact absurd (by simpa using k1) hq1
      | exact absurd (by simpa using k2) hc1
      | exact absurd (by rwa [pow_succ, hq, one_mul] at k1) hq1
      | exact absurd (by
          have : c ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, k2, one_pow]
          rwa [pow_succ, hc, one_mul] at this) hc1
  have hD6 : Module.finrank ℚ D = 6 ^ 2 := by rw [← TauCeti.Algebra.deg_sq, h6]
  refine ⟨D, inferInstance, inferInstance, inferInstance, hD6, ?_⟩
  obtain ⟨s, _, B, _, _, _, _, _, ⟨e'⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing ℝ (ℝ ⊗[ℚ] D)
  have hR : Module.finrank ℝ (ℝ ⊗[ℚ] D) = 6 ^ 2 := by rw [Module.finrank_baseChange, hD6]
  have hdeg' := TauCeti.Algebra.deg_eq_mul_deg_of_algEquiv_matrix e'
  rw [TauCeti.Algebra.deg_eq_of_finrank_eq_sq hR] at hdeg'
  rcases nonempty_algEquiv_real_or_quaternion B with ⟨⟨b⟩⟩ | ⟨⟨b⟩⟩
  · exfalso
    have : baseChange ℚ ℝ (mk (CSA.of ℚ D)) = 1 :=
      (mk_mem_ker_baseChange_iff_isSplittingField ℚ ℝ).2
        ((TauCeti.Algebra.isSplittingField_iff ℚ D ℝ).2 ⟨s, ⟨e'.trans b.mapMatrix⟩⟩)
    rw [hD, map_mul, hcR, mul_one, hqR] at this
    exact Quaternion.mk_ne_one this
  · rw [TauCeti.Algebra.deg_eq_of_finrank_eq_sq (n := 2)
      (by rw [b.toLinearEquiv.finrank_eq, _root_.Quaternion.finrank_eq_four]; rfl)] at hdeg'
    obtain rfl : s = 3 := by omega
    exact ⟨e'.trans b.mapMatrix⟩

end

end KernelCore.Ex

namespace KernelCore

theorem existsAlg : KernelCore.Contract.Exists :=
  ⟨Ex.exists_example, fun _ _ _ _ _ h _ => ⟨Ord.nonempty_splitting h, Ord.exists_isMaxOrder⟩⟩

end KernelCore
end
