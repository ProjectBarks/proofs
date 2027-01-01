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

public import TernaryKernel.Orbits.Alg
public import TernaryKernel.HasseMinkowski.Meyer

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open TernaryKernel WithZero
open scoped Matrix

namespace OrbitLib

open CoreLib

noncomputable section

/-! # Every positive rational is a reduced norm -/

variable {δ b₁ b₂ : ℕ}

/-! ## Global representation -/

theorem nd_eq_zero {z : DQ ℚ δ b₁ b₂} (hδ : 0 < δ) (h1 : 0 < b₁) (h2 : 0 < b₂) (h : nd z = 0) :
    z = 0 := by
  obtain ⟨a, b, c, d⟩ := z
  simp only [nd, nq, kx, ky] at h
  have hδ' : (0 : ℚ) < δ := by exact_mod_cast hδ
  have hβ : (0 : ℚ) < b₁ * b₂ := by positivity
  have ha := sq_nonneg a
  have hb := mul_nonneg hδ'.le (sq_nonneg b)
  have hc := sq_nonneg c
  have hd := mul_nonneg hδ'.le (sq_nonneg d)
  have hcd := mul_nonneg hβ.le (add_nonneg hc hd)
  have e1 : a ^ 2 = 0 := by linarith
  have e2 : (δ : ℚ) * b ^ 2 = 0 := by linarith
  have e3 : (b₁ * b₂ : ℚ) * (c ^ 2 + δ * d ^ 2) = 0 := by linarith
  have e3' := (mul_eq_zero.1 e3).resolve_left hβ.ne'
  have e4 : c ^ 2 = 0 := by linarith
  have e5 : (δ : ℚ) * d ^ 2 = 0 := by linarith
  simp only [mul_eq_zero, hδ'.ne', false_or, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true] at e1 e2 e4 e5
  subst e1 e2 e4 e5; rfl

/-- Every positive rational is a reduced norm. -/
theorem exists_nd (hδ : 0 < δ) (h1 : 0 < b₁) (h2 : 0 < b₂) {M : ℚ} (hM : 0 < M) :
    ∃ z : DQ ℚ δ b₁ b₂, nd z = M := by
  obtain ⟨x, hx, h⟩ := HM.Rat.exists_diagonal_eq_zero_of_indefinite_of_five_le (n := 5) le_rfl
    ![1, δ, b₁ * b₂, δ * (b₁ * b₂), -M] ⟨0, by simp⟩ ⟨4, by simpa using hM⟩
  simp [Fin.sum_univ_five] at h
  let z : DQ ℚ δ b₁ b₂ := ⟨x 0, x 1, x 2, x 3⟩
  have hz : nd z = M * x 4 ^ 2 := by simp only [z, nd, nq, kx, ky]; linear_combination h
  by_cases h4 : x 4 = 0
  · have := nd_eq_zero hδ h1 h2 (z := z) (by rw [hz, h4]; ring)
    have e0 : x 0 = 0 := congrArg QuaternionAlgebra.re this
    have e1 : x 1 = 0 := congrArg QuaternionAlgebra.imI this
    have e2 : x 2 = 0 := congrArg QuaternionAlgebra.imJ this
    have e3 : x 3 = 0 := congrArg QuaternionAlgebra.imK this
    exact absurd (funext fun i => by fin_cases i <;> assumption) hx
  · exact ⟨(x 4)⁻¹ • z, by rw [nd_smul, hz]; field_simp⟩

end

end OrbitLib
