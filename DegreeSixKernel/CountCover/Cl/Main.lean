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
public import DegreeSixKernel.CountCover.Cl.Loc
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Integral isotropic vectors -/

set_option linter.all false

namespace CountCover.Cl.Iv

open Matrix Finset CountCover.Cl.BB

attribute [local instance] Classical.propDecidable

noncomputable section

theorem qf_cast (A : M3 ℤ) (v : Fin 3 → ℤ) :
    qf (castM ℚ A) (fun i => (v i : ℚ)) = ((qf A v : ℤ) : ℚ) := by
  simp [qf, castM, dotProduct, mulVec]

theorem cast_ne_zero {v : Fin 3 → ℤ} (hv : v ≠ 0) : (fun i => (v i : ℚ)) ≠ 0 := fun e =>
  hv (funext fun i => by simpa using congrFun e i)

theorem isot_int {A : M3 ℤ} (h : Isot (castM ℚ A)) : Isot A := by
  obtain ⟨x, hx, h0⟩ := h
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  have hc' : ∀ i, ∃ y : ℤ, (y : ℚ) = ((c : ℤ) : ℚ) * x i := fun i => by
    obtain ⟨y, hy⟩ := hc i
    exact ⟨y, by simpa [Algebra.smul_def] using hy⟩
  choose z hz using hc'
  have hc0 : ((c : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero c)
  have e : (fun i => (z i : ℚ)) = ((c : ℤ) : ℚ) • x := funext hz
  refine ⟨z, fun h => hx ?_, ?_⟩
  · rw [h] at e
    exact (smul_eq_zero.1 (e.symm.trans (by funext i; simp))).resolve_left hc0
  · have : ((qf A z : ℤ) : ℚ) = 0 := by
      rw [← qf_cast, e]
      simp only [qf] at h0 ⊢
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul, h0]; simp
    exact_mod_cast this

theorem isoVec_main : IsoVec := by
  rintro A hA ⟨v, hv, hv0⟩
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  obtain ⟨P, d, hP, h⟩ := Matrix.IsSymm.exists_isUnit_transpose_mul_mul_eq_diagonal
    (symm_castM (R := ℚ) hA)
  have hP' := (isUnit_iff_isUnit_det P).1 hP
  have hneg : d 0 < 0 ∨ d 1 < 0 ∨ d 2 < 0 := by
    by_contra hn
    push Not at hn
    have hd : (diagonal d).det ≠ 0 := by
      rw [← h]; change (pb P _).det ≠ 0
      rw [det_pb, det_castM hA, mul_one]; exact pow_ne_zero _ hP'.ne_zero
    rw [det_diagonal, Fin.prod_univ_three] at hd
    have d0 : 0 < d 0 := hn.1.lt_of_ne (left_ne_zero_of_mul (left_ne_zero_of_mul hd)).symm
    have d1 : 0 < d 1 := hn.2.1.lt_of_ne (right_ne_zero_of_mul (left_ne_zero_of_mul hd)).symm
    have d2 : 0 < d 2 := hn.2.2.lt_of_ne (right_ne_zero_of_mul hd).symm
    set x := P⁻¹ *ᵥ fun i => (v i : ℚ)
    have hx : x ≠ 0 := mulVec_ne_zero' (isUnit_nonsing_inv_det _ hP') (cast_ne_zero hv0)
    have e : qf (diagonal d) x = qf A v := by
      rw [← qf_cast, ← h]; change qf (pb P _) x = _
      rw [qf_pb]; simp only [x, mulVec_mulVec, mul_nonsing_inv _ hP', one_mulVec]
    have hle : qf (diagonal d) x ≤ 0 := by rw [e]; exact_mod_cast hv
    rw [qf_diag] at hle
    have a0 : 0 ≤ d 0 * x 0 ^ 2 := by positivity
    have a1 : 0 ≤ d 1 * x 1 ^ 2 := by positivity
    have a2 : 0 ≤ d 2 * x 2 ^ 2 := by positivity
    have z : ∀ {a y : ℚ}, 0 < a → a * y ^ 2 ≤ 0 → y = 0 := fun {a y} ha hy => by
      by_contra hy0
      have h3 : 0 < a * y ^ 2 := mul_pos ha (by positivity)
      linarith
    have z0 := z (y := x 0) d0 (by linarith)
    have z1 := z (y := x 1) d1 (by linarith)
    have z2 := z (y := x 2) d2 (by linarith)
    refine hx (funext fun i => ?_)
    fin_cases i
    exacts [z0, z1, z2]
  obtain ⟨w, hw, h0⟩ := isot_int (isot_rat hA hP' h hneg)
  exact ⟨w, h0, hw⟩

end

end CountCover.Cl.Iv
end
