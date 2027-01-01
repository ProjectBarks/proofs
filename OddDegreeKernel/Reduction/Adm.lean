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

public import OddDegreeKernel.Reduction.Basic

/-! Invariance of admissibility under change of basis and scaling. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset

noncomputable section

variable {n : ℕ}

open Polynomial

lemma comp_charpoly_smul (T : Mat n ℚ) (c : ℚ) :
    (c • T).charpoly.comp (C c * X) = C (c ^ n) * T.charpoly := by
  have h := RingHom.map_det (compRingHom (C c * X)) (charmatrix (c • T))
  change compRingHom (C c * X) (c • T).charmatrix.det = _
  have h' := det_smul (charmatrix T) (C c)
  rw [Fintype.card_fin] at h'
  rw [h, map_pow, charpoly, ← h']
  congr 1
  ext i j : 2
  simp only [RingHom.mapMatrix_apply, map_apply, coe_compRingHom_apply, charmatrix_apply,
    Matrix.smul_apply, smul_eq_mul, sub_comp, C_comp, map_mul, diagonal_apply]
  split_ifs <;> simp [mul_sub]

lemma irreducible_charpoly_smul {T : Mat n ℚ} {c : ℚ} (hc : c ≠ 0) (h : Irreducible T.charpoly) :
    Irreducible (c • T).charpoly := by
  let e := algEquivOfCompEqX (C c * X) (C c⁻¹ * X) (by simp [← mul_assoc, ← C_mul, hc])
    (by simp [← mul_assoc, ← C_mul, hc])
  have h2 : Irreducible (e (c • T).charpoly) := by
    change Irreducible ((c • T).charpoly.comp (C c * X))
    rw [comp_charpoly_smul]
    exact (irreducible_isUnit_mul (isUnit_C.2 (pow_ne_zero n hc).isUnit)).2 h
  exact (MulEquiv.irreducible_iff e).1 h2

lemma commonIso_of_pb {P Q A B A' B' : Mat n ℚ} (hQ : Q * P = 1) {a b : ℚ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hA : A' = a • pb P A) (hB : B' = b • pb P B) (h : CommonIso A' B') :
    CommonIso A B := by
  obtain ⟨W, hW, h0⟩ := h
  have hinj : Function.Injective P.mulVecLin := fun x y e => by
    have := congrArg (Q *ᵥ ·) e
    simpa [mulVec_mulVec, hQ] using this
  refine ⟨W.map P.mulVecLin, ?_, ?_⟩
  · rw [← hW]; exact (Submodule.equivMapOfInjective _ hinj W).finrank_eq.symm
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨h1, h2⟩ := h0 x hx y hy
  change bf A' x y = 0 at h1
  change bf B' x y = 0 at h2
  subst hA hB
  simp only [bf, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero, ha, hb, false_or] at h1 h2
  exact ⟨(bf_pb P A x y).symm.trans h1, (bf_pb P B x y).symm.trans h2⟩

lemma inv_smul_pb {P Q M : Mat n ℚ} (hPQ : P * Q = 1) (hM : M.det ≠ 0) {a : ℚ} (ha : a ≠ 0) :
    (a • pb P M)⁻¹ = a⁻¹ • (Q * M⁻¹ * Qᵀ) := by
  have hQP : Q * P = 1 := mul_eq_one_comm.1 hPQ
  refine inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_inv_cancel₀ ha, one_smul, pb]
  calc Pᵀ * M * P * (Q * M⁻¹ * Qᵀ) = Pᵀ * (M * (P * Q) * M⁻¹) * Qᵀ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hPQ, Matrix.mul_one, mul_nonsing_inv _ hM.isUnit, Matrix.mul_one, ← transpose_mul,
          hQP, transpose_one]

/-- Admissibility is invariant under change of basis and independent scaling. -/
theorem admissible_pb {P Q A B A' B' : Mat n ℚ} (hPQ : P * Q = 1) (hA0 : A.det ≠ 0)
    (hB0 : B.det ≠ 0) {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hA : A' = a • pb P A)
    (hB : B' = b • pb P B) (h : Admissible A B) : Admissible A' B' := by
  have hQP : Q * P = 1 := mul_eq_one_comm.1 hPQ
  have hP : P.det ≠ 0 := fun e => by simpa [e] using congrArg det hPQ
  obtain ⟨hirr, h1, h2⟩ := h
  refine ⟨?_, fun h => h1 (commonIso_of_pb hQP ha hb hA hB h), fun h => h2 ?_⟩
  · have e : (A⁻¹ * B) * P = P * (Q * (A⁻¹ * B) * P) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
    have e' : (A'⁻¹ * B') = (a⁻¹ * b) • (Q * (A⁻¹ * B) * P) := by
      rw [hA, hB, inv_smul_pb hPQ hA0 ha, smul_mul_smul_comm, pb]
      congr 1
      calc Q * A⁻¹ * Qᵀ * (Pᵀ * B * P) = Q * A⁻¹ * (P * Q)ᵀ * B * P := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = _ := by simp [hPQ, Matrix.mul_assoc]
    rw [e']
    refine irreducible_charpoly_smul (mul_ne_zero (inv_ne_zero ha) hb) ?_
    rwa [← charpoly_eq_of_mul_eq_mul hP e]
  · refine commonIso_of_pb hQP ha (mul_ne_zero (mul_ne_zero ha (inv_ne_zero hb)) ha) hA ?_ h
    rw [hA, hB, inv_smul_pb hPQ hB0 hb, smul_mul_smul_comm, smul_mul_smul_comm, pb, pb]
    congr 1
    calc Pᵀ * A * P * (Q * B⁻¹ * Qᵀ) * (Pᵀ * A * P)
        = Pᵀ * A * (P * Q) * B⁻¹ * (P * Q)ᵀ * A * P := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = _ := by simp [hPQ, Matrix.mul_assoc]

end
end Inputs.BB
