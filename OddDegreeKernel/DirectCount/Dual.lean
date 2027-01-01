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

public import OddDegreeKernel.Reduction.Bound
public import OddDegreeKernel.Lattice.Ker
import all OddDegreeKernel.Reduction.Bound
import all OddDegreeKernel.Lattice.Ker

/-! # The dual pair attached to an element of SL_n(Z) -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace DirectPart.A

open Matrix Finset Filter Inputs Inputs.BB

noncomputable section

variable {n : ℕ}

open DirectPart.K (GZ GQ mz mz_mul mz_one det_mz k0 dref dref_ne dref_self prod_dref)

lemma adj_mul1 {R : Type} [CommRing R] {M : Mat n R} (h : M.det = 1) : M.adjugate * M = 1 := by
  rw [adjugate_mul, h, one_smul]

lemma mul_adj1 {R : Type} [CommRing R] {M : Mat n R} (h : M.det = 1) : M * M.adjugate = 1 := by
  rw [mul_adjugate, h, one_smul]

lemma mz_inv (γ : GZ n) : mz γ⁻¹ = (mz γ).adjugate := rfl

lemma mz_mul_inv (γ : GZ n) : mz γ * mz γ⁻¹ = 1 := by rw [← mz_mul, mul_inv_cancel, mz_one]

lemma mz_inv_mul (γ : GZ n) : mz γ⁻¹ * mz γ = 1 := mul_eq_one_comm.1 (mz_mul_inv γ)

lemma cast_mul_inv (R : Type) [CommRing R] (γ : GZ n) : castM R (mz γ) * castM R (mz γ⁻¹) = 1 := by
  rw [← castM_mul, mz_mul_inv, castM_one]

lemma cast_inv_mul (R : Type) [CommRing R] (γ : GZ n) : castM R (mz γ⁻¹) * castM R (mz γ) = 1 :=
  mul_eq_one_comm.1 (cast_mul_inv R γ)

lemma det_cast1 {M : Mat n ℤ} (h : M.det = 1) : (castM ℝ M).det = 1 := by rw [castM_det, h]; simp

/-- An element of `SLₙ(ℤ)` from its matrix. -/
def mkZ (M : Mat n ℤ) (h : M.det = 1) : GZ n := ⟨M, h⟩

/-! ### The dual form -/

/-- The second form of the dual pair `(B₀, B₀ A'⁻¹ B₀)`, `A' = γ⁻ᵀ A γ⁻¹`. -/
def dual (A B₀ γ : Mat n ℤ) : Mat n ℤ := B₀ * (γ * A.adjugate * γᵀ) * B₀

lemma unimod_dual {A B₀ γ : Mat n ℤ} (hA : Unimod A) (hB : Unimod B₀) (hγ : γ.det = 1) :
    Unimod (dual A B₀ γ) := by
  have hA' : Aᵀ = A := hA.1
  have hB' : B₀ᵀ = B₀ := hB.1
  refine ⟨?_, ?_⟩
  · change (dual A B₀ γ)ᵀ = _
    simp only [dual, transpose_mul, transpose_transpose, adjugate_transpose, hA', hB',
      Matrix.mul_assoc]
  · simp [dual, det_adjugate, hA.2, hB.2, hγ]

lemma dual_mul (A B₀ γ : Mat n ℤ) : dual A B₀ γ * γ = B₀ * γ * (A.adjugate * pb γ B₀) := by
  simp only [dual, pb, Matrix.mul_assoc]

lemma charpoly_dual {A B₀ γ : Mat n ℤ} (hB : B₀.det = 1) :
    (B₀.adjugate * dual A B₀ γ).charpoly = (A.adjugate * pb γ B₀).charpoly := by
  have e : B₀.adjugate * dual A B₀ γ = γ * (A.adjugate * γᵀ * B₀) := by
    rw [dual, Matrix.mul_assoc B₀, ← Matrix.mul_assoc, adj_mul1 hB, Matrix.one_mul,
      Matrix.mul_assoc γ, Matrix.mul_assoc γ]
  rw [e, charpoly_mul_comm]
  simp only [pb, Matrix.mul_assoc]

lemma inv_iso {A δ : Mat n ℤ} (hA : A.det = 1) (h : Iso A δ) : δ * A.adjugate * δᵀ = A.adjugate := by
  have e : δ * A.adjugate * δᵀ * A = 1 := by
    calc δ * A.adjugate * δᵀ * A = δ * (A.adjugate * pb δ A) * δ.adjugate := by
          simp only [pb, Matrix.mul_assoc, h.adj.1, Matrix.mul_one]
      _ = 1 := by rw [h.2, adj_mul1 hA, Matrix.mul_one, h.adj.1]
  calc δ * A.adjugate * δᵀ = δ * A.adjugate * δᵀ * A * A.adjugate := by
        rw [Matrix.mul_assoc _ A, mul_adj1 hA, Matrix.mul_one]
    _ = _ := by rw [e, Matrix.one_mul]

lemma dual_move {A B₀ δ₁ δ₂ : Mat n ℤ} (hA : A.det = 1) (γ : Mat n ℤ) (h₁ : Iso A δ₁)
    (h₂ : Iso B₀ δ₂) : dual A B₀ (δ₂.adjugate * γ * δ₁) = pb δ₂ (dual A B₀ γ) := by
  have e1 : δ₂.adjugate * γ * δ₁ * A.adjugate * (δ₂.adjugate * γ * δ₁)ᵀ =
      δ₂.adjugate * (γ * (δ₁ * A.adjugate * δ₁ᵀ) * γᵀ) * δ₂.adjugateᵀ := by
    simp only [transpose_mul, Matrix.mul_assoc]
  have e2 : B₀ * δ₂.adjugate = δ₂ᵀ * B₀ := by
    conv_lhs => rw [← h₂.2]
    rw [pb, Matrix.mul_assoc, h₂.adj.1, Matrix.mul_one]
  have e3 : δ₂.adjugateᵀ * B₀ = B₀ * δ₂ := by
    conv_lhs => rw [← h₂.2]
    rw [pb, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, h₂.adj.1, transpose_one,
      Matrix.one_mul]
  rw [dual, e1, inv_iso hA h₁]
  calc _ = B₀ * δ₂.adjugate * (γ * A.adjugate * γᵀ) * (δ₂.adjugateᵀ * B₀) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [e2, e3]; simp only [dual, pb, Matrix.mul_assoc]

lemma inv_eq_adj {M : Mat n ℤ} (h : M.det = 1) : (castM ℚ M)⁻¹ = castM ℚ M.adjugate :=
  inv_eq_right_inv (by rw [← castM_mul, mul_adj1 h, castM_one])

lemma commonIso_swap {A B : Mat n ℚ} (h : CommonIso A B) : CommonIso B A := by
  obtain ⟨W, hW, h0⟩ := h
  exact ⟨W, hW, fun x hx y hy => (h0 x hx y hy).symm⟩

/-- Admissibility of `(B, B A⁻¹ B)`. -/
lemma adm_dual' {A B : Mat n ℚ} (hA : Aᵀ = A) (hB : Bᵀ = B) (hA1 : A.det = 1) (hB1 : B.det = 1)
    (h : Admissible A B) : Admissible B (B * (A⁻¹ * B)) := by
  obtain ⟨hirr, h1, h2⟩ := h
  have a1 : A * A⁻¹ = 1 := mul_nonsing_inv _ (by rw [hA1]; simp)
  have a2 : A⁻¹ * A = 1 := mul_eq_one_comm.1 a1
  have b1 : B * B⁻¹ = 1 := mul_nonsing_inv _ (by rw [hB1]; simp)
  have b2 : B⁻¹ * B = 1 := mul_eq_one_comm.1 b1
  have t1 : (A⁻¹ * B)ᵀ = B * A⁻¹ := by rw [transpose_mul, transpose_nonsing_inv, hA, hB]
  have q : B⁻¹ * A * (A⁻¹ * B) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, a1, Matrix.one_mul, b2]
  have i2 : (B * (A⁻¹ * B))⁻¹ = B⁻¹ * A * B⁻¹ := inv_eq_right_inv (by
    calc B * (A⁻¹ * B) * (B⁻¹ * A * B⁻¹) = B * (A⁻¹ * ((B * B⁻¹) * A)) * B⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [b1, Matrix.one_mul, a2, Matrix.mul_one, b1])
  refine ⟨?_, fun hc => h2 (commonIso_swap ?_), fun hc => h1 (commonIso_swap ?_)⟩
  · rwa [← Matrix.mul_assoc, b2, Matrix.one_mul]
  · refine commonIso_of_pb q one_ne_zero one_ne_zero ?_ ?_ hc
    · rw [one_smul, pb, t1]
      calc B = B * ((A⁻¹ * A) * (B⁻¹ * (A * A⁻¹))) * B := by
            rw [a2, a1, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, b2, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    · rw [one_smul, pb, t1, Matrix.mul_assoc B, a2, Matrix.mul_one]
  · rwa [i2, show B * (B⁻¹ * A * B⁻¹) * B = (B * B⁻¹) * A * (B⁻¹ * B) by
      simp only [Matrix.mul_assoc], b1, b2, Matrix.one_mul, Matrix.mul_one] at hc

lemma dual_eq {A B₀ : Mat n ℤ} (γ : GZ n) :
    dual A B₀ (mz γ) = pb (mz γ⁻¹) (pb (mz γ) B₀ * (A.adjugate * pb (mz γ) B₀)) := by
  calc dual A B₀ (mz γ) = (mz γ * mz γ⁻¹)ᵀ * B₀ * (mz γ * A.adjugate * (mz γ)ᵀ) *
        (B₀ * (mz γ * mz γ⁻¹)) := by
        rw [mz_mul_inv, transpose_one, Matrix.one_mul, Matrix.mul_one]; rfl
    _ = _ := by simp only [pb, transpose_mul, Matrix.mul_assoc]

lemma adm_dual {A B₀ : Mat n ℤ} (hA : Unimod A) (hB : Unimod B₀) (γ : GZ n)
    (h : Admissible (castM ℚ A) (castM ℚ (pb (mz γ) B₀))) :
    Admissible (castM ℚ B₀) (castM ℚ (dual A B₀ (mz γ))) := by
  have hB1 : (pb (mz γ) B₀).det = 1 := by rw [det_pb, det_mz, hB.2]; simp
  have h' := adm_dual' (castM_symm ℚ hA.1) (castM_symm ℚ (isSymm_pb _ hB.1))
    (by rw [castM_det, hA.2]; simp) (by rw [castM_det, hB1]; simp) h
  rw [inv_eq_adj hA.2, ← castM_mul, ← castM_mul] at h'
  refine admissible_pb (cast_inv_mul ℚ γ) (det_castQ hB1) (det_castQ ?_) one_ne_zero one_ne_zero
    ?_ ?_ h'
  · simp [det_adjugate, hA.2, hB1]
  · rw [one_smul, ← castM_pb, pb_pb, mz_mul_inv, pb_one]
  · rw [one_smul, dual_eq, castM_pb]

end

end DirectPart.A
