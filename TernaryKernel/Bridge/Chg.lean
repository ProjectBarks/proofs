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

public import TernaryKernel.Core.Defs

/-!
# Change of basis between unitary groups
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib.Br

open TernaryKernel CoreLib
open scoped Matrix

noncomputable section

/-- The underlying matrix. -/
abbrev mm {R : Type} [CommRing R] {H : Subgroup (Matrix.SpecialLinearGroup (Fin 3) R)}
    (g : H) : Mat R := ((g : Matrix.SpecialLinearGroup (Fin 3) R) : Mat R)

section Gen

variable {R : Type} [CommRing R] {H : Subgroup (Matrix.SpecialLinearGroup (Fin 3) R)}

theorem mm_mul (g h : H) : mm (g * h) = mm g * mm h := rfl
theorem mm_one : mm (1 : H) = 1 := rfl
theorem mm_mul_inv (g : H) : mm g * mm g⁻¹ = 1 := by rw [← mm_mul, mul_inv_cancel, mm_one]
theorem mm_inv_mul (g : H) : mm g⁻¹ * mm g = 1 := by rw [← mm_mul, inv_mul_cancel, mm_one]
theorem mm_ext {g h : H} (e : mm g = mm h) : g = h := Subtype.ext (Subtype.ext e)
theorem det_mm (g : H) : (mm g).det = 1 := (g : Matrix.SpecialLinearGroup (Fin 3) R).2

end Gen

/-- Data identifying `SU τ J` with `SUq F δ b₁ b₂`. -/
structure Chg {R : Type} [CommRing R] (τ : R →+* R) (J : Mat R) (F : Type) [CommRing F]
    (δ b₁ b₂ : ℕ) where
  φ : R ≃+* QA F δ
  φ_cj : ∀ x, φ (τ x) = cjQ (φ x)
  B : Mat (QA F δ)
  Bi : Mat (QA F δ)
  B_Bi : B * Bi = 1
  Bi_B : Bi * B = 1
  r : QA F δ
  r_unit : IsUnit r
  form : Bᵀ * J.map φ * B.map cjQ = r • gram b₁ b₂

namespace Chg

variable {R F : Type} [CommRing R] [CommRing F] {τ : R →+* R} {J : Mat R} {δ b₁ b₂ : ℕ}
  (c : Chg τ J F δ b₁ b₂)

theorem map_map_cj (A : Mat R) : (A.map τ).map c.φ = (A.map c.φ).map cjQ :=
  Matrix.ext fun _ _ => c.φ_cj _

theorem map_map_symm (A : Mat (QA F δ)) : (A.map c.φ.symm).map c.φ = A :=
  Matrix.ext fun _ _ => c.φ.apply_symm_apply _

theorem map_inj {A A' : Mat R} (h : A.map c.φ = A'.map c.φ) : A = A' :=
  Matrix.map_injective c.φ.injective h

theorem det_conj (A : Mat (QA F δ)) : (c.Bi * A * c.B).det = A.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, c.Bi_B, Matrix.det_one,
    one_mul]

theorem det_conj' (A : Mat (QA F δ)) : (c.B * A * c.Bi).det = A.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, c.B_Bi, Matrix.det_one,
    one_mul]

theorem det_map {R' : Type} [CommRing R'] (f : R ≃+* R') (A : Mat R) : (A.map f).det = f A.det :=
  (RingHom.map_det f.toRingHom A).symm

theorem form_conj (A : Mat (QA F δ)) :
    (c.Bi * A * c.B)ᵀ * (c.r • gram b₁ b₂) * (c.Bi * A * c.B).map cjQ =
      c.Bᵀ * (Aᵀ * J.map c.φ * A.map cjQ) * c.B.map cjQ := by
  rw [← c.form]
  have h1 : (c.Bi * A * c.B)ᵀ * c.Bᵀ = c.Bᵀ * Aᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c.B_Bi, Matrix.one_mul,
      Matrix.transpose_mul]
  have h2 : c.B.map cjQ * (c.Bi * A * c.B).map cjQ = A.map cjQ * c.B.map cjQ := by
    rw [← Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c.B_Bi, Matrix.one_mul,
      Matrix.map_mul]
  calc _ = ((c.Bi * A * c.B)ᵀ * c.Bᵀ) * J.map c.φ *
        (c.B.map cjQ * (c.Bi * A * c.B).map cjQ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, h2]; simp only [Matrix.mul_assoc]

theorem form_inj {A A' : Mat (QA F δ)}
    (h : c.Bᵀ * A * c.B.map cjQ = c.Bᵀ * A' * c.B.map cjQ) : A = A' := by
  have key : ∀ A : Mat (QA F δ), c.Biᵀ * (c.Bᵀ * A * c.B.map cjQ) * c.Bi.map cjQ = A :=
    fun A => by
      rw [Matrix.mul_assoc c.Biᵀ, Matrix.mul_assoc (c.Bᵀ * A), ← Matrix.map_mul, c.B_Bi, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.transpose_mul, c.B_Bi,
        Matrix.transpose_one, Matrix.one_mul]
  rw [← key A, h, key]

theorem iso_iff (A : Mat R) :
    (c.Bi * A.map c.φ * c.B)ᵀ * gram b₁ b₂ * (c.Bi * A.map c.φ * c.B).map cjQ = gram b₁ b₂ ↔
      Aᵀ * J * A.map τ = J := by
  rw [← (c.r_unit.smul_left_cancel (β := Mat (QA F δ))), ← Matrix.smul_mul,
    ← Matrix.mul_smul, c.form_conj, ← c.form]
  have e : (Aᵀ * J * A.map τ).map c.φ = (A.map c.φ)ᵀ * J.map c.φ * (A.map c.φ).map cjQ := by
    rw [Matrix.map_mul, Matrix.map_mul, c.map_map_cj, Matrix.transpose_map]
  rw [← e]
  exact ⟨fun h => c.map_inj (c.form_inj h), fun h => by rw [h]⟩

theorem conj_conj (A : Mat (QA F δ)) : c.Bi * (c.B * A * c.Bi) * c.B = A := by
  rw [Matrix.mul_assoc c.Bi, Matrix.mul_assoc (c.B * A), c.Bi_B, Matrix.mul_one, ← Matrix.mul_assoc, c.Bi_B, Matrix.one_mul]

theorem conj_conj' (A : Mat (QA F δ)) : c.B * (c.Bi * A * c.B) * c.Bi = A := by
  rw [Matrix.mul_assoc c.B, Matrix.mul_assoc (c.Bi * A), c.B_Bi, Matrix.mul_one, ← Matrix.mul_assoc, c.B_Bi, Matrix.one_mul]

/-- The isomorphism of unitary groups. -/
def e : SU τ J ≃* SUq F δ b₁ b₂ where
  toFun g := ⟨⟨c.Bi * (mm g).map c.φ * c.B, by rw [c.det_conj, det_map c.φ, det_mm,
    map_one]⟩, (c.iso_iff _).2 g.2⟩
  invFun h := ⟨⟨(c.B * mm h * c.Bi).map c.φ.symm, by
      rw [det_map c.φ.symm, c.det_conj', det_mm, map_one]⟩, by
    change _ = J
    rw [← c.iso_iff]
    change (c.Bi * ((c.B * mm h * c.Bi).map c.φ.symm).map c.φ * c.B)ᵀ * _ *
      (c.Bi * ((c.B * mm h * c.Bi).map c.φ.symm).map c.φ * c.B).map cjQ = _
    rw [c.map_map_symm, c.conj_conj]; exact h.2⟩
  left_inv g := mm_ext (by
    change (c.B * (c.Bi * (mm g).map c.φ * c.B) * c.Bi).map c.φ.symm = mm g
    rw [c.conj_conj']; exact Matrix.ext fun _ _ => c.φ.symm_apply_apply _)
  right_inv h := mm_ext (by
    change c.Bi * ((c.B * mm h * c.Bi).map c.φ.symm).map c.φ * c.B = mm h
    rw [c.map_map_symm, c.conj_conj])
  map_mul' g h := mm_ext (by
    change c.Bi * (mm g * mm h).map c.φ * c.B =
      c.Bi * (mm g).map c.φ * c.B * (c.Bi * (mm h).map c.φ * c.B)
    rw [Matrix.map_mul]
    calc _ = c.Bi * (mm g).map c.φ * (c.B * c.Bi) * (mm h).map c.φ * c.B := by
          rw [c.B_Bi]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc])

theorem mm_e (g : SU τ J) : mm (c.e g) = c.Bi * (mm g).map c.φ * c.B := rfl

theorem mm_e_symm (h : SUq F δ b₁ b₂) : mm (c.e.symm h) = (c.B * mm h * c.Bi).map c.φ.symm := rfl

theorem mm_e_sub_one (g : SU τ J) : mm (c.e g) - 1 = c.Bi * ((mm g).map c.φ - 1) * c.B := by
  rw [mm_e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, c.Bi_B]

theorem sub_one_eq (g : SU τ J) :
    (mm g).map c.φ - 1 = c.B * (mm (c.e g) - 1) * c.Bi := by
  rw [mm_e_sub_one, c.conj_conj']

/-- Change of coordinates on vectors. -/
def cv : (Fin 3 → R) ≃+ (Fin 3 → QA F δ) where
  toFun x := c.Bi *ᵥ fun i => c.φ (x i)
  invFun y i := c.φ.symm ((c.B *ᵥ y) i)
  left_inv x := funext fun i => by
    simp only [Matrix.mulVec_mulVec, c.B_Bi, Matrix.one_mulVec, RingEquiv.symm_apply_apply]
  right_inv y := by
    simp only [RingEquiv.apply_symm_apply, Matrix.mulVec_mulVec, c.Bi_B, Matrix.one_mulVec]
  map_add' x y := by
    rw [← Matrix.mulVec_add]; congr 1; funext i; exact map_add _ _ _

theorem cv_mulVec (g : SU τ J) (x : Fin 3 → R) : c.cv (mm g *ᵥ x) = mm (c.e g) *ᵥ c.cv x := by
  change c.Bi *ᵥ (fun i => c.φ ((mm g *ᵥ x) i)) = _ *ᵥ (c.Bi *ᵥ fun i => c.φ (x i))
  rw [mm_e, Matrix.mulVec_mulVec, Matrix.mul_assoc, c.B_Bi, Matrix.mul_one,
    ← Matrix.mulVec_mulVec]
  congr 1
  funext i
  exact RingHom.map_mulVec c.φ.toRingHom _ _ i

end Chg

end

end LayerLib.Br
