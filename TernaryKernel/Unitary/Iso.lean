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

public import TernaryKernel.Unitary.Chg
public import TernaryKernel.Unitary.Gen

/-! # The isomorphism between the model and the diagonal form -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.U3

noncomputable section

open Matrix

variable {L : Type} [Field L] [QF L]

namespace Bas

variable (B : Bas L) {D : Mt L}

theorem map_mul' (X Y : Mt L) : (X * Y).map cj = X.map cj * Y.map cj := Matrix.map_mul

theorem map_one' : (1 : Mt L).map cj = 1 := Matrix.map_one _ (map_zero _) (map_one _)

theorem iso_iff (hD : D = Dm B.b B.c) (g : Mt L) :
    (B.Q * g * B.Qi)ᵀ * D * (B.Q * g * B.Qi).map cj = D ↔ gᵀ * Jm * g.map cj = Jm := by
  subst hD
  have hJ : gᵀ * Jm * g.map cj = Jm ↔ gᵀ * ((th : L)⁻¹ • Jm) * g.map cj = (th : L)⁻¹ • Jm := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact (smul_right_injective _ (inv_ne_zero th_ne)).eq_iff.symm
  rw [hJ, ← B.gram]
  have e1 : B.Qi.map cj * B.Q.map cj = 1 := by rw [← map_mul', Qi_Q, map_one']
  have e2 : B.Q.map cj * B.Qi.map cj = 1 := by rw [← map_mul', Q_Qi, map_one']
  have e3 : B.Qᵀ * B.Qiᵀ = 1 := by rw [← transpose_mul, Qi_Q, transpose_one]
  have e4 : B.Qiᵀ * B.Qᵀ = 1 := by rw [← transpose_mul, Q_Qi, transpose_one]
  have key : B.Qᵀ * ((B.Q * g * B.Qi)ᵀ * Dm B.b B.c * (B.Q * g * B.Qi).map cj) * B.Q.map cj =
      gᵀ * (B.Qᵀ * Dm B.b B.c * B.Q.map cj) * g.map cj := by
    simp only [transpose_mul, map_mul', ← Matrix.mul_assoc, e3, Matrix.one_mul]
    rw [Matrix.mul_assoc, e1, Matrix.mul_one]
  constructor
  · intro h; rw [← key, h]
  · intro h
    rw [← key] at h
    have := congrArg (fun X => B.Qiᵀ * X * B.Qi.map cj) h
    simp only [← Matrix.mul_assoc, e4, Matrix.one_mul] at this
    simp only [Matrix.mul_assoc _ _ (B.Qi.map cj), e2, Matrix.mul_one] at this
    simpa only [Matrix.mul_assoc] using this

theorem det_conj (g : Mt L) : (B.Q * g * B.Qi).det = g.det := by
  rw [det_mul, det_mul, mul_right_comm, ← det_mul, Q_Qi, det_one, one_mul]

theorem conj_conj (g : Mt L) : B.Q * (B.Qi * g * B.Q) * B.Qi = g := by
  simp only [← Matrix.mul_assoc, Q_Qi, Matrix.one_mul]
  rw [Matrix.mul_assoc, Q_Qi, Matrix.mul_one]

theorem conj_conj' (g : Mt L) : B.Qi * (B.Q * g * B.Qi) * B.Q = g := by
  simp only [← Matrix.mul_assoc, Qi_Q, Matrix.one_mul]
  rw [Matrix.mul_assoc, Qi_Q, Matrix.mul_one]

/-- The isomorphism. -/
def iso (hD : D = Dm B.b B.c) : Gm L ≃* TernaryKernel.SU (cj : L →+* L) D where
  toFun g := ⟨⟨B.Q * mv g * B.Qi, (B.det_conj _).trans (mv_det g)⟩, (B.iso_iff hD _).2 g.2⟩
  invFun g := ⟨⟨B.Qi * ((g : Matrix.SpecialLinearGroup (Fin 3) L) : Mt L) * B.Q, by
      rw [← B.det_conj, conj_conj]; exact (g : Matrix.SpecialLinearGroup (Fin 3) L).2⟩,
    (B.iso_iff hD _).1 (by rw [conj_conj]; exact g.2)⟩
  left_inv g := mv_inj (B.conj_conj' _)
  right_inv g := Subtype.ext (Subtype.ext (B.conj_conj _))
  map_mul' g h := Subtype.ext (Subtype.ext (show B.Q * (mv g * mv h) * B.Qi =
      B.Q * mv g * B.Qi * (B.Q * mv h * B.Qi) by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B.Qi, Qi_Q, Matrix.one_mul]))

theorem iso_val (hD : D = Dm B.b B.c) (g : Gm L) :
    ((B.iso hD g : Matrix.SpecialLinearGroup (Fin 3) L) : Mt L) = B.Q * mv g * B.Qi := rfl

theorem fix_col {g : Mt L} (h0 : g 0 1 = 0) (h1 : g 1 1 = 1) (h2 : g 2 1 = 0) :
    (B.Q * g * B.Qi) 0 0 = 1 ∧ (B.Q * g * B.Qi) 1 0 = 0 ∧ (B.Q * g * B.Qi) 2 0 = 0 := by
  simp [Q, Qi, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h0, h1, h2]

variable [QV L]

theorem mi_Q (hs : ord B.s = 0) (hb : ord B.b = 0) : MI B.Q ∧ MI B.Qi := by
  have hbt : ord (B.b * th) = 0 := by rw [ord_mul B.hb th_ne, hb]; simp
  have nbt : B.b * th ≠ 0 := mul_ne_zero B.hb th_ne
  have d1 := dp_of_ord hs
  have d2 := dp_of_ord (ord_hv (L := L))
  have d3 := dp_of_ord hbt
  have d4 : Dp 0 B.k := dp_of_ord (by rw [k, ord_neg, ord_div hv_ne nbt, hbt]; simp)
  have d5 : Dp 0 (B.k * B.s) := d4.mul' d1 le_rfl
  have d6 : Dp 0 (hv / B.s) := dp_of_ord (by rw [ord_div hv_ne B.s_ne, hs]; simp)
  have d7 : Dp 0 (B.b * th / B.s) := dp_of_ord (by rw [ord_div nbt B.s_ne, hs, hbt]; simp)
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [Q, Qi, d1, d2, d3, d4, d5, d6, d7, dp_one, dp_zero]

theorem mi_iff (hs : ord B.s = 0) (hb : ord B.b = 0) (g : Mt L) :
    MI (B.Q * g * B.Qi) ↔ MI g := by
  obtain ⟨h1, h2⟩ := B.mi_Q hs hb
  exact ⟨fun h => B.conj_conj' g ▸ (h2.mul h).mul h1, fun h => (h1.mul h).mul h2⟩

end Bas

end

end ShellLib.U3
