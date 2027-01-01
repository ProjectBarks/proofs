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

public import TernaryKernel.Unitary.Mat
public import TernaryKernel.Unitary.Val

/-! # Change of basis from a diagonal form -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.U3

noncomputable section

open Matrix

variable {L : Type} [Field L] [QF L]

/-- The diagonal form. -/
def Dm (b c : L) : Mt L := !![1, 0, 0; 0, b, 0; 0, 0, c]

variable (L) in
/-- Data for the change of basis. -/
structure Bas where
  b : L
  c : L
  s : L
  hb : b ≠ 0
  fb : cj b = b
  hs : c * nm s = -b

namespace Bas

variable (B : Bas L)

theorem s_ne : B.s ≠ 0 := fun h => B.hb (by simpa [h] using B.hs.symm)

/-- The scaling of the third column. -/
def k : L := -(hv / (B.b * th))

theorem cj_k : cj B.k = -B.k := by rw [k, map_neg, map_div₀, map_mul, cj_hv, B.fb, cj_th]; ring

theorem bk : -(2 * B.b * th * B.k) = 1 := by
  have := B.hb; have := th_ne (L := L)
  rw [k]; field_simp; linear_combination two_hv (L := L)

/-- The change of basis. -/
def Q : Mt L := !![0, 1, 0; 1, 0, B.k; B.s, 0, -(B.k * B.s)]

/-- Its inverse. -/
def Qi : Mt L := !![0, hv, hv / B.s; 1, 0, 0; 0, -(B.b * th), B.b * th / B.s]

theorem Q_Qi : B.Q * B.Qi = 1 := by
  have := B.s_ne; have := B.hb; have := th_ne (L := L); have h2 := two_hv (L := L)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Q, Qi, k, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;>
    first | ring1 | linear_combination h2

theorem Qi_Q : B.Qi * B.Q = 1 := mul_eq_one_comm.1 B.Q_Qi

theorem gram : B.Qᵀ * Dm B.b B.c * B.Q.map cj = (th : L)⁻¹ • Jm := by
  have h := B.hs; unfold nm at h
  have h1 : (th : L)⁻¹ = -(2 * B.b * B.k) := (eq_inv_of_mul_eq_one_left (by linear_combination B.bk)).symm
  have e : B.Qᵀ * Dm B.b B.c * B.Q.map cj =
      !![B.b + B.c * (B.s * cj B.s), 0, -((B.b - B.c * (B.s * cj B.s)) * B.k); 0, 1, 0;
        (B.b - B.c * (B.s * cj B.s)) * B.k, 0, -((B.b + B.c * (B.s * cj B.s)) * B.k ^ 2)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Dm, cj_k, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> ring
  have h2 : (th : L)⁻¹ * th = 1 := inv_mul_cancel₀ th_ne
  rw [e, h]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Jm, h2] <;>
    first | ring1 | linear_combination h1 | linear_combination -h1

end Bas

end

end ShellLib.U3
