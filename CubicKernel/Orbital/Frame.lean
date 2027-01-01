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

public import CubicKernel.Base
public import CubicKernel.Shell.Orb
public import CubicKernel.Shell.Reg
public import CubicKernel.Sieve.Emb
public import CubicKernel.Sieve.Roots

@[expose] public section

/-! # Diagonalizing frames in SL₃(ℝ) -/

set_option linter.all false

namespace CubicKernel.Arith.Ob

open NumberField Module Finset Filter CubicKernel.Core CubicKernel.Core.MPf CubicKernel.Core.Sh Sv

noncomputable section

open CubicKernel.Layers (mat sl_ext dg mat_mul mat_inv_mul mat_mul_inv)
open Matrix (diagonal diagonal_mul_diagonal)

/-! ### Diagonal elements -/

/-- The diagonal element with entries `d`, when their product is one. -/
def dgm (d : Fin 3 → ℝ) : SL3 ℝ := if h : d 0 * d 1 * d 2 = 1 then dg d h else 1

theorem mat_dgm {d : Fin 3 → ℝ} (h : d 0 * d 1 * d 2 = 1) : mat (dgm d) = diagonal d := by
  rw [dgm, dif_pos h]; rfl

/-- The positive diagonal element `exp(a)`. -/
def ex (a : Fin 3 → ℝ) : SL3 ℝ := dgm fun i => Real.exp (a i)

theorem mat_ex {a : Fin 3 → ℝ} (h : a 0 + a 1 + a 2 = 0) :
    mat (ex a) = diagonal fun i => Real.exp (a i) :=
  mat_dgm (by rw [← Real.exp_add, ← Real.exp_add, h, Real.exp_zero])

theorem ex_inv {a : Fin 3 → ℝ} (h : a 0 + a 1 + a 2 = 0) : (ex a)⁻¹ = ex (-a) := by
  apply sl_ext
  have h' : (-a) 0 + (-a) 1 + (-a) 2 = 0 := by simp only [Pi.neg_apply]; linarith
  rw [mat_ex h']
  refine CubicKernel.Layers.mat_inv_eq ?_
  rw [mat_ex h, diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; simp [← Real.exp_add]

theorem ex_comm {a d : Fin 3 → ℝ} (h : a 0 + a 1 + a 2 = 0) (hd : d 0 * d 1 * d 2 = 1) :
    dgm d * ex a = ex a * dgm d := by
  apply sl_ext
  rw [mat_mul, mat_mul, mat_ex h, mat_dgm hd, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; funext i; ring

/-- `A` is diagonal with entries `d` in the frame `h`. -/
def InFr (h : SL3 ℝ) (A : M3 ℝ) (d : Fin 3 → ℝ) : Prop := A * mat h = mat h * diagonal d

theorem InFr.eq {h g : SL3 ℝ} {d : Fin 3 → ℝ} (hd : d 0 * d 1 * d 2 = 1)
    (H : InFr h (mat g) d) : g * h = h * dgm d :=
  sl_ext (by rw [mat_mul, mat_mul, mat_dgm hd]; exact H)

/-! ### Diagonalization -/

theorem exists_eigvec {U : M3 ℝ} {x y z : ℝ} (h1 : U.trace = x + y + z)
    (h2 : U.adjugate.trace = x * y + x * z + y * z) (h3 : U.det = x * y * z) :
    ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ U.mulVec v = x • v := by
  have hd : (Matrix.scalar (Fin 3) x - U).det = 0 := by
    rw [← Matrix.eval_charpoly, charpoly_M3, eval_cubic, h1, h2, h3]; ring
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at h
  rw [← h]
  funext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

/-- A real matrix with three distinct real eigenvalues is diagonalizable by `SL₃(ℝ)`. -/
theorem exists_frame {U : M3 ℝ} {r : Fin 3 → ℝ} (hr : Function.Injective r)
    (h1 : U.trace = r 0 + r 1 + r 2)
    (h2 : U.adjugate.trace = r 0 * r 1 + r 0 * r 2 + r 1 * r 2)
    (h3 : U.det = r 0 * r 1 * r 2) : ∃ h : SL3 ℝ, InFr h U r := by
  have hv : ∀ i, ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ U.mulVec v = r i • v := by
    intro i
    fin_cases i
    · exact exists_eigvec h1 h2 h3
    · exact exists_eigvec (y := r 2) (z := r 0) (by rw [h1]; simp; ring) (by rw [h2]; simp; ring)
        (by rw [h3]; simp; ring)
    · exact exists_eigvec (y := r 0) (z := r 1) (by rw [h1]; simp; ring) (by rw [h2]; simp; ring)
        (by rw [h3]; simp; ring)
  choose v hv0 hv using hv
  let P : M3 ℝ := Matrix.of fun a i => v i a
  have hli : LinearIndependent ℝ v :=
    Module.End.eigenvectors_linearIndependent' (Matrix.toLin' U) r hr v fun i =>
      ⟨Module.End.mem_eigenspace_iff.2 (hv i), hv0 i⟩
  have hP : P.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det P).1 (Matrix.linearIndependent_col_iff_isUnit.1 hli)).ne_zero
  let s : Fin 3 → ℝ := ![P.det⁻¹, 1, 1]
  have hdet : (P * diagonal s).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three]
    simp [s, hP]
  have hUP : U * P = P * diagonal r := by
    refine Matrix.ext fun a i => ?_
    rw [Matrix.mul_diagonal, mul_comm]
    exact congrFun (hv i) a
  refine ⟨⟨P * diagonal s, hdet⟩, ?_⟩
  change U * (P * diagonal s) = P * diagonal s * diagonal r
  rw [← mul_assoc, hUP, mul_assoc, mul_assoc, diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp only [mul_comm]

end

end CubicKernel.Arith.Ob
