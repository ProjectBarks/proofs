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
public import DegreeSixKernel.KernelCore.DT.Flt
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Block decomposition and Schur complements -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.DT

open Matrix

noncomputable section
abbrev Mx (n : ℕ) (D : Type) : Type := Matrix (Fin n) (Fin n) D

section Ring
variable {D : Type} [Ring D] {n : ℕ}

/-- The matrix with corner `a`, first row `r`, first column `c` and block `M`. -/
def blk (a : D) (r c : Fin n → D) (M : Mx n D) : Mx (n + 1) D :=
  Matrix.of (Fin.cons (Fin.cons a r) fun i ↦ Fin.cons (c i) (M i))

def cv (a : D) (c : Fin n → D) : Fin (n + 1) → D := Fin.cons a c

def hd (X : Mx (n + 1) D) : D := X 0 0
def rw' (X : Mx (n + 1) D) : Fin n → D := fun j ↦ X 0 j.succ
def cl (X : Mx (n + 1) D) : Fin n → D := fun i ↦ X i.succ 0
def tl (X : Mx (n + 1) D) : Mx n D := Matrix.of fun i j ↦ X i.succ j.succ

@[simp] theorem blk_00 (a : D) (r c : Fin n → D) (M : Mx n D) : blk a r c M 0 0 = a := rfl
@[simp] theorem blk_0s (a : D) (r c : Fin n → D) (M : Mx n D) (j : Fin n) :
    blk a r c M 0 j.succ = r j := rfl
@[simp] theorem blk_s0 (a : D) (r c : Fin n → D) (M : Mx n D) (i : Fin n) :
    blk a r c M i.succ 0 = c i := rfl
@[simp] theorem blk_ss (a : D) (r c : Fin n → D) (M : Mx n D) (i j : Fin n) :
    blk a r c M i.succ j.succ = M i j := rfl
@[simp] theorem hd_blk (a : D) (r c : Fin n → D) (M : Mx n D) : hd (blk a r c M) = a := rfl
@[simp] theorem rw_blk (a : D) (r c : Fin n → D) (M : Mx n D) : rw' (blk a r c M) = r := rfl
@[simp] theorem cl_blk (a : D) (r c : Fin n → D) (M : Mx n D) : cl (blk a r c M) = c := rfl
@[simp] theorem tl_blk (a : D) (r c : Fin n → D) (M : Mx n D) : tl (blk a r c M) = M := rfl
@[simp] theorem cv_0 (a : D) (c : Fin n → D) : cv a c 0 = a := rfl
@[simp] theorem cv_s (a : D) (c : Fin n → D) (i : Fin n) : cv a c i.succ = c i := rfl

theorem blk_eta (X : Mx (n + 1) D) : blk (hd X) (rw' X) (cl X) (tl X) = X := by
  ext i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;> rfl

theorem cv_eta (c : Fin (n + 1) → D) : cv (c 0) (fun i ↦ c i.succ) = c := by
  ext i; exact Fin.cases rfl (fun _ ↦ rfl) i

theorem forall_cv {P : D → Prop} {a : D} {c : Fin n → D} :
    (∀ i, P (cv a c i)) ↔ P a ∧ ∀ i, P (c i) := Fin.forall_fin_succ

theorem forall_blk {P : D → Prop} {a : D} {r c : Fin n → D} {M : Mx n D} :
    (∀ i j, P (blk a r c M i j)) ↔ P a ∧ (∀ j, P (r j)) ∧ (∀ i, P (c i)) ∧ ∀ i j, P (M i j) := by
  simp only [Fin.forall_fin_succ, blk_00, blk_0s, blk_s0, blk_ss, forall_and]; tauto

/-- Outer product. -/
def out (c r : Fin n → D) : Mx n D := Matrix.of fun i j ↦ c i * r j
/-- Left scaling. -/
def ls (a : D) (r : Fin n → D) : Fin n → D := fun j ↦ a * r j
/-- Right scaling. -/
def rs (c : Fin n → D) (a : D) : Fin n → D := fun i ↦ c i * a

@[simp] theorem out_apply (c r : Fin n → D) (i j : Fin n) : out c r i j = c i * r j := rfl
@[simp] theorem ls_apply (a : D) (r : Fin n → D) (j : Fin n) : ls a r j = a * r j := rfl
@[simp] theorem rs_apply (c : Fin n → D) (a : D) (i : Fin n) : rs c a i = c i * a := rfl

theorem blk_mul (a b : D) (r c s d : Fin n → D) (M P : Mx n D) :
    blk a r c M * blk b s d P =
      blk (a * b + r ⬝ᵥ d) (ls a s + r ᵥ* P) (rs c b + M *ᵥ d) (out c s + M * P) := by
  rw [← blk_eta (blk a r c M * blk b s d P)]
  congr 1
  · simp [hd, Matrix.mul_apply, Fin.sum_univ_succ, dotProduct]
  · ext j; simp [rw', Matrix.mul_apply, Fin.sum_univ_succ, vecMul, dotProduct]
  · ext i; simp [cl, Matrix.mul_apply, Fin.sum_univ_succ, mulVec, dotProduct]
  · ext i j; simp [tl, Matrix.mul_apply, Fin.sum_univ_succ]

theorem blk_one : (1 : Mx (n + 1) D) = blk 1 0 0 1 := by
  ext i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;>
    simp [Matrix.one_apply, (Fin.succ_ne_zero _).symm]

theorem blk_add (a b : D) (r c s d : Fin n → D) (M P : Mx n D) :
    blk a r c M + blk b s d P = blk (a + b) (r + s) (c + d) (M + P) := by
  rw [← blk_eta (blk a r c M + blk b s d P)]; rfl

theorem blk_sub (a b : D) (r c s d : Fin n → D) (M P : Mx n D) :
    blk a r c M - blk b s d P = blk (a - b) (r - s) (c - d) (M - P) := by
  rw [← blk_eta (blk a r c M - blk b s d P)]; rfl

theorem out_cv (a b : D) (c r : Fin n → D) :
    out (cv a c) (cv b r) = blk (a * b) (ls a r) (rs c b) (out c r) := by
  rw [← blk_eta (out (cv a c) (cv b r))]; rfl

theorem dot_cv (a b : D) (c r : Fin n → D) : cv a r ⬝ᵥ cv b c = a * b + r ⬝ᵥ c := by
  simp [dotProduct, Fin.sum_univ_succ]

theorem mul_out (M : Mx n D) (c r : Fin n → D) : M * out c r = out (M *ᵥ c) r := mul_vecMulVec M c r
theorem out_mul (M : Mx n D) (c r : Fin n → D) : out c r * M = out c (r ᵥ* M) := vecMulVec_mul c r M
theorem mulVec_out (c r d : Fin n → D) : out c r *ᵥ d = rs c (r ⬝ᵥ d) := vecMulVec_mulVec c r d
theorem vecMul_out (s c r : Fin n → D) : s ᵥ* out c r = ls (s ⬝ᵥ c) r := vecMul_vecMulVec s c r

theorem out_rs (c r : Fin n → D) (a : D) : out (rs c a) r = out c (ls a r) := by
  ext; simp [mul_assoc]
theorem out_rs_ls (c r : Fin n → D) (a b : D) : out (rs c a) (ls b r) = out (rs c (a * b)) r := by
  ext; simp [mul_assoc]
theorem out_add_l (c d r : Fin n → D) : out (c + d) r = out c r + out d r := by
  ext; simp [add_mul]
theorem out_sub_l (c d r : Fin n → D) : out (c - d) r = out c r - out d r := by
  ext; simp [sub_mul]
theorem out_add_r (c r s : Fin n → D) : out c (r + s) = out c r + out c s := by
  ext; simp [mul_add]
theorem out_sub_r (c r s : Fin n → D) : out c (r - s) = out c r - out c s := by
  ext; simp [mul_sub]
theorem rs_rs (c : Fin n → D) (a b : D) : rs (rs c a) b = rs c (a * b) := by
  ext; simp [mul_assoc]
theorem ls_ls (r : Fin n → D) (a b : D) : ls a (ls b r) = ls (a * b) r := by
  ext; simp [mul_assoc]
@[simp] theorem rs_one (c : Fin n → D) : rs c 1 = c := by ext; simp
@[simp] theorem ls_one (c : Fin n → D) : ls 1 c = c := by ext; simp
theorem rs_sub (c : Fin n → D) (a b : D) : rs c (a - b) = rs c a - rs c b := by
  ext; simp [mul_sub]
theorem ls_sub (c : Fin n → D) (a b : D) : ls (a - b) c = ls a c - ls b c := by
  ext; simp [sub_mul]
theorem rs_add_l (c d : Fin n → D) (a : D) : rs (c + d) a = rs c a + rs d a := by
  ext; simp [add_mul]
theorem ls_add_r (c d : Fin n → D) (a : D) : ls a (c + d) = ls a c + ls a d := by
  ext; simp [mul_add]
theorem mulVec_rs (M : Mx n D) (c : Fin n → D) (a : D) : M *ᵥ rs c a = rs (M *ᵥ c) a := by
  ext; simp [mulVec, dotProduct, Finset.sum_mul, mul_assoc]
theorem ls_vecMul (M : Mx n D) (c : Fin n → D) (a : D) : ls a c ᵥ* M = ls a (c ᵥ* M) := by
  ext; simp [vecMul, dotProduct, Finset.mul_sum, mul_assoc]
theorem ls_dot (a : D) (r c : Fin n → D) : ls a r ⬝ᵥ c = a * r ⬝ᵥ c := by
  simp [dotProduct, Finset.mul_sum, mul_assoc]
theorem dot_rs (a : D) (r c : Fin n → D) : r ⬝ᵥ rs c a = r ⬝ᵥ c * a := by
  simp [dotProduct, Finset.sum_mul, mul_assoc]

@[simp] theorem rs_zero (a : D) : rs (0 : Fin n → D) a = 0 := by ext; simp
@[simp] theorem ls_zero (a : D) : ls a (0 : Fin n → D) = 0 := by ext; simp
@[simp] theorem rs_zero' (c : Fin n → D) : rs c 0 = 0 := by ext; simp
@[simp] theorem ls_zero' (c : Fin n → D) : ls 0 c = 0 := by ext; simp
@[simp] theorem out_zero_l (c : Fin n → D) : out 0 c = 0 := by ext; simp
@[simp] theorem out_zero_r (c : Fin n → D) : out c 0 = 0 := by ext; simp

theorem mx_zero_ext (X Y : Mx 0 D) : X = Y := Subsingleton.elim _ _

end Ring

section Div
variable {D : Type} [DivisionRing D] {n : ℕ}

/-- The Schur complement. -/
def sch (X : Mx (n + 1) D) : Mx n D := tl X - out (rs (cl X) (hd X)⁻¹) (rw' X)

@[simp] theorem sch_blk (a : D) (r c : Fin n → D) (M : Mx n D) :
    sch (blk a r c M) = M - out (rs c a⁻¹) r := rfl

/-- The product of the successive pivots. -/
def piv : ∀ {n : ℕ}, Mx n D → D
  | 0, _ => 1
  | _ + 1, X => hd X * piv (sch X)

theorem piv_succ (X : Mx (n + 1) D) : piv X = hd X * piv (sch X) := rfl

theorem one_sub_aux {x y : D} (h : 1 + x * y ≠ 0) (h' : 1 + y * x ≠ 0) :
    1 - y * (1 + x * y)⁻¹ * x = (1 + y * x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have : (1 + x * y)⁻¹ * x * (1 + y * x) = x := by
    rw [mul_assoc, show x * (1 + y * x) = (1 + x * y) * x by noncomm_ring,
      inv_mul_cancel_left₀ h]
  rw [sub_mul, one_mul, mul_assoc, mul_assoc, ← mul_assoc _ x, this]; abel

theorem sch_out (x y : D) (c r : Fin n → D) (h : 1 + x * y ≠ 0) (h' : 1 + y * x ≠ 0) :
    sch (1 + out (cv x c) (cv y r)) = 1 + out (rs c (1 + y * x)⁻¹) r := by
  rw [blk_one, out_cv, blk_add, sch_blk, zero_add, zero_add, rs_rs, ← one_sub_aux h h', rs_sub,
    rs_one, out_sub_l, ← out_rs, rs_rs, add_sub_assoc]

theorem sch_aux {a α : D} (ha : a ≠ 0) (hα : α ≠ 0) (r c d : Fin n → D) (M : Mx n D) :
    (M - out (rs c a⁻¹) r) * (1 - out (rs d α⁻¹) r) =
      M - out (rs (rs c (a⁻¹ * (α - r ⬝ᵥ d)) + M *ᵥ d) α⁻¹) r := by
  have : a⁻¹ - a⁻¹ * (r ⬝ᵥ d * α⁻¹) = a⁻¹ * (α - r ⬝ᵥ d) * α⁻¹ := by
    rw [mul_assoc a⁻¹, sub_mul, mul_inv_cancel₀ hα, mul_sub, mul_one]
  rw [mul_sub, mul_one, mul_out, sub_mulVec, mulVec_out, mulVec_rs, dot_rs, rs_add_l,
    out_add_l, out_sub_l, rs_rs, rs_rs, ← this, rs_sub, out_sub_l]
  abel

theorem sch_aux' {b α : D} (hα : α ≠ 0) (r s e d : Fin n → D) (M P : Mx n D) :
    (M - out (rs e α⁻¹) r) * (P - out (rs d b⁻¹) s) =
      M * P - out (rs (M *ᵥ d) b⁻¹) s + out (rs e b⁻¹) s -
        out (rs e α⁻¹) (ls ((α - r ⬝ᵥ d) * b⁻¹) s + r ᵥ* P) := by
  have : b⁻¹ - α⁻¹ * (r ⬝ᵥ d * b⁻¹) = α⁻¹ * ((α - r ⬝ᵥ d) * b⁻¹) := by
    rw [← mul_assoc α⁻¹, ← mul_assoc α⁻¹, mul_sub, sub_mul, inv_mul_cancel₀ hα, one_mul]
  rw [sub_mul, mul_sub, mul_sub, mul_out, mulVec_rs, out_mul, out_mul, vecMul_out, dot_rs,
    out_add_r, out_rs_ls, out_rs_ls, ← this, rs_sub, out_sub_l]
  abel

/-- The Schur complement of a product. -/
theorem sch_mul {a b : D} (ha : a ≠ 0) (hb : b ≠ 0) (r c s d : Fin n → D) (M P : Mx n D)
    (hα : a * b + r ⬝ᵥ d ≠ 0) :
    sch (blk a r c M * blk b s d P) =
      sch (blk a r c M) * (1 - out (rs d (a * b + r ⬝ᵥ d)⁻¹) r) * sch (blk b s d P) := by
  rw [blk_mul, sch_blk, sch_blk, sch_blk, sch_aux ha hα, sch_aux' hα, add_sub_cancel_right,
    inv_mul_cancel_left₀ ha, mul_inv_cancel_right₀ hb, show rs (rs c b + M *ᵥ d) b⁻¹ = c + rs (M *ᵥ d) b⁻¹ by
      rw [rs_add_l, rs_rs, mul_inv_cancel₀ hb, rs_one],
    out_add_l]
  abel

/-- The triangular factorization. -/
theorem ldu {a : D} (ha : a ≠ 0) (r c : Fin n → D) (M : Mx n D) :
    blk a r c M = blk 1 0 (rs c a⁻¹) 1 * blk a 0 0 (sch (blk a r c M)) * blk 1 (ls a⁻¹ r) 0 1 := by
  simp [blk_mul, rs_rs, ls_ls, inv_mul_cancel₀ ha, mul_inv_cancel₀ ha, ← out_rs]

end Div

end
end KernelCore.DT
end
