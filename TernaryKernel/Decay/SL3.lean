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

public import Mathlib

/-! # Transvections and diagonal elements in `SL₃` -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.Dc

open Matrix Matrix.SpecialLinearGroup

/-- `SL₃(R)`. -/
abbrev SL3 (R : Type*) [CommRing R] := Matrix.SpecialLinearGroup (Fin 3) R

/-- `M₃(R)`. -/
abbrev M3 (R : Type*) := Matrix (Fin 3) (Fin 3) R

section Ring

variable {R : Type*} [CommRing R]

/-- The matrix of an element of `SL₃`. -/
abbrev mat (g : SL3 R) : M3 R := g.1

theorem sl_ext {g h : SL3 R} (H : mat g = mat h) : g = h := Subtype.ext H

@[simp] theorem mat_mul (g h : SL3 R) : mat (g * h) = mat g * mat h := rfl
@[simp] theorem mat_one : mat (1 : SL3 R) = 1 := rfl
@[simp] theorem mat_pow (g : SL3 R) (n : ℕ) : mat (g ^ n) = mat g ^ n := coe_pow _ _
@[simp] theorem mat_mk (A : M3 R) (h : A.det = 1) : mat (⟨A, h⟩ : SL3 R) = A := rfl
@[simp] theorem mat_inv_mul (g : SL3 R) : mat g⁻¹ * mat g = 1 := by rw [← mat_mul]; simp
@[simp] theorem mat_mul_inv (g : SL3 R) : mat g * mat g⁻¹ = 1 := by rw [← mat_mul]; simp
theorem det_mat (g : SL3 R) : (mat g).det = 1 := g.2

theorem mat_inv_eq {g : SL3 R} {A : M3 R} (h : mat g * A = 1) : mat g⁻¹ = A := by
  rw [← one_mul A, ← mat_inv_mul g, mul_assoc, h, mul_one]

/-- The transvection `1 + c E_ij`. -/
abbrev tv {i j : Fin 3} (h : i ≠ j) (c : R) : SL3 R := transvection h c

theorem mat_tv {i j : Fin 3} (h : i ≠ j) (c : R) : mat (tv h c) = 1 + single i j c := rfl

theorem tv_apply {i j : Fin 3} (h : i ≠ j) (c : R) (a b : Fin 3) :
    mat (tv h c) a b = (if a = b then 1 else 0) + if i = a ∧ j = b then c else 0 := by
  simp [mat_tv, Matrix.one_apply, single_apply]

theorem tv_mul_apply {i j : Fin 3} (h : i ≠ j) (c : R) (A : M3 R) (a b : Fin 3) :
    (mat (tv h c) * A) a b = A a b + if a = i then c * A j b else 0 := by
  rw [mat_tv, add_mul, one_mul, Matrix.add_apply]
  split_ifs with ha
  · subst ha; simp
  · simp [single_mul_apply_of_ne _ _ _ _ _ ha]

theorem mul_tv_apply {i j : Fin 3} (h : i ≠ j) (c : R) (A : M3 R) (a b : Fin 3) :
    (A * mat (tv h c)) a b = A a b + if b = j then A a i * c else 0 := by
  rw [mat_tv, mul_add, mul_one, Matrix.add_apply]
  split_ifs with hb
  · subst hb; simp
  · simp [mul_single_apply_of_ne _ _ _ _ _ hb]

theorem tv_add {i j : Fin 3} (h : i ≠ j) (c d : R) : tv h (c + d) = tv h c * tv h d :=
  transvection_add h c d

theorem tv_inv {i j : Fin 3} (h : i ≠ j) (c : R) : (tv h c)⁻¹ = tv h (-c) := transvection_inv h c

theorem tv_zero {i j : Fin 3} (h : i ≠ j) : tv h (0 : R) = 1 := transvection_coeff_zero h

theorem tv_injective {i j : Fin 3} (h : i ≠ j) : Function.Injective (tv (R := R) h) := by
  intro c d e
  simpa [tv_apply, h] using congrArg (fun g => mat g i j) e

theorem tv_nsmul {i j : Fin 3} (h : i ≠ j) (c : R) (n : ℕ) : tv h (n * c) = tv h c ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← ih, ← tv_add]; congr 1; push_cast; ring

/-- The third index. -/
def third (i j : Fin 3) : Fin 3 := -(i + j)

theorem third_ne : ∀ i j : Fin 3, i ≠ j → i ≠ third i j ∧ third i j ≠ j := by decide

theorem eq_or_third : ∀ i j k : Fin 3, i ≠ j → k = i ∨ k = j ∨ k = third i j := by decide

/-- `[x_ij(c), x_jk(d)] = x_ik(cd)`. -/
theorem tv_comm {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (c d : R) :
    tv hij c * tv hjk d = tv hik (c * d) * (tv hjk d * tv hij c) := by
  apply sl_ext
  simp only [mat_mul]
  simp only [mat_tv, mul_add, add_mul, mul_one, one_mul, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ hij.symm, single_mul_single_of_ne _ _ _ _ hjk.symm,
    single_mul_single_of_ne _ _ _ _ hik.symm, single_mul_single_of_ne _ _ _ _ hik,
    single_mul_single_of_ne _ _ _ _ hij, single_mul_single_of_ne _ _ _ _ hjk, add_zero]
  abel

theorem tv_comm' {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (c d : R) :
    tv hij c * tv hjk d * (tv hij c)⁻¹ * (tv hjk d)⁻¹ = tv hik (c * d) := by
  rw [tv_comm hij hjk hik]; group

/-- Transvections in a common row or column commute. -/
theorem tv_commute {i j k l : Fin 3} (hij : i ≠ j) (hkl : k ≠ l) (h1 : j ≠ k) (h2 : l ≠ i)
    (c d : R) : Commute (tv hij c) (tv hkl d) := by
  apply sl_ext
  simp [mat_tv, mul_add, add_mul, single_mul_single_of_ne _ _ _ _ h1,
    single_mul_single_of_ne _ _ _ _ h2, add_right_comm]

theorem tv_comm_rev {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (c d : R) :
    tv hjk d * tv hij c = tv hik (-(c * d)) * (tv hij c * tv hjk d) := by
  rw [tv_comm hij hjk hik, ← mul_assoc, ← tv_add, neg_add_cancel, tv_zero, one_mul]

/-- A diagonal element of `SL₃`. -/
def dg (d : Fin 3 → R) (h : d 0 * d 1 * d 2 = 1) : SL3 R :=
  ⟨diagonal d, by rw [det_diagonal, Fin.prod_univ_three, h]⟩

@[simp] theorem mat_dg (d : Fin 3 → R) (h : d 0 * d 1 * d 2 = 1) : mat (dg d h) = diagonal d := rfl

theorem dg_mul_tv (d : Fin 3 → R) (hd : d 0 * d 1 * d 2 = 1) {i j : Fin 3} (h : i ≠ j)
    {c c' : R} (hc : d i * c = c' * d j) : dg d hd * tv h c = tv h c' * dg d hd := by
  apply sl_ext
  ext a b
  rw [mat_mul, mat_mul, mul_tv_apply, tv_mul_apply, mat_dg]
  congr 1
  by_cases ha : a = i <;> by_cases hb : b = j
  · subst ha hb; simpa using hc
  · subst ha; simp [hb, diagonal_apply_ne _ (Ne.symm hb)]
  · subst hb; simp [ha, diagonal_apply_ne _ ha]
  · simp [ha, hb]

end Ring

section Field

variable {F : Type*} [Field F]

/-- The Weyl element in the plane `(i, j)`. -/
def wl {i j : Fin 3} (h : i ≠ j) (a : F) : SL3 F := tv h a * tv h.symm (-a⁻¹) * tv h a

theorem mat_wl_mul {i j : Fin 3} (h : i ≠ j) {a : F} (ha : a ≠ 0) (A : M3 F) (r s : Fin 3) :
    (mat (wl h a) * A) r s = if r = i then a * A j s else if r = j then -a⁻¹ * A i s
      else A r s := by
  simp only [wl, mat_mul, mul_assoc, tv_mul_apply]
  by_cases hi : r = i
  · subst hi; simp [h, h.symm]; field_simp; ring
  · by_cases hj : r = j
    · subst hj; simp [h, h.symm]; field_simp; ring
    · simp [hi, hj]

theorem mat_wl {i j : Fin 3} (h : i ≠ j) {a : F} (ha : a ≠ 0) (r s : Fin 3) :
    mat (wl h a) r s = if r = i then (if j = s then a else 0)
      else if r = j then (if i = s then -a⁻¹ else 0) else if r = s then 1 else 0 := by
  have := mat_wl_mul h ha 1 r s
  rw [mul_one] at this
  rw [this]; simp [Matrix.one_apply]

theorem diag2n_eq_wl {i j : Fin 3} (h : i ≠ j) {a : F} (ha : a ≠ 0) :
    diag2n h a ha = wl h a * wl h (-1) := by
  apply sl_ext
  ext r s
  rw [mat_mul, mat_wl_mul h ha]
  simp only [mat_wl h (neg_ne_zero.2 (one_ne_zero (α := F))), diag2n_coe, diagonal_apply]
  have h' := h.symm
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;> simp_all

/-- A subgroup containing every transvection is everything. -/
theorem eq_top_of_tv_mem {H : Subgroup (SL3 F)}
    (hH : ∀ (i j : Fin 3) (h : i ≠ j) (c : F), tv h c ∈ H) : H = ⊤ := by
  have hw : ∀ (i j : Fin 3) (h : i ≠ j) (a : F), wl h a ∈ H := fun i j h a =>
    mul_mem (mul_mem (hH _ _ _ _) (hH _ _ _ _)) (hH _ _ _ _)
  refine eq_top_iff.2 fun g _ => diagonal_transvection_induction' (· ∈ H) g ?_ hH
    fun _ _ => mul_mem
  intro i j h c hc
  rw [diag2n_eq_wl]; exact mul_mem (hw _ _ _ _) (hw _ _ _ _)

end Field

end ShellLib.Dc
