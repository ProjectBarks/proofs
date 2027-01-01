/-
Original code: Peter W. Murphy, The Boundaries of Class (2026),
https://github.com/DrMurphyIsIn/boundaries-of-class, commit d7d82c36, Apache License 2.0.
Copyright 2026 Brandon Barker (modifications).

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

-- Copied from the Lean development for quaternion division algebras cited in README.md
-- (namespaces renamed).
-- Adapted from CubicKernel/Zeta/Det/Rows.lean (after github.com/DrMurphyIsIn/boundaries-of-class,
-- commit d7d82c36, Apache-2.0). Changes: arbitrary commutative ring and nodes, ideals in place
-- of the element `p`.
-- This file was also given a `module` header and its declarations were made public.

public import CubicKernel.Base
public import CubicKernel.Zeta.Det.Main

@[expose] public section

/-!
# Green's row replacement for ideals
-/

set_option autoImplicit false
set_option linter.all false

namespace CubicKernel.Arith.Zeta

open Polynomial Finset CubicKernel.Arith.Zeta.Det CubicKernel.Arith.Zeta.Det.Divisibility

variable {K : Type*} [CommRing K] {ι : Type*} (R S : ℕ) (x w : ι → K)

/-- If `p` and `z^p - t` lie in `I`, the derivatives of `G (X^p - t)^h` at `z` lie in `I^h`. -/
theorem eval_mem_pow {I : Ideal K} {p : ℕ} {z t : K} (hp : (p : K) ∈ I) (hz : z ^ p - t ∈ I) :
    ∀ (h k : ℕ) (G : K[X]), (derivative^[k] (G * (X ^ p - C t) ^ h)).eval z ∈ I ^ h := by
  intro h
  induction h with
  | zero => intro k G; simp
  | succ h ih =>
    intro k
    induction k with
    | zero =>
      intro G
      simp only [Function.iterate_zero, id_eq, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hz _)
    | succ k ihk =>
      intro G
      have hd : derivative (G * (X ^ p - C t) ^ (h + 1)) =
          derivative G * (X ^ p - C t) ^ (h + 1) +
            C (p : K) * ((G * C ((h + 1 : ℕ) : K) * X ^ (p - 1)) * (X ^ p - C t) ^ h) := by
        rw [derivative_mul, derivative_pow, derivative_sub, derivative_X_pow, derivative_C,
          Nat.add_one_sub_one]
        ring
      rw [Function.iterate_succ_apply, hd, iterate_derivative_add', iterate_derivative_C_mul,
        eval_add, eval_mul, eval_C]
      exact add_mem (ihk _) (by rw [pow_succ']; exact Ideal.mul_mem_mul hp (ih k _))

/-- The replaced matrix. -/
noncomputable def Mtil (p : ℕ) : Matrix (Fin R × Fin S) (ι × Fin S) K := fun rs zk =>
  (derivative^[zk.2] (C (w zk.1 ^ (rs.2 : ℕ)) *
      X ^ ((rs.1 : ℕ) - p * hgt p S rs.1 rs.2) *
      (X ^ p - C (w zk.1)) ^ hgt p S rs.1 rs.2)).eval (x zk.1)

theorem sum_fst_Umat (p : ℕ) (rs : Fin R × Fin S) (zk : ι × Fin S) (y : Fin S) :
    ∑ a : Fin R, Umat K R S p rs (a, y) * derivMatrix R S S x w (a, y) zk =
      if (rs.2 : ℕ) ≤ y ∧ (y : ℕ) - rs.2 ≤ hgt p S rs.1 rs.2 then
        (-1) ^ ((y : ℕ) - rs.2) * ((hgt p S rs.1 rs.2).choose ((y : ℕ) - rs.2) : K) *
          ((((rs.1 : ℕ) - p * ((y : ℕ) - rs.2)).descFactorial zk.2 : ℕ) *
            x zk.1 ^ ((rs.1 : ℕ) - p * ((y : ℕ) - rs.2) - zk.2) * w zk.1 ^ (y : ℕ))
      else 0 := by
  obtain ⟨r, s⟩ := rs
  split_ifs with hc
  · have hle : p * ((y : ℕ) - s) ≤ r :=
      (Nat.mul_le_mul_left p hc.2).trans (mul_hgt_le p S r s)
    have hlt : (r : ℕ) - p * ((y : ℕ) - s) < R := by omega
    rw [sum_eq_single ⟨(r : ℕ) - p * ((y : ℕ) - s), hlt⟩]
    · rw [Umat, if_pos ⟨hc.1, hc.2, by simp only; omega⟩]
      rfl
    · intro a _ ha
      rw [Umat, if_neg, zero_mul]
      rintro ⟨-, -, h3⟩
      apply ha
      ext
      simp only at h3 ⊢
      omega
    · simp
  · refine sum_eq_zero fun a _ => ?_
    rw [Umat, if_neg (fun h' => hc ⟨h'.1, h'.2.1⟩), zero_mul]

theorem Umat_mul (p : ℕ) : Umat K R S p * derivMatrix R S S x w = Mtil R S x w p := by
  refine Matrix.ext fun rs zk => ?_
  obtain ⟨r, s⟩ := rs
  set h := hgt p S r s with hh
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
  simp_rw [sum_fst_Umat R S x w p (r, s) zk]
  rw [Mtil, eval_iterate_derivative_row p r s h zk.2 (mul_hgt_le p S r s)]
  set F : ℕ → K := fun y =>
    if (s : ℕ) ≤ y ∧ y - s ≤ h then
      (-1) ^ (y - s) * (h.choose (y - s) : K) *
        ((((r : ℕ) - p * (y - s)).descFactorial zk.2 : ℕ) *
          x zk.1 ^ ((r : ℕ) - p * (y - s) - zk.2) * w zk.1 ^ y)
    else 0 with hF
  have hS : (s : ℕ) + (h + 1) ≤ S := by
    have : h ≤ S - 1 - s := min_le_right _ _
    have := s.isLt
    omega
  refine (Fin.sum_univ_eq_sum_range F S).trans ?_
  have hsub : Ico (s : ℕ) (s + (h + 1)) ⊆ range S := by
    intro y hy
    simp only [mem_Ico] at hy
    simp only [mem_range]
    omega
  rw [← sum_subset hsub]
  · rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [hF]
    simp only [Nat.add_sub_cancel_left, le_add_iff_nonneg_right, zero_le, true_and, hi', if_true]
  · intro y _ hy
    simp only [mem_Ico, not_and, not_lt] at hy
    rw [hF]
    simp only
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have := hy h1
    omega

theorem det_mem_pow {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m K) (I : Ideal K)
    (e : m → ℕ) (h : ∀ i j, A i j ∈ I ^ e i) : A.det ∈ I ^ ∑ i, e i := by
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine Ideal.mul_mem_left _ _ ?_
  rw [← Equiv.sum_comp σ e, ← prod_pow_eq_pow_sum]
  have key : ∀ s : Finset m, ∏ i ∈ s, A (σ i) i ∈ ∏ i ∈ s, I ^ e (σ i) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [prod_insert hi, prod_insert hi]; exact Ideal.mul_mem_mul (h _ _) ih
  exact key _

/-- The total exponent. -/
def Hsum (p : ℕ) : ℕ := ∑ i : Fin R × Fin S, hgt p S i.1 i.2

/-- Every maximal minor lies in `I ^ Hsum`. -/
theorem minor_mem_pow {I : Ideal K} {p : ℕ} (hp0 : 0 < p) (hp : (p : K) ∈ I)
    (hz : ∀ i, x i ^ p - w i ∈ I) (f : Fin R × Fin S → ι × Fin S) :
    ((derivMatrix R S S x w).submatrix id f).det ∈ I ^ Hsum R S p := by
  rw [← det_submatrix_mul_of_fst_unitriangular _ (Umat_diag K R S p) (Umat_low K R S p hp0),
    Umat_mul]
  exact det_mem_pow _ I (fun i : Fin R × Fin S => hgt p S i.1 i.2) fun i j =>
    eval_mem_pow hp (hz _) _ _ _

end CubicKernel.Arith.Zeta
