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

public import FunctionFieldKernel.Trees.Endo

/-! # The axis of a split torus in the tree -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false

namespace TreeSystem

open KernelCore.Trees

noncomputable section

variable {K : Type} [Field K] [DVal K]

/-! ### Diagonalization -/

/-- The diagonal matrix `diag(x, y)`. -/
def dd (x y : K) : M2 K := !![x, 0; 0, y]

@[simp] theorem dd_00 (x y : K) : dd x y 0 0 = x := rfl
@[simp] theorem dd_01 (x y : K) : dd x y 0 1 = 0 := rfl
@[simp] theorem dd_10 (x y : K) : dd x y 1 0 = 0 := rfl
@[simp] theorem dd_11 (x y : K) : dd x y 1 1 = y := rfl

theorem mext {A B : M2 K} (h1 : A 0 0 = B 0 0) (h2 : A 0 1 = B 0 1) (h3 : A 1 0 = B 1 0)
    (h4 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

theorem dd_mul (x y z w : K) : dd x y * dd z w = dd (x * z) (y * w) :=
  mext (by simp [mul_apply2]) (by simp [mul_apply2]) (by simp [mul_apply2]) (by simp [mul_apply2])

theorem det_dd (x y : K) : (dd x y).det = x * y := by simp [Matrix.det_fin_two]

theorem tr_dd (x y : K) : tr (dd x y) = x + y := rfl

theorem dd_one (x : K) : dd x x = x • (1 : M2 K) := mext (by simp) (by simp) (by simp) (by simp)

theorem dd_lin (a b x y : K) : a • (1 : M2 K) + b • dd x y = dd (a + b * x) (a + b * y) :=
  mext (by simp) (by simp) (by simp) (by simp)

theorem conj_of {g h : G2 K} {B : M2 K} (e : mat g * mat h = mat h * B) :
    mat h⁻¹ * mat g * mat h = B := by
  rw [mul_assoc, e, ← mul_assoc, mat_inv_mul, one_mul]

theorem exists_diag_aux {a b c d p q r s x y : K}
    (h1 : a * p + b * q = p * x) (h2 : c * p + d * q = q * x)
    (h3 : a * r + b * s = r * y) (h4 : c * r + d * s = s * y) (hD : p * s - r * q ≠ 0) :
    ∃ h : G2 K, (!![a, b; c, d] : M2 K) * mat h = mat h * dd x y := by
  refine ⟨gl !![p, r; q, s] (by rwa [Matrix.det_fin_two_of]), ?_⟩
  refine mext ?_ ?_ ?_ ?_ <;> simp only [mul_apply2, mat_gl, dd_00, dd_01, dd_10, dd_11,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  · linear_combination h1
  · linear_combination h3
  · linear_combination h2
  · linear_combination h4

/-- A matrix of square `z² ≠ 0` is diagonalizable. -/
theorem exists_diag {A : M2 K} {z : K} (h2 : (2 : K) ≠ 0) (hz : z ≠ 0)
    (hA : A * A = (z * z) • (1 : M2 K)) : ∃ (h : G2 K) (x y : K), A * mat h = mat h * dd x y := by
  rw [← dd_one] at hA
  have e00 := congrFun (congrFun hA 0) 0
  have e01 := congrFun (congrFun hA 0) 1
  have e10 := congrFun (congrFun hA 1) 0
  have e11 := congrFun (congrFun hA 1) 1
  simp only [mul_apply2, dd_00, dd_01, dd_10, dd_11] at e00 e01 e10 e11
  have hAe : A = !![A 0 0, A 0 1; A 1 0, A 1 1] := mext rfl rfl rfl rfl
  generalize A 0 0 = a, A 0 1 = b, A 1 0 = c, A 1 1 = d at *
  subst hAe
  by_cases ht : a + d = 0
  · obtain rfl : d = -a := by linear_combination ht
    have h2z := mul_ne_zero h2 hz
    by_cases ha : a + z = 0
    · have hb : z - a ≠ 0 := fun hb => h2z (by linear_combination ha + hb)
      refine (exists_diag_aux (p := b) (q := z - a) (r := a - z) (s := c) (x := z) (y := -z)
        (by ring) (by linear_combination e00) (by linear_combination e00) (by ring) ?_).imp
        fun _ h => ⟨_, _, h⟩
      rw [show b * c - (a - z) * (z - a) = (z - a) * (2 * z) by linear_combination e00]
      exact mul_ne_zero hb h2z
    · refine (exists_diag_aux (p := a + z) (q := c) (r := b) (s := -z - a) (x := z) (y := -z)
        (by linear_combination e00) (by ring) (by ring) (by linear_combination e00) ?_).imp
        fun _ h => ⟨_, _, h⟩
      rw [show (a + z) * (-z - a) - b * c = -((a + z) * (2 * z)) by linear_combination -e00]
      exact neg_ne_zero.2 (mul_ne_zero ha h2z)
  · obtain rfl : b = 0 := (mul_eq_zero.1 (show (a + d) * b = 0 by linear_combination e01)).resolve_left ht
    obtain rfl : c = 0 := (mul_eq_zero.1 (show (a + d) * c = 0 by linear_combination e10)).resolve_left ht
    exact ⟨1, a, d, by rw [mat_one, mul_one, one_mul]; rfl⟩

/-! ### The axis -/

theorem mat_dg (c : K) (hc : c ≠ 0) : mat (dg c hc) = dd c 1 := rfl

theorem dex_dg (c : K) (hc : c ≠ 0) : dex (dg c hc) = ex c := by rw [dex, det_dg]

theorem len_dg_eq (c : K) (hc : c ≠ 0) : len (dg c hc) = (ex c).natAbs := by
  have h1 := len_eq (dg c hc)
  rw [dex_dg] at h1
  have h2 : top (mat (dg c hc)) ≤ max (ex c) 0 := (mbd_iff (det_ne _)).1 (forall_fin2.2
    ⟨(bd_ex c).mono (le_max_left _ _), bd_zero _, bd_zero _, bd_one.mono (le_max_right _ _)⟩)
  have h3 := mbd_top (det_ne (dg c hc))
  have h4 : ex c ≤ top (mat (dg c hc)) := (bd_iff hc).1 (h3 0 0)
  have h5 : ex (1 : K) ≤ top (mat (dg c hc)) := (bd_iff one_ne_zero).1 (h3 1 1)
  rw [ex_one] at h5
  omega

/-- The point of the standard axis at distance `2m`. -/
def ax (m : ℕ) : G2 K := dg (unif K ^ (2 * m)) (pow_ne_zero _ unif_ne)

theorem ex_ax (m : ℕ) : ex (unif K ^ (2 * m)) = -(2 * m) := by
  rw [ex_pow, ex_unif]; push_cast; ring

theorem dst_ax (h : G2 K) (m n : ℕ) :
    dst (vert (h * ax m)) (vert (h * ax n)) = 2 * ((m : ℤ) - n).natAbs := by
  have hm : unif K ^ (2 * m) ≠ 0 := pow_ne_zero _ unif_ne
  have hn : unif K ^ (2 * n) ≠ 0 := pow_ne_zero _ unif_ne
  have hc := mul_ne_zero (inv_ne_zero hm) hn
  have e : (h * ax m)⁻¹ * (h * ax n) = dg _ hc := by
    rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left, inv_mul_eq_iff_eq_mul]
    apply Units.ext
    change dd _ 1 = dd _ 1 * dd _ 1
    rw [dd_mul, mul_inv_cancel_left₀ hm, mul_one]
  rw [dst_vert, e, len_dg_eq, ex_mul (inv_ne_zero hm) hn, ex_inv, ex_ax, ex_ax]
  omega

theorem ex_add_of_lt {x y : K} (hx : x ≠ 0) (h : Bd (ex x - 1) y) : ex (x + y) = ex x := by
  rw [ex, Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt h (by
    rw [val_eq_ex hx, WithZero.exp_lt_exp]; omega))]
  rfl

theorem ex_tr_eq {x : K} (hx : x ≠ 0) : (ex x).natAbs = (ex (x + x⁻¹)).toNat := by
  have hi : x⁻¹ ≠ 0 := inv_ne_zero hx
  have e := ex_inv x
  rcases lt_trichotomy (ex x) 0 with h | h | h
  · rw [add_comm, ex_add_of_lt hi ((bd_ex x).mono (by omega))]; omega
  · rw [h]
    by_cases h0 : x + x⁻¹ = 0
    · rw [h0, ex, map_zero]; rfl
    · have := (bd_iff h0).1 ((bd_ex x).add ((bd_ex x⁻¹).mono (by omega))); omega
  · rw [ex_add_of_lt hx ((bd_ex x⁻¹).mono (by omega))]; omega

/-- A matrix of determinant one, diagonal in the basis `h`, moves every point of the axis
by twice the pole order of its trace. -/
theorem dst_ax_smul {g h : G2 K} {x y : K} (hg : (mat g).det = 1)
    (e : mat g * mat h = mat h * dd x y) (m : ℕ) :
    dst (vert (h * ax m)) (g • vert (h * ax m)) = 2 * (ex (tr (mat g))).toNat := by
  rw [← det_conj h, conj_of e, det_dd] at hg
  rw [← tr_conj h, conj_of e, tr_dd]
  obtain rfl : y = x⁻¹ := eq_inv_of_mul_eq_one_right hg
  have hx : x ≠ 0 := left_ne_zero_of_mul_eq_one hg
  have hc := mul_ne_zero hx hx
  have e2 : vert ((h * ax m)⁻¹ * (g * (h * ax m))) = vert (dg _ hc) := by
    refine (vert_eq_of_smul hx ?_).symm
    have e3 : g * (h * ax m) = h * ax m * gl (dd x x⁻¹) (by rw [det_dd, hg]; exact one_ne_zero) := by
      apply Units.ext
      change mat g * (mat h * dd _ 1) = mat h * dd _ 1 * dd x x⁻¹
      rw [← mul_assoc, e, mul_assoc, mul_assoc, dd_mul, dd_mul, mul_comm x, mul_comm x⁻¹]
    rw [e3, inv_mul_cancel_left, mat_gl, mat_dg]
    refine mext ?_ ?_ ?_ ?_ <;> simp [hx]
  rw [smul_vert, dst_vert, ← dst_root, e2, dst_root, len_dg_eq, ex_mul hx hx, ← ex_tr_eq hx]
  omega

/-- The axis of the torus generated by `A`. -/
theorem exists_axis {A : M2 K} {z : K} (h2 : (2 : K) ≠ 0) (hz : z ≠ 0)
    (hA : A * A = (z * z) • (1 : M2 K)) :
    ∃ w : ℕ → Vert K, (∀ m n, dst (w m) (w n) = 2 * ((m : ℤ) - n).natAbs) ∧
      ∀ (g : G2 K) (a b : K), (mat g).det = 1 → mat g = a • (1 : M2 K) + b • A →
        ∀ m, dst (w m) (g • w m) = 2 * (ex (tr (mat g))).toNat := by
  obtain ⟨h, x, y, e⟩ := exists_diag h2 hz hA
  refine ⟨fun m => vert (h * ax m), dst_ax h, fun g a b hg e' => dst_ax_smul (h := h) (x := a + b * x) (y := a + b * y) hg ?_⟩
  rw [e', ← dd_lin, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul, one_mul, mul_one, e]

end

end TreeSystem
