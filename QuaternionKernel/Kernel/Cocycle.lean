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

public import QuaternionKernel.Hyperbolic.Cartan
public import QuaternionKernel.Kernel.Moment

/-!
# The Lyapunov function on `SL(2, 𝕜)`

`rowC g` is the squared norm of the bottom row of `g`, the inverse height in the upper
half-space. It transforms by a cocycle: `rowC (x * y) = rowC x * rowC (k * y)` for a rotation
`k` depending on `x`. Averaging `rowC ^ (-s)` over four rotations gives contraction.
-/

@[expose] public section

namespace QuaternionKernel.Kernel

open QuaternionKernel.Hyperbolic RCLike Real Finset
open scoped ComplexConjugate

noncomputable section

variable {𝕜 : Type} [RCLike 𝕜]

theorem normSq_ofReal' (t : ℝ) : normSq (t : 𝕜) = t ^ 2 := by
  rw [normSq_eq_def', norm_ofReal, sq_abs]

/-- The rotation with the same bottom row direction as `x`. -/
theorem exists_isK_rowC_mul (x : SL2 𝕜) :
    ∃ k : SL2 𝕜, IsK k ∧ ∀ y, rowC (x * y) = rowC x * rowC (k * y) := by
  set n := √(rowC x) with hn
  have hn0 : 0 < n := sqrt_pos.2 (rowC_pos x)
  have hn2 : n ^ 2 = rowC x := sq_sqrt (rowC_nonneg x)
  have hnk : (n : 𝕜) ≠ 0 := ofReal_ne_zero.2 hn0.ne'
  have hdet : (conj (x 1 1) / n) * (x 1 1 / n) - (-conj (x 1 0) / n) * (x 1 0 / n) = 1 := by
    have : ((rowC x : ℝ) : 𝕜) = (n : 𝕜) ^ 2 := by rw [← hn2]; push_cast; rfl
    have key : ∀ z : 𝕜, ((normSq z : ℝ) : 𝕜) = z * conj z := fun z => by
      rw [mul_conj, normSq_eq_def']; push_cast; rfl
    rw [rowC, ofReal_add, key, key] at this
    rw [show ∀ p q r t : 𝕜, p / n * (q / n) - -r / n * (t / n) = (t * r + q * p) / (n : 𝕜) ^ 2 from
      fun _ _ _ _ => by ring, this, div_self (pow_ne_zero _ hnk)]
  let k : SL2 𝕜 := mk2 (conj (x 1 1) / n) (-conj (x 1 0) / n) (x 1 0 / n) (x 1 1 / n) hdet
  have hdiv : ∀ z : 𝕜, normSq (z / n) = normSq z / rowC x := fun z => by
    rw [map_div₀, normSq_ofReal', hn2]
  have hx := (rowC_pos x).ne'
  refine ⟨k, isK_of_rows ?_ ?_, fun y => ?_⟩
  · simp only [k, rowA, mk2_00, mk2_01, hdiv, normSq_neg, normSq_conj]
    rw [← add_div, add_comm, div_eq_one_iff_eq hx]; rfl
  · change normSq (x 1 0 / n) + normSq (x 1 1 / n) = 1
    rw [hdiv, hdiv, ← add_div, div_eq_one_iff_eq hx]; rfl
  · have e : x 1 0 / n * conj (x 1 1 / n) = (((rowC x)⁻¹ : ℝ) : 𝕜) * (x 1 0 * conj (x 1 1)) := by
      rw [map_div₀, conj_ofReal, ← hn2]; push_cast; field_simp
    rw [rowC_mul, rowC_mul]
    simp only [k, mk2_10, mk2_11, hdiv, e, mul_assoc, re_ofReal_mul]
    field_simp

/-- `√(1/2)`. -/
def halfRoot : ℝ := √(1 / 2)

theorem halfRoot_sq : halfRoot * halfRoot = 1 / 2 := mul_self_sqrt (by norm_num)

/-- Rotation by `π/4`. -/
def rot8 : SL2 𝕜 := mk2 (halfRoot : 𝕜) (halfRoot : 𝕜) (-(halfRoot : 𝕜)) (halfRoot : 𝕜) (by
  have : (halfRoot : 𝕜) * halfRoot = 1 / 2 := by rw [← ofReal_mul, halfRoot_sq]; push_cast; rfl
  linear_combination 2 * this)

theorem isK_rot8 : IsK (rot8 : SL2 𝕜) := by
  apply isK_of_rows <;> simp only [rot8, rowA, rowC, mk2_00, mk2_01, mk2_10, mk2_11,
    normSq_neg, normSq_ofReal'] <;> linear_combination 2 * halfRoot_sq

/-- Four rotations moving the bottom row to four equally spaced directions. -/
def rot4 : Fin 4 → SL2 𝕜 := ![1, weyl, rot8, rot8 * weyl]

theorem isK_rot4 (i : Fin 4) : IsK (rot4 i : SL2 𝕜) := by
  fin_cases i
  exacts [isK_one, isK_weyl, isK_rot8, isK_rot8.mul isK_weyl]

theorem rowC_weyl_mul (g : SL2 𝕜) : rowC (weyl * g) = rowA g := by
  rw [rowC_mul]; simp [weyl]

theorem rowA_weyl_mul (g : SL2 𝕜) : rowA (weyl * g) = rowC g := by
  rw [rowA_mul]; simp [weyl]

theorem rowB_weyl_mul (g : SL2 𝕜) : rowB (weyl * g) = -conj (rowB g) := by
  rw [rowB_mul]; simp [weyl]

theorem rowC_rot8_mul (g : SL2 𝕜) : rowC (rot8 * g) = frob g / 2 - re (rowB g) := by
  rw [rowC_mul]
  simp only [rot8, mk2_10, mk2_11, normSq_neg, normSq_ofReal', conj_ofReal, frob]
  have : -(halfRoot : 𝕜) * halfRoot * rowB g = ((-(1 / 2) : ℝ) : 𝕜) * rowB g := by
    rw [neg_mul, ← ofReal_mul, halfRoot_sq]; push_cast; rfl
  rw [this, re_ofReal_mul]
  linear_combination (rowA g + rowC g) * halfRoot_sq

theorem prod_aux {a c v b : ℝ} (h1 : a * c = 1 + b) (h2 : v ^ 2 ≤ b) :
    ((a + c) / 2) ^ 2 ≤ c * (a * (((a + c) / 2 - v) * ((a + c) / 2 - -v))) := by
  have huv : ((a - c) / 2) ^ 2 + v ^ 2 ≤ ((a + c) / 2) ^ 2 - 1 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left huv (sq_nonneg ((a + c) / 2))
  have h4 := mul_nonneg (sq_nonneg ((a - c) / 2)) (sq_nonneg v)
  linear_combination h3 + h4

/-- The product of the four rotated values is at least `cosh² (disp g)`. -/
theorem prod_rowC_rot4 (g : SL2 𝕜) : (frob g / 2) ^ 2 ≤ ∏ i, rowC (rot4 i * g) := by
  rw [Fin.prod_univ_four]
  simp only [rot4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_mul, mul_assoc,
    rowC_weyl_mul, rowC_rot8_mul]
  have hf : frob (weyl * g) = frob g := by rw [frob, rowA_weyl_mul, rowC_weyl_mul, frob, add_comm]
  rw [hf, rowB_weyl_mul, map_neg, conj_re]
  have h1 := rowA_mul_rowC g
  have h2 : re (rowB g) ^ 2 ≤ normSq (rowB g) := by
    rw [normSq_apply]; nlinarith [mul_self_nonneg (im (rowB g))]
  exact prod_aux h1 h2

theorem abs_log_rowC_le (g : SL2 𝕜) : |log (rowC g)| ≤ disp g := by
  have := abs_log_ht_sub_le g 1
  rwa [ht_one, log_one, sub_zero, hdist_one_right, ht, log_inv, abs_neg] at this

/-- The Lyapunov function `rowC ^ (-s) = ht ^ s`. -/
def lyap (s : ℝ) (g : SL2 𝕜) : ℝ := rowC g ^ (-s)

/-- The gain `1 - 1/cosh (disp g)`, positive off `K`. -/
def gain (g : SL2 𝕜) : ℝ := 1 - 1 / (frob g / 2)

theorem lyap_pos (s : ℝ) (g : SL2 𝕜) : 0 < lyap s g := rpow_pos_of_pos (rowC_pos g) _

@[simp] theorem lyap_one (s : ℝ) : lyap s (1 : SL2 𝕜) = 1 := by simp [lyap]

theorem lyap_eq_exp (s : ℝ) (g : SL2 𝕜) : lyap s g = exp (-(s * log (rowC g))) := by
  rw [lyap, rpow_def_of_pos (rowC_pos g)]; ring_nf

theorem exp_le_lyap {s : ℝ} (hs : 0 ≤ s) (g : SL2 𝕜) : exp (-(s * disp g)) ≤ lyap s g := by
  rw [lyap_eq_exp, exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (abs_le.1 (abs_log_rowC_le g)).2 hs

theorem lyap_le_exp {s : ℝ} (hs : 0 ≤ s) (g : SL2 𝕜) : lyap s g ≤ exp (s * disp g) := by
  rw [lyap_eq_exp, exp_le_exp, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (neg_le.1 (abs_le.1 (abs_log_rowC_le g)).1) hs

theorem gain_nonneg (g : SL2 𝕜) : 0 ≤ gain g := by
  have := one_le_frob_half g
  rw [gain, sub_nonneg, div_le_one (by linarith)]; exact this

theorem gain_le_one (g : SL2 𝕜) : gain g ≤ 1 := by
  have := one_le_frob_half g
  have : 0 ≤ 1 / (frob g / 2) := by positivity
  rw [gain]; linarith

theorem gain_pos {g : SL2 𝕜} (hg : ¬ IsK g) : 0 < gain g := by
  have h : 2 < frob g := (two_le_frob g).lt_of_ne (Ne.symm hg)
  rw [gain, sub_pos, div_lt_one (by linarith)]; linarith

theorem exists_isK_lyap_mul (s : ℝ) (x : SL2 𝕜) :
    ∃ k : SL2 𝕜, IsK k ∧ ∀ y, lyap s (x * y) = lyap s x * lyap s (k * y) := by
  obtain ⟨k, hk, h⟩ := exists_isK_rowC_mul x
  exact ⟨k, hk, fun y => by rw [lyap, lyap, lyap, h, mul_rpow (rowC_nonneg x) (rowC_nonneg _)]⟩

/-- Pointwise contraction after averaging over four rotations. -/
theorem lyap_rot4_le {s L : ℝ} (hs : 0 ≤ s) (hsL : s * L ≤ 1) {g : SL2 𝕜} (hg : disp g ≤ L) :
    (∑ i, lyap s (rot4 i * g)) / 4 + s / 2 * gain g ≤ 1 + s ^ 2 * L ^ 2 :=
  mean_rpow_le (fun _ => rowC_pos _)
    (fun i => (abs_log_rowC_le _).trans (by rwa [(isK_rot4 i).disp_mul_left]))
    (one_le_frob_half g) (prod_rowC_rot4 g) hs hsL

end

end QuaternionKernel.Kernel
