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

public import OddDegreeKernel.Shell.Low
import all OddDegreeKernel.Shell.Low

/-! # The reference diagonal and the lower bound along it -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Sh

noncomputable section

open Filter Finset

variable {n : ℕ}

/-- The entries `X y_i` for `i ≠ k`, with the entry at `k` making the product one. -/
def dv (k : Fin n) (y : Fin n → ℝ) (X : ℝ) : Fin n → ℝ :=
  fun i ↦ if i = k then (∏ j ∈ univ.erase k, X * y j)⁻¹ else X * y i

/-- The product of the `|y_i|` for `i ≠ k`. -/
def yp (k : Fin n) (y : Fin n → ℝ) : ℝ := ∏ j ∈ univ.erase k, |y j|

/-- An upper bound for the `|y_i|`. -/
def ym (y : Fin n → ℝ) : ℝ := 1 + ∑ i, |y i|

theorem one_le_ym (y : Fin n → ℝ) : 1 ≤ ym y :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem le_ym (y : Fin n → ℝ) (i : Fin n) : |y i| ≤ ym y := by
  have := single_le_sum (f := fun i ↦ |y i|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)
  unfold ym; linarith

theorem dv_ne {k i : Fin n} (h : i ≠ k) (y : Fin n → ℝ) (X : ℝ) : dv k y X i = X * y i :=
  if_neg h

theorem dv_self (k : Fin n) (y : Fin n → ℝ) (X : ℝ) :
    dv k y X k = (∏ j ∈ univ.erase k, X * y j)⁻¹ := if_pos rfl

theorem abs_dv_self (k : Fin n) (y : Fin n → ℝ) {X : ℝ} (hX : 0 < X) :
    |dv k y X k| = (X ^ (n - 1) * yp k y)⁻¹ := by
  rw [dv_self, abs_inv, prod_mul_distrib, abs_mul, abs_prod (univ.erase k) y, prod_const, abs_pow, abs_of_pos hX]
  simp [yp]

theorem abs_dv_ne {k i : Fin n} (h : i ≠ k) (y : Fin n → ℝ) {X : ℝ} (hX : 0 < X) :
    |dv k y X i| = X * |y i| := by rw [dv_ne h, abs_mul, abs_of_pos hX]

/-- The reference diagonal. -/
def dX (k : Fin n) (y : Fin n → ℝ) (X : ℝ) : SL n := dgm (dv k y X)

/-- The constant in the expansion bound. -/
def eC (k : Fin n) (y : Fin n → ℝ) : ℝ := ym y * yp k y

section
variable {k : Fin n} {y : Fin n → ℝ} (hy : ∀ i, i ≠ k → 1 ≤ |y i|)
include hy

theorem one_le_yp : 1 ≤ yp k y :=
  one_le_prod₀ fun j hj ↦ hy j (ne_of_mem_erase hj)

theorem prod_dv {X : ℝ} (hX : 0 < X) : ∏ i, dv k y X i = 1 := by
  rw [← mul_prod_erase _ _ (mem_univ k), dv_self,
    prod_congr rfl fun j hj ↦ dv_ne (ne_of_mem_erase hj) y X]
  refine inv_mul_cancel₀ (prod_ne_zero_iff.2 fun j hj ↦ mul_ne_zero hX.ne' ?_)
  exact abs_pos.1 (one_pos.trans_le (hy j (ne_of_mem_erase hj)))

theorem isDg_dX {X : ℝ} (hX : 0 < X) : IsDg (dX k y X) (dv k y X) := isDg_dgm (prod_dv hy hX)

theorem abs_dv_self_le {X : ℝ} (hX : 1 ≤ X) : |dv k y X k| ≤ 1 := by
  rw [abs_dv_self k y (by linarith)]
  exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hX) (one_le_yp hy))

theorem expands_dv {X : ℝ} (hX : 1 ≤ X) : Expands k (eC k y) (X ^ n) (dv k y X) := by
  have hX0 : 0 < X := by linarith
  have hp := one_le_yp hy
  have hm := one_le_ym y
  have hC : ym y ≤ eC k y := le_mul_of_one_le_right (by linarith) hp
  intro i j

  rw [abs_div]
  by_cases hi : i = k <;> by_cases hj : j = k
  · rw [if_neg (by tauto), hi, hj, div_self (abs_ne_zero.2 ((isDg_dX hy hX0).ne k))]
    linarith
  · rw [if_pos ⟨hi, hj⟩, hi, abs_dv_self k y hX0, abs_dv_ne hj y hX0, div_inv_eq_mul, eC,
      ← pow_sub_one_mul (k.pos.ne')]
    have := mul_le_mul_of_nonneg_right (le_ym y j)
      (show 0 ≤ yp k y * (X ^ (n - 1) * X) by positivity)
    linarith
  · rw [if_neg (by tauto), hj, abs_dv_ne hi y hX0, div_le_iff₀ (by have := hy i hi; positivity)]
    have : 1 ≤ X * |y i| := one_le_mul_of_one_le_of_one_le hX (hy i hi)
    have := one_le_mul_of_one_le_of_one_le (hm.trans hC) this
    linarith [abs_dv_self_le hy hX]
  · rw [if_neg (by tauto), abs_dv_ne hi y hX0, abs_dv_ne hj y hX0,
      mul_div_mul_left _ _ hX0.ne']
    exact ((div_le_self (abs_nonneg _) (hy i hi)).trans (le_ym y j)).trans hC

end

/-- The ratio of the entries at `j` and `k` is large enough for the decay estimate. -/
theorem sep_dv (τ : Tri n) (hn : 3 ≤ n) {y : Fin n → ℝ} (hy : ∀ i, i ≠ τ.k → 1 ≤ |y i|)
    {X : ℝ} (hX : 16 ≤ X) : (3 * (mX X : ℝ) ^ 2) ^ 2 * |dv τ.k y X τ.k| ≤ |dv τ.k y X τ.j| := by
  have hX0 : 0 < X := by linarith
  have h1 : |dv τ.k y X τ.k| * X ^ 2 ≤ 1 := by
    rw [abs_dv_self _ _ hX0, inv_mul_le_iff₀ (by have := one_le_yp hy; positivity), mul_one]
    exact (pow_le_pow_right₀ (by linarith) (by omega)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_yp hy))
  rw [abs_dv_ne τ.hjk y hX0]
  have h2 := mul_le_mul_of_nonneg_right (mX_spec hX).2.2 (abs_nonneg (dv τ.k y X τ.k))
  have h3 := le_mul_of_one_le_right hX0.le (hy _ τ.hjk)
  linarith

/-- The shift along the reference diagonal at scale `X`. -/
def shiftX (τ : Tri n) (hn : 3 ≤ n) {y : Fin n → ℝ} (hy : ∀ i, i ≠ τ.k → 1 ≤ |y i|) (X : ℝ) :
    Shift τ.flow :=
  τ.shift (isDg_dX hy (X := max X 16) (lt_max_of_lt_right (by norm_num)))
    (mX_spec (le_max_right X 16)).1 (sep_dv τ hn hy (le_max_right X 16))

theorem shiftX_d (τ : Tri n) (hn : 3 ≤ n) {y : Fin n → ℝ} (hy : ∀ i, i ≠ τ.k → 1 ≤ |y i|)
    {X : ℝ} (hX : 16 ≤ X) : (shiftX τ hn hy X).d = dX τ.k y X := by
  change dX τ.k y (max X 16) = _; rw [max_eq_left hX]

theorem shiftX_m (τ : Tri n) (hn : 3 ≤ n) {y : Fin n → ℝ} (hy : ∀ i, i ≠ τ.k → 1 ≤ |y i|) :
    ∀ᶠ X in atTop, X ^ (1 / 2 : ℝ) / 2 ≤ (shiftX τ hn hy X).m := by
  filter_upwards [eventually_ge_atTop (16 : ℝ)] with X hX
  change _ ≤ (mX (max X 16) : ℝ)
  rw [max_eq_left hX]; exact (mX_spec hX).2.1

/-- **Lower bound** `≫ X^{-n(n-1)}` for the averaged kernel on `B d_X B`. -/
theorem exists_bump_X (τ : Tri n) (hn : 3 ≤ n) {y : Fin n → ℝ} (hy : ∀ i, i ≠ τ.k → 1 ≤ |y i|)
    (R : ℝ) : ∃ r c : ℝ, 0 ≤ r ∧ 0 < c ∧ ∀ X : ℝ, 16 ≤ X →
      ∀ c₁ ∈ ball R, ∀ c₂ ∈ ball R,
        c / X ^ (n * (n - 1)) ≤ kavg (shiftX τ hn hy X) (plat r) (c₁ * dX τ.k y X * c₂) := by
  obtain ⟨r, c, hr, hc, h⟩ := exists_bump_ge τ R (eC τ.k y)
  refine ⟨r, c, hr, hc, fun X hX c₁ h1 c₂ h2 ↦ ?_⟩
  have := h (shiftX τ hn hy X) (dv τ.k y X) (X ^ n) (one_le_pow₀ (by linarith))
    (by rw [shiftX_d τ hn hy hX]; exact isDg_dX hy (by linarith))
    (expands_dv hy (by linarith)) c₁ h1 c₂ h2
  rwa [shiftX_d τ hn hy hX, ← pow_mul] at this

end

end LayerPart.Sh
