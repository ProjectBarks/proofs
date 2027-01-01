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
public import DegreeSixKernel.CountCover.Cnt.Pert
public import DegreeSixKernel.CountCover.Cubes
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# The six coordinates of a symmetric matrix and the box of one cell
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace CountCover.Cnt

open Matrix hiding J
open CountCover.Sg Finset

noncomputable section
abbrev V6 (R : Type*) := Fin 6 → R

def ix : V6 (Fin 3) := ![0, 0, 0, 1, 1, 2]
def jx : V6 (Fin 3) := ![0, 1, 2, 1, 2, 2]
def wt {R : Type*} [CommRing R] : V6 R := ![1, 2, 2, 1, 2, 1]

/-- The symmetric matrix with the given entries. -/
def sym {R : Type*} (x : V6 R) : Mat3 R := !![x 0, x 1, x 2; x 1, x 3, x 4; x 2, x 4, x 5]

/-- The six entries of a symmetric matrix. -/
def co {R : Type*} (M : Mat3 R) : V6 R := fun k => M (ix k) (jx k)

theorem co_sym {R : Type*} (x : V6 R) : co (sym x) = x := by
  ext k; fin_cases k <;> rfl

theorem sym_tr {R : Type*} (x : V6 R) : (sym x)ᵀ = sym x := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem sym_co {R : Type*} [CommRing R] {M : Mat3 R} (h : Mᵀ = M) : sym (co M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact symm_apply h _ _

theorem sym_apply {R : Type*} (x : V6 R) (i j : Fin 3) : ∃ k, sym x i j = x k := by
  fin_cases i <;> fin_cases j <;> simp [sym]

theorem bnd_sym {x : V6 ℝ} {c : ℝ} (h : ∀ k, |x k| ≤ c) : Bnd c (sym x) := fun i j => by
  obtain ⟨k, hk⟩ := sym_apply x i j; rw [hk]; exact h k

theorem sym_sub (x y : V6 ℝ) : sym x - sym y = sym fun k => x k - y k := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem co_add {R : Type*} [Add R] (A B : Mat3 R) : co (A + B) = co A + co B := rfl
theorem co_smul (c : ℤ) (A : Mat3 ℤ) : co (c • A) = c • co A := rfl

/-- Pairing of a matrix with a symmetric matrix, in coordinates. -/
def pr (A : Mat3 ℝ) : V6 ℝ := fun k => wt k * ((A (ix k) (jx k) + A (jx k) (ix k)) / 2)

theorem pr_sym (A : Mat3 ℝ) (x : V6 ℝ) :
    ∑ k, pr A k * x k = ∑ i, ∑ j, A i j * sym x i j := by
  simp [pr, wt, ix, jx, sym, Fin.sum_univ_six, Fin.sum_univ_three]; ring

theorem pr_le {A : Mat3 ℝ} {c : ℝ} (h : Bnd c A) (k : Fin 6) : |pr A k| ≤ 2 * c := by
  have w : |wt (R := ℝ) k| ≤ 2 := by fin_cases k <;> norm_num [wt]
  have m : |(A (ix k) (jx k) + A (jx k) (ix k)) / 2| ≤ c := by
    rw [abs_div, abs_two]
    have := (abs_add_le _ _).trans (add_le_add (h (ix k) (jx k)) (h (jx k) (ix k)))
    linarith
  exact abs_mul_le' w m

theorem bf_sym (x : V6 ℝ) (u v : Vec3 ℝ) : bf (sym x) u v = ∑ k, pr (vecMulVec u v) k * x k := by
  rw [pr_sym, bf_eq]; simp [Fin.sum_univ_three, vecMulVec_apply]; ring

/-- The column `a` of `F`. -/
def cl (F : Mat3 ℝ) (a : Fin 3) : Vec3 ℝ := fun i => F i a

theorem pb_sym (F : Mat3 ℝ) (x : V6 ℝ) (a b : Fin 3) :
    pb F (sym x) a b = ∑ k, pr (vecMulVec (cl F a) (cl F b)) k * x k := by
  rw [← bf_sym, pb_apply, bf_eq]; simp [cl, Fin.sum_univ_three]; ring

/-! ### Scales -/

/-- The scale of coordinate `k`. -/
def kap (σ : Vec3 ℝ) (H : ℝ) : V6 ℝ := fun k => σ (ix k) * σ (jx k) / H

/-- Normalized coordinates. -/
def nm (κ : V6 ℝ) (x : V6 ℤ) : V6 ℝ := fun k => κ k * x k

theorem sym_nm (σ : Vec3 ℝ) (H : ℝ) (x : V6 ℤ) :
    sym (nm (kap σ H) x) = H⁻¹ • pb (diagonal σ) (zm (sym x)) := by
  ext i j
  simp only [pb, diagonal_transpose, Matrix.smul_apply, mul_diagonal, diagonal_mul, zm_apply]
  fin_cases i <;> fin_cases j <;> simp [sym, nm, kap, ix, jx] <;> ring

/-- The half width of the box. -/
def hw (κ : V6 ℝ) (B : ℝ) : V6 ℕ := fun k => ⌈B / κ k⌉₊

def blo (κ : V6 ℝ) (B : ℝ) : V6 ℤ := fun k => -(hw κ B k : ℤ)
def blen (κ : V6 ℝ) (B : ℝ) : V6 ℕ := fun k => 2 * hw κ B k + 1

theorem one_le_blen (κ : V6 ℝ) (B : ℝ) (k : Fin 6) : 1 ≤ blen κ B k := by unfold blen; omega

theorem mem_box {κ : V6 ℝ} {B : ℝ} (hκ : ∀ k, 0 < κ k) {x : V6 ℤ}
    (h : Bnd B (sym (nm κ x))) : x ∈ Slab.rbox (blo κ B) (blen κ B) := by
  rw [Slab.mem_rbox]; intro k
  have h1 : |κ k * x k| ≤ B := by simpa [co_sym, nm] using (show |co (sym (nm κ x)) k| ≤ B from h _ _)
  rw [abs_mul, abs_of_pos (hκ k), mul_comm, ← le_div_iff₀ (hκ k)] at h1
  have h2 : |(x k : ℝ)| ≤ hw κ B k := h1.trans (Nat.le_ceil _)
  have h3 : |x k| ≤ hw κ B k := by exact_mod_cast h2
  rw [abs_le] at h3
  simp only [blo, blen]; push_cast; omega

theorem le_blen {κ : V6 ℝ} {B : ℝ} (hκ : ∀ k, 0 < κ k) (k : Fin 6) :
    2 * B ≤ κ k * blen κ B k := by
  have := Nat.le_ceil (B / κ k)
  rw [div_le_iff₀ (hκ k)] at this
  simp only [blen, hw]; push_cast; nlinarith [hκ k]

theorem blen_le {κ : V6 ℝ} {B : ℝ} (hκ : ∀ k, 0 < κ k) (hB : 0 ≤ B) (k : Fin 6) :
    κ k * blen κ B k ≤ 2 * B + 3 * κ k := by
  have := (Nat.ceil_lt_add_one (div_nonneg hB (hκ k).le)).le
  have := mul_le_mul_of_nonneg_left this (hκ k).le
  rw [mul_add, mul_div_cancel₀ _ (hκ k).ne'] at this
  simp only [blen, hw]; push_cast; linarith

theorem prod_kap (σ : Vec3 ℝ) (H : ℝ) (hσ : σ 0 * σ 1 * σ 2 = 1) :
    ∏ k, kap σ H k = 1 / H ^ 6 := by
  rw [show ∏ k, kap σ H k = (σ 0 * σ 1 * σ 2) ^ 4 / H ^ 6 by
    simp [kap, ix, jx, Fin.prod_univ_six]; ring, hσ, one_pow]

theorem prod_le_of_kap {κ : V6 ℝ} {H c : ℝ} (hκ : ∀ k, 0 < κ k) (hp : ∏ k, κ k = 1 / H ^ 6)
    (hH : 0 < H) (f : V6 ℝ) (hf : ∀ k, 0 ≤ f k) (h : ∀ k, κ k * f k ≤ c) :
    ∏ k, f k ≤ c ^ 6 * H ^ 6 := by
  have : ∏ k, κ k * f k ≤ ∏ _k : Fin 6, c :=
    prod_le_prod₀ (fun k _ => mul_nonneg (hκ k).le (hf k)) fun k _ => h k
  rw [prod_mul_distrib, hp, prod_const, card_univ, Fintype.card_fin, one_div_mul_eq_div,
    div_le_iff₀ (by positivity)] at this
  exact this

end

end CountCover.Cnt
end
