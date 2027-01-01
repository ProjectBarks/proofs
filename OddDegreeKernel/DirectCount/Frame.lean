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

public import OddDegreeKernel.DirectCount.Dual
import all OddDegreeKernel.DirectCount.Dual

/-! # Normalized frames and the dual frame -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace DirectPart.A

open Matrix Finset Filter Inputs Inputs.BB

noncomputable section

variable {n : ℕ}

open DirectPart.K (GZ GQ mz mz_mul mz_one det_mz k0 dref dref_ne dref_self prod_dref)

/-- A frame of determinant one. -/
lemma exists_frame1 (hodd : Odd n) {A B F : Mat n ℝ} {ε : Fin n → Bool} {r : Fin n → ℝ}
    (hA : A.det = 1) (h : Frame A B F ε r) : ∃ F' : Mat n ℝ, F'.det = 1 ∧ Frame A B F' ε r := by
  have hF := h.abs_det (by rw [hA, abs_one])
  rcases (abs_eq zero_le_one).1 hF with h1 | h1
  · exact ⟨F, h1, h⟩
  · refine ⟨-F, by rw [det_neg, h1, Fintype.card_fin, hodd.neg_one_pow]; norm_num, ?_⟩
    simpa [Frame, pb] using h

/-- The diagonal `√|r_i|`. -/
def dd (r : Fin n → ℝ) (i : Fin n) : ℝ := √|r i|

lemma ne_zero_of_prod {r : Fin n → ℝ} (hp : ∏ i, r i = 1) (i : Fin n) : r i ≠ 0 :=
  prod_ne_zero_iff.1 (by rw [hp]; exact one_ne_zero) i (mem_univ i)

lemma dd_pos {r : Fin n → ℝ} (hp : ∏ i, r i = 1) (i : Fin n) : 0 < dd r i :=
  Real.sqrt_pos.2 (abs_pos.2 (ne_zero_of_prod hp i))

lemma prod_dd {r : Fin n → ℝ} (hp : ∏ i, r i = 1) : ∏ i, dd r i = 1 := by
  have h1 : (∏ i, dd r i) ^ 2 = 1 := by
    simp only [dd, ← prod_pow, Real.sq_sqrt (abs_nonneg _)]
    rw [← abs_prod, hp, abs_one]
  exact (pow_eq_one_iff_of_nonneg (prod_nonneg fun i _ => Real.sqrt_nonneg _) two_ne_zero).1 h1

lemma diag_dd_mul {r : Fin n → ℝ} (hp : ∏ i, r i = 1) :
    diagonal (dd r) * diagonal (fun i => (dd r i)⁻¹) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
  exact mul_inv_cancel₀ (dd_pos hp i).ne'

lemma det_ddi {r : Fin n → ℝ} (hp : ∏ i, r i = 1) :
    (diagonal fun i => (dd r i)⁻¹ : Mat n ℝ).det = 1 :=
  det_mul_of_inv (diag_dd_mul hp) (by rw [det_diagonal, prod_dd hp])

/-- The signs of the dual pair. -/
def sgn' (ε : Fin n → Bool) (r : Fin n → ℝ) (i : Fin n) : Bool :=
  decide (0 < sgn ε i * r i)

lemma sgn_sgn' (ε : Fin n → Bool) {r : Fin n → ℝ} (hp : ∏ i, r i = 1) (i : Fin n) :
    (dd r i)⁻¹ * (sgn ε i * r i) * (dd r i)⁻¹ = sgn (sgn' ε r) i := by
  have h0 := ne_zero_of_prod hp i
  have e : (dd r i)⁻¹ * (sgn ε i * r i) * (dd r i)⁻¹ = sgn ε i * r i / |r i| := by
    rw [mul_right_comm, ← mul_inv, dd, Real.mul_self_sqrt (abs_nonneg _)]; ring
  rw [e]
  rcases lt_or_gt_of_ne h0 with l | l
  · cases hε : ε i <;> simp [sgn, sgn', hε, l, l.not_gt, abs_of_neg l, h0]
  · cases hε : ε i <;> simp [sgn, sgn', hε, l, l.not_gt, abs_of_pos l, h0]

lemma pb_diag (d e : Fin n → ℝ) :
    pb (diagonal d) (diagonal e) = diagonal fun i => d i * e i * d i := by
  rw [pb, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]

/-- The dual frame. -/
def dfr (γ F : Mat n ℝ) (r : Fin n → ℝ) : Mat n ℝ := γ * F * diagonal fun i => (dd r i)⁻¹

lemma frame_dual {A B₀ : Mat n ℤ} (hA : A.det = 1) (γ : GZ n) {F : Mat n ℝ}
    {ε : Fin n → Bool} {r : Fin n → ℝ} (hp : ∏ i, r i = 1)
    (h : Frame (castM ℝ A) (castM ℝ (pb (mz γ) B₀)) F ε r) :
    Frame (castM ℝ B₀) (castM ℝ (dual A B₀ (mz γ))) (dfr (castM ℝ (mz γ)) F r) (sgn' ε r) r := by
  have hT := h.conj (T := castM ℝ (A.adjugate * pb (mz γ) B₀)) (by rw [← castM_mul, mul_adj hA])
  have e1 : pb (castM ℝ (mz γ) * F) (castM ℝ B₀) = diagonal fun i => sgn ε i * r i := by
    rw [← h.2, castM_pb, pb_pb]
  have e2 : pb (castM ℝ (mz γ) * F) (castM ℝ (dual A B₀ (mz γ))) =
      (diagonal fun i => sgn ε i * r i) * diagonal r := by
    rw [dual_eq, castM_pb, pb_pb, ← Matrix.mul_assoc, cast_inv_mul, Matrix.one_mul, ← h.2]
    generalize pb (mz γ) B₀ = B at hT
    rw [pb, pb, Matrix.mul_assoc _ F, ← hT, castM_mul ℝ B]
    simp only [Matrix.mul_assoc]
  constructor
  · rw [dfr, ← pb_pb, e1, pb_diag]; congr 1; ext i; exact sgn_sgn' ε hp i
  · rw [dfr, ← pb_pb, e2, diagonal_mul_diagonal, pb_diag]; congr 1; ext i
    rw [← sgn_sgn' ε hp i]; ring

lemma det_dfr {γ F : Mat n ℝ} {r : Fin n → ℝ} (hp : ∏ i, r i = 1) (hγ : γ.det = 1)
    (hF : F.det = 1) : (dfr γ F r).det = 1 := by
  rw [dfr, det_mul, det_mul, hγ, hF, det_ddi hp]; simp

lemma dfr_move {γ δ₁ δ₁' δ₂' F : Mat n ℝ} (h : δ₁ * δ₁' = 1) (r : Fin n → ℝ) :
    dfr (δ₂' * γ * δ₁) (δ₁' * F) r = δ₂' * dfr γ F r := by
  simp only [dfr, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc δ₁, h, Matrix.one_mul]

lemma eq_dfr {γ F : Mat n ℝ} {r : Fin n → ℝ} (hp : ∏ i, r i = 1) (hF : F.det = 1) :
    dfr γ F r * diagonal (dd r) * F⁻¹ = γ := by
  rw [dfr, Matrix.mul_assoc _ _ (diagonal (dd r)), mul_eq_one_comm.1 (diag_dd_mul hp),
    Matrix.mul_one, Matrix.mul_assoc, mul_nonsing_inv _ (by rw [hF]; simp), Matrix.mul_one]

/-! ### Comparison with the reference diagonal -/

lemma k0_val (hn : 3 ≤ n) : (k0 hn).1 = 2 := rfl

lemma dref_pos (hn : 3 ≤ n) {X : ℝ} (hX : 0 < X) (i : Fin n) : 0 < dref hn X i := by
  by_cases h : i = k0 hn
  · rw [h, dref_self]; positivity
  · rw [dref_ne hn h]; positivity

/-- The ratio of the two diagonals. -/
def ee (hn : 3 ≤ n) (X : ℝ) (r : Fin n → ℝ) (i : Fin n) : ℝ := dd r i / dref hn X i

lemma prod_ee (hn : 3 ≤ n) {X : ℝ} (hX : 0 < X) {r : Fin n → ℝ} (hp : ∏ i, r i = 1) :
    ∏ i, ee hn X r i = 1 := by
  simp only [ee, prod_div_distrib, prod_dd hp, prod_dref hn hX, div_one]

lemma dref_mul_ee (hn : 3 ≤ n) {X : ℝ} (hX : 0 < X) (r : Fin n → ℝ) :
    diagonal (dref hn X) * diagonal (ee hn X r) = diagonal (dd r) := by
  rw [diagonal_mul_diagonal]; congr 1; ext i
  exact mul_div_cancel₀ _ (dref_pos hn hX i).ne'

/-- The bound for the ratio. -/
def eC (n : ℕ) : ℝ := (2 * n) ^ n

lemma ee_le (hn : 3 ≤ n) {X : ℝ} (hX : 0 < X) {r : Fin n → ℝ} (hr : Roots (1 / 8) X r)
    (hp : ∏ i, r i = 1) (i : Fin n) : |ee hn X r i| ≤ eC n := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : ∀ j, 0 < ee hn X r j := fun j => div_pos (dd_pos hp j) (dref_pos hn hX j)
  have hsq : ∀ j, j ≠ k0 hn → ee hn X r j ^ 2 = |r j| / X := fun j hj => by
    rw [ee, dref_ne hn hj, div_pow, dd, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt hX.le]
  have hup : ∀ j, j ≠ k0 hn → ee hn X r j ≤ 2 * n := fun j hj => by
    have : ee hn X r j ^ 2 ≤ n := by
      rw [hsq j hj, div_le_iff₀ hX]; exact hr.le hX.le (by norm_num) hn j
    nlinarith [hpos j]
  have hlo : ∀ j, j ≠ k0 hn → (ee hn X r j)⁻¹ ≤ 2 * n := fun j hj => by
    have hj' : j.1 ≠ 2 := fun e => hj (Fin.ext e)
    have h1 : 1 / 2 ≤ ee hn X r j ^ 2 := by
      rw [hsq j hj, le_div_iff₀ hX]; linarith [hr.big hX.le (by norm_num) hj']
    have h2 : 1 / 2 ≤ ee hn X r j := by nlinarith [hpos j]
    have : (ee hn X r j)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (hpos j) two_pos]; linarith
    linarith
  rw [abs_of_pos (hpos i), eC]
  by_cases hi : i = k0 hn
  · have e : ee hn X r i = ∏ j ∈ univ.erase i, (ee hn X r j)⁻¹ := by
      rw [prod_inv_distrib]
      exact eq_inv_of_mul_eq_one_left (by rw [mul_prod_erase _ _ (mem_univ i), prod_ee hn hX hp])
    rw [e]
    calc ∏ j ∈ univ.erase i, (ee hn X r j)⁻¹ ≤ ∏ _j ∈ univ.erase i, (2 * n : ℝ) :=
          prod_le_prod₀ (fun j _ => (inv_pos.2 (hpos j)).le) fun j hj =>
            hlo j (hi ▸ ne_of_mem_erase hj)
      _ = (2 * n : ℝ) ^ (n - 1) := by simp
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
  · exact (hup i hi).trans (le_self_pow₀ (by linarith) (by omega))

end

end DirectPart.A
