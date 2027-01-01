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

public import OddDegreeKernel.Reduction.Frame

/-! Stability of eigenframes under small perturbations. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset

noncomputable section

variable {n : ℕ}

open Polynomial

/-- A matrix close to the identity has positive determinant. -/
lemma exists_det_pos (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ M : Mat n ℝ, Bd δ (M - 1) → 0 < M.det := by
  have hc : Continuous fun M : Fin n → Fin n → ℝ => (Matrix.of M).det :=
    Continuous.matrix_det continuous_id
  have : ∀ᶠ M in nhds (fun i j => (1 : Mat n ℝ) i j), 0 < (Matrix.of M).det :=
    (hc.tendsto _).eventually (lt_mem_nhds (show 0 < (1 : Mat n ℝ).det by simp))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 this
  refine ⟨δ / 2, by positivity, fun M hM => h (y := fun i j => M i j) ?_⟩
  refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).2 fun i =>
    (dist_pi_le_iff (by positivity)).2 fun j => ?_) (half_lt_self hδ)
  rw [Real.dist_eq]; exact hM i j

lemma det_shift (r : Fin n → ℝ) (Δ : Mat n ℝ) {t : ℝ} (ht : ∀ j, t - r j ≠ 0) :
    (diagonal r + Δ).charpoly.eval t =
      (∏ j, (t - r j)) * (1 - diagonal (fun j => (t - r j)⁻¹) * Δ).det := by
  rw [eval_charpoly, ← det_diagonal, ← det_mul]
  congr 1
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, diagonal_mul_diagonal]
  simp only [mul_inv_cancel₀ (ht _), diagonal_one, Matrix.one_mul]
  rw [← sub_sub]; congr 2
  ext i j; simp [diagonal_apply]; split_ifs <;> simp

lemma bd_diag_mul {d : Fin n → ℝ} {c e : ℝ} {M : Mat n ℝ} (hd : ∀ i, |d i| ≤ c) (h : Bd e M) :
    Bd (c * e) (diagonal d * M) := fun i j => by rw [diagonal_mul]; exact abs_mul_le (hd i) (h i j)

lemma exists_eig_near {δ : ℝ} (hδ : ∀ M : Mat n ℝ, Bd δ (M - 1) → 0 < M.det)
    {r : Fin n → ℝ} {Δ : Mat n ℝ} {τ e : ℝ} (hτ : 0 < τ) (hsep : ∀ i j, i < j → r i + 2 * τ < r j)
    (hΔ : Bd e Δ) (he : 1 / τ * e ≤ δ) :
    ∃ r' : Fin n → ℝ, ∀ i, |r' i - r i| ≤ τ ∧ (diagonal r + Δ).charpoly.eval (r' i) = 0 := by
  have pos : ∀ t, (∀ j, τ ≤ |t - r j|) →
      (∀ j, t - r j ≠ 0) ∧ 0 < (1 - diagonal (fun j => (t - r j)⁻¹) * Δ).det := fun t ht => by
    refine ⟨fun j h => by have := ht j; rw [h, abs_zero] at this; linarith, hδ _ ?_⟩
    rw [sub_sub_cancel_left]
    intro i j
    rw [Matrix.neg_apply, abs_neg]
    refine (bd_diag_mul (c := 1 / τ) (fun j => ?_) hΔ).mono he i j
    rw [abs_inv, one_div]; exact inv_anti₀ hτ (ht j)
  refine exists_roots_near (Polynomial.continuous _) hτ hsep fun i => ?_
  obtain ⟨a1, a2⟩ := pos _ fun j => (gap_near hτ hsep i j).1
  obtain ⟨b1, b2⟩ := pos _ fun j => (gap_near hτ hsep i j).2
  rw [det_shift r Δ a1, det_shift r Δ b1]
  have := mul_neg_of_neg_of_pos (prod_sign_near hτ hsep i) (mul_pos a2 b2)
  nlinarith

/-- An eigenvector of a perturbed diagonal matrix, normalized. -/
lemma exists_vec_near {r : Fin n → ℝ} {Δ : Mat n ℝ} {g e t : ℝ} {i : Fin n} (hg : 0 < g)
    (he : 0 ≤ e) (hΔ : Bd e Δ) (hsep : ∀ j, j ≠ i → g ≤ |t - r j|)
    (ht : (diagonal r + Δ).charpoly.eval t = 0) (hsmall : n * e / g < 1) :
    ∃ v : Fin n → ℝ, (diagonal r + Δ) *ᵥ v = t • v ∧ v i = 1 ∧
      ∀ j, j ≠ i → |v j| ≤ n * e / g := by
  obtain ⟨v, hv, hT⟩ := exists_eigvec ht
  have hvi : ∀ j, j ≠ i → |v j| ≤ n * e / g * ‖v‖ := fun j hj => by
    have h1 := congrFun hT j
    rw [add_mulVec, Pi.add_apply, mulVec_diagonal] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    have h2 : |(t - r j) * v j| ≤ n * (e * ‖v‖) := by
      rw [show (t - r j) * v j = (Δ *ᵥ v) j by linarith]
      exact hΔ.mulVec (vbd_norm v) j
    rw [abs_mul] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ hg]
    nlinarith [mul_le_mul_of_nonneg_right (hsep j hj) (abs_nonneg (v j))]
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hi : ‖v‖ ≤ |v i| := by
    refine VBd.norm_le (abs_nonneg _) fun j => ?_
    by_contra hc
    have : ‖v‖ ≤ max |v i| (n * e / g * ‖v‖) := VBd.norm_le (le_max_of_le_left (abs_nonneg _))
      fun k => by
        by_cases hk : k = i
        · subst hk; exact le_max_left _ _
        · exact le_max_of_le_right (hvi k hk)
    have hlt : n * e / g * ‖v‖ < ‖v‖ := mul_lt_of_lt_one_left hn hsmall
    rcases le_total |v i| (n * e / g * ‖v‖) with l | l
    · rw [max_eq_right l] at this; linarith
    · rw [max_eq_left l] at this
      by_cases hj : j = i
      · exact hc (hj ▸ le_rfl)
      · exact hc ((hvi j hj).trans l)
  have hi0 : v i ≠ 0 := fun h => by rw [h, abs_zero] at hi; linarith
  refine ⟨(v i)⁻¹ • v, by rw [mulVec_smul, hT, smul_comm], inv_mul_cancel₀ hi0, fun j hj => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 hi0), mul_comm]
  exact (hvi j hj).trans (mul_le_mul_of_nonneg_left hi (by positivity))

lemma rescale_near {ε : Fin n → Bool} {v : Fin n → ℝ} {i : Fin n} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρ1 : n * ρ ≤ 1 / 2) (hvi : v i = 1) (hv : ∀ j, j ≠ i → |v j| ≤ ρ) :
    ∃ c : ℝ, bf (diagonal (sgn ε)) (c • v) (c • v) = sgn ε i ∧
      ∀ j, |(c • v) j - (1 : Mat n ℝ) j i| ≤ 2 * ((n + 1) * ρ) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hρ' : ρ ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast i.pos
    nlinarith
  set q := ∑ j ∈ univ.erase i, sgn ε i * (v j * (sgn ε j * v j)) with hq
  have hqb : |q| ≤ n * ρ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _j ∈ univ.erase i, ρ := sum_le_sum fun j hj => by
          simp only [abs_mul, abs_sgn, one_mul]
          have := hv j (ne_of_mem_erase hj)
          nlinarith [abs_nonneg (v j)]
      _ ≤ ∑ _j : Fin n, ρ := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => hρ
      _ = n * ρ := by simp
  obtain ⟨q1, q2⟩ := abs_le.1 hqb
  have hbf : bf (diagonal (sgn ε)) v v = sgn ε i * (1 + q) := by
    rw [bf_diagonal, ← add_sum_erase _ _ (mem_univ i), hvi, mul_add, hq, mul_sum]
    simp only [mul_one, one_mul]
    congr 1
    exact sum_congr rfl fun j _ => by rw [← mul_assoc (sgn ε i), sgn_mul_self, one_mul]
  have hp : 0 < 1 + q := by linarith
  set s := √(1 + q) with hs
  have hs2 : s * s = 1 + q := Real.mul_self_sqrt hp.le
  have hs0 : 0 < s := Real.sqrt_pos.2 hp
  have hs1 : 1 / 2 ≤ s := by nlinarith
  refine ⟨1 / s, ?_, fun j => ?_⟩
  · rw [bf_smul_left, bf_smul_right, hbf, ← hs2]; field_simp
  rw [Pi.smul_apply, smul_eq_mul, Matrix.one_apply]
  split_ifs with hj
  · subst hj
    rw [hvi, mul_one, div_sub_one hs0.ne', abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
    have : |1 - s| ≤ n * ρ := by
      have : |1 - s| * (1 + s) = |q| := by
        rw [← abs_of_pos (show 0 < 1 + s by linarith), ← abs_mul,
          show (1 - s) * (1 + s) = -q by linarith, abs_neg]
      nlinarith [abs_nonneg (1 - s)]
    nlinarith
  · rw [sub_zero, abs_mul, abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ hs0]
    nlinarith [hv j hj, mul_nonneg hn0 hρ]

/-- Perturbation of the eigenframe in diagonal coordinates. -/
theorem perturb (n : ℕ) {τ ρ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1 / 8) (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (X : ℝ) (ε : Fin n → Bool) (r : Fin n → ℝ) (M : Mat n ℝ), 0 < X →
      Roots (1 / 8) X r → Mᵀ = M → Bd (δ * X) (M - diagonal fun i => sgn ε i * r i) →
      ∃ g r', Frame (diagonal (sgn ε)) M g ε r' ∧ Bd ρ (g - 1) ∧ ∀ i, |r' i - r i| ≤ τ * X := by
  obtain ⟨δ₀, hδ₀, hdet⟩ := exists_det_pos n
  set ρ' := min (1 / 2) (ρ / 2) / (n + 1) with hρ'def
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hρ'0 : 0 < ρ' := by positivity
  have hρ'1 : (n + 1) * ρ' ≤ 1 / 2 := by
    rw [hρ'def, mul_div_cancel₀ _ hn1.ne']; exact min_le_left _ _
  have hρ'2 : (n + 1) * ρ' ≤ ρ / 2 := by
    rw [hρ'def, mul_div_cancel₀ _ hn1.ne']; exact min_le_right _ _
  set δ := min (δ₀ * τ) (ρ' / (4 * (n + 1))) with hδdef
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun X ε r M hX hr hM hbd => ?_⟩
  set S := diagonal (sgn ε) with hS
  set Δ := S * (M - diagonal fun i => sgn ε i * r i) with hΔdef
  have hΔ : Bd (δ * X) Δ := by
    simpa using bd_diag_mul (fun i => (abs_sgn ε i).le) hbd
  have hT : diagonal r + Δ = S * M := by
    rw [hΔdef, Matrix.mul_sub, hS, diagonal_mul_diagonal]
    simp only [← mul_assoc, sgn_mul_self, one_mul, add_sub_cancel]
  have hsep : ∀ i j, i < j → r i + 2 * (τ * X) < r j := fun i j h => by
    have := mul_le_mul_of_nonneg_left (yr_gap h) hX.le
    nlinarith [(abs_le.1 (hr i)).2, (abs_le.1 (hr j)).1]
  obtain ⟨r', hr'⟩ := exists_eig_near hdet (mul_pos hτ hX) hsep hΔ (by
    rw [show 1 / (τ * X) * (δ * X) = δ / τ by field_simp, div_le_iff₀ hτ]
    exact min_le_left _ _)
  have hsm : n * (δ * X) / (X / 4) ≤ ρ' := by
    rw [show n * (δ * X) / (X / 4) = 4 * n * δ by field_simp]
    have : δ * (4 * (n + 1)) ≤ ρ' := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  have hvec : ∀ i, ∃ w : Fin n → ℝ, (S * M) *ᵥ w = r' i • w ∧ bf S w w = sgn ε i ∧
      ∀ j, |w j - (1 : Mat n ℝ) j i| ≤ ρ := fun i => by
    obtain ⟨v, hv, hvi, hvj⟩ := exists_vec_near (g := X / 4) (i := i) (by positivity)
      (by positivity) hΔ (fun j hj => by
        have a := hr.sep hX.le (by norm_num) hj.symm
        have b := abs_sub_le (r i) (r' i) (r j)
        rw [abs_sub_comm (r i) (r' i)] at b
        nlinarith [(hr' i).1]) (hr' i).2 (by nlinarith)
    obtain ⟨c, hc, hcj⟩ := rescale_near (ε := ε) hρ'0.le (by nlinarith) hvi
      fun j hj => (hvj j hj).trans hsm
    exact ⟨c • v, by rw [← hT, mulVec_smul, hv, smul_comm], hc, fun j => by linarith [hcj j]⟩
  choose w hw1 hw2 hw3 using hvec
  have hinj : Function.Injective r' := fun i j e => by
    by_contra hij
    rcases lt_or_gt_of_ne hij with l | l
    · nlinarith [hsep i j l, (abs_le.1 (hr' i).1).2, (abs_le.1 (hr' j).1).1]
    · nlinarith [hsep j i l, (abs_le.1 (hr' j).1).2, (abs_le.1 (hr' i).1).1]
  refine ⟨Matrix.of fun j i => w i j, r', frame_of_eig (T := S * M) (diagonal_transpose _) hM
    (by rw [← Matrix.mul_assoc, hS, sgn_mul_sgn, Matrix.one_mul]) hinj hw1 hw2,
    fun j i => hw3 i j, fun i => (hr' i).1⟩

end
end Inputs.BB
