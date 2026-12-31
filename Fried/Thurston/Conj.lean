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

public import Fried.Algebra

/-! Thurston words have determinant one, and a hyperbolic one is conjugate in `SL(2, ℝ)`
to `±diag(ρ, 1/ρ)`. -/

@[expose] public section

namespace Fried.Thurston

open Matrix

/-- The matrix of one letter of a Thurston word. -/
noncomputable def letter (r : ℝ) (b : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  if b then !![1, r; 0, 1] else !![1, 0; -r, 1]

theorem thurstonWord_nil (r : ℝ) : thurstonWord r [] = 1 := rfl

theorem thurstonWord_cons (r : ℝ) (b : Bool) (w : List Bool) :
    thurstonWord r (b :: w) = letter r b * thurstonWord r w := rfl

theorem det_letter (r : ℝ) (b : Bool) : (letter r b).det = 1 := by
  cases b <;> simp [letter, det_fin_two_of]

theorem det_thurstonWord (r : ℝ) (w : List Bool) : (thurstonWord r w).det = 1 := by
  induction w with
  | nil => simp [thurstonWord_nil]
  | cons b w ih => rw [thurstonWord_cons, det_mul, det_letter, ih, one_mul]

/-- A matrix of determinant one with an eigenvector for `s`, `|s| > 1`, is conjugate in
`SL(2, ℝ)` to `diag(s, 1/s)`. -/
theorem exists_conj_diag (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det = 1) (s : ℝ)
    (hs : 1 < |s|) (u : Fin 2 → ℝ) (hu : u ≠ 0) (hMu : M *ᵥ u = s • u) :
    ∃ G : Matrix (Fin 2) (Fin 2) ℝ, G.det = 1 ∧ G * M = !![s, 0; 0, s⁻¹] * G := by
  rw [det_fin_two] at hM
  have h0 : M 0 0 * u 0 + M 0 1 * u 1 = s * u 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun hMu 0
  have h1 : M 1 0 * u 0 + M 1 1 * u 1 = s * u 1 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun hMu 1
  have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext fun i => by fin_cases i <;> simp [h.1, h.2])
  have hch : s ^ 2 - (M 0 0 + M 1 1) * s + 1 = 0 := by
    rcases hne with h | h
    · apply mul_right_cancel₀ h
      linear_combination (M 1 1 - s) * h0 - M 0 1 * h1 - u 0 * hM
    · apply mul_right_cancel₀ h
      linear_combination (M 0 0 - s) * h1 - M 1 0 * h0 - u 1 * hM
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hss : s ^ 2 ≠ 1 := by
    intro h
    have : |s| ^ 2 = 1 := by rw [sq_abs, h]
    nlinarith
  have ht : s⁻¹ = M 0 0 + M 1 1 - s := by
    field_simp
    linear_combination hch
  have hst' : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0
  generalize s⁻¹ = t at *
  have hst : s - t ≠ 0 := by
    intro h
    apply hss
    linear_combination s * h + hst'
  -- left eigenvectors
  have key : ∀ (p q x y : ℝ), p * M 0 0 + q * M 1 0 = s * p → p * M 0 1 + q * M 1 1 = s * q →
      x * M 0 0 + y * M 1 0 = t * x → x * M 0 1 + y * M 1 1 = t * y → p * y - q * x ≠ 0 →
      ∃ G : Matrix (Fin 2) (Fin 2) ℝ, G.det = 1 ∧ G * M = !![s, 0; 0, t] * G := by
    intro p q x y e1 e2 e3 e4 hd
    refine ⟨!![p, q; x / (p * y - q * x), y / (p * y - q * x)], ?_, ?_⟩
    · rw [det_fin_two_of]; field_simp
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination e1
      · linear_combination e2
      · linear_combination e3 / (p * y - q * x)
      · linear_combination e4 / (p * y - q * x)
  -- candidate rows
  have hprod : (M 0 0 - t) * (M 1 1 - t) = M 0 1 * M 1 0 := by
    rw [ht]; linear_combination hch + hM
  by_cases hb : M 0 1 ≠ 0
  · refine key (M 0 0 - t) (M 0 1) (M 0 0 - s) (M 0 1) ?_ ?_ ?_ ?_ ?_
    · rw [ht]; linear_combination -hch - hM
    · rw [ht]; ring
    · rw [ht]; linear_combination -hch - hM
    · linear_combination (-M 0 1) * ht
    · convert mul_ne_zero hb hst using 1; ring
  by_cases hc : M 1 0 ≠ 0
  · refine key (M 1 0) (M 1 1 - t) (M 1 0) (M 1 1 - s) ?_ ?_ ?_ ?_ ?_
    · rw [ht]; ring
    · rw [ht]; linear_combination -hch - hM
    · linear_combination (-M 1 0) * ht
    · rw [ht]; linear_combination -hch - hM
    · convert mul_ne_zero hc (neg_ne_zero.2 hst) using 1; ring
  push Not at hb hc
  rw [hb, hc] at hprod
  have hprod' : (M 0 0 - t) * (M 1 1 - t) = 0 := by linear_combination hprod
  rcases mul_eq_zero.1 hprod' with h | h
  · refine key 0 1 1 0 ?_ ?_ ?_ ?_ (by norm_num)
    · rw [hc]; ring
    · linear_combination -h - ht
    · linear_combination h
    · rw [hb]; ring
  · refine key 1 0 0 1 ?_ ?_ ?_ ?_ (by norm_num)
    · linear_combination -h - ht
    · rw [hb]; ring
    · rw [hc]; ring
    · linear_combination h

/-- The conjugating matrix and its inverse intertwine `M` with `±diag(ρ, 1/ρ)`. -/
theorem exists_conj_thurstonWord {r ρ s : ℝ} {w : List Bool} (hρ : 1 < ρ)
    (hs : s = ρ ∨ s = -ρ) {u : Fin 2 → ℝ} (hu : u ≠ 0)
    (hMu : (thurstonWord r w) *ᵥ u = s • u) :
    ∃ (G H : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧ G.det = 1 ∧
      G * H = 1 ∧ H * G = 1 ∧ G * thurstonWord r w * H = ε • !![ρ, 0; 0, ρ⁻¹] := by
  have habs : 1 < |s| := by
    rcases hs with rfl | rfl
    · rwa [abs_of_pos (by linarith)]
    · rwa [abs_neg, abs_of_pos (by linarith)]
  obtain ⟨G, hG, hGM⟩ := exists_conj_diag _ (det_thurstonWord r w) s habs u hu hMu
  have hGH : G * G.adjugate = 1 := by rw [mul_adjugate, hG, one_smul]
  have hHG : G.adjugate * G = 1 := by rw [adjugate_mul, hG, one_smul]
  have hconj : G * thurstonWord r w * G.adjugate = !![s, 0; 0, s⁻¹] := by
    rw [hGM, mul_assoc, hGH, mul_one]
  rcases hs with rfl | rfl
  · exact ⟨G, G.adjugate, 1, Or.inl rfl, hG, hGH, hHG, by rw [hconj, one_smul]⟩
  · refine ⟨G, G.adjugate, -1, Or.inr rfl, hG, hGH, hHG, ?_⟩
    rw [hconj]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

end Fried.Thurston
