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

public import QuaternionKernel.Hyperbolic.Coords

/-!
# Cartan decomposition, two-point homogeneity and geodesics
-/

@[expose] public section

namespace QuaternionKernel.Hyperbolic

open RCLike Real
open scoped ComplexConjugate

noncomputable section

variable {𝕜 : Type} [RCLike 𝕜]

/-- The unitary matrix `[[x, -conj y], [y, conj x]]`. -/
def rot (x y : 𝕜) (h : normSq x + normSq y = 1) : SL2 𝕜 :=
  mk2 x (-conj y) y (conj x) (by
    rw [neg_mul, sub_neg_eq_add, mul_comm (conj y), mul_conj, mul_conj, ← ofReal_pow,
      ← ofReal_pow, ← ofReal_add, ← normSq_eq_def', ← normSq_eq_def', h, ofReal_one])

theorem isK_rot (x y : 𝕜) (h : normSq x + normSq y = 1) : IsK (rot x y h) :=
  isK_of_rows (by simpa [rowA, rot] using h) (by simpa [rowC, rot, add_comm] using h)

theorem isK_weyl : IsK (weyl : SL2 𝕜) := isK_of_rows (by simp [rowA, weyl]) (by simp [rowC, weyl])

theorem rot_rows (x y : 𝕜) (h : normSq x + normSq y = 1) (s : ℝ) :
    rowA (rot x y h * transl s) = normSq x * exp s + normSq y * exp (-s) ∧
    rowC (rot x y h * transl s) = normSq y * exp s + normSq x * exp (-s) ∧
    rowB (rot x y h * transl s) = x * conj y * ((exp s - exp (-s) : ℝ) : 𝕜) := by
  rw [rowA_mul, rowC_mul, rowB_mul]
  simp only [rot, mk2_00, mk2_01, mk2_10, mk2_11, rowA_transl, rowC_transl, rowB_transl,
    normSq_neg, normSq_conj, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_zero,
    map_zero, add_zero, ofReal_sub]
  refine ⟨trivial, trivial, by ring⟩

theorem exp_disp_add (g : SL2 𝕜) : exp (disp g) + exp (-disp g) = rowA g + rowC g := by
  have := cosh_disp g
  rw [cosh_eq, frob] at this; linarith

/-- Every point is `k • transl r • o` with `k` fixing `o`. -/
theorem exists_isK_transl (g : SL2 𝕜) :
    ∃ k : SL2 𝕜, IsK k ∧ hdist (k * transl (disp g)) g = 0 := by
  have hsum := exp_disp_add g
  have hdet := rowA_mul_rowC g
  have hprod : exp (disp g) * exp (-disp g) = 1 := by rw [← exp_add]; simp
  have hr := disp_nonneg g
  set r := disp g
  set l := exp r with hl
  set m := exp (-r) with hm
  by_cases hB : rowB g = 0
  · rw [hB, normSq_zero, add_zero] at hdet
    have hfac : (rowA g - l) * (rowA g - m) = 0 := by
      linear_combination (-rowA g) * hsum - hdet + hprod
    rcases mul_eq_zero.1 hfac with h | h
    · refine ⟨1, isK_one, hdist_eq_zero_of_rows ?_ ?_ ?_⟩ <;> simp only [one_mul, rowA_transl,
        rowC_transl, rowB_transl, ← hl, ← hm, hB]
      · linarith
      · linarith
    · refine ⟨weyl, isK_weyl, hdist_eq_zero_of_rows ?_ ?_ ?_⟩
      · rw [rowA_mul]; simp [weyl, ← hm]; linarith
      · rw [rowC_mul]; simp [weyl, ← hl]; linarith
      · rw [rowB_mul]; simp [weyl, hB]
  · have hBpos : 0 < normSq (rowB g) := normSq_pos.2 hB
    have hlm : m < l := by
      have hne : r ≠ 0 := by
        intro h0
        have hl1 : l = 1 := by rw [hl, h0, exp_zero]
        have hm1 : m = 1 := by rw [hm, h0, neg_zero, exp_zero]
        rw [hl1, hm1] at hsum
        have hC1 : rowC g = 2 - rowA g := by linarith
        rw [hC1] at hdet
        nlinarith [sq_nonneg (rowA g - 1)]
      rw [hl, hm, exp_lt_exp]; have := lt_of_le_of_ne hr (Ne.symm hne); linarith
    have hBB : normSq (rowB g) = (l - rowA g) * (rowA g - m) := by
      linear_combination -hdet - rowA g * hsum + hprod
    have hC : rowC g = l + m - rowA g := by linarith
    have hA1 : 0 < l - rowA g := by
      by_contra hneg
      rw [not_lt] at hneg
      nlinarith
    set n := √((l - rowA g) * (l - m)) with hn
    have hq : 0 < (l - rowA g) * (l - m) := mul_pos hA1 (sub_pos.2 hlm)
    have hnpos : 0 < n := sqrt_pos.2 hq
    have hn2 : n ^ 2 = (l - rowA g) * (l - m) := sq_sqrt hq.le
    have hns : ∀ t : ℝ, normSq ((t : ℝ) : 𝕜) = t ^ 2 := fun t => by
      rw [normSq_eq_def', norm_ofReal, sq_abs]
    set x : 𝕜 := rowB g * ((n⁻¹ : ℝ) : 𝕜) with hx
    set y : 𝕜 := (((l - rowA g) * n⁻¹ : ℝ) : 𝕜) with hy
    have hlm' : l - m ≠ 0 := (sub_pos.2 hlm).ne'
    have hA1' := hA1.ne'
    have hx2 : normSq x = (rowA g - m) / (l - m) := by
      rw [hx, normSq_mul, hns, hBB, inv_pow, hn2]; field_simp
    have hy2 : normSq y = (l - rowA g) / (l - m) := by
      rw [hy, hns, mul_pow, inv_pow, hn2]; field_simp
    have hxy : normSq x + normSq y = 1 := by rw [hx2, hy2]; field_simp; ring
    obtain ⟨e1, e2, e3⟩ := rot_rows x y hxy r
    rw [← hl, ← hm] at e1 e2 e3
    refine ⟨rot x y hxy, isK_rot _ _ _, hdist_eq_zero_of_rows ?_ ?_ ?_⟩
    · rw [e1, hx2, hy2]; field_simp; ring
    · rw [e2, hx2, hy2, hC]; field_simp; ring
    · rw [e3, hx, hy, conj_ofReal, mul_assoc, mul_assoc, ← ofReal_mul, ← ofReal_mul]
      have : n⁻¹ * ((l - rowA g) * n⁻¹ * (l - m)) = 1 := by
        rw [show n⁻¹ * ((l - rowA g) * n⁻¹ * (l - m)) = (l - rowA g) * (l - m) / n ^ 2 by
          field_simp, hn2, div_self hq.ne']
      rw [this]; simp

/-- Cartan decomposition `g = k₁ transl (disp g) k₂`. -/
theorem cartan (g : SL2 𝕜) : ∃ k₁ k₂ : SL2 𝕜, IsK k₁ ∧ IsK k₂ ∧ g = k₁ * transl (disp g) * k₂ := by
  obtain ⟨k, hk, h⟩ := exists_isK_transl g
  exact ⟨k, _, hk, hdist_eq_zero_iff.1 h, (mul_inv_cancel_left _ _).symm⟩

/-- The stabilizer of `o` acts transitively on spheres around `o`. -/
theorem exists_isK_of_disp_eq {g h : SL2 𝕜} (H : disp g = disp h) :
    ∃ k : SL2 𝕜, IsK k ∧ hdist (k * g) h = 0 := by
  obtain ⟨k₁, h1, e1⟩ := exists_isK_transl g
  obtain ⟨k₂, h2, e2⟩ := exists_isK_transl h
  refine ⟨k₂ * k₁⁻¹, h2.mul h1.inv, ?_⟩
  have e3 : hdist (k₂ * transl (disp g)) (k₂ * k₁⁻¹ * g) = 0 := by
    have := (hdist_mul_left (k₂ * k₁⁻¹) _ _).trans e1
    rwa [show k₂ * k₁⁻¹ * (k₁ * transl (disp g)) = k₂ * transl (disp g) by
      simp only [mul_assoc, inv_mul_cancel_left]] at this
  rw [← hdist_congr_left e3, H]
  exact e2

/-- Two-point homogeneity. -/
theorem exists_mul_of_hdist_eq {a b c d : SL2 𝕜} (H : hdist a b = hdist c d) :
    ∃ g : SL2 𝕜, hdist (g * a) c = 0 ∧ hdist (g * b) d = 0 := by
  obtain ⟨k, hk, e⟩ := exists_isK_of_disp_eq H
  refine ⟨c * k * a⁻¹, ?_, ?_⟩
  · rw [inv_mul_cancel_right, hdist_comm, hdist, inv_mul_cancel_left, disp_eq_zero_iff]; exact hk
  · have := (hdist_mul_left c _ _).trans e
    rwa [mul_inv_cancel_left, show c * (k * (a⁻¹ * b)) = c * k * a⁻¹ * b by
      simp only [mul_assoc]] at this

/-- A geodesic from `a • o` through `b • o`. -/
theorem exists_geodesic (a b : SL2 𝕜) :
    ∃ γ : ℝ → SL2 𝕜, (∀ s t, hdist (γ s) (γ t) = |t - s|) ∧ hdist (γ 0) a = 0 ∧
      hdist (γ (hdist a b)) b = 0 := by
  obtain ⟨k, hk, e⟩ := exists_isK_transl (a⁻¹ * b)
  refine ⟨fun s => a * k * transl s, fun s t => by simp, ?_, ?_⟩
  · simp only [transl_zero, mul_one]
    rw [hdist_comm, hdist, inv_mul_cancel_left, disp_eq_zero_iff]; exact hk
  · simp only
    have := (hdist_mul_left a _ _).trans e
    rwa [mul_inv_cancel_left, ← mul_assoc] at this

/-- A point on the segment from `a` to `b` at distance `s` from `a`. -/
theorem exists_between (a b : SL2 𝕜) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ hdist a b) :
    ∃ c : SL2 𝕜, hdist a c = s ∧ hdist c b = hdist a b - s := by
  obtain ⟨γ, hγ, h0, h1⟩ := exists_geodesic a b
  refine ⟨γ s, ?_, ?_⟩
  · rw [← hdist_congr_left h0, hγ, sub_zero, abs_of_nonneg hs]
  · rw [← hdist_congr_right h1, hγ, abs_of_nonneg (sub_nonneg.2 hs')]

/-- The projection of `b` to the sphere of radius `r` around `a`. -/
theorem exists_on_sphere (a b : SL2 𝕜) {r : ℝ} (hr : 0 ≤ r) :
    ∃ c : SL2 𝕜, hdist a c = r ∧ hdist c b = |hdist a b - r| := by
  obtain ⟨γ, hγ, h0, h1⟩ := exists_geodesic a b
  refine ⟨γ r, ?_, ?_⟩
  · rw [← hdist_congr_left h0, hγ, sub_zero, abs_of_nonneg hr]
  · rw [← hdist_congr_right h1, hγ]

/-- A chain of `n` steps of length `hdist a b / n` from `a` to `b`. -/
theorem exists_chain (a b : SL2 𝕜) {n : ℕ} (hn : 0 < n) :
    ∃ c : ℕ → SL2 𝕜, c 0 = a ∧ c n = b ∧ ∀ i < n, hdist (c i) (c (i + 1)) = hdist a b / n := by
  classical
  obtain ⟨γ, hγ, h0, h1⟩ := exists_geodesic a b
  have hn' : (n : ℝ) ≠ 0 := by positivity
  let f : ℕ → ℝ := fun i => i * (hdist a b / n)
  have hf0 : hdist (γ (f 0)) a = 0 := by simpa [f] using h0
  have hfn : hdist (γ (f n)) b = 0 := by
    have : f n = hdist a b := by simp only [f]; field_simp
    rwa [this]
  refine ⟨fun i => if i = 0 then a else if i = n then b else γ (f i), by simp,
    by simp [hn.ne'], fun i _ => ?_⟩
  have key : ∀ i, hdist (γ (f i)) (if i = 0 then a else if i = n then b else γ (f i)) = 0 := by
    intro i
    split_ifs with e e
    · rwa [e]
    · rwa [e]
    · simp
  simp only
  rw [← hdist_congr_left (key i), ← hdist_congr_right (key (i + 1)), hγ]
  have : f (i + 1) - f i = hdist a b / n := by simp only [f]; push_cast; ring
  rw [this, abs_of_nonneg (div_nonneg (hdist_nonneg a b) n.cast_nonneg)]

end

end QuaternionKernel.Hyperbolic
