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

public import Fried.Core.Perron
public import Fried.Core.Converse

/-! Further Perron–Frobenius facts for primitive matrices: simplicity of the Perron eigenvalue,
strict dominance, left eigenvectors, and eigenvectors with entries in `ℚ(ρ)`. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Core

open Finset Matrix Polynomial IntermediateField

section Real

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- For a positive matrix, the eigenspace of the Perron eigenvalue is a line. -/
theorem pos_eigen_unique {P : Matrix V V ℝ} (hP : ∀ i j, 0 < P i j) {ρ : ℝ}
    {w : V → ℝ} (hw : ∀ i, 0 < w i) (hPw : P *ᵥ w = ρ • w) {v : V → ℝ} (hv : P *ᵥ v = ρ • v) :
    ∃ c : ℝ, v = c • w := by
  rcases isEmpty_or_nonempty V with h | h
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨i, -, hi⟩ := exists_min_image univ (fun i => v i / w i) univ_nonempty
  set c := v i / w i
  refine ⟨c, ?_⟩
  let d := v - c • w
  have hd : ∀ j, 0 ≤ d j := fun j => sub_nonneg.2 ((le_div_iff₀ (hw j)).1 (hi j (mem_univ _)))
  have hdi : d i = 0 := by simp [d, c, (hw i).ne']
  have hPd : P *ᵥ d = ρ • d := by simp only [d, mulVec_sub, mulVec_smul, hv, hPw, smul_sub, smul_comm c]
  have h0 : ∑ j, P i j * d j = 0 := by
    change (P *ᵥ d) i = 0
    rw [hPd]; simp [hdi]
  rw [sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hP i j).le (hd j)] at h0
  funext j
  exact sub_eq_zero.1 ((mul_eq_zero.1 (h0 j (mem_univ _))).resolve_left (hP i j).ne')

omit [DecidableEq V] in
/-- For a positive matrix, every eigenvalue of maximal modulus equals the Perron eigenvalue. -/
theorem pos_eigen_strict {P : Matrix V V ℝ} (hP : ∀ i j, 0 < P i j) {ρ : ℝ} (hρ : 0 < ρ)
    {w : V → ℝ} (hw : ∀ i, 0 < w i) (hPw : P *ᵥ w = ρ • w) {z : ℂ} {y : V → ℂ} (hy : y ≠ 0)
    (hPy : (P.map fun x : ℝ => (x : ℂ)) *ᵥ y = z • y) (hz : ‖z‖ = ρ) :
    z = ρ ∧ ∃ c : ℂ, y = fun i => c * w i := by
  obtain ⟨u0, hu0⟩ := Function.ne_iff.1 hy
  obtain ⟨u, -, hu⟩ := exists_max_image univ (fun u => ‖y u‖ / w u) ⟨u0, mem_univ _⟩
  have hle : ∀ t, ‖y t‖ ≤ ‖y u‖ / w u * w t := fun t => (div_le_iff₀ (hw t)).1 (hu t (mem_univ _))
  have hr0 : 0 < ‖y u‖ / w u := lt_of_lt_of_le (div_pos (norm_pos_iff.2 hu0) (hw u0)) (hu u0 (mem_univ _))
  have hyu : 0 < ‖y u‖ := (div_pos_iff_of_pos_right (hw u)).1 hr0
  have e1 : ∀ i, z * y i = ∑ t, (P i t : ℂ) * y t := fun i => (congrFun hPy i).symm
  have e2 : ∀ i, ρ * w i = ∑ t, P i t * w t := fun i => (congrFun hPw i).symm
  -- rotate so that `z * y u` is positive real
  set c : ℂ := z * y u / (ρ * w u) with hc
  have hcn : ‖c‖ = ‖y u‖ / w u := by
    rw [hc, norm_div, norm_mul, norm_mul, hz, norm_ofReal_of_pos hρ, norm_ofReal_of_pos (hw u)]
    field_simp
  have hc0 : c ≠ 0 := norm_pos_iff.1 (hcn ▸ hr0)
  let y' : V → ℂ := fun t => y t / c
  have hy' : ∀ t, ‖y' t‖ ≤ w t := fun t => by
    simp only [y', norm_div, hcn]; rw [div_le_iff₀ hr0, mul_comm]; exact hle t
  have hsum : ∑ t, (P u t : ℂ) * y' t = ρ * w u := by
    simp only [y', mul_div_assoc', ← sum_div, ← e1, hc]
    have : y u ≠ 0 := norm_pos_iff.1 hyu
    have : z ≠ 0 := norm_pos_iff.1 (hz ▸ hρ)
    field_simp
  have hre : ∑ t, P u t * (w t - (y' t).re) = 0 := by
    have := congrArg Complex.re hsum
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero] at this
    simp only [mul_sub, sum_sub_distrib, this, ← e2, sub_self]
  have hnn : ∀ t, 0 ≤ w t - (y' t).re := fun t => sub_nonneg.2 ((Complex.re_le_norm _).trans (hy' t))
  rw [sum_eq_zero_iff_of_nonneg fun t _ => mul_nonneg (hP u t).le (hnn t)] at hre
  have hall : ∀ t, y t = c * w t := fun t => by
    have h1 : (y' t).re = w t :=
      (sub_eq_zero.1 ((mul_eq_zero.1 (hre t (mem_univ _))).resolve_left (hP u t).ne')).symm
    have h2 : y' t = w t := by
      refine Complex.ext (by simpa using h1) ?_
      have h3 := hy' t
      have h4 : Complex.normSq (y' t) ≤ w t ^ 2 := by
        rw [Complex.normSq_eq_norm_sq]; gcongr
      rw [Complex.normSq_apply, h1] at h4
      simp only [Complex.ofReal_im]
      nlinarith [mul_self_nonneg (y' t).im]
    rw [← h2]; simp only [y']; field_simp
  refine ⟨?_, c, funext hall⟩
  have := e1 u
  simp only [hall] at this
  have h5 : ∑ t, (P u t : ℂ) * (c * w t) = ρ * (c * w u) := by
    have := congrArg (fun x : ℝ => (x : ℂ)) (e2 u)
    push_cast at this
    rw [mul_left_comm, this, mul_sum]
    exact sum_congr rfl fun t _ => by ring
  rw [h5] at this
  exact mul_right_cancel₀ (mul_ne_zero hc0 (by exact_mod_cast (hw u).ne')) this

theorem pow_mulVec_of_eigen {K : Type} [Field K] {M : Matrix V V K} {z : K} {y : V → K}
    (h : M *ᵥ y = z • y) (n : ℕ) : (M ^ n) *ᵥ y = z ^ n • y := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']

variable {M : Matrix V V ℝ} {k : ℕ} {ρ : ℝ} {w : V → ℝ}

/-- Simplicity of the Perron eigenvalue of a primitive matrix. -/
theorem perron_eigen_unique (hk : ∀ i j, 0 < (M ^ k) i j)
    (hw : ∀ i, 0 < w i) (hMw : M *ᵥ w = ρ • w) {v : V → ℝ} (hv : M *ᵥ v = ρ • v) :
    ∃ c : ℝ, v = c • w :=
  pos_eigen_unique hk hw (pow_mulVec_of_eigen hMw k) (pow_mulVec_of_eigen hv k)

/-- Strict dominance for a primitive matrix. -/
theorem perron_strict (hM : ∀ i j, 0 ≤ M i j) (hk : ∀ i j, 0 < (M ^ k) i j) (hρ : 0 < ρ)
    (hw : ∀ i, 0 < w i) (hMw : M *ᵥ w = ρ • w) {z : ℂ} {y : V → ℂ} (hy : y ≠ 0)
    (hMy : (M.map fun x : ℝ => (x : ℂ)) *ᵥ y = z • y) (hne : z ≠ ρ) : ‖z‖ < ρ := by
  refine lt_of_le_of_ne (spec_bound M hM ρ w hw hMw z y hy hMy) fun hz => hne ?_
  have hmap : ((M ^ k).map fun x : ℝ => (x : ℂ)) = (M.map fun x : ℝ => (x : ℂ)) ^ k :=
    Matrix.map_pow M Complex.ofRealHom k
  obtain ⟨-, c, rfl⟩ := pos_eigen_strict hk (pow_pos hρ k) hw (pow_mulVec_of_eigen hMw k) hy
    (hmap ▸ pow_mulVec_of_eigen hMy k) (by rw [norm_pow, hz])
  obtain ⟨u, hu⟩ := Function.ne_iff.1 hy
  have h1 := congrFun hMy u
  have h2 : ρ * w u = ∑ t, M u t * w t := (congrFun hMw u).symm
  have h3 : ((M.map fun x : ℝ => (x : ℂ)) *ᵥ fun i => c * w i) u = ρ * (c * w u) := by
    have := congrArg (fun x : ℝ => (x : ℂ)) h2
    push_cast at this
    rw [mul_left_comm, this, mul_sum]
    exact sum_congr rfl fun t _ => by simp; ring
  rw [h3] at h1
  exact (mul_right_cancel₀ hu h1).symm

/-- A left Perron eigenvector has the same eigenvalue as the right one. -/
theorem left_eigen_eq [Nonempty V] {σ : ℝ} {l : V → ℝ} (hw : ∀ i, 0 < w i)
    (hMw : M *ᵥ w = ρ • w) (hl : ∀ i, 0 < l i) (hlM : l ᵥ* M = σ • l) : σ = ρ := by
  have hpos : 0 < l ⬝ᵥ w := sum_pos (fun i _ => mul_pos (hl i) (hw i)) univ_nonempty
  have := dotProduct_mulVec l M w
  rw [hMw, hlM, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at this
  exact (mul_right_cancel₀ hpos.ne' this).symm

end Real

/-- An eigenvector of a natural matrix for the eigenvalue `ρ` can be chosen in `ℚ(ρ)`. -/
theorem exists_eigen_adjoin {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℕ) {ρ : ℝ}
    (h : ∃ y : V → ℝ, y ≠ 0 ∧ castM ℝ M *ᵥ y = ρ • y) :
    ∃ y : V → ℚ⟮ρ⟯, y ≠ 0 ∧ castM ℚ⟮ρ⟯ M *ᵥ y = AdjoinSimple.gen ℚ ρ • y := by
  rw [exists_eigen_castM_iff] at h ⊢
  apply (ℚ⟮ρ⟯).val.toRingHom.injective
  rw [map_zero]
  exact (aeval_algHom_apply ((ℚ⟮ρ⟯).val.restrictScalars ℤ) _ _).symm.trans h

/-- The spectral radius of a primitive natural matrix of size `n` has degree at most `n`. -/
theorem degree_le_of_hasPFMatrix {ρ : ℝ} {n : ℕ} (h : HasPFMatrix ρ n) : degree ρ ≤ n := by
  obtain ⟨M, -, -, ⟨y, hy, hM⟩, -⟩ := h
  have hint := isIntegral_of_eigen M hy hM
  have hd : minpoly ℤ ρ ∣ charpolyZ M :=
    minpoly.isIntegrallyClosed_dvd hint ((exists_eigen_castM_iff M ρ).1 ⟨y, hy, hM⟩)
  rw [degree, minpoly_rat_eq hint, (minpoly.monic hint).natDegree_map]
  refine (natDegree_le_of_dvd hd (charpoly_monic _).ne_zero).trans ?_
  simp [charpolyZ]

end Fried.Core
