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

public import Fried.Contracts

/-! Basic facts on the spectral radius of nonnegative matrices. -/

@[expose] public section

namespace Fried.Core

open Finset

/-- Every complex eigenvalue of a nonnegative matrix is bounded by the eigenvalue of a
positive eigenvector. -/
lemma spec_bound {V : Type} [Fintype V] (M : Matrix V V ℝ) (hM : ∀ u t, 0 ≤ M u t) (ρ : ℝ)
    (w : V → ℝ) (hw : ∀ u, 0 < w u) (hMw : M.mulVec w = ρ • w) (z : ℂ) (y : V → ℂ) (hy : y ≠ 0)
    (hMy : (M.map fun x : ℝ => (x : ℂ)).mulVec y = z • y) : ‖z‖ ≤ ρ := by
  obtain ⟨u0, hu0⟩ := Function.ne_iff.1 hy
  obtain ⟨u, -, hu⟩ := exists_max_image univ (fun u => ‖y u‖ / w u) ⟨u0, mem_univ _⟩
  set r := ‖y u‖ / w u with hr
  have hr0 : 0 < r := lt_of_lt_of_le (div_pos (norm_pos_iff.2 hu0) (hw u0)) (hu u0 (mem_univ _))
  have h1 : ‖z‖ * ‖y u‖ ≤ r * (ρ * w u) := by
    have e1 : z * y u = ∑ t, (M u t : ℂ) * y t := (congrFun hMy u).symm
    have e2 : ρ * w u = ∑ t, M u t * w t := (congrFun hMw u).symm
    rw [← norm_mul, e1, e2, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hM u t), mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hw t)).1 (hu t (mem_univ _))) (hM u t)
  have : r * (ρ * w u) = ρ * ‖y u‖ := by rw [hr]; field_simp [(hw u).ne']
  rw [this] at h1
  exact le_of_mul_le_mul_right h1 ((div_pos_iff_of_pos_right (hw u)).1 hr0)

/-- The spectral radius is unique. -/
theorem isSpectralRadius_le {V : Type} [Fintype V] {M : Matrix V V ℝ} {ρ σ : ℝ}
    (h : IsSpectralRadius M ρ) (h' : IsSpectralRadius M σ) : ρ ≤ σ := by
  obtain ⟨w, hw, hM⟩ := h.1
  have := h'.2 ρ (fun i => (w i : ℂ)) (fun e => hw (funext fun i => by
    simpa using congrFun e i)) (by
    funext i
    have := congrFun hM i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this ⊢
    simp only [Matrix.map_apply]
    exact_mod_cast this)
  rw [Complex.norm_real, Real.norm_eq_abs] at this
  exact (le_abs_self ρ).trans this

theorem isSpectralRadius_unique {V : Type} [Fintype V] {M : Matrix V V ℝ} {ρ σ : ℝ}
    (h : IsSpectralRadius M ρ) (h' : IsSpectralRadius M σ) : ρ = σ :=
  le_antisymm (isSpectralRadius_le h h') (isSpectralRadius_le h' h)

theorem perronBasic : Fried.Contract.PerronBasic := by
  intro V _ M ρ w hM hw hMw hV
  refine ⟨⟨w, fun e => ?_, hMw⟩, spec_bound M hM ρ w hw hMw⟩
  obtain ⟨i⟩ := hV
  have := hw i
  rw [e] at this
  exact lt_irrefl _ this

end Fried.Core
