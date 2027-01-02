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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import Mathlib

@[expose] public section

set_option linter.all false

/-!
# Consequences of Dirichlet's unit theorem for differences of logarithms
-/

set_option linter.unusedSectionVars false

namespace GapTheory.QF.Squares

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem InfinitePlace

variable {L : Type} [Field L] [NumberField L]

/-- Weighted logarithm. -/
noncomputable def wlog (W : InfinitePlace L) (x : L) : ℝ := W.mult * Real.log (W x)

theorem wlog_mul (W : InfinitePlace L) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    wlog W (x * y) = wlog W x + wlog W y := by
  rw [wlog, wlog, wlog, map_mul, Real.log_mul (pos_iff.2 hx).ne' (pos_iff.2 hy).ne']; ring

theorem mult_pos' (W : InfinitePlace L) : (0 : ℝ) < W.mult := by exact_mod_cast mult_pos

open scoped Classical in
/-- The coordinate of `W` as a functional on the log space. -/
noncomputable def coord (W : InfinitePlace L) : logSpace L →ₗ[ℝ] ℝ :=
  if h : W ≠ w₀ then LinearMap.proj (⟨W, h⟩ : {w : InfinitePlace L // w ≠ w₀})
  else -∑ w : {w : InfinitePlace L // w ≠ w₀}, LinearMap.proj w

theorem coord_unit (W : InfinitePlace L) (u : (𝓞 L)ˣ) :
    coord W (logEmbedding L (Additive.ofMul u)) = wlog W u := by
  classical
  unfold coord wlog
  split_ifs with h
  · rfl
  · rw [not_ne_iff] at h; subst h
    have := sum_logEmbedding_component u
    simp only [LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.proj_apply, this]; ring

open scoped Classical in
theorem coord_restrict (g : InfinitePlace L → ℝ) (hg : ∑ w, g w = 0) (W : InfinitePlace L) :
    coord W (fun w => g w.1) = g W := by
  unfold coord
  split_ifs with h
  · rfl
  · rw [not_ne_iff] at h; subst h
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hg
    simp only [LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.proj_apply]
    linarith

/-- A functional on the log space vanishing on all units vanishes. -/
theorem eq_zero_of_units (f : logSpace L →ₗ[ℝ] ℝ)
    (h : ∀ u : (𝓞 L)ˣ, f (logEmbedding L (Additive.ofMul u)) = 0) (x : logSpace L) : f x = 0 := by
  have : Submodule.span ℝ (unitLattice L : Set (logSpace L)) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ ⟨u, -, rfl⟩
    exact h u.toMul
  rw [unitLattice_span_eq_top] at this
  exact this Submodule.mem_top

/-- A unit whose weighted logarithm is larger at `W` than at `W'`. -/
theorem exists_unit_gt {W W' : InfinitePlace L} (hne : W ≠ W') :
    ∃ u : (𝓞 L)ˣ, wlog W' u < wlog W u := by
  classical
  obtain ⟨u, hu⟩ := exists_unit L W
  refine ⟨u, ?_⟩
  have hneg : ∀ w, w ≠ W → wlog w u < 0 := fun w hw =>
    mul_neg_of_pos_of_neg (mult_pos' w) (hu w hw)
  have hs : ∑ w : InfinitePlace L, wlog w u = 0 := sum_mult_mul_log u
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ W)] at hs
  have : ∑ w ∈ Finset.univ.erase W, wlog w u < 0 :=
    Finset.sum_neg (fun w hw => hneg w (Finset.ne_of_mem_erase hw))
      ⟨W', Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩⟩
  linarith [hneg W' hne.symm]

/-- Two disjoint pairs of places give independent differences of logarithms of units. -/
theorem exists_units_indep {W W' V V' : InfinitePlace L} (h1 : W ≠ W') (h2 : V ≠ V')
    (h3 : W ≠ V) (h4 : W ≠ V') (h5 : W' ≠ V) (h6 : W' ≠ V') :
    ∃ u v : (𝓞 L)ˣ, (wlog W u - wlog W' u) * (wlog V v - wlog V' v) ≠
      (wlog V u - wlog V' u) * (wlog W v - wlog W' v) := by
  classical
  obtain ⟨u, hu⟩ := exists_unit_gt h1
  by_contra! H
  set a := wlog W u - wlog W' u
  set b := wlog V u - wlog V' u
  let g : InfinitePlace L → ℝ := fun w => (if w = V then 1 else 0) - (if w = V' then 1 else 0)
  have hg : ∑ w, g w = 0 := by simp [g, Finset.sum_sub_distrib]
  have := eq_zero_of_units (a • (coord V - coord V') - b • (coord W - coord W'))
    (fun v => by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, coord_unit, smul_eq_mul, sub_eq_zero]
      exact H u v) (fun w => g w.1)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, coord_restrict g hg, smul_eq_mul] at this
  simp [g, h2, h2.symm, h3, h4, h5, h6] at this
  linarith

end GapTheory.QF.Squares
