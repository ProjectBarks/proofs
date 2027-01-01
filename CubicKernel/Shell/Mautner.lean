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

public import CubicKernel.Base
public import CubicKernel.Shell.Haar

@[expose] public section

/-! # The Mautner phenomenon for SL3(R) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.Sh

noncomputable section

open Filter Topology CubicKernel.Layers Matrix.SpecialLinearGroup

theorem cont_tv {i j : Fin 3} (h : i ≠ j) : Continuous (tv (R := ℝ) h) :=
  cont_mk (f := tv h) (continuous_const.add (continuous_matrix fun a b ↦ by
    change Continuous fun c : ℝ ↦ Matrix.single i j c a b
    simp only [Matrix.single_apply]
    split_ifs
    exacts [continuous_id, continuous_const]))

theorem tendsto_tv {i j : Fin 3} (h : i ≠ j) : Tendsto (tv h) (𝓝 (0 : ℝ)) (𝓝 1) :=
  (cont_tv h).tendsto' _ _ (tv_zero h)

variable {ν : GroupSeminorm GR}

theorem nu_sandwich {u v : GR} (a : ν u = 0) (b : ν v = 0) (g : GR) : ν (u * g * v) = ν g := by
  have k : ∀ {u v : GR}, ν u = 0 → ν v = 0 → ∀ g, ν (u * g * v) ≤ ν g := fun {u v} a b g ↦ by
    linarith [map_mul_le_add ν (u * g) v, map_mul_le_add ν u g]
  exact (k a b g).antisymm (by simpa [mul_assoc] using k (u := u⁻¹) (v := v⁻¹) (by simpa) (by simpa) (u * g * v))

theorem diag2n_apply {i j : Fin 3} (h : i ≠ j) {c : ℝ} (hc : c ≠ 0) (a b : Fin 3) :
    mat (diag2n h c hc) a b = if a = b then (if a = i then c else if a = j then c⁻¹ else 1) else 0 := by
  simp [diag2n_coe, Matrix.diagonal_apply]

theorem diag2n_factor {i j : Fin 3} (h : i ≠ j) {c e : ℝ} (hc : c ≠ 0) (he : e ≠ 0) :
    diag2n h c hc = tv h ((c - 1) / e) * tv h.symm e * tv h ((c⁻¹ - 1) / e) * tv h.symm (-(c * e)) := by
  apply sl_ext
  ext a b
  rw [diag2n_apply]
  simp only [mat_mul, mul_tv_apply, tv_mul_apply, tv_apply]
  have h' := h.symm
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all <;> field_simp <;> ring

variable (cont : Tendsto ν (𝓝 1) (𝓝 0))
include cont

theorem nu_diag {i j : Fin 3} (h : i ≠ j) (z : ∀ t, ν (tv h t) = 0) {c : ℝ} (hc : c ≠ 0) :
    ν (diag2n h c hc) = 0 := by
  have t := cont.comp (tendsto_tv h.symm)
  have s : Tendsto (fun e : ℝ ↦ -(c * e)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have t2 : Tendsto (fun e : ℝ ↦ ν (tv h.symm e) + ν (tv h.symm (-(c * e)))) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (t.add (t.comp s)).mono_left nhdsWithin_le_nhds
  refine le_antisymm (ge_of_tendsto t2 ?_) (apply_nonneg ..)
  filter_upwards [self_mem_nhdsWithin] with e (he : e ≠ 0)
  rw [diag2n_factor h hc he]
  refine (map_mul_le_add ..).trans_eq ?_
  rw [nu_sandwich (z _) (z _)]

theorem nu_root {i j : Fin 3} (h : i ≠ j) {d : Fin 3 → ℝ} {g : GR} (e : mat g = Matrix.diagonal d)
    (z : ν g = 0) (n : |d i| ≠ |d j|) (t : ℝ) : ν (tv h t) = 0 := by
  have k : ∀ t, ν (tv h (d i * t)) = ν (tv h (d j * t)) := fun t ↦ by
    rw [← nu_sandwich z (v := g⁻¹) (by simpa) (tv h (d j * t))]
    refine congrArg ν (eq_mul_inv_of_mul_eq (sl_ext ?_))
    ext a b
    rw [mat_mul, mat_mul, e, Matrix.mul_diagonal, Matrix.diagonal_mul, tv_apply, tv_apply]
    by_cases hab : a = b
    · subst hab
      by_cases hi : i = a
      · subst hi; simp [h.symm]
      · simp [hi]
    · simp only [hab, if_false]; split_ifs with h2
      · obtain ⟨rfl, rfl⟩ := h2; ring
      · simp
  generalize d i = a, d j = b at n k
  wlog lt : |a| < |b| generalizing a b
  · exact this b a n.symm (fun t ↦ (k t).symm) ((not_lt.1 lt).lt_of_ne n.symm)
  have p := (abs_nonneg a).trans_lt lt
  have hb := abs_pos.1 p
  have s : Tendsto (fun n : ℕ ↦ (a / b) ^ n * t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := a / b)
      (by rwa [abs_div, div_lt_one p])).mul_const t
  refine tendsto_const_nhds_iff.1 ((cont.comp ((tendsto_tv h).comp s)).congr fun n ↦ ?_)
  induction n with
  | zero => simp
  | succ n ih =>
    have := k ((a / b) ^ n * t / b)
    rw [mul_div_cancel₀ _ hb] at this
    refine .trans ?_ (this.trans ih)
    exact congrArg (fun t ↦ ν (tv h t)) (by ring)

/-- **Mautner phenomenon.** A continuous seminorm on `SL₃(ℝ)` vanishing on one root group
vanishes. -/
theorem nu_eq_zero (z : ∀ t, ν (tv (i := 0) (j := 1) zero_ne_one t) = 0) (g : GR) : ν g = 0 := by
  have hc : (3 : ℝ) ≠ 0 := by norm_num
  have r (i j : Fin 3) (h : i ≠ j) := nu_root cont h (diag2n_coe zero_ne_one 3 hc)
    (nu_diag cont zero_ne_one z hc) <| by
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> norm_num
  exact diagonal_transvection_induction' (ν · = 0) g (fun i j h _ ↦ nu_diag cont h (r i j h)) r
    fun u v a b ↦ by simpa using nu_sandwich a b 1

end

end CubicKernel.Core.Sh
