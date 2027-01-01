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

public import FunctionFieldKernel.Defs.Two

/-!
# Square roots in complete ultrametric fields, by Newton's method
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

namespace KernelCore.Algebra

open Filter Topology

section Ultra

variable {F : Type} [NormedField F] [IsUltrametricDist F]

theorem nadd_le (x y : F) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max x y

theorem nsub_le (x y : F) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using nadd_le x (-y)

theorem nadd_le_of {x y : F} {c : ℝ} (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) : ‖x + y‖ ≤ c :=
  (nadd_le x y).trans (max_le hx hy)

theorem nsub_le_of {x y : F} {c : ℝ} (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) : ‖x - y‖ ≤ c :=
  (nsub_le x y).trans (max_le hx hy)

theorem nadd_eq_left {x y : F} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

theorem nsub_eq_left {x y : F} (h : ‖y‖ < ‖x‖) : ‖x - y‖ = ‖x‖ := by
  rw [sub_eq_add_neg, nadd_eq_left (by rwa [norm_neg])]

theorem nadd_eq_right {x y : F} (h : ‖x‖ < ‖y‖) : ‖x + y‖ = ‖y‖ := by
  rw [add_comm, nadd_eq_left h]

theorem norm_two_le : ‖(2 : F)‖ ≤ 1 := by
  rw [← one_add_one_eq_two]; exact nadd_le_of (by simp) (by simp)

theorem norm_four_le : ‖(4 : F)‖ ≤ 1 := by
  rw [show (4 : F) = 2 * 2 by norm_num, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) norm_two_le).trans norm_two_le

theorem norm_le_one_of_sq {x : F} (h : ‖x ^ 2‖ ≤ 1) : ‖x‖ ≤ 1 := by
  rw [norm_pow] at h
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem norm_eq_one_of_sq {x : F} (h : ‖x ^ 2‖ = 1) : ‖x‖ = 1 := by
  rw [norm_pow] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

variable [CompleteSpace F] [NeZero (2 : F)]

/-- Newton's method for square roots: if `‖x₀² - c‖ < ‖2 x₀‖²`, then `c` has a square root
`z` with `‖z - x₀‖ ≤ ‖x₀² - c‖ / ‖2 x₀‖`. -/
theorem exists_sqrt_near {c x₀ : F} (h : ‖x₀ ^ 2 - c‖ < ‖2 * x₀‖ ^ 2) :
    ∃ z : F, z ^ 2 = c ∧ ‖z - x₀‖ * ‖2 * x₀‖ ≤ ‖x₀ ^ 2 - c‖ := by
  set d := ‖2 * x₀‖ with hd
  set e := ‖x₀ ^ 2 - c‖ with he
  have he0 : 0 ≤ e := norm_nonneg _
  have hd0 : 0 < d := lt_of_le_of_ne (norm_nonneg _) fun h' => by rw [← h'] at h; linarith
  have hd2 : 0 < d ^ 2 := by positivity
  set r := e / d ^ 2 with hr
  have hr0 : 0 ≤ r := div_nonneg he0 hd2.le
  have hr1 : r < 1 := (div_lt_one hd2).2 h
  -- invariant
  let P : F → Prop := fun x => ‖x - x₀‖ * d ≤ e ∧ ‖x ^ 2 - c‖ ≤ e
  have hdx : ∀ x, P x → ‖2 * x‖ = d := fun x hx => by
    have hlt : ‖2 * (x - x₀)‖ < d := by
      rw [norm_mul]
      have : ‖x - x₀‖ < d := by
        by_contra hc; push Not at hc
        have := mul_le_mul_of_nonneg_right hc hd0.le
        have := hx.1
        nlinarith
      calc ‖(2 : F)‖ * ‖x - x₀‖ ≤ 1 * ‖x - x₀‖ := by gcongr; exact norm_two_le
        _ < d := by rwa [one_mul]
    rw [show 2 * x = 2 * x₀ + 2 * (x - x₀) by ring, nadd_eq_left hlt]
  let step : F → F := fun x => x - (x ^ 2 - c) / (2 * x)
  have hne : ∀ x, P x → 2 * x ≠ 0 := fun x hx h0 => by
    have := hdx x hx; rw [h0, norm_zero] at this; linarith
  have hstep : ∀ x, P x → ‖step x - x‖ * d = ‖x ^ 2 - c‖ := fun x hx => by
    simp only [step, sub_sub_cancel_left, norm_neg, norm_div, hdx x hx]
    field_simp
  have herr : ∀ x, P x → ‖step x ^ 2 - c‖ ≤ r * ‖x ^ 2 - c‖ := fun x hx => by
    have hx2 := hne x hx
    have : step x ^ 2 - c = ((x ^ 2 - c) / (2 * x)) ^ 2 := by
      simp only [step]
      have hx0 : x ≠ 0 := fun h0 => hx2 (by simp [h0])
      field_simp; ring
    rw [this, norm_pow, norm_div, hdx x hx, div_pow, hr, div_mul_eq_mul_div, sq (‖x ^ 2 - c‖)]
    gcongr; exact hx.2
  have hP : ∀ x, P x → P (step x) := fun x hx => by
    refine ⟨?_, (herr x hx).trans ((mul_le_of_le_one_left (norm_nonneg _) hr1.le).trans hx.2)⟩
    have h1 : ‖step x - x₀‖ ≤ max ‖step x - x‖ ‖x - x₀‖ := by
      simpa using nadd_le (step x - x) (x - x₀)
    calc ‖step x - x₀‖ * d ≤ max ‖step x - x‖ ‖x - x₀‖ * d := by gcongr
      _ ≤ e := by rw [max_mul_of_nonneg _ _ hd0.le, hstep x hx]; exact max_le hx.2 hx.1
  let u : ℕ → F := fun n => step^[n] x₀
  have hu : ∀ n, u (n + 1) = step (u n) := fun n => Function.iterate_succ_apply' _ _ _
  have hPu : ∀ n, P (u n) := fun n => by
    induction n with
    | zero => exact ⟨by simpa [u] using he0, le_rfl⟩
    | succ n ih => rw [hu]; exact hP _ ih
  have heu : ∀ n, ‖u n ^ 2 - c‖ ≤ e * r ^ n := fun n => by
    induction n with
    | zero => simp [u, he]
    | succ n ih =>
      rw [hu]
      calc _ ≤ r * ‖u n ^ 2 - c‖ := herr _ (hPu n)
        _ ≤ r * (e * r ^ n) := by gcongr
        _ = e * r ^ (n + 1) := by ring
  have hC : CauchySeq u := cauchySeq_of_le_geometric r (e / d) hr1 fun n => by
    rw [dist_comm, dist_eq_norm, hu, div_mul_eq_mul_div, le_div_iff₀ hd0, hstep _ (hPu n)]
    exact heu n
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨z, ?_, ?_⟩
  · have t1 : Tendsto (fun n => ‖u n ^ 2 - c‖) atTop (𝓝 ‖z ^ 2 - c‖) :=
      ((hz.pow 2).sub_const c).norm
    have t2 : Tendsto (fun n => e * r ^ n) atTop (𝓝 (e * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul e
    have := le_of_tendsto_of_tendsto' t1 t2 heu
    rw [mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  · exact le_of_tendsto' ((hz.sub_const x₀).norm.mul_const d) fun n => (hPu n).1

theorem exists_sqrt {c x₀ : F} (h : ‖x₀ ^ 2 - c‖ < ‖2 * x₀‖ ^ 2) : ∃ z : F, z ^ 2 = c :=
  let ⟨z, hz, _⟩ := exists_sqrt_near h; ⟨z, hz⟩

/-- Elements close to `1` are squares. -/
theorem exists_sqrt_of_near_one {c : F} (h : ‖c - 1‖ < ‖(4 : F)‖) : ∃ z : F, z ^ 2 = c :=
  exists_sqrt (x₀ := 1) (by
    rw [one_pow, norm_sub_rev, mul_one, ← norm_pow]; norm_num; exact h)

/-- If `‖n‖ < ‖t‖²`, the quadratic `X² - t X + n` has a root. -/
theorem exists_root_quadratic {t n : F} (h : ‖n‖ < ‖t‖ ^ 2) : ∃ z : F, z ^ 2 - t * z + n = 0 := by
  obtain ⟨w, hw⟩ := exists_sqrt (c := t ^ 2 - 4 * n) (x₀ := t) (by
    rw [show t ^ 2 - (t ^ 2 - 4 * n) = 2 ^ 2 * n by ring, norm_mul, norm_pow, norm_mul, mul_pow]
    exact mul_lt_mul_of_pos_left h (pow_pos (norm_pos_iff.2 two_ne_zero) 2))
  have h2 : (2 : F) ≠ 0 := two_ne'
  exact ⟨(t + w) / 2, by field_simp; linear_combination hw⟩

end Ultra

end KernelCore.Algebra
