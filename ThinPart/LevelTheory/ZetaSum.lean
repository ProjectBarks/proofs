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

public import Mathlib

@[expose] public section

set_option linter.all false

/-!
# Numerical estimates of Section 6

The Hölder step and the interpolation step of Proposition 6.4, and the summation over levels in
Lemmas 6.2 and 6.3.
-/

namespace LevelTheory

open Finset Real

/-- Hölder step of Proposition 6.4. -/
theorem holder_zeta {ι : Type*} (s : Finset ι) (m D : ι → ℝ) {τ M : ℝ} (hM : 1 ≤ M)
    (hm : ∀ i, 0 ≤ m i) (hD : ∀ i, 0 < D i) (hmD : ∀ i ∈ s, m i ≤ D i) :
    ∑ i ∈ s, m i * D i ^ (1 - τ) ≤
      (∑ i ∈ s, m i * D i) ^ (1 - M⁻¹) * (∑ i ∈ s, D i ^ (-(τ * M - 2))) ^ M⁻¹ := by
  have hM0 : 0 < M := by linarith
  have h := Real.inner_le_weight_mul_Lp_of_nonneg s hM (fun i => m i * D i) (fun i => D i ^ (-τ))
    (fun i => mul_nonneg (hm i) (hD i).le) (fun i => (rpow_pos_of_pos (hD i) _).le)
  have e1 : ∀ i, m i * D i ^ (1 - τ) = m i * D i * D i ^ (-τ) := fun i => by
    rw [sub_eq_add_neg, rpow_add (hD i), rpow_one, mul_assoc]
  simp only [e1]
  refine h.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow ?_ ?_ (inv_pos.2 hM0).le) ?_)
  · exact sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hm i) (hD i).le)
      (rpow_pos_of_pos (rpow_pos_of_pos (hD i) _) _).le
  · refine sum_le_sum fun i hi => ?_
    rw [← rpow_mul (hD i).le, show -(τ * M - 2) = 1 + 1 + -τ * M by ring, rpow_add (hD i),
      rpow_add (hD i), rpow_one]
    have := rpow_pos_of_pos (hD i) (-τ * M)
    have := hD i
    gcongr
    exact hmD i hi
  · exact rpow_nonneg (sum_nonneg fun i _ => mul_nonneg (hm i) (hD i).le) _

/-- Interpolation between the trivial bound `D` and a character bound `b`. -/
theorem le_interp {x D b θ : ℝ} (hD : 0 ≤ D) (hb : 0 ≤ b) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hxD : x ≤ D) (hxb : x ≤ b) : x ≤ b ^ θ * D ^ (1 - θ) := by
  rcases le_total x 0 with hx | hx
  · exact hx.trans (by positivity)
  calc x = x ^ θ * x ^ (1 - θ) := by
        rw [← rpow_add' hx (by simp), add_sub_cancel, rpow_one]
    _ ≤ _ := mul_le_mul (rpow_le_rpow hx hxb hθ) (rpow_le_rpow hx hxD (by linarith))
        (by positivity) (by positivity)

/-- Local factor at a good place: `C₀ ≤ √D` gives `x ≤ Δ * D ^ (1 - θ/2)`. -/
theorem le_good {x D C₀ Δ θ : ℝ} (hD : 0 < D) (hC : 0 ≤ C₀) (hΔ : 1 ≤ Δ) (hθ : 0 ≤ θ)
    (hθ' : θ ≤ 1) (hCD : C₀ ^ 2 ≤ D) (hxD : x ≤ D) (hxb : x ≤ C₀ * Δ) :
    x ≤ Δ * D ^ (1 - θ / 2) := by
  have hΔ0 : 0 ≤ Δ := by linarith
  refine (le_interp hD.le (by positivity) hθ hθ' hxD hxb).trans ?_
  rw [mul_rpow hC hΔ0]
  have h1 : C₀ ^ θ ≤ D ^ (θ / 2) := by
    calc C₀ ^ θ = (C₀ ^ 2) ^ (θ / 2) := by
          rw [← rpow_natCast, ← rpow_mul hC]; congr 1; push_cast; ring
      _ ≤ _ := rpow_le_rpow (by positivity) hCD (by positivity)
  have h2 : Δ ^ θ ≤ Δ := by simpa using rpow_le_rpow_of_exponent_le hΔ hθ'
  calc C₀ ^ θ * Δ ^ θ * D ^ (1 - θ) ≤ D ^ (θ / 2) * Δ * D ^ (1 - θ) := by gcongr
    _ = Δ * D ^ (1 - θ / 2) := by
      rw [mul_right_comm, ← rpow_add hD, mul_comm]; congr 2; ring

/-- Local factor at a bad place. -/
theorem le_bad {x D C₀ Δ θ : ℝ} (hD : 1 ≤ D) (hC : 0 ≤ C₀) (hΔ : 1 ≤ Δ) (hθ : 0 ≤ θ)
    (hθ' : θ ≤ 1) (hxD : x ≤ D) (hxb : x ≤ C₀ * Δ) :
    x ≤ C₀ ^ θ * Δ * D ^ (1 - θ / 2) := by
  have hΔ0 : 0 ≤ Δ := by linarith
  refine (le_interp (by linarith) (by positivity) hθ hθ' hxD hxb).trans ?_
  rw [mul_rpow hC hΔ0]
  have h2 : Δ ^ θ ≤ Δ := by simpa using rpow_le_rpow_of_exponent_le hΔ hθ'
  have h3 : D ^ (1 - θ) ≤ D ^ (1 - θ / 2) := rpow_le_rpow_of_exponent_le hD (by linarith)
  gcongr

/-- A finite sum of `r ^ n` with `0 ≤ r ≤ 1/2` is at most `2`. -/
theorem sum_geom_le_two (s : Finset ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) :
    ∑ n ∈ s, r ^ n ≤ 2 := by
  have h1 : r < 1 := by linarith
  refine ((summable_geometric_of_lt_one hr h1).sum_le_tsum s fun _ _ => by positivity).trans ?_
  rw [tsum_geometric_of_lt_one hr h1, inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- Summation over levels. Each element `i` has a level `lev i` and a weight `w i`; the total
weight at level `n` is at most `A * r ^ n` with `r ≤ 1/2`. -/
theorem sum_levels_le {ι : Type*} (s : Finset ι) (lev : ι → ℕ) (w : ι → ℝ) {A r : ℝ}
    (hA : 0 ≤ A) (hr : 0 ≤ r) (hr' : r ≤ 1 / 2)
    (h : ∀ n, ∑ i ∈ s with lev i = n, w i ≤ A * r ^ n) : ∑ i ∈ s, w i ≤ 2 * A := by
  rw [← sum_fiberwise_of_maps_to (g := lev) (t := s.image lev) fun i hi => mem_image_of_mem _ hi]
  calc _ ≤ ∑ n ∈ s.image lev, A * r ^ n := sum_le_sum fun n _ => h n
    _ = A * ∑ n ∈ s.image lev, r ^ n := (mul_sum _ _ _).symm
    _ ≤ A * 2 := mul_le_mul_of_nonneg_left (sum_geom_le_two _ hr hr') hA
    _ = 2 * A := mul_comm _ _

/-- Tail of a representation zeta function. If at most `q ^ (C (n + κ))` objects have level `n`
and each has dimension at least `q ^ (n / L)`, and `σ / L ≥ C + 1`, then their contribution to
`∑ D ^ (-σ)` is at most `2 q ^ (C κ)`. -/
theorem zeta_tail_le {ι : Type*} (s : Finset ι) (lev : ι → ℕ) (D : ι → ℝ) {q C κ L σ : ℝ}
    (hq : 2 ≤ q) (hσ : 0 ≤ σ) (hCσ : C + 1 ≤ σ / L)
    (hcount : ∀ n : ℕ, ((s.filter fun i => lev i = n).card : ℝ) ≤ q ^ (C * (n + κ)))
    (hD : ∀ i ∈ s, q ^ ((lev i : ℝ) / L) ≤ D i) :
    ∑ i ∈ s, D i ^ (-σ) ≤ 2 * q ^ (C * κ) := by
  have hq0 : 0 < q := by linarith
  refine sum_levels_le s lev _ (r := 1 / 2) (by positivity) (by norm_num) le_rfl fun n => ?_
  calc ∑ i ∈ s with lev i = n, D i ^ (-σ)
      ≤ ∑ i ∈ s with lev i = n, (q ^ ((n : ℝ) / L)) ^ (-σ) := by
        refine sum_le_sum fun i hi => ?_
        have h1 := (Finset.mem_filter.1 hi).1
        have h2 := (Finset.mem_filter.1 hi).2
        subst h2
        exact rpow_le_rpow_of_nonpos (by positivity) (hD i h1) (by linarith)
    _ ≤ q ^ (C * (n + κ)) * (q ^ ((n : ℝ) / L)) ^ (-σ) := by
        rw [sum_const, nsmul_eq_mul]; gcongr; exact hcount n
    _ = q ^ (C * κ) * q ^ ((C - σ / L) * n) := by
        rw [← rpow_mul hq0.le, ← rpow_add hq0, ← rpow_add hq0]; congr 1; ring
    _ ≤ q ^ (C * κ) * (1 / 2) ^ n := by
        gcongr
        rw [rpow_mul hq0.le, rpow_natCast]
        gcongr
        calc q ^ (C - σ / L) ≤ q ^ (-1 : ℝ) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ ≤ 1 / 2 := by rw [rpow_neg_one, one_div]; gcongr

end LevelTheory
