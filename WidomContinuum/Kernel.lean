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

public import WidomContinuum.Distortion

/-!
# The localized kernel

A Jackson-type kernel and the localized polynomial kernel of Lemma 6.
-/

@[expose] public section

section

/-! # A Jackson-type kernel -/

open Set Finset Complex Polynomial
open scoped Real

namespace WidomContinuum.Proof.Ker

noncomputable section

/-- The point `exp (-i t)` of the unit circle. -/
def rot (t : ℝ) : ℂ := exp ((-t : ℝ) * I)

lemma norm_rot (t : ℝ) : ‖rot t‖ = 1 := norm_exp_ofReal_mul_I _

lemma rot_ne_zero (t : ℝ) : rot t ≠ 0 := exp_ne_zero _

lemma continuous_rot : Continuous rot := by unfold rot; fun_prop

/-- `∑_{j<m} X^j`. -/
def dsum (m : ℕ) : ℂ[X] := ∑ j ∈ range m, X ^ j

lemma eval_dsum (m : ℕ) (v : ℂ) : (dsum m).eval v = ∑ j ∈ range m, v ^ j := by
  simp [dsum, eval_finsetSum]

lemma norm_dsum_le (m : ℕ) (t : ℝ) : ‖(dsum m).eval (rot t)‖ ≤ m := by
  rw [eval_dsum]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_rot]

lemma norm_dsum_mul_le (m : ℕ) {t : ℝ} (ht : |t| ≤ π) :
    ‖(dsum m).eval (rot t)‖ * |t| ≤ π := by
  have h1 : ‖(dsum m).eval (rot t)‖ * ‖rot t - 1‖ ≤ 2 := by
    rw [← norm_mul, eval_dsum, geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    simp [norm_rot]; norm_num
  have h2 : 2 / π * |t| ≤ ‖rot t - 1‖ := by
    rw [rot, mul_comm _ I, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
    have : |Real.sin (-t / 2)| = Real.sin (|t| / 2) := by
      rw [neg_div, Real.sin_neg, abs_neg]
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h] at ht ⊢
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      · rw [abs_of_nonpos h] at ht ⊢
        rw [neg_div, Real.sin_neg]
        exact abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))
    rw [this]
    have := Real.mul_le_sin (x := |t| / 2) (by positivity) (by linarith)
    linarith
  have h3 := (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans h1
  have hp := Real.pi_pos
  rw [show ‖(dsum m).eval (rot t)‖ * (2 / π * |t|) =
    2 * (‖(dsum m).eval (rot t)‖ * |t|) / π by ring, div_le_iff₀ hp] at h3
  linarith

lemma le_norm_dsum {m : ℕ} {t : ℝ} (ht : m * |t| ≤ 1) :
    (m : ℝ) / 2 ≤ ‖(dsum m).eval (rot t)‖ := by
  refine le_trans ?_ (re_le_norm _)
  rw [eval_dsum, re_sum]
  calc (m : ℝ) / 2 = ∑ _j ∈ range m, (1 / 2 : ℝ) := by simp; ring
    _ ≤ _ := sum_le_sum fun j hj => by
      rw [rot, ← exp_nat_mul, ← mul_assoc, ← ofReal_natCast, ← ofReal_mul, exp_ofReal_mul_I_re]
      have hj' : (j : ℝ) ≤ m := by exact_mod_cast (mem_range.1 hj).le
      have : |(j : ℝ) * -t| ≤ 1 := by
        rw [abs_mul, abs_neg, Nat.abs_cast]
        exact (mul_le_mul_of_nonneg_right hj' (abs_nonneg _)).trans ht
      have := Real.one_sub_sq_div_two_le_cos (x := (j : ℝ) * -t)
      have := sq_abs ((j : ℝ) * -t)
      nlinarith [abs_nonneg ((j : ℝ) * -t)]

/-- The normalized Fejér kernel. -/
def fejer (m : ℕ) (t : ℝ) : ℝ := (‖(dsum m).eval (rot t)‖ / m) ^ 2

/-- The unnormalized Jackson kernel. -/
def jackson (l m : ℕ) (t : ℝ) : ℝ := fejer m t ^ l

lemma jackson_nonneg (l m : ℕ) (t : ℝ) : 0 ≤ jackson l m t := by
  unfold jackson fejer; positivity

lemma continuous_jackson (l m : ℕ) : Continuous (jackson l m) := by
  unfold jackson fejer
  simp only [eval_dsum]
  have := continuous_rot
  fun_prop

lemma fejer_le_one {m : ℕ} (hm : 1 ≤ m) (t : ℝ) : fejer m t ≤ 1 :=
  pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (norm_dsum_le m t))

lemma fejer_decay {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : |t| ≤ π) :
    fejer m t * (1 + m * |t|) ^ 2 ≤ 25 := by
  have hm' : (0 : ℝ) < m := by positivity
  have h1 : ‖(dsum m).eval (rot t)‖ / m ≤ 1 := (div_le_one hm').2 (norm_dsum_le m t)
  have h2 : ‖(dsum m).eval (rot t)‖ / m * (m * |t|) ≤ 4 := by
    rw [show ‖(dsum m).eval (rot t)‖ / m * (m * |t|) = ‖(dsum m).eval (rot t)‖ * |t| by
      field_simp]
    exact (norm_dsum_mul_le m ht).trans Real.pi_le_four
  rw [fejer, ← mul_pow]
  calc _ ≤ (5 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = 25 := by norm_num

lemma le_jackson {l m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : m * |t| ≤ 1) :
    (1 / 4 : ℝ) ^ l ≤ jackson l m t := by
  refine pow_le_pow_left₀ (by norm_num) ?_ l
  have : (1 / 2 : ℝ) ≤ ‖(dsum m).eval (rot t)‖ / m := by
    rw [le_div_iff₀ (by positivity)]; linarith [le_norm_dsum ht]
  calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) this 2

/-- Mass of the kernel. -/
def mass (l m : ℕ) : ℝ := ∫ t in (-π)..π, jackson l m t

lemma le_mass (l : ℕ) {m : ℕ} (hm : 1 ≤ m) : (1 / 4 : ℝ) ^ l / m ≤ mass l m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h1 : (1 : ℝ) / m ≤ 1 := (div_le_one hm0).2 hm'
  have hc := continuous_jackson l m
  calc (1 / 4 : ℝ) ^ l / m = ∫ _t in (0 : ℝ)..1 / m, (1 / 4 : ℝ) ^ l := by simp; ring
    _ ≤ ∫ t in (0 : ℝ)..1 / m, jackson l m t := by
      refine intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const
        (hc.intervalIntegrable _ _) fun t ht => le_jackson hm ?_
      rw [abs_of_nonneg ht.1, ← le_div_iff₀' hm0]; exact ht.2
    _ ≤ mass l m := intervalIntegral.integral_mono_interval (by linarith [Real.pi_pos])
      (by positivity) (by linarith [Real.pi_gt_three])
      (Filter.Eventually.of_forall (jackson_nonneg l m)) (hc.intervalIntegrable _ _)

lemma mass_pos (l : ℕ) {m : ℕ} (hm : 1 ≤ m) : 0 < mass l m :=
  lt_of_lt_of_le (by positivity) (le_mass l hm)

lemma continuous_majorant (m : ℝ) : Continuous fun t : ℝ => 2 / (1 + (m * t) ^ 2) :=
  continuous_const.div (f := fun _ => (2 : ℝ)) (g := fun t : ℝ => 1 + (m * t) ^ 2) (by fun_prop)
    fun t => by positivity

lemma integral_majorant_le {m : ℝ} (hm : 0 < m) :
    ∫ t in (-π)..π, 2 / (1 + (m * t) ^ 2) ≤ 2 * π / m := by
  have hd : ∀ t ∈ uIcc (-π) π, HasDerivAt (fun t => 2 / m * Real.arctan (m * t))
      (2 / (1 + (m * t) ^ 2)) t := fun t _ => by
    refine ((((hasDerivAt_id' t).const_mul m).arctan).const_mul (2 / m)).congr_deriv ?_
    field_simp
  have hc := continuous_majorant m
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  have : Real.arctan (m * π) - Real.arctan (m * -π) ≤ π := by
    linarith [Real.arctan_lt_pi_div_two (m * π), Real.neg_pi_div_two_lt_arctan (m * -π)]
  calc _ = 2 / m * (Real.arctan (m * π) - Real.arctan (m * -π)) := by ring
    _ ≤ 2 / m * π := by gcongr
    _ = _ := by ring

lemma jackson_decay {q l m : ℕ} (hl : q + 1 ≤ l) (hm : 1 ≤ m) {t : ℝ} (ht : |t| ≤ π) :
    jackson l m t * (1 + m * |t|) ^ q ≤ 25 ^ l * (2 / (1 + (m * t) ^ 2)) := by
  set x : ℝ := m * |t| with hx
  have hx0 : 0 ≤ x := by positivity
  have h1 : jackson l m t * (1 + x) ^ (2 * l) ≤ 25 ^ l := by
    rw [jackson, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by unfold fejer; positivity) (fejer_decay hm ht) l
  have h2 : (1 + x) ^ q * (1 + (m * t) ^ 2) ≤ 2 * (1 + x) ^ (2 * l) := by
    have e : (m * t) ^ 2 = x ^ 2 := by rw [hx, mul_pow, mul_pow, sq_abs]
    rw [e]
    calc _ ≤ (1 + x) ^ q * (1 + x) ^ 2 := by gcongr; nlinarith
      _ = (1 + x) ^ (q + 2) := by ring
      _ ≤ (1 + x) ^ (2 * l) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ _ := by have : 0 ≤ (1 + x) ^ (2 * l) := by positivity
                  linarith
  rw [mul_div_assoc', le_div_iff₀ (by positivity), mul_assoc]
  calc _ ≤ jackson l m t * (2 * (1 + x) ^ (2 * l)) :=
        mul_le_mul_of_nonneg_left h2 (jackson_nonneg l m t)
    _ = 2 * (jackson l m t * (1 + x) ^ (2 * l)) := by ring
    _ ≤ _ := by linarith

/-- (3.1): moments of the kernel are bounded. -/
lemma moment_le (q : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∫ t in (-π)..π, jackson (q + 1) m t * (1 + m * |t|) ^ q ≤
      25 ^ (q + 1) * (2 * π) * 4 ^ (q + 1) * mass (q + 1) m := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hc := continuous_jackson (q + 1) m
  have hc2 : Continuous fun t : ℝ => 25 ^ (q + 1) * (2 / (1 + (m * t) ^ 2)) :=
    continuous_const.mul (continuous_majorant m)
  calc _ ≤ ∫ t in (-π)..π, 25 ^ (q + 1) * (2 / (1 + (m * t) ^ 2)) :=
        intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          ((hc.mul (by fun_prop)).intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
          fun t ht => jackson_decay le_rfl hm (abs_le.2 ht)
    _ = 25 ^ (q + 1) * ∫ t in (-π)..π, 2 / (1 + (m * t) ^ 2) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ 25 ^ (q + 1) * (2 * π / m) := by gcongr; exact integral_majorant_le hm0
    _ = 25 ^ (q + 1) * (2 * π) * 4 ^ (q + 1) * ((1 / 4 : ℝ) ^ (q + 1) / m) := by
        rw [div_pow, one_pow]; field_simp
    _ ≤ _ := by gcongr; exact le_mass _ hm

/-! ### The kernel as a trigonometric polynomial -/

lemma conj_rot (t : ℝ) : (starRingEnd ℂ) (rot t) = (rot t)⁻¹ := by
  rw [← inv_eq_conj (norm_rot t)]

lemma dsum_inv (m : ℕ) {v : ℂ} (hv : v ≠ 0) :
    (dsum m).eval v⁻¹ * v ^ (m - 1) = (dsum m).eval v := by
  rw [eval_dsum, eval_dsum, sum_mul, ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ m - 1 := Nat.le_sub_one_of_lt (mem_range.1 hj)
  rw [inv_pow, inv_mul_eq_div, eq_comm, eq_div_iff (pow_ne_zero _ hv), ← pow_add,
    Nat.add_sub_cancel' hj']

/-- The polynomial `T` with `jackson l m t = rot t ^ (-(l (m-1))) T (rot t)`. -/
def jpoly (l m : ℕ) : ℂ[X] := C ((m : ℂ)⁻¹ ^ (2 * l)) * dsum m ^ (2 * l)

lemma jackson_eq (l m : ℕ) (t : ℝ) :
    (jackson l m t : ℂ) * rot t ^ ((m - 1) * l) = (jpoly l m).eval (rot t) := by
  have hv := rot_ne_zero t
  have h1 : ((‖(dsum m).eval (rot t)‖ ^ 2 : ℝ) : ℂ) * rot t ^ (m - 1) =
      (dsum m).eval (rot t) ^ 2 := by
    have h2 : (starRingEnd ℂ) ((dsum m).eval (rot t)) = (dsum m).eval (rot t)⁻¹ := by
      simp [eval_dsum, conj_rot]
    rw [ofReal_pow, ← mul_conj', h2, mul_assoc, dsum_inv m hv, sq]
  have h3 : (jackson l m t : ℂ) = ((m : ℂ)⁻¹ ^ 2 * ((‖(dsum m).eval (rot t)‖ ^ 2 : ℝ) : ℂ)) ^ l := by
    rw [jackson, fejer]; push_cast; ring
  rw [h3, jpoly, eval_mul, eval_C, eval_pow, pow_mul (rot t), ← mul_pow, mul_assoc, h1, mul_pow,
    ← pow_mul, ← pow_mul]

end

end WidomContinuum.Proof.Ker

end

section

/-! # The localized polynomial kernel (Lemma 6) -/

open Set Metric Filter Finset Complex Polynomial
open scoped Real

namespace WidomContinuum.Proof.Ker

open WidomContinuum.Proof.Core

noncomputable section

lemma wpt_inv_add (s θ t : ℝ) : (wpt s (θ + t))⁻¹ = (wpt s θ)⁻¹ * rot t := by
  rw [wpt, wpt, rot, ← exp_neg, ← exp_neg, ← exp_add]
  congr 1; push_cast; ring

lemma norm_wpt_inv_lt {s : ℝ} (hs : 0 < s) (θ : ℝ) : ‖(wpt s θ)⁻¹‖ < 1 :=
  mem_ball_zero_iff.1 (inv_mem_ball (wpt_mem hs θ))

/-- The mean of a function holomorphic near the unit disc and vanishing at `0` is zero. -/
lemma integral_rot_eq_zero {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (closedBall 0 1))
    (h0 : F 0 = 0) : ∫ t in (-π)..π, F (rot t) = 0 := by
  have hmean : Real.circleAverage F 0 1 = F 0 :=
    circleAverage_of_differentiable_on_off_countable countable_empty
      (by rw [abs_one]; exact hF.continuousOn) fun z hz =>
        hF.differentiableAt (mem_of_superset (isOpen_ball.mem_nhds hz.1)
          (by rw [abs_one]; exact ball_subset_closedBall))
  rw [h0] at hmean
  rw [Real.circleAverage_def, smul_eq_zero] at hmean
  have hper : Function.Periodic (fun θ : ℝ => F (circleMap 0 1 θ)) (2 * π) := fun θ => by
    simp only [periodic_circleMap 0 1 θ]
  have e : ∀ t, rot t = circleMap 0 1 (-t) := fun t => by simp [rot, circleMap_zero]
  simp only [e]
  rw [intervalIntegral.integral_comp_neg (fun θ => F (circleMap 0 1 θ)), neg_neg]
  have := hper.intervalIntegral_add_eq (-π) 0
  rw [zero_add, show -π + 2 * π = π by ring] at this
  rw [this]
  exact hmean.resolve_left (inv_ne_zero Real.two_pi_pos.ne')

lemma scale_mem {u₀ v : ℂ} (hu : ‖u₀‖ < 1) (hv : v ∈ closedBall (0 : ℂ) 1) :
    u₀ * v ∈ ball (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff] at hv
  rw [mem_ball_zero_iff, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans_lt hu

lemma continuous_scaled {F : ℂ → ℂ} (hF : ContinuousOn F (ball 0 1)) {u₀ : ℂ} (hu : ‖u₀‖ < 1) :
    Continuous fun t => F (u₀ * rot t) :=
  hF.comp_continuous (continuous_const.mul continuous_rot) fun t =>
    scale_mem hu (by simp [norm_rot])

/-- High modes are killed by the kernel. -/
lemma integral_high_eq_zero (l m : ℕ) {R : ℂ → ℂ} (hR : DifferentiableOn ℂ R (ball 0 1))
    {u₀ : ℂ} (hu : ‖u₀‖ < 1) :
    ∫ t in (-π)..π, (jackson l m t : ℂ) * ((u₀ * rot t) ^ ((m - 1) * l + 1) * R (u₀ * rot t))
      = 0 := by
  have e : ∀ t, (jackson l m t : ℂ) * ((u₀ * rot t) ^ ((m - 1) * l + 1) * R (u₀ * rot t)) =
      (fun v => u₀ ^ ((m - 1) * l + 1) * (v * (jpoly l m).eval v * R (u₀ * v))) (rot t) := by
    intro t
    simp only [← jackson_eq]
    ring
  simp only [e]
  refine integral_rot_eq_zero
    (F := fun v => u₀ ^ ((m - 1) * l + 1) * (v * (jpoly l m).eval v * R (u₀ * v))) ?_ (by simp)
  have h1 : DifferentiableOn ℂ (fun v => R (u₀ * v)) (closedBall 0 1) :=
    hR.comp (differentiableOn_id.const_mul u₀) fun v hv => scale_mem hu hv
  exact ((differentiableOn_id.mul (jpoly l m).differentiable.differentiableOn).mul h1).const_mul _

lemma geom_expand {a c u : ℂ} (ha : a ≠ 0) (hab : a - c * u ≠ 0) (n : ℕ) :
    u * (a - c * u)⁻¹ = ∑ k ∈ range n, c ^ k * (u ^ (k + 1) * a⁻¹ ^ (k + 1)) +
      u ^ (n + 1) * (c ^ n * (a⁻¹ ^ n * (a - c * u)⁻¹)) := by
  have h1 : (a - c * u)⁻¹ = a⁻¹ + c * u * a⁻¹ * (a - c * u)⁻¹ := by
    have h2 : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
    have h3 : (a - c * u) * (a - c * u)⁻¹ = 1 := mul_inv_cancel₀ hab
    linear_combination (-(a - c * u)⁻¹) * h2 + a⁻¹ * h3
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, sum_range_succ]
    linear_combination (u ^ (n + 1) * c ^ n * a⁻¹ ^ n) * h1

/-- The smoothed Cauchy kernel is a polynomial on `L`. -/
lemma exists_poly (E : Setting) (l m : ℕ) {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    ∃ p : ℂ[X], p.natDegree ≤ (m - 1) * l ∧ ∀ z ∈ E.L,
      p.eval z = ∫ t in (-π)..π, (jackson l m t : ℂ) * (E.pt s (θ + t) - z)⁻¹ := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∈ E.L := E.connected.nonempty
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun u => E.h u - x₀ * u := ⟨_, rfl⟩
  have hgd : ∀ u ∈ ball (0 : ℂ) 1, HasDerivAt g (deriv E.h u - x₀) u := fun u hu =>
    hg ▸ hasDerivAt_h_sub E hu x₀
  have hg0 : ∀ u ∈ ball (0 : ℂ) 1, g u ≠ 0 := fun u hu => hg ▸ h_sub_ne E hu hx₀
  have hgc : ContinuousOn g (ball 0 1) := fun u hu =>
    (hgd u hu).continuousAt.continuousWithinAt
  obtain ⟨n, hn⟩ : ∃ n, n = (m - 1) * l := ⟨_, rfl⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ = (wpt s θ)⁻¹ := ⟨_, rfl⟩
  have hu : ‖u₀‖ < 1 := hu₀ ▸ norm_wpt_inv_lt hs θ
  rw [← hn]
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℂ → ℂ, A = fun k u => u ^ (k + 1) * (g u)⁻¹ ^ (k + 1) := ⟨_, rfl⟩
  have hAc : ∀ k, ContinuousOn (A k) (ball 0 1) := fun k =>
    hA ▸ (continuousOn_id.pow _).mul ((hgc.inv₀ hg0).pow _)
  have hJ : Continuous fun t => (jackson l m t : ℂ) :=
    continuous_ofReal.comp (continuous_jackson l m)
  have hJA : ∀ k, Continuous fun t => (jackson l m t : ℂ) * A k (u₀ * rot t) := fun k =>
    hJ.mul (continuous_scaled (hAc k) hu)
  refine ⟨∑ k ∈ range n, C (∫ t in (-π)..π, (jackson l m t : ℂ) * A k (u₀ * rot t)) *
      (X - C x₀) ^ k,
    natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_le _ _).trans ?_,
    fun z hz => ?_⟩
  · refine natDegree_pow_le.trans ?_
    rw [natDegree_X_sub_C, mul_one]; exact (mem_range.1 hk).le
  obtain ⟨R, hR⟩ : ∃ R : ℂ → ℂ,
      R = fun u => (z - x₀) ^ n * ((g u)⁻¹ ^ n * (E.h u - z * u)⁻¹) := ⟨_, rfl⟩
  have hRd : DifferentiableOn ℂ R (ball 0 1) := by
    intro u hu
    rw [hR]
    exact (((((hgd u hu).inv (hg0 u hu)).fun_pow n).fun_mul
      ((hasDerivAt_h_sub E hu z).inv (h_sub_ne E hu hz))).const_mul
        ((z - x₀) ^ n)).differentiableAt.differentiableWithinAt
  have e : ∀ t, (jackson l m t : ℂ) * (E.pt s (θ + t) - z)⁻¹ =
      ∑ k ∈ range n, (z - x₀) ^ k * ((jackson l m t : ℂ) * A k (u₀ * rot t)) +
        (jackson l m t : ℂ) * ((u₀ * rot t) ^ (n + 1) * R (u₀ * rot t)) := by
    intro t
    rw [Setting.pt, inv_psi_sub E (wpt_mem hs _), wpt_inv_add, div_eq_mul_inv, ← hu₀]
    have hmem := scale_mem hu (v := rot t) (by simp [norm_rot])
    have hdiff : E.h (u₀ * rot t) - z * (u₀ * rot t) =
        g (u₀ * rot t) - (z - x₀) * (u₀ * rot t) := by rw [hg]; ring
    have hne := h_sub_ne E hmem hz
    rw [hdiff] at hne
    rw [hdiff, geom_expand (hg0 _ hmem) hne n, mul_add, mul_sum, hR, hA]
    simp only [hdiff]
    congr 1
    exact sum_congr rfl fun k _ => by ring
  have hi : ∀ k ∈ range n, IntervalIntegrable
      (fun t => (z - x₀) ^ k * ((jackson l m t : ℂ) * A k (u₀ * rot t)))
      MeasureTheory.volume (-π) π :=
    fun k _ => (continuous_const.mul (hJA k)).intervalIntegrable _ _
  have hi1 : IntervalIntegrable
      (fun t => ∑ k ∈ range n, (z - x₀) ^ k * ((jackson l m t : ℂ) * A k (u₀ * rot t)))
      MeasureTheory.volume (-π) π :=
    (continuous_finsetSum _ fun k _ => continuous_const.mul (hJA k)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun t => (jackson l m t : ℂ) * ((u₀ * rot t) ^ (n + 1) * R (u₀ * rot t)))
      MeasureTheory.volume (-π) π :=
    (hJ.mul (((continuous_const.mul continuous_rot).pow _).mul
      (continuous_scaled hRd.continuousOn hu))).intervalIntegrable _ _
  have hzero := integral_high_eq_zero l m hRd hu
  rw [← hn] at hzero
  simp only [e]
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_finsetSum hi,
    hzero, add_zero, eval_finsetSum]
  refine sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul]
  simp [mul_comm]

/-! ### The error estimate -/

lemma ratio_le {Δ ρ ρt d dt B : ℝ} (hd : 0 < d) (hdt : 0 < dt) (hρ : d ≤ ρ)
    (hρt : dt ≤ ρt) (htri : ρ ≤ Δ + ρt) (hB : 1 ≤ B) (h1 : Δ ≤ B * d) (h2 : d ≤ B * dt) :
    Δ / ρt ≤ 2 * B ^ 3 * (d / ρ) := by
  have hρ0 : 0 < ρ := hd.trans_le hρ
  have hρt0 : 0 < ρt := hdt.trans_le hρt
  rw [mul_div_assoc', div_le_div_iff₀ hρt0 hρ0]
  have hB0 : 0 ≤ B := by linarith
  rcases le_total ρ (2 * ρt) with h | h
  · have hB3 : B ≤ B ^ 3 := le_self_pow₀ hB (by norm_num)
    calc Δ * ρ ≤ (B * d) * (2 * ρt) := mul_le_mul h1 h hρ0.le (by positivity)
      _ = 2 * B * d * ρt := by ring
      _ ≤ _ := by gcongr
  · calc Δ * ρ ≤ (B * d) * (2 * (B * d)) :=
          mul_le_mul h1 (by linarith) hρ0.le (by positivity)
      _ = 2 * B ^ 2 * d * d := by ring
      _ ≤ 2 * B ^ 2 * d * (B * ρt) := by
          gcongr; exact h2.trans (mul_le_mul_of_nonneg_left hρt hB0)
      _ = _ := by ring

lemma one_le_of_levelDistortion (E : Setting) {s Cd : ℝ} {b : ℕ} (hs : 0 < s)
    (h : LevelDistortion E s Cd b) : 1 ≤ Cd := by
  have := (h 0 0 (by simp [Real.pi_pos.le])).2
  simp only [abs_zero, zero_div, add_zero, one_pow, mul_one] at this
  exact (le_mul_iff_one_le_left (dist_pos E hs 0)).1 this

lemma continuous_inv_pt (E : Setting) {s : ℝ} (hs : 0 < s) (θ : ℝ) {z : ℂ} (hz : z ∈ E.L) :
    Continuous fun t => (E.pt s (θ + t) - z)⁻¹ :=
  (((continuous_pt E hs).comp (continuous_const.add continuous_id)).sub continuous_const).inv₀
    fun _ => norm_pos_iff.1 ((dist_pos E hs _).trans_le (dist_le_norm E s _ hz))

/-- Constant in the first-order error bound. -/
def errConst (Cd : ℝ) (b : ℕ) : ℝ :=
  2 * Cd ^ 3 * (25 ^ (3 * b + 1) * (2 * π) * 4 ^ (3 * b + 1))

lemma pointwise_err (E : Setting) {Cd s : ℝ} {b m : ℕ} (hsm : s = 1 / m) (hs : 0 < s)
    (hL : LevelDistortion E s Cd b) (θ : ℝ) {z : ℂ} (hz : z ∈ E.L) {t : ℝ} (ht : |t| ≤ π) :
    ‖(E.pt s (θ + t) - E.pt s θ) * (E.pt s (θ + t) - z)⁻¹‖ ≤
      2 * Cd ^ 3 * (E.dist s θ / ‖E.pt s θ - z‖) * (1 + m * |t|) ^ (3 * b) := by
  have hCd := one_le_of_levelDistortion E hs hL
  obtain ⟨h1, h2⟩ := hL θ t ht
  have e : |t| / s = m * |t| := by rw [hsm, one_div, div_inv_eq_mul, mul_comm]
  rw [e] at h1 h2
  have hτ : (1 : ℝ) ≤ 1 + m * |t| := le_add_of_nonneg_right (by positivity)
  have hB : 1 ≤ Cd * (1 + m * |t|) ^ b := one_le_mul_of_one_le_of_one_le hCd (one_le_pow₀ hτ)
  have htri : ‖E.pt s θ - z‖ ≤ ‖E.pt s (θ + t) - E.pt s θ‖ + ‖E.pt s (θ + t) - z‖ := by
    rw [norm_sub_rev (E.pt s (θ + t)) (E.pt s θ)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have := ratio_le (dist_pos E hs θ) (dist_pos E hs _) (dist_le_norm E s θ hz)
    (dist_le_norm E s _ hz) htri hB h1 h2
  rw [← div_eq_mul_inv, norm_div]
  refine this.trans (le_of_eq ?_)
  ring

lemma err_eq (E : Setting) (l m : ℕ) {s : ℝ} (hs : 0 < s) (θ : ℝ) {z : ℂ} (hz : z ∈ E.L) :
    (mass l m : ℂ) - (E.pt s θ - z) *
        ∫ t in (-π)..π, (jackson l m t : ℂ) * (E.pt s (θ + t) - z)⁻¹ =
      ∫ t in (-π)..π, (jackson l m t : ℂ) *
        ((E.pt s (θ + t) - E.pt s θ) * (E.pt s (θ + t) - z)⁻¹) := by
  have hJc : Continuous fun t => (jackson l m t : ℂ) :=
    continuous_ofReal.comp (continuous_jackson l m)
  have i1 : IntervalIntegrable (fun t => (E.pt s θ - z) *
      ((jackson l m t : ℂ) * (E.pt s (θ + t) - z)⁻¹)) MeasureTheory.volume (-π) π :=
    (continuous_const.mul (hJc.mul (continuous_inv_pt E hs θ hz))).intervalIntegrable _ _
  rw [mass, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hJc.intervalIntegrable _ _) i1]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hne : E.pt s (θ + t) - z ≠ 0 :=
    norm_pos_iff.1 ((dist_pos E hs _).trans_le (dist_le_norm E s _ hz))
  have := mul_inv_cancel₀ hne
  linear_combination (-(jackson l m t : ℂ)) * this

lemma err_le (E : Setting) {Cd s : ℝ} {b m : ℕ} (hm : 1 ≤ m) (hsm : s = 1 / m)
    (hL : LevelDistortion E s Cd b) (θ : ℝ) {z : ℂ} (hz : z ∈ E.L) :
    ‖(mass (3 * b + 1) m : ℂ) - (E.pt s θ - z) *
        ∫ t in (-π)..π, (jackson (3 * b + 1) m t : ℂ) * (E.pt s (θ + t) - z)⁻¹‖ ≤
      errConst Cd b * (E.dist s θ / ‖E.pt s θ - z‖) * mass (3 * b + 1) m := by
  have hs : (0 : ℝ) < s := by rw [hsm]; positivity
  have hCd := one_le_of_levelDistortion E hs hL
  have hd0 := dist_pos E hs θ
  rw [err_eq E _ m hs θ hz]
  have hpow : Continuous fun t : ℝ => (1 + (m : ℝ) * |t|) ^ (3 * b) := by fun_prop
  have hmaj : Continuous fun t : ℝ => 2 * Cd ^ 3 * (E.dist s θ / ‖E.pt s θ - z‖) *
      (jackson (3 * b + 1) m t * (1 + m * |t|) ^ (3 * b)) :=
    continuous_const.mul ((continuous_jackson (3 * b + 1) m).mul hpow)
  refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos])
    (Eventually.of_forall fun t ht => ?_) (hmaj.intervalIntegrable _ _)).trans ?_
  · have := pointwise_err E hsm hs hL θ hz (abs_le.2 ⟨ht.1.le, ht.2⟩)
    rw [norm_mul, norm_real, Real.norm_of_nonneg (jackson_nonneg _ _ _)]
    exact (mul_le_mul_of_nonneg_left this (jackson_nonneg _ _ _)).trans (le_of_eq (by ring))
  · rw [intervalIntegral.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (moment_le (3 * b) hm) (by positivity)).trans (le_of_eq ?_)
    rw [errConst]; ring

/-- The kernel part `KernelC` holds. -/
theorem kernel : KernelC := by
  intro Cd b
  refine ⟨3 * (3 * b + 1), errConst Cd b ^ 3, by omega, fun E m hm hL θ => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hs : (0 : ℝ) < 1 / m := by positivity
  obtain ⟨p, hp, hpz⟩ := exists_poly E (3 * b + 1) m hs θ
  have hM := mass_pos (3 * b + 1) hm1
  have hM0 : (mass (3 * b + 1) m : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  obtain ⟨e, he⟩ : ∃ e : ℂ[X], e = 1 - C (mass (3 * b + 1) m : ℂ)⁻¹ *
      ((C (E.pt (1 / m) θ) - X) * p) := ⟨_, rfl⟩
  have hdeg : e.natDegree ≤ (3 * b + 1) * m := by
    have h1 : ((C (E.pt (1 / m) θ) - X) * p).natDegree ≤ 1 + (m - 1) * (3 * b + 1) :=
      natDegree_mul_le_of_le ((natDegree_sub_le _ _).trans (by simp)) hp
    have h2 : e.natDegree ≤ 1 + (m - 1) * (3 * b + 1) := by
      rw [he]
      exact (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans h1))
    refine h2.trans ?_
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]; nlinarith
  refine ⟨e ^ 3, natDegree_pow_le.trans ?_, by simp [he], fun z hz => ?_⟩
  · rw [mul_assoc]; exact Nat.mul_le_mul_left 3 hdeg
  have herr := err_le E hm1 rfl hL θ hz
  rw [← hpz z hz] at herr
  have : e.eval z = (mass (3 * b + 1) m : ℂ)⁻¹ * ((mass (3 * b + 1) m : ℂ) -
      (E.pt (1 / m) θ - z) * p.eval z) := by
    rw [he]; simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    rw [mul_sub, inv_mul_cancel₀ hM0]
  rw [eval_pow, norm_pow, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 3
  rw [this, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hM.le, inv_mul_le_iff₀ hM]
  rwa [mul_comm (mass _ m)]

end

end WidomContinuum.Proof.Ker

end
