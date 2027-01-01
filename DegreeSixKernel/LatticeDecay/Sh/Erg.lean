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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LatticeDecay.Sh.Comb
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Mean ergodic averages in the plane -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace LatticeDecay.Sh

noncomputable section

open Finset MeasureTheory Complex Filter Topology

/-- Sum of the first `N` multiples of `u`. -/
def geo (u : Pl) : ℕ → Cb
  | 0 => []
  | N + 1 => ((N : ℝ) • u, 1) :: geo u N

theorem mul_geo (u ξ : Pl) (N : ℕ) : Cb.mul (geo u N) ξ = ∑ k ∈ range N, ch ξ u ^ k := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [geo, Cb.mul_cons, ih, sum_range_succ, add_comm]
    simp only [ch, inner_smul_right, ← exp_nat_mul, ofReal_one, one_mul]
    congr 2; push_cast; ring

/-- One-dimensional Cesàro mean with step `u/n` and `n²` terms. -/
def ces (u : Pl) (n : ℕ) : Cb := Cb.sc ((n : ℝ) ^ 2)⁻¹ (geo ((n : ℝ)⁻¹ • u) (n ^ 2))

theorem mul_ces (u ξ : Pl) (n : ℕ) :
    Cb.mul (ces u n) ξ = ((n : ℂ) ^ 2)⁻¹ * ∑ k ∈ range (n ^ 2), ch ξ ((n : ℝ)⁻¹ • u) ^ k := by
  rw [ces, Cb.mul_sc, mul_geo]; push_cast; rfl

theorem norm_ces_le (u ξ : Pl) (n : ℕ) : ‖Cb.mul (ces u n) ξ‖ ≤ 1 := by
  rw [mul_ces, norm_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : ‖∑ k ∈ range (n ^ 2), ch ξ ((n : ℝ)⁻¹ • u) ^ k‖ ≤ (n : ℝ) ^ 2 :=
    (norm_sum_le _ _).trans (by simp [norm_ch])
  rw [norm_inv, norm_pow, norm_natCast, inv_mul_le_iff₀ (by positivity), mul_one]
  exact this

theorem mul_ces_zero (u ξ : Pl) {n : ℕ} (hn : 0 < n) (h : inner ℝ ξ u = 0) :
    Cb.mul (ces u n) ξ = 1 := by
  rw [mul_ces]
  simp only [ch, inner_smul_right, h, mul_zero, ofReal_zero, zero_mul, exp_zero, one_pow,
    sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast
  exact inv_mul_cancel₀ (by exact_mod_cast (pow_pos hn 2).ne')

theorem tendsto_ces (u ξ : Pl) (h : inner ℝ ξ u ≠ 0) :
    Tendsto (fun n ↦ Cb.mul (ces u n) ξ) atTop (𝓝 0) := by
  set θ := inner ℝ ξ u
  have hθ : 0 < |θ| := abs_pos.2 h
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ 2 * Real.pi / |θ| / n) ?_
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop ⌈|θ|⌉₊, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hle : |θ| ≤ n := Nat.ceil_le.1 hn
  set φ := (n : ℝ)⁻¹ * θ
  have hφ : |φ| = |θ| / n := by simp [φ, abs_mul, div_eq_inv_mul]
  have hφ1 : |φ| ≤ 1 := by rw [hφ, div_le_one hn']; exact hle
  have hs : 2 / Real.pi * |φ| ≤ ‖ch ξ ((n : ℝ)⁻¹ • u) - 1‖ := by
    refine le_trans ?_ ((abs_im_le_norm _))
    rw [ch, inner_smul_right, sub_im, exp_ofReal_mul_I_im, one_im, sub_zero]
    change _ ≤ |Real.sin φ|
    have hpi : |φ| ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
    have := Real.mul_le_sin (abs_nonneg φ) hpi
    rcases le_total 0 φ with h | h
    · rw [abs_of_nonneg h] at this ⊢; exact this.trans (le_abs_self _)
    · rw [abs_of_nonpos h, Real.sin_neg] at this
      rw [abs_of_nonpos h]; exact this.trans (neg_le_abs _)
  set z := ch ξ ((n : ℝ)⁻¹ • u)
  have hg : ‖∑ k ∈ range (n ^ 2), z ^ k‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    simp [z, norm_ch]; norm_num
  have hpos : 0 < 2 / Real.pi * |φ| := by rw [hφ]; positivity
  have hg2 : ‖∑ k ∈ range (n ^ 2), z ^ k‖ ≤ 2 / (2 / Real.pi * |φ|) := by
    rw [le_div_iff₀ hpos]
    exact (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans hg
  rw [mul_ces, norm_mul, norm_inv, norm_pow, norm_natCast]
  calc _ ≤ ((n : ℝ) ^ 2)⁻¹ * (2 / (2 / Real.pi * |φ|)) := by gcongr
    _ = Real.pi / |θ| / n := by rw [hφ]; field_simp
    _ ≤ _ := by gcongr; linarith [Real.pi_pos]

/-- Two-dimensional Cesàro mean. -/
def erg (n : ℕ) : Cb := Cb.comp (ces (pt 1 0) n) (ces (pt 0 1) n)

theorem norm_erg_le (ξ : Pl) (n : ℕ) : ‖Cb.mul (erg n) ξ‖ ≤ 1 := by
  rw [erg, Cb.mul_comp, norm_mul]
  exact mul_le_one₀ (norm_ces_le _ _ _) (norm_nonneg _) (norm_ces_le _ _ _)

theorem mul_erg_zero {n : ℕ} (hn : 0 < n) : Cb.mul (erg n) 0 = 1 := by
  rw [erg, Cb.mul_comp, mul_ces_zero _ _ hn (by simp), mul_ces_zero _ _ hn (by simp), one_mul]

theorem tendsto_erg {ξ : Pl} (h : ξ ≠ 0) : Tendsto (fun n ↦ Cb.mul (erg n) ξ) atTop (𝓝 0) := by
  simp only [erg, Cb.mul_comp]
  by_cases h0 : ξ 0 = 0
  · have h1 : inner ℝ ξ (pt 0 1) ≠ 0 := by
      rw [inner_pl]; simp only [pt_zero, pt_one, mul_zero, mul_one, zero_add]
      exact fun h1 ↦ h (pl_ext h0 h1)
    refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_ces _ _ h1))
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_ces_le _ _ _)
  · have h0' : inner ℝ ξ (pt 1 0) ≠ 0 := by rw [inner_pl]; simpa using h0
    refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_ces _ _ h0'))
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_ces_le _ _ _)

/-- The indicator of the origin. -/
def ind0 (ξ : Pl) : ℂ := if ξ = 0 then 1 else 0

theorem tendsto_erg' (ξ : Pl) : Tendsto (fun n ↦ Cb.mul (erg n) ξ) atTop (𝓝 (ind0 ξ)) := by
  by_cases h : ξ = 0
  · subst h
    rw [ind0, if_pos rfl]
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ (mul_erg_zero hn).symm)
  · rw [ind0, if_neg h]; exact tendsto_erg h

theorem meas_ind0 : Measurable ind0 :=
  Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const

theorem norm_sub_ind0_le (c : Cb) (ξ : Pl) : ‖Cb.mul c ξ - ind0 ξ‖ ≤ Cb.wt c + 1 := by
  refine (norm_sub_le _ _).trans (add_le_add (Cb.norm_mul_le _ _) ?_)
  unfold ind0; split_ifs <;> simp

namespace Rep
variable {E : Type} [AddCommGroup E] [Module ℝ E] {R : PRep E} {x : E}

/-- Squared distance between a combination and the invariant projection. -/
def dist0 (R : PRep E) (x : E) (c : Cb) : ℝ := ∫ ξ, ‖Cb.mul c ξ - ind0 ξ‖ ^ 2 ∂R.spec x

theorem dist0_nonneg (x : E) (c : Cb) : 0 ≤ R.dist0 x c := integral_nonneg fun _ ↦ by positivity

theorem integ_dist0 (x : E) (c : Cb) :
    Integrable (fun ξ ↦ ‖Cb.mul c ξ - ind0 ξ‖ ^ 2) (R.spec x) := by
  refine Integrable.of_bound (C := (Cb.wt c + 1) ^ 2)
    (((Cb.cont_mul c).measurable.sub meas_ind0).norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_ind0_le c ξ) 2

theorem tendsto_dist0 (x : E) : Tendsto (fun n ↦ R.dist0 x (erg n)) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := R.spec x) (F := fun n ξ ↦
    ‖Cb.mul (erg n) ξ - ind0 ξ‖ ^ 2) (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ 4)
    (fun n ↦ (((Cb.cont_mul _).measurable.sub meas_ind0).norm.pow_const 2).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ ae_of_all _ fun ξ ↦ ?_) (ae_of_all _ fun ξ ↦ ?_)
  · rw [integral_zero] at h; exact h
  · rw [Real.norm_of_nonneg (by positivity)]
    have : ‖Cb.mul (erg n) ξ - ind0 ξ‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have := norm_erg_le ξ n
      unfold ind0; split_ifs <;> simp <;> linarith
    nlinarith [norm_nonneg (Cb.mul (erg n) ξ - ind0 ξ)]
  · simpa using ((tendsto_erg' ξ).sub_const (ind0 ξ)).norm.pow 2

theorem n2_ev_sub_le (hc : R.Cont) (x : E) (c d : Cb) :
    R.n2 (R.ev x c - R.ev x d) ≤ 2 * R.dist0 x c + 2 * R.dist0 x d := by
  rw [← ev_sub, n2_ev hc, dist0, dist0, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integ_dist0 x c).const_mul 2) ((integ_dist0 x d).const_mul 2)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
    (((integ_dist0 x c).const_mul 2).add ((integ_dist0 x d).const_mul 2)) (ae_of_all _ fun ξ ↦ ?_)
  simp only [Cb.mul_sub]
  have h1 := norm_sub_le_norm_sub_add_norm_sub (Cb.mul c ξ) (ind0 ξ) (Cb.mul d ξ)
  rw [norm_sub_rev (ind0 ξ)] at h1
  nlinarith [norm_nonneg (Cb.mul c ξ - Cb.mul d ξ), norm_nonneg (Cb.mul c ξ - ind0 ξ),
    norm_nonneg (Cb.mul d ξ - ind0 ξ), sq_nonneg (‖Cb.mul c ξ - ind0 ξ‖ - ‖Cb.mul d ξ - ind0 ξ‖)]

theorem dist0_shift (x : E) (v : Pl) (c : Cb) : R.dist0 x (Cb.comp [(v, 1)] c) = R.dist0 x c := by
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [Cb.mul_comp, Cb.mul_cons, Cb.mul_nil, ofReal_one, one_mul, add_zero]
  have : ind0 ξ = ch ξ v * ind0 ξ := by
    unfold ind0; split_ifs with h
    · simp [h, ch]
    · simp
  conv_lhs => rw [this]
  rw [← mul_sub, norm_mul, norm_ch, one_mul]

theorem dist0_one (hc : R.Cont) (x : E) : R.dist0 x [(0, 1)] = R.n2 x - R.sm x {0} := by
  have h : (fun ξ ↦ ‖Cb.mul [(0, 1)] ξ - ind0 ξ‖ ^ 2) = ({0}ᶜ : Set Pl).indicator fun _ ↦ 1 := by
    funext ξ
    by_cases h : ξ = 0 <;> simp [ind0, ch, h]
  rw [dist0, h, integral_indicator_const _ (measurableSet_singleton 0).compl, smul_eq_mul, mul_one,
    ← sm_add_compl hc x (measurableSet_singleton 0)]
  simp [sm]

end Rep

end

end LatticeDecay.Sh
end
