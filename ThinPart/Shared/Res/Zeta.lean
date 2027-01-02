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

public import ThinPart.Shared.Res.Model
public import ThinPart.Shared.Zf.Continuation
public import ThinPart.Shared.Zf.Mangoldt
public import TauCeti.Analysis.Complex.LocalLogDeriv
public import TauCeti.Analysis.Meromorphic.Divisor

@[expose] public section

set_option linter.all false

/-!
# The logarithmic derivative of a Dedekind zeta function near `1`

`A K u = -ζ'/ζ(1+u)`. By Landau's lemma, `1/u - A K u` is a sum over the zeros of `(s-1)ζ(s)`
near `1`, up to an error polynomial in the size of the field.
-/

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000

noncomputable section

namespace Shared.Res

open Finset Real Filter Topology Set NumberField Shared.Zf Metric

/-- The Dirichlet series of `f` at `1 + u`. -/
def dser (f : ℕ → ℝ) (u : ℝ) : ℝ := ∑' n : ℕ, f n / (n : ℝ) ^ (1 + u)

variable (K : Type) [Field K] [NumberField K]

/-- `-ζ'/ζ(1+u)`. -/
def A (u : ℝ) : ℝ := dser (mangoldt K) u

/-- `ζ(1+u)`. -/
def zeta (u : ℝ) : ℝ := ‖dedekindZeta K (1 + u : ℝ)‖

variable {K} {u : ℝ} {s : ℂ}

theorem hasSum_lseries {f : ℕ → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (h : LSeriesSummable (fun n => (f n : ℂ)) σ) :
    HasSum (fun n : ℕ => f n / (n : ℝ) ^ σ) (LSeries (fun n => (f n : ℂ)) σ).re ∧
      LSeries (fun n => (f n : ℂ)) σ = ((LSeries (fun n => (f n : ℂ)) σ).re : ℂ) := by
  have sum : HasSum (fun n : ℕ => ((f n / (n : ℝ) ^ σ : ℝ) : ℂ)) (LSeries (fun n => (f n : ℂ)) σ) :=
    h.hasSum.congr_fun fun n => by
      simp [LSeries.term_of_ne_zero' (Complex.ofReal_ne_zero.2 hσ.ne'), Complex.ofReal_cpow]
  have real := (Complex.summable_ofReal.1 sum.summable).hasSum
  rw [sum.unique (Complex.hasSum_ofReal.2 real), Complex.ofReal_re]
  exact ⟨real, rfl⟩

theorem hasSum_A (hu : 0 < u) :
    HasSum (fun n : ℕ => mangoldt K n / (n : ℝ) ^ (1 + u)) (A K u) := by
  have := (hasSum_lseries (σ := 1 + u) (by linarith)
    (LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissa_mangoldt_lt (K := K) (by simpa)))).1
  rwa [A, dser, this.tsum_eq]

theorem lseries_eq_A (hu : 0 < u) :
    LSeries (fun n => (mangoldt K n : ℂ)) (1 + u : ℝ) = A K u := by
  obtain ⟨h1, h2⟩ := hasSum_lseries (σ := 1 + u) (by linarith)
    (LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissa_mangoldt_lt (K := K) (by simpa)))
  rw [h2, h1.unique (hasSum_A hu)]

theorem A_nonneg (u : ℝ) : 0 ≤ A K u :=
  tsum_nonneg fun n => div_nonneg mangoldt_nonneg (by positivity)

theorem one_le_zeta (hu : 0 < u) : 1 ≤ zeta K u := by
  have h := (hasSum_dedekindZeta_ofReal K (σ := 1 + u) (by linarith)).1
  have : 1 ≤ idealCount K 1 := by
    have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} :=
      Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) 1
    have : Nonempty {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} := ⟨⟨⊤, by simp⟩⟩
    exact Nat.card_pos
  refine le_trans ?_ (le_hasSum h 1 fun n _ => by positivity)
  simpa using this

theorem zeta_pos (hu : 0 < u) : 0 < zeta K u := one_pos.trans_le (one_le_zeta hu)

theorem zeta_eq (hu : 0 < u) : dedekindZeta K (1 + u : ℝ) = zeta K u :=
  (hasSum_dedekindZeta_ofReal K (by linarith)).2.symm

theorem hasDerivAt_zeta (hu : 0 < u) : HasDerivAt (zeta K) (-(A K u * zeta K u)) u := by
  have h := (hasDerivAt_dedekindZeta (K := K) (s := (1 + u : ℝ)) (by simpa))
  rw [lseries_eq_A hu, zeta_eq hu] at h
  have h2 : HasDerivAt (fun x : ℝ => (dedekindZeta K x).re) (-(A K u * zeta K u)) (1 + u) := by
    simpa using h.real_of_complex
  refine (h2.comp_const_add 1 u).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hu] with x hx
  rw [zeta_eq hx, Complex.ofReal_re]

theorem tendsto_shift : Tendsto (fun u : ℝ => 1 + u) (𝓝[>] 0) (𝓝[>] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun u hu => ?_⟩
  · have : Tendsto (fun u : ℝ => 1 + u) (𝓝 0) (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_id
    simpa using this.mono_left nhdsWithin_le_nhds
  · simpa using hu

theorem tendsto_mul_zeta :
    Tendsto (fun u => u * zeta K u) (𝓝[>] 0) (𝓝 (dedekindZeta_residue K)) := by
  have := (Complex.continuous_re.tendsto _).comp
    ((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp tendsto_shift)
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  simp only [Function.comp, zeta_eq hu]
  simp

variable (K) in
/-- The data of the zeta function of `K`. -/
def data : Data where
  A := A K
  Q u := log (u * zeta K u)
  q0 := log (dedekindZeta_residue K)
  nonneg u _ := A_nonneg u
  deriv u hu := by
    have hz := zeta_pos (K := K) hu
    convert ((hasDerivAt_id' u).fun_mul (hasDerivAt_zeta hu)).log (by positivity) using 1
    field_simp
    ring
  lim := tendsto_mul_zeta.log (dedekindZeta_residue_pos K).ne'

/-! ### Nonvanishing -/

theorem isOpen_re_gt (a : ℝ) : IsOpen {s : ℂ | a < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

theorem norm_lseries_le (hs : 1 < s.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖LSeries (fun n => (mangoldt K n : ℂ)) (s + t)‖ ≤ A K (s.re - 1) := by
  have h1 : HasSum (fun n : ℕ => mangoldt K n / (n : ℝ) ^ s.re) (A K (s.re - 1)) := by
    simpa using hasSum_A (K := K) (sub_pos.2 hs)
  have h2 := (LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (abscissa_mangoldt_lt (K := K) (s := s + t) (by simp; linarith))).hasSum
  refine h2.norm_le_of_bounded h1 fun n => ?_
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · exact div_nonneg mangoldt_nonneg (by positivity)
  · rw [Complex.norm_of_nonneg mangoldt_nonneg]
    exact div_le_div_of_nonneg_left mangoldt_nonneg
      (rpow_pos_of_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)) _)
      (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn)) (by simpa))

theorem zeta_ne_zero (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  intro h0
  set C := A K (s.re - 1)
  let g : ℝ → ℂ := fun t => dedekindZeta K (s + t)
  have hre : ∀ t : ℝ, 0 ≤ t → 1 < (s + t).re := fun t ht => by simp; linarith
  have hg : ∀ t : ℝ, 0 ≤ t → HasDerivAt g
      (-(LSeries (fun n => (mangoldt K n : ℂ)) (s + t) * g t)) t := fun t ht =>
    ((hasDerivAt_dedekindZeta (hre t ht)).comp_const_add s (t : ℂ)).comp_ofReal
  let φ : ℝ → ℝ := fun t => -(((g t).re * (g t).re + (g t).im * (g t).im) * exp (-(2 * C) * t))
  have hφ : ∀ t : ℝ, 0 ≤ t → ∃ d, 0 ≤ d ∧ HasDerivAt φ d t := fun t ht => by
    set l := LSeries (fun n => (mangoldt K n : ℂ)) (s + t)
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hg t ht)
    have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hg t ht)
    have he := ((hasDerivAt_id' t).const_mul (-(2 * C))).exp
    have hd := (((hr.fun_mul hr).fun_add (hi.fun_mul hi)).fun_mul he).fun_neg
    refine ⟨_, ?_, hd⟩
    have hl : -C ≤ l.re := neg_le_of_abs_le ((Complex.abs_re_le_norm l).trans
      (norm_lseries_le hs ht))
    simp only [Function.comp, Complex.reCLM_apply, Complex.imCLM_apply, Complex.neg_re,
      Complex.neg_im, Complex.mul_re, Complex.mul_im]
    have := mul_nonneg (mul_nonneg (show 0 ≤ C + l.re by linarith)
      (add_nonneg (mul_self_nonneg (g t).re) (mul_self_nonneg (g t).im)))
      (exp_pos (-(2 * C) * t)).le
    linarith
  choose! d hd0 hd using hφ
  have hmono : MonotoneOn φ (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht).1).hasDerivWithinAt)
      fun t ht => hd0 t (interior_subset ht).1
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, g t = 0 := fun t ht => by
    have := hmono (left_mem_Icc.2 zero_le_one) ht ht.1
    simp only [φ, g, Complex.ofReal_zero, add_zero, h0, Complex.zero_re, Complex.zero_im,
      mul_zero, add_zero, zero_mul, neg_zero, neg_nonneg] at this
    have h3 := nonpos_of_mul_nonpos_left this (exp_pos _)
    have h4 : Complex.normSq (g t) ≤ 0 := h3
    exact Complex.normSq_eq_zero.1 (le_antisymm h4 (Complex.normSq_nonneg _))
  have han := (differentiableOn_dedekindZeta K).analyticOnNhd (isOpen_re_gt 1)
  have hcl : s ∈ closure ({z | dedekindZeta K z = 0} \ {s}) := by
    have := map_mem_closure (f := fun t : ℝ => s + t) (s := Ioc 0 1) (x := 0)
      (t := {z | dedekindZeta K z = 0} \ {s}) (by fun_prop) (by simp)
      fun t ht => ⟨hz t ⟨ht.1.le, ht.2⟩, by simpa using ht.1.ne'⟩
    simpa using this
  have := han.eqOn_zero_of_preconnected_of_mem_closure
    (convex_halfSpace_re_gt 1).isPreconnected hs hcl (show ((1 + 1 : ℝ) : ℂ) ∈ {s : ℂ | 1 < s.re}
      by simp)
  have h5 := one_le_zeta (K := K) one_pos
  rw [zeta, this] at h5; norm_num at h5

/-! ### Landau's lemma -/

section cont
variable {Z : ℂ → ℂ} (hZ : DifferentiableOn ℂ Z {s | 0 < s.re})
  (agrees : ∀ s, 1 < s.re → Z s = (s - 1) * dedekindZeta K s)
include agrees

theorem cont_ne_zero (hs : 1 < s.re) : Z s ≠ 0 := by
  rw [agrees s hs]
  exact mul_ne_zero (sub_ne_zero.2 (by rintro rfl; simp at hs)) (zeta_ne_zero hs)

theorem cont_eq (hu : 0 < u) : Z (1 + u : ℝ) = (u * zeta K u : ℝ) := by
  rw [agrees _ (by simpa), zeta_eq hu]; push_cast; ring

theorem logDeriv_cont (hu : 0 < u) : logDeriv Z (1 + u : ℝ) = (1 / u - A K u : ℝ) := by
  have hs : 1 < ((1 + u : ℝ) : ℂ).re := by simpa
  have near : Z =ᶠ[𝓝 ((1 + u : ℝ) : ℂ)] fun s => (s - 1) * dedekindZeta K s :=
    eventually_of_mem ((isOpen_re_gt 1).mem_nhds hs) agrees
  rw [logDeriv_apply, near.deriv_eq,
    (((hasDerivAt_id' _).sub_const 1).fun_mul (hasDerivAt_dedekindZeta hs)).deriv,
    agrees _ hs, lseries_eq_A hu, zeta_eq hu]
  have h1 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu.ne'
  have h2 : (zeta K u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (zeta_pos hu).ne'
  push_cast
  rw [add_sub_cancel_left]
  field_simp
  ring

include hZ in
theorem cont_one_ne_zero : Z 1 ≠ 0 := fun zero => by
  have continuous : ContinuousAt (fun x : ℝ => Z x) 1 :=
    (hZ.continuousOn.continuousAt ((isOpen_re_gt 0).mem_nhds (by simp))).comp
      Complex.continuous_ofReal.continuousAt
  have := tendsto_nhds_unique_of_eventuallyEq continuous.continuousWithinAt.tendsto
    (tendsto_sub_one_mul_dedekindZeta_nhdsGT K) (eventually_nhdsWithin_of_forall fun x hx => agrees x hx)
  exact dedekindZeta_residue_ne_zero K (by simpa [zero] using this.symm)

end cont

theorem landau_const {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    4 * (5 / 4 + d) / (5 / 4 - d) ^ 2 +
      5 / 4 / (((11 / 8) ^ 2 - 5 / 4 * d) * log (11 / 8 / (5 / 4))) ≤ 256 := by
  have hl : 1 / 11 ≤ log (11 / 8 / (5 / 4)) := by
    have := one_sub_inv_le_log_of_pos (x := 11 / 8 / (5 / 4)) (by norm_num)
    norm_num at this ⊢; linarith
  have h1 : 4 * (5 / 4 + d) / (5 / 4 - d) ^ 2 ≤ 144 := by
    rw [div_le_iff₀ (pow_pos (by linarith) _)]
    nlinarith
  have h2 : 5 / 4 / (((11 / 8) ^ 2 - 5 / 4 * d) * log (11 / 8 / (5 / 4))) ≤ 112 := by
    have : 1 / 2 ≤ (11 / 8) ^ 2 - 5 / 4 * d := by linarith
    rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    nlinarith
  linarith

/-- **Partial fractions near `1`.** -/
theorem exists_partial_fractions : ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
    ∃ (S : Finset (Σ _ : ℂ, ℕ)), (∀ i ∈ S, i.1.re ≤ 1 ∧ i.1 ≠ 1) ∧
      ∀ u, 0 < u → u ≤ 1 → |1 / u - A K u - ∑ i ∈ S, fr (1 - i.1.re) i.1.im u| ≤
        fieldSize K ^ c := by
  obtain ⟨c, hc⟩ := exists_continuation
  refine ⟨c + 8, fun K _ _ => ?_⟩
  obtain ⟨Z, hZ, agrees, hM⟩ := hc K
  have hsub : closedBall (2 : ℂ) (11 / 8) ⊆ ball 2 (3 / 2) :=
    closedBall_subset_ball (by norm_num)
  have han : AnalyticOnNhd ℂ Z (closedBall 2 (11 / 8)) :=
    (hZ.analyticOnNhd (isOpen_re_gt 0)).mono fun s hs =>
      show (0 : ℝ) < s.re by linarith [(re_mem_of_mem_disc (hsub hs)).1]
  set D := MeromorphicOn.divisor Z (closedBall 2 (5 / 4)) with hDdef
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall _ _)
  have hsub' : closedBall (2 : ℂ) (5 / 4) ⊆ closedBall 2 (11 / 8) :=
    closedBall_subset_closedBall (by norm_num)
  have hD : ∀ ρ, 0 ≤ D ρ := fun ρ => MeromorphicOn.AnalyticOnNhd.divisor_nonneg (han.mono hsub') ρ
  have hz : ∀ ρ ∈ hfin.toFinset, Z ρ = 0 := fun ρ hρ => by
    by_contra hne
    have hρ' := hfin.mem_toFinset.1 hρ
    exact hρ' ((han ρ (hsub' (D.supportWithinDomain hρ'))).divisor_apply_eq_zero hne)
  refine ⟨hfin.toFinset.sigma fun ρ => range (D ρ).toNat, fun i hi => ?_, fun u hu hu1 => ?_⟩
  · have := hz _ (mem_sigma.1 hi).1
    exact ⟨not_lt.1 fun h => cont_ne_zero agrees h this,
      fun h => cont_one_ne_zero hZ agrees (h ▸ this)⟩
  set z : ℂ := ((1 + u : ℝ) : ℂ)
  have hd : ‖z - 2‖ = 1 - u := by
    rw [show z - 2 = ((u - 1 : ℝ) : ℂ) by simp only [z]; push_cast; ring, Complex.norm_real,
      Real.norm_of_nonpos (by linarith)]; ring
  have hL := han.norm_logDeriv_sub_finsum_divisor_le (r := 5 / 4) (M := exp (fieldSize K ^ c))
    (by norm_num) (fun w hw => hM w (hsub (sphere_subset_closedBall hw)))
    (z := z) (by rw [hd]; linarith) (cont_ne_zero agrees (by simpa [z]))
  rw [← hDdef, hd, log_exp, logDeriv_cont agrees hu,
    finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun ρ hρ => by
      rw [Set.Finite.coe_toFinset]; intro h; simp [h] at hρ] at hL
  have hre : (∑ ρ ∈ hfin.toFinset, (D ρ : ℂ) / (z - ρ)).re =
      ∑ i ∈ hfin.toFinset.sigma fun ρ => range (D ρ).toNat, fr (1 - i.1.re) i.1.im u := by
    rw [Complex.re_sum, sum_sigma]
    refine sum_congr rfl fun ρ _ => ?_
    have : ((D ρ).toNat : ℝ) = D ρ := by exact_mod_cast Int.toNat_of_nonneg (hD ρ)
    simp only [sum_const, card_range, nsmul_eq_mul, this, div_eq_mul_inv (D ρ : ℂ),
      Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero,
      Complex.inv_re, Complex.normSq_apply, fr, z]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring_nf
  have h3 := (Complex.abs_re_le_norm _).trans hL
  rw [Complex.sub_re, Complex.ofReal_re, hre] at h3
  refine h3.trans ?_
  have h4 := two_le_fieldSize K
  rw [pow_add, mul_comm (fieldSize K ^ c)]
  exact mul_le_mul ((landau_const (by linarith) (by linarith)).trans
    (by exact_mod_cast pow_le_pow_left₀ zero_le_two h4 8)) le_rfl (by positivity) (by positivity)

/-- **The model for a Dedekind zeta function.** -/
theorem exists_model_data : ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (E : ℝ),
    fieldSize K ^ c ≤ E → ∃ b, (data K).Model b (200 * E) (1 / (16 * E)) := by
  obtain ⟨c, hc⟩ := exists_partial_fractions
  refine ⟨c, fun K _ _ E hE => ?_⟩
  obtain ⟨S, hS, hD⟩ := hc K
  have h1 : 1 ≤ fieldSize K ^ c := one_le_pow₀ (one_le_two.trans (two_le_fieldSize K))
  obtain ⟨b, -, hb⟩ := (data K).exists_model S (fun i => 1 - i.1.re) (fun i => i.1.im)
    (E := E) (T := 1) (by linarith) ((div_le_one (by linarith)).2 (by linarith))
    (fun i hi => ⟨sub_nonneg.2 (hS i hi).1, by
      have := Complex.normSq_pos.2 (sub_ne_zero.2 (hS i hi).2.symm)
      rw [Complex.normSq_apply] at this
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at this
      linarith⟩)
    fun u hu hu1 => (hD u hu hu1).trans hE
  exact ⟨b, hb⟩

end Shared.Res
end
