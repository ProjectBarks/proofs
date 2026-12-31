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

public import Fried.Full.Assemble.Basic

/-! The limit of the scaled target and the positive top coefficients in Proposition 9.3. -/

@[expose] public section


set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Fried.Full.Assemble

open Finset Filter Topology
open Fried.Core.Build (rcomb_add)

noncomputable section

variable (R : Roots)

/-! ### The scaled target -/

lemma tend_shift {α : Type} {l : Filter α} {f : ℕ → α} (h : Tendsto f atTop l) (d : ℕ) :
    Tendsto (fun t => f (t + d)) atTop l := h.comp (tendsto_add_atTop_nat d)

lemma tend_inv_μ : Tendsto (fun t : ℕ => (R.μ : ℂ)⁻¹ ^ t) atTop (𝓝 0) := by
  refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (μ_pos R).le]
  exact inv_lt_one_of_one_lt₀ R.hμ

/-- `μ^{-d} 𝒩_t (ξ^{t+d} + ξ^{-(t+d)})` at `θ`. -/
def kern (t d : ℕ) (θ : R.Θ) : ℂ :=
  (R.μ : ℂ)⁻¹ ^ d * ((amp R θ ^ t)⁻¹ * (R.b θ ^ (t + d) + (R.b θ ^ (t + d))⁻¹))

lemma kern_eq {θ : R.Θ} (h : ‖R.b θ‖ ≠ 1) (t d : ℕ) :
    kern R t d θ = (amp R θ / R.μ) ^ d +
      (R.μ : ℂ)⁻¹ ^ d * ((amp R θ)⁻¹ ^ t * ((amp R θ)⁻¹ ^ t * (amp R θ)⁻¹ ^ d)) := by
  have ha := amp_ne R θ
  have e : R.b θ ^ (t + d) + (R.b θ ^ (t + d))⁻¹ = amp R θ ^ (t + d) + (amp R θ ^ (t + d))⁻¹ := by
    unfold amp
    rw [ite_eq_right h]
    split_ifs
    · rfl
    · rw [inv_pow, inv_inv, add_comm]
  rw [kern, e]
  have e2 : (amp R θ ^ t)⁻¹ * amp R θ ^ t = 1 := inv_mul_cancel₀ (pow_ne_zero _ ha)
  simp only [pow_add, div_eq_mul_inv, mul_pow, mul_inv, inv_pow]
  linear_combination ((R.μ ^ d)⁻¹ * amp R θ ^ d) * e2

lemma tend_kern (s d : ℕ) (θ : R.Θ) :
    Tendsto (fun k : ℕ => kern R (k + s) (k + d) θ) atTop
      (𝓝 (if θ = R.o ∨ θ = R.iv R.o then 1 else 0)) := by
  have hμ : (R.μ : ℂ) ≠ 0 := by exact_mod_cast (μ_pos R).ne'
  have hi := tend_shift (tend_inv_μ R) d
  by_cases hc : ‖R.b θ‖ = 1
  · have hne : ¬ (θ = R.o ∨ θ = R.iv R.o) := by
      rintro (rfl | rfl)
      · rw [norm_o] at hc; linarith [R.hμ]
      · rw [norm_iv, norm_o, inv_eq_one] at hc; linarith [R.hμ]
    rw [ite_eq_right hne, tendsto_zero_iff_norm_tendsto_zero]
    have := hi.norm.mul_const 2
    rw [norm_zero, zero_mul] at this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) this
    simp only [kern, amp, hc, ↓reduceIte, one_pow, inv_one, one_mul, norm_mul]
    gcongr
    refine (norm_add_le _ _).trans ?_
    simp [hc]; norm_num
  have hamp : 1 < ‖amp R θ‖ := by
    refine lt_of_le_of_ne (one_le_amp R θ) fun e => hc ?_
    unfold amp at e
    rw [ite_eq_right hc] at e
    split_ifs at e
    · exact e.symm
    · rw [norm_inv, eq_comm, inv_eq_one] at e; exact e
  have hx1 : Tendsto (fun t : ℕ => (amp R θ)⁻¹ ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hamp)
  have hx := tend_shift hx1 s
  have htail := hi.mul (hx.mul (hx.mul (tend_shift hx1 d)))
  have hmain : Tendsto (fun t : ℕ => (amp R θ / R.μ) ^ t) atTop
      (𝓝 (if θ = R.o ∨ θ = R.iv R.o then 1 else 0)) := by
    split_ifs with h
    · have : amp R θ = R.μ := by rcases h with rfl | rfl <;> simp [amp_iv, amp_o]
      simp [this, hμ]
    · rw [not_or] at h
      refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (μ_pos R).le, div_lt_one (μ_pos R)]
      exact amp_lt R h.1 h.2
  have := (tend_shift hmain d).add htail
  simp only [mul_zero, add_zero] at this
  exact this.congr fun k => (kern_eq R hc _ _).symm

lemma T_apply (p : Bool → R.E) (m : ℕ) (k : Bool × Bool) (θ : R.Θ) :
    R.T p m (k, θ) = (R.b θ ^ m + (R.b θ ^ m)⁻¹) * p k.2 θ := by
  obtain ⟨_ | _, r⟩ := k <;> simp [Roots.T, Roots.pw]

lemma tend_T (ν : ℝ) (p : Bool → R.E) (s d : ℕ) :
    Tendsto (fun k : ℕ => (((R.μ ^ (k + d))⁻¹ : ℝ) : ℂ) •
      Nh R ν (k + s) (R.T p (k + s + (k + d)))) atTop (𝓝 (R.y (qq R ν p))) := by
  refine tendsto_pi_nhds.2 ?_
  rintro ⟨j, θ⟩
  have := (tend_kern R s d θ).mul_const (qq R ν p j.2 θ)
  have e : (if θ = R.o ∨ θ = R.iv R.o then (1 : ℂ) else 0) * qq R ν p j.2 θ = R.y (qq R ν p) (j, θ) := by
    unfold Roots.y; simp only; split_ifs <;> simp
  rw [e] at this
  refine this.congr fun k => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Nh_apply, T_apply, kern, qq]
  push_cast
  rw [inv_pow]; ring

/-- A fixed lattice correction does not change the limit. -/
lemma tend_T_sub (ν : ℝ) (p : Bool → R.E) (s d : ℕ) (Z : R.V) :
    Tendsto (fun k : ℕ => (((R.μ ^ (k + d))⁻¹ : ℝ) : ℂ) •
      Nh R ν (k + s) (R.T p (k + s + (k + d)) - Z)) atTop (𝓝 (R.y (qq R ν p))) := by
  have hZ : Tendsto (fun k : ℕ => (((R.μ ^ (k + d))⁻¹ : ℝ) : ℂ) • Nh R ν (k + s) Z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := (tend_shift (tend_inv_μ R) d).norm.mul_const ‖Nh R ν 0 Z‖
    rw [norm_zero, zero_mul] at this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) this
    rw [norm_smul]
    push_cast
    rw [inv_pow]
    exact mul_le_mul_of_nonneg_left (N_down_le R ν _ Z) (norm_nonneg _)
  simpa [smul_sub] using (tend_T R ν p s d).sub hZ

/-! ### Continuity in the phase -/

lemma cont_coef (τ : R.I) (side : Bool) (θ : R.Θ) :
    ContinuousOn (fun ω => R.coef ω τ side θ) {ω | R.Phase ω} := by
  unfold Roots.coef
  by_cases hc : ‖R.b θ‖ = 1
  · simp only [hc, ↓reduceIte]
    have hφ : ContinuousOn (fun ω : R.E => ω θ * (R.b θ ^ (τ.2.2.1 : ℕ))⁻¹) {ω | R.Phase ω} := by
      fun_prop
    split_ifs
    · exact hφ
    · refine hφ.inv₀ fun ω hω => mul_ne_zero ?_ (inv_ne_zero (pow_ne_zero _ (b_ne R θ)))
      exact norm_pos_iff.1 (by rw [(hω.2 θ).1 hc]; exact one_pos)
  · simp only [hc, ↓reduceIte]; exact continuousOn_const

lemma cont_L (q : Bool → R.E) (τ : R.I) :
    ContinuousOn (fun ω => R.L q ω τ) {ω | R.Phase ω} := by
  refine continuousOn_pi.2 ?_
  rintro ⟨⟨s, r⟩, θ⟩
  simp only [Roots.L, mk'_apply]
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs
  exacts [(cont_coef R τ _ θ).mul continuousOn_const, continuousOn_const,
    (cont_coef R τ _ θ).mul continuousOn_const, continuousOn_const]

/-! ### Positive coefficients at the top scale -/

/-- Targets tending to `y_q` have uniformly positive coefficients at large scales. -/
lemma eventually_pos {q : Bool → R.E} {δ κ : ℝ} {t₀ : ℕ} (hδ : 0 < δ) (hκ : 0 < κ)
    (hclose : Tendsto (fun t => R.Lt q t - R.L q (R.phase t)) atTop (𝓝 0))
    (hph : ∀ t, R.Phase (R.phase t)) (hcpt : IsCompact {ω | R.Phase ω})
    (hch : ∀ ω, R.Phase ω → ∃ c : R.I → ℝ, (∀ τ, δ ≤ c τ) ∧ rcomb (R.L q ω) c = R.y q)
    (hsol : ∀ t ≥ t₀, ∀ Z, R.W q Z → Sym R.σ Z →
      ∃ c, rcomb (R.Lt q t) c = Z ∧ ‖c‖ ≤ κ * ‖Z‖)
    (hcol : ∀ t τ, R.W q (R.Lt q t τ) ∧ Sym R.σ (R.Lt q t τ))
    (s : ℕ) (w : ℕ → R.V) (hw : ∀ k, R.W q (w k) ∧ Sym R.σ (w k))
    (hlim : Tendsto w atTop (𝓝 (R.y q))) :
    ∀ᶠ k in atTop, ∃ c : R.I → ℝ, (∀ τ, δ / 2 ≤ c τ) ∧ rcomb (R.Lt q (k + s)) c = w k := by
  by_contra hno
  rw [not_eventually] at hno
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hno
  obtain ⟨ω, hω, ψ, hψ, hconv⟩ := hcpt.tendsto_subseq (x := fun n => R.phase (φ n + s))
    fun n => hph _
  have hidx : Tendsto (fun n => φ (ψ n)) atTop atTop := (hφ.comp hψ).tendsto_atTop
  have hidx' : Tendsto (fun n => φ (ψ n) + s) atTop atTop := (tendsto_add_atTop_nat s).comp hidx
  obtain ⟨c, hc, hcy⟩ := hch ω hω
  have hconv' : Tendsto (fun n => R.phase (φ (ψ n) + s)) atTop (𝓝[{ω | R.Phase ω}] ω) :=
    tendsto_nhdsWithin_iff.2 ⟨hconv, Eventually.of_forall fun n => hph _⟩
  have hLt : ∀ τ, Tendsto (fun n => R.Lt q (φ (ψ n) + s) τ) atTop (𝓝 (R.L q ω τ)) := fun τ => by
    have := (tendsto_pi_nhds.1 (hclose.comp hidx') τ).add ((cont_L R q τ ω hω).tendsto.comp hconv')
    simpa using this
  have hrc : Tendsto (fun n => rcomb (R.Lt q (φ (ψ n) + s)) c) atTop (𝓝 (R.y q)) := by
    rw [← hcy]
    exact tendsto_finsetSum _ fun τ _ => (hLt τ).const_smul (c τ : ℂ)
  have hr := (hlim.comp hidx).sub hrc
  rw [sub_self, tendsto_zero_iff_norm_tendsto_zero] at hr
  obtain ⟨n, hn, ht⟩ := ((hr.eventually (gt_mem_nhds (show (0 : ℝ) < δ / (2 * κ) by positivity))).and
    (hidx'.eventually_ge_atTop t₀)).exists
  obtain ⟨e, he, hen⟩ := hsol _ ht _ (W_sub R (hw (φ (ψ n))).1 (W_rcomb R (fun τ => (hcol (φ (ψ n) + s) τ).1) c))
    (sym_sub (hw _).2 (sym_rcomb (fun τ => (hcol (φ (ψ n) + s) τ).2) c))
  refine hbad (ψ n) ⟨c + e, fun τ => ?_, ?_⟩
  · have h1 : |e τ| ≤ δ / 2 := by
      refine ((norm_le_pi_norm e τ).trans hen).trans ?_
      simp only [Function.comp] at hn
      rw [lt_div_iff₀ (by positivity)] at hn; linarith
    have := neg_abs_le (e τ); have := hc τ
    simp only [Pi.add_apply]; linarith
  · rw [show rcomb (R.Lt q (φ (ψ n) + s)) (c + e) = rcomb _ c + rcomb _ e from rcomb_add _ _ _, he,
      add_sub_cancel]

lemma tend_close {q : Bool → R.E} {C₁ β : ℝ} (hβ : 1 < β)
    (h : ∀ t : ℕ, Fintype.card R.Θ ≤ t → ∀ τ, ‖R.Lt q t τ - R.L q (R.phase t) τ‖ ≤ C₁ / β ^ t) :
    Tendsto (fun t => R.Lt q t - R.L q (R.phase t)) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun τ => ?_
  rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by linarith : 0 ≤ β))
    (inv_lt_one_of_one_lt₀ hβ)).const_mul C₁
  rw [mul_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ this
  filter_upwards [eventually_ge_atTop (Fintype.card R.Θ)] with t ht
  simpa [div_eq_mul_inv] using h t ht τ

end

end Fried.Full.Assemble
