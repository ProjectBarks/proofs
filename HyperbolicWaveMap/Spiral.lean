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

public import HyperbolicWaveMap.Interface

/-!
# The inner spiral

Comparison tools for differential inequalities and the convergence of the amplitude of an
orbit of the inner (Gelfand) system.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

@[expose] public section

section
/-!
## Scalar comparison tools for differential inequalities
-/

open Set Filter Topology Real

namespace WaveMapProof.Fwd

/-- A function with nonpositive derivative on `[a, b]` does not increase. -/
theorem le_of_deriv_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (h : ∀ t ∈ Icc a b, f' t ≤ 0) : f b ≤ f a := by
  have := image_le_of_deriv_right_le_deriv_boundary (f := f) (f' := f') (a := a) (b := b)
    (B := fun _ => f a) (B' := fun _ => 0)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt) le_rfl
    continuousOn_const (fun t _ => (hasDerivAt_const t (f a)).hasDerivWithinAt)
    (fun t ht => h t (Ico_subset_Icc_self ht)) (right_mem_Icc.2 hab)
  exact this

/-- A function with nonnegative derivative on `[a, b]` does not decrease. -/
theorem le_of_deriv_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (h : ∀ t ∈ Icc a b, 0 ≤ f' t) : f a ≤ f b := by
  have := le_of_deriv_nonpos (f := fun t => -f t) (f' := fun t => -f' t) hab
    (fun t ht => (hf t ht).neg) (fun t ht => neg_nonpos.2 (h t ht))
  simpa using this

/-- Derivative of `exp (c * t)`. -/
theorem hasDerivAt_exp_mul (c t : ℝ) : HasDerivAt (fun t => exp (c * t)) (c * exp (c * t)) t := by
  have := ((hasDerivAt_id t).const_mul c).exp
  simpa [mul_comm] using this

/-- Integrating factor comparison: if `f' ≤ ψ' * f` on `[a, b]` then `f b ≤ f a * exp (ψ b - ψ a)`. -/
theorem le_mul_exp_of_deriv_le {f f' ψ ψ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hψ : ∀ t ∈ Icc a b, HasDerivAt ψ (ψ' t) t)
    (h : ∀ t ∈ Icc a b, f' t ≤ ψ' t * f t) : f b ≤ f a * exp (ψ b - ψ a) := by
  have key := le_of_deriv_nonpos (f := fun t => f t * exp (-ψ t))
    (f' := fun t => (f' t - ψ' t * f t) * exp (-ψ t)) hab
    (fun t ht => by
      have := (hf t ht).mul (hψ t ht).neg.exp
      convert this using 1
      simp only [Pi.neg_apply]; ring)
    (fun t ht => mul_nonpos_of_nonpos_of_nonneg (by linarith [h t ht]) (exp_pos _).le)
  have e : exp (ψ b - ψ a) = exp (-ψ a) * exp (ψ b) := by rw [← exp_add]; ring_nf
  have e2 : exp (-ψ b) * exp (ψ b) = 1 := by rw [← exp_add]; simp
  have := mul_le_mul_of_nonneg_right key (exp_pos (ψ b)).le
  rw [mul_assoc, e2, mul_one] at this
  rw [e, ← mul_assoc]; exact this

/-- Reverse integrating factor comparison. -/
theorem mul_exp_le_of_le_deriv {f f' ψ ψ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hψ : ∀ t ∈ Icc a b, HasDerivAt ψ (ψ' t) t)
    (h : ∀ t ∈ Icc a b, ψ' t * f t ≤ f' t) : f a * exp (ψ b - ψ a) ≤ f b := by
  have := le_mul_exp_of_deriv_le (f := fun t => -f t) (f' := fun t => -f' t) hab
    (fun t ht => (hf t ht).neg) hψ (fun t ht => by linarith [h t ht])
  linarith

/-- Increment bound with a variable majorant. -/
theorem norm_sub_le_of_deriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {ψ ψ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hψ : ∀ t ∈ Icc a b, HasDerivAt ψ (ψ' t) t)
    (h : ∀ t ∈ Icc a b, ‖f' t‖ ≤ ψ' t) : ‖f b - f a‖ ≤ ψ b - ψ a := by
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun t => f t - f a) (f' := f')
    (a := a) (b := b) (B := fun t => ψ t - ψ a) (B' := ψ')
    (fun t ht => ((hf t ht).sub_const _).continuousAt.continuousWithinAt)
    (fun t ht => ((hf t (Ico_subset_Icc_self ht)).sub_const _).hasDerivWithinAt) (by simp)
    (fun t ht => ((hψ t ht).sub_const _).continuousAt.continuousWithinAt)
    (fun t ht => ((hψ t (Ico_subset_Icc_self ht)).sub_const _).hasDerivWithinAt)
    (fun t ht => h t (Ico_subset_Icc_self ht)) (right_mem_Icc.2 hab)
  exact this

/-- A curve whose derivative decays exponentially converges, with the same rate. -/
theorem exists_tendsto_of_deriv_le_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f f' : ℝ → E} {a K c : ℝ} (hc : 0 < c)
    (hf : ∀ t, a ≤ t → HasDerivAt f (f' t) t) (h : ∀ t, a ≤ t → ‖f' t‖ ≤ K * exp (-c * t)) :
    ∃ L, Tendsto f atTop (𝓝 L) ∧ ∀ t, a ≤ t → ‖f t - L‖ ≤ K / c * exp (-c * t) := by
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (h a le_rfl)
    exact nonneg_of_mul_nonneg_left this (exp_pos _)
  have inc : ∀ s t, a ≤ s → s ≤ t → ‖f t - f s‖ ≤ K / c * exp (-c * s) := by
    intro s t hs hst
    have := norm_sub_le_of_deriv_le (f := f) (f' := f') (ψ := fun t => -(K / c) * exp (-c * t))
      (ψ' := fun t => K * exp (-c * t)) hst (fun t ht => hf t (hs.trans ht.1))
      (fun t _ => by
        convert (hasDerivAt_exp_mul (-c) t).const_mul (-(K / c)) using 1
        field_simp)
      (fun t ht => h t (hs.trans ht.1))
    have : 0 ≤ K / c * exp (-c * t) := by positivity
    linarith
  have hlim : Tendsto (fun t => K / c * exp (-c * t)) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => exp (-c * t)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa using this.const_mul (K / c)
  have hC : CauchySeq (fun t => f (max t a)) := by
    refine cauchySeq_of_le_tendsto_0' (fun t => K / c * exp (-c * max t a)) ?_ ?_
    · intro s t hst
      rw [dist_comm, dist_eq_norm]
      exact inc _ _ (le_max_right _ _) (max_le_max hst le_rfl)
    · refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop a] with t ht
      rw [max_eq_left ht]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hC
  have hL' : Tendsto f atTop (𝓝 L) := by
    refine hL.congr' ?_
    filter_upwards [eventually_ge_atTop a] with t ht
    rw [max_eq_left ht]
  refine ⟨L, hL', fun t ht => ?_⟩
  rw [norm_sub_rev]
  refine le_of_tendsto ((hL'.sub_const (f t)).norm) ?_
  filter_upwards [eventually_ge_atTop t] with s hs
  exact inc t s ht hs

/-- Bootstrap principle: if `g ≤ M` on `[a, t]` always improves to `g t < M`, then `g < M` on
`[a, b]`. -/
theorem bootstrap_lt {g : ℝ → ℝ} {M a b : ℝ} (hg : ContinuousOn g (Icc a b)) (ha : g a ≤ M)
    (h : ∀ t ∈ Icc a b, (∀ s ∈ Icc a t, g s ≤ M) → g t < M) : ∀ t ∈ Icc a b, g t < M := by
  have hcl : IsClosed ({t | g t ≤ M} ∩ Icc a b) := by
    rw [inter_comm]; exact hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have key : Icc a b ⊆ {t | g t ≤ M} := by
    refine hcl.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ha fun t ht hsub => ?_
    have ht' : t ∈ Icc a b := Ico_subset_Icc_self ht
    have hlt := h t ht' fun s hs => hsub hs
    have h1 : ∀ᶠ s in 𝓝[Icc a b] t, g s < M := (hg t ht').eventually (gt_mem_nhds hlt)
    have h2 : Icc a b ∈ 𝓝[>] t := Icc_mem_nhdsGT_of_mem ht
    exact (h1.filter_mono (nhdsWithin_le_iff.2 h2)).mono fun s hs => hs.le
  exact fun t ht => h t ht fun s hs => key ⟨hs.1, hs.2.trans ht.2⟩

end WaveMapProof.Fwd
end

section
/-!
## The inner spiral (Lemma 3.2)

For any solution of `G' = G (1 - q)`, `q' = G² - q` on `[a, ∞)` with `G > 0` that is not the
equilibrium `(1, 1)`, the amplitude `α` with `(G - 1, q - 1) = 2 Re (α e^{λσ} e)` converges to a
nonzero limit at rate `e^{-σ/2}`. Convergence to the equilibrium comes from a strict Lyapunov
function.
-/

open Set Filter Topology Real

namespace WaveMapProof.Fwd


noncomputable section

/-- `ω = √7 / 2`. -/
def om : ℝ := Real.sqrt 7 / 2

theorem om_sq : om ^ 2 = 7 / 4 := by
  unfold om; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem om_pos : 0 < om := by unfold om; positivity

/-- `λ = -1/2 + iω`. -/
def lam : ℂ := ⟨-1 / 2, om⟩

/-- The complex amplitude `β` of `(ξ, h)`, so that `(ξ, h) = 2 Re (β e)`, `e = ((1+λ)/2, 1)`. -/
def amp (ξ h : ℝ) : ℂ := ((h / 2 : ℝ) : ℂ) + (((h / 4 - ξ) / om : ℝ) : ℂ) * Complex.I

/-- First component of `2 Re (β e)`. -/
def xiOf (β : ℂ) : ℝ := β.re / 2 - om * β.im

/-- Second component of `2 Re (β e)`. -/
def hOf (β : ℂ) : ℝ := 2 * β.re

@[simp] theorem amp_re (ξ h : ℝ) : (amp ξ h).re = h / 2 := by simp [amp]
@[simp] theorem amp_im (ξ h : ℝ) : (amp ξ h).im = (h / 4 - ξ) / om := by simp [amp]

theorem xiOf_amp (ξ h : ℝ) : xiOf (amp ξ h) = ξ := by
  have := om_pos.ne'
  simp only [xiOf, amp_re, amp_im]; field_simp; ring

theorem hOf_amp (ξ h : ℝ) : hOf (amp ξ h) = h := by simp [hOf]; ring

theorem amp_xiOf_hOf (β : ℂ) : amp (xiOf β) (hOf β) = β := by
  have := om_pos.ne'
  apply Complex.ext
  · simp [hOf]
  · simp [xiOf, hOf]; field_simp; ring

/-- The quadratic form `ξ² - ξh/2 + h²/2 = (7/4)|β|²`. -/
def nrm (ξ h : ℝ) : ℝ := ξ ^ 2 - ξ * h / 2 + h ^ 2 / 2

theorem normSq_amp (ξ h : ℝ) : Complex.normSq (amp ξ h) = 4 / 7 * nrm ξ h := by
  rw [Complex.normSq_apply, amp_re, amp_im]
  have : (h / 4 - ξ) / om * ((h / 4 - ξ) / om) = (h / 4 - ξ) ^ 2 / om ^ 2 := by ring
  rw [this, om_sq, nrm]; ring

theorem norm_amp_sq (ξ h : ℝ) : ‖amp ξ h‖ ^ 2 = 4 / 7 * nrm ξ h := by
  rw [Complex.sq_norm, normSq_amp]

theorem sq_le_nrm (ξ h : ℝ) : ξ ^ 2 ≤ 2 * nrm ξ h ∧ h ^ 2 ≤ 4 * nrm ξ h := by
  unfold nrm
  constructor
  · nlinarith [sq_nonneg (ξ - h / 2), sq_nonneg h]
  · nlinarith [sq_nonneg (ξ - h / 4), sq_nonneg h]

theorem nrm_nonneg (ξ h : ℝ) : 0 ≤ nrm ξ h := by nlinarith [(sq_le_nrm ξ h).1, sq_nonneg ξ]

theorem nrm_le (ξ h : ℝ) : nrm ξ h ≤ 2 * (ξ ^ 2 + h ^ 2) := by
  unfold nrm; nlinarith [sq_nonneg (ξ + h), sq_nonneg ξ, sq_nonneg h]

theorem amp_lin (ξ h : ℝ) : amp (-h) (2 * ξ - h) = lam * amp ξ h := by
  have h0 := om_pos.ne'
  have h2 := om_sq
  apply Complex.ext
  · simp [lam]; field_simp; ring
  · simp [lam]; field_simp
    rw [h2]; ring

theorem amp_add (ξ h ξ' h' : ℝ) : amp (ξ + ξ') (h + h') = amp ξ h + amp ξ' h' := by
  apply Complex.ext <;> simp <;> ring

theorem hasDerivAt_amp {ξ h : ℝ → ℝ} {ξ' h' t : ℝ} (h1 : HasDerivAt ξ ξ' t)
    (h2 : HasDerivAt h h' t) : HasDerivAt (fun t => amp (ξ t) (h t)) (amp ξ' h') t :=
  ((h2.div_const 2).ofReal_comp).add
    ((((h2.div_const 4).sub h1).div_const om).ofReal_comp.mul_const Complex.I)

/-- `e^{-λσ}`. -/
def unrot (t : ℝ) : ℂ := Complex.exp (-lam * t)

theorem hasDerivAt_unrot (t : ℝ) : HasDerivAt unrot (-lam * unrot t) t := by
  have := (((hasDerivAt_id' t).ofReal_comp).const_mul (-lam)).cexp
  exact this.congr_deriv (by simp [unrot]; ring)

theorem norm_unrot_sq (t : ℝ) : ‖unrot t‖ ^ 2 = exp t := by
  rw [unrot, Complex.norm_exp, ← exp_nat_mul]; congr 1; simp [lam]; ring

theorem norm_unrot (t : ℝ) : ‖unrot t‖ = exp (t / 2) := by
  rw [unrot, Complex.norm_exp]; congr 1; simp [lam]; ring

/-! ### Energy -/

/-- The energy of the inner system, normalized to vanish at `(1, 1)`. -/
def energy (G q : ℝ) : ℝ := G ^ 2 / 2 - log G - 1 / 2 + (q - 1) ^ 2 / 2

theorem energy_ge {G : ℝ} (q : ℝ) (hG : 0 < G) : (G - 1) ^ 2 / 2 + (q - 1) ^ 2 / 2 ≤ energy G q := by
  have := log_le_sub_one_of_pos hG
  unfold energy; linarith

theorem energy_le {G : ℝ} (q : ℝ) (hG : 0 < G) :
    energy G q ≤ (1 / 2 + 1 / G) * (G - 1) ^ 2 + (q - 1) ^ 2 / 2 := by
  have h1 := one_sub_inv_le_log_of_pos hG
  have h2 : G ^ 2 / 2 - (1 - G⁻¹) - 1 / 2 = (1 / 2 + 1 / G) * (G - 1) ^ 2 := by
    field_simp; ring
  unfold energy; linarith

theorem energy_nonneg {G : ℝ} (q : ℝ) (hG : 0 < G) : 0 ≤ energy G q := by
  nlinarith [energy_ge q hG, sq_nonneg (G - 1), sq_nonneg (q - 1)]

/-- A sublevel set of the energy lies in a box. -/
theorem box_of_energy_le {G q E : ℝ} (hG : 0 < G) (h : energy G q ≤ E) :
    exp (-(E + 1)) ≤ G ∧ G ≤ E + 2 ∧ |q - 1| ≤ E + 1 := by
  have h1 := energy_ge q hG
  have hE : 0 ≤ E := (energy_nonneg q hG).trans h
  refine ⟨?_, ?_, ?_⟩
  · rw [← le_log_iff_exp_le hG]
    unfold energy at h
    nlinarith [sq_nonneg G, sq_nonneg (q - 1)]
  · nlinarith [sq_nonneg (q - 1), sq_nonneg (G - 2)]
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (G - 1), sq_nonneg q, sq_nonneg (q - 2)]

/-- `(G, q)` solves the inner system (3.1) at time `t`. -/
def InnerAt (G q : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt G (G t * (1 - q t)) t ∧ HasDerivAt q (G t ^ 2 - q t) t

theorem InnerAt.energy {G q : ℝ → ℝ} {t : ℝ} (h : InnerAt G q t) (hG : 0 < G t) :
    HasDerivAt (fun t => WaveMapProof.Fwd.energy (G t) (q t)) (-(q t - 1) ^ 2) t := by
  have := ((((h.1.pow 2).div_const 2).sub (h.1.log hG.ne')).sub_const (1 / 2)).add
    (((h.2.sub_const 1).pow 2).div_const 2)
  refine this.congr_deriv ?_
  have := hG.ne'
  simp only [Nat.cast_ofNat]
  field_simp; ring

/-- Pointwise estimates for the strict Lyapunov function. -/
theorem lyap_bounds {G q E : ℝ} (hG : 0 < G) (h : energy G q ≤ E) :
    let ε := 1 / (4 * (E + 2))
    let c := ε / (4 * (1 + exp (E + 1)))
    let L := energy G q - ε * ((q - 1) * (G - 1))
    let L' := -(q - 1) ^ 2 - ε * ((G ^ 2 - q) * (G - 1) + (q - 1) * (G * (1 - q)))
    energy G q / 2 ≤ L ∧ L ≤ 2 * energy G q ∧ L' ≤ -c * L := by
  intro ε c L L'
  obtain ⟨hlo, hhi, -⟩ := box_of_energy_le hG h
  have hE : 0 ≤ E := (energy_nonneg q hG).trans h
  have hge := energy_ge q hG
  have hle := energy_le q hG
  have hε : 0 < ε := by positivity
  have hεB : ε * (E + 2) = 1 / 4 := by simp only [ε]; field_simp
  have hε8 : ε ≤ 1 / 8 := by nlinarith
  have hεG : ε * G ≤ 1 / 4 := by nlinarith
  have hinv : 1 / G ≤ exp (E + 1) := by
    rw [div_le_iff₀ hG]
    have := mul_le_mul_of_nonneg_left hlo (exp_pos (E + 1)).le
    rwa [← exp_add, add_neg_cancel, exp_zero] at this
  have hX := exp_pos (E + 1)
  have hc : c * (4 * (1 + exp (E + 1))) = ε := by simp only [c]; field_simp
  have hc0 : 0 < c := by positivity
  set e := energy G q
  set ξ := G - 1 with hξ
  set k := q - 1 with hk
  have hL' : L' = -(1 - ε * G) * k ^ 2 - ε * (G + 1) * ξ ^ 2 + ε * (k * ξ) := by
    simp only [L', hξ, hk]; ring
  have hcross1 : k * ξ ≤ (k ^ 2 + ξ ^ 2) / 2 := by nlinarith [sq_nonneg (k - ξ)]
  have hcross2 : -(k * ξ) ≤ (k ^ 2 + ξ ^ 2) / 2 := by nlinarith [sq_nonneg (k + ξ)]
  have a1 := mul_le_mul_of_nonneg_left hcross1 hε.le
  have a2 := mul_le_mul_of_nonneg_left hcross2 hε.le
  have hk2 := sq_nonneg k
  have hξ2 := sq_nonneg ξ
  have a3 : ε * ((k ^ 2 + ξ ^ 2) / 2) ≤ e / 2 := by nlinarith
  have hL1 : e / 2 ≤ L := by simp only [L]; linarith
  have hL2 : L ≤ 2 * e := by simp only [L]; nlinarith
  refine ⟨hL1, hL2, ?_⟩
  have b1 : ε / 2 * k ^ 2 ≤ (1 - ε * G - ε / 2) * k ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hk2
  have b2 : ε / 2 * ξ ^ 2 ≤ ε * (G + 1 / 2) * ξ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) hξ2
  have b3 : L' ≤ -(ε / 2) * (ξ ^ 2 + k ^ 2) := by rw [hL']; linarith
  have b4 : e ≤ (1 + exp (E + 1)) * (ξ ^ 2 + k ^ 2) := by
    have := mul_le_mul_of_nonneg_right hinv hξ2
    nlinarith
  have b5 : c * L ≤ c * (2 * ((1 + exp (E + 1)) * (ξ ^ 2 + k ^ 2))) :=
    mul_le_mul_of_nonneg_left (by linarith) hc0.le
  have b6 : c * (2 * ((1 + exp (E + 1)) * (ξ ^ 2 + k ^ 2))) = ε / 2 * (ξ ^ 2 + k ^ 2) := by
    rw [← hc]; ring
  linarith

section orbit
variable {G q : ℝ → ℝ} {a : ℝ}

theorem energy_anti (hs : ∀ t, a ≤ t → InnerAt G q t) (hG : ∀ t, a ≤ t → 0 < G t) {s t : ℝ}
    (hs0 : a ≤ s) (hst : s ≤ t) : energy (G t) (q t) ≤ energy (G s) (q s) :=
  le_of_deriv_nonpos hst (fun u hu => (hs u (hs0.trans hu.1)).energy (hG u (hs0.trans hu.1)))
    (fun u _ => neg_nonpos.2 (sq_nonneg _))

/-- Exponential decay of the energy. -/
theorem energy_decay (hs : ∀ t, a ≤ t → InnerAt G q t) (hG : ∀ t, a ≤ t → 0 < G t) :
    ∃ C c : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ t, a ≤ t → energy (G t) (q t) ≤ C * exp (-c * t) := by
  set E := energy (G a) (q a) with hEdef
  have hE : 0 ≤ E := energy_nonneg _ (hG a le_rfl)
  set ε := 1 / (4 * (E + 2)) with hεdef
  set c := ε / (4 * (1 + exp (E + 1))) with hcdef
  have hc : 0 < c := by positivity
  let L := fun t => energy (G t) (q t) - ε * ((q t - 1) * (G t - 1))
  let L' := fun t => -(q t - 1) ^ 2 - ε * ((G t ^ 2 - q t) * (G t - 1) + (q t - 1) * (G t * (1 - q t)))
  have bd := fun t (ht : a ≤ t) => lyap_bounds (hG t ht) (energy_anti hs hG le_rfl ht)
  have dL : ∀ t, a ≤ t → HasDerivAt L (L' t) t := fun t ht =>
    ((hs t ht).energy (hG t ht)).sub
      ((((hs t ht).2.sub_const 1).mul ((hs t ht).1.sub_const 1)).const_mul ε)
  refine ⟨4 * E * exp (c * a), c, hc, by positivity, fun t ht => ?_⟩
  have key := le_mul_exp_of_deriv_le (f := L) (f' := L') ht (fun u hu => dL u hu.1)
    (fun u _ => (hasDerivAt_id u).const_mul (-c)) (fun u hu => by have := (bd u hu.1).2.2; rw [mul_one]; exact this)
  have h1 : energy (G t) (q t) / 2 ≤ L t := (bd t ht).1
  have h2 : L a ≤ 2 * E := (bd a le_rfl).2.1
  have h3 : exp (-c * id t - -c * id a) = exp (c * a) * exp (-c * t) := by
    rw [← exp_add]; congr 1; simp; ring
  rw [h3] at key
  have h4 := mul_le_mul_of_nonneg_right h2 (mul_pos (exp_pos (c * a)) (exp_pos (-c * t))).le
  linarith

/-- The cubic remainder in the derivative of `nrm`. -/
def rem (ξ h : ℝ) : ℝ := ξ * (-ξ ^ 2 / 2 - ξ * h + h ^ 2 / 2)

theorem abs_rem_le (ξ h : ℝ) : |rem ξ h| ≤ 6 * |ξ| * nrm ξ h := by
  obtain ⟨h1, h2⟩ := sq_le_nrm ξ h
  have : |-ξ ^ 2 / 2 - ξ * h + h ^ 2 / 2| ≤ 6 * nrm ξ h := by
    rw [abs_le]; constructor <;>
      nlinarith [sq_nonneg (ξ - h), sq_nonneg (ξ + h), sq_nonneg ξ, sq_nonneg h]
  rw [rem, abs_mul, show 6 * |ξ| * nrm ξ h = |ξ| * (6 * nrm ξ h) by ring]
  exact mul_le_mul_of_nonneg_left this (abs_nonneg _)

theorem InnerAt.nrm {G q : ℝ → ℝ} {t : ℝ} (h : InnerAt G q t) :
    HasDerivAt (fun t => WaveMapProof.Fwd.nrm (G t - 1) (q t - 1))
      (-WaveMapProof.Fwd.nrm (G t - 1) (q t - 1) + rem (G t - 1) (q t - 1)) t := by
  have h1 := h.1.sub_const 1
  have h2 := h.2.sub_const 1
  have := ((h1.pow 2).sub ((h1.mul h2).div_const 2)).add ((h2.pow 2).div_const 2)
  refine this.congr_deriv ?_
  simp only [WaveMapProof.Fwd.nrm, rem]
  push_cast; ring

/-- The rescaled squared amplitude `e^σ |U|²` stays between two positive multiples of its
initial value. -/
theorem nrm_bounds (hs : ∀ t, a ≤ t → InnerAt G q t) (hG : ∀ t, a ≤ t → 0 < G t) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ t, a ≤ t →
      lo * nrm (G a - 1) (q a - 1) ≤ exp t * nrm (G t - 1) (q t - 1) ∧
      exp t * nrm (G t - 1) (q t - 1) ≤ hi * nrm (G a - 1) (q a - 1) := by
  obtain ⟨C, c, hc, hC, hdec⟩ := energy_decay hs hG
  set K := 6 * Real.sqrt (2 * C) with hK
  set d := c / 2 with hd
  have hd0 : 0 < d := by positivity
  have hK0 : 0 ≤ K := by positivity
  have hξ : ∀ t, a ≤ t → 6 * |G t - 1| ≤ K * exp (-d * t) := by
    intro t ht
    have h1 := energy_ge (q t) (hG t ht)
    have h2 := hdec t ht
    have h3 : (Real.sqrt (2 * C) * exp (-d * t)) ^ 2 = 2 * (C * exp (-c * t)) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← exp_nat_mul, hd]
      rw [show ((2 : ℕ) : ℝ) * (-(c / 2) * t) = -c * t by push_cast; ring]; ring
    have h4 : |G t - 1| ≤ Real.sqrt (2 * C) * exp (-d * t) :=
      abs_le_of_sq_le_sq (by rw [h3]; nlinarith [sq_nonneg (q t - 1)]) (by positivity)
    rw [hK]; linarith
  let m := fun t => exp (1 * t) * nrm (G t - 1) (q t - 1)
  let m' := fun t => exp (1 * t) * rem (G t - 1) (q t - 1)
  have dm : ∀ t, a ≤ t → HasDerivAt m (m' t) t := fun t ht =>
    ((hasDerivAt_exp_mul 1 t).mul (hs t ht).nrm).congr_deriv (by simp only [m']; ring)
  have bm : ∀ t, a ≤ t → |m' t| ≤ K * exp (-d * t) * m t := by
    intro t ht
    simp only [m, m']
    rw [abs_mul, abs_of_pos (exp_pos _)]
    have := (abs_rem_le (G t - 1) (q t - 1)).trans
      (mul_le_mul_of_nonneg_right (hξ t ht) (nrm_nonneg _ _))
    have := mul_le_mul_of_nonneg_left this (exp_pos (1 * t)).le
    linarith
  have hA : 0 ≤ K / d * exp (-d * a) := by positivity
  refine ⟨exp a * exp (-(K / d * exp (-d * a))), exp a * exp (K / d * exp (-d * a)),
    by positivity, by positivity, fun t ht => ?_⟩
  have hm0 : 0 ≤ m a := mul_nonneg (exp_pos _).le (nrm_nonneg _ _)
  have hT : 0 ≤ K / d * exp (-d * t) := by positivity
  have up := le_mul_exp_of_deriv_le (f := m) (f' := m') (ψ := fun t => -(K / d) * exp (-d * t))
    (ψ' := fun t => K * exp (-d * t)) ht (fun u hu => dm u hu.1)
    (fun u _ => ((hasDerivAt_exp_mul (-d) u).const_mul _).congr_deriv (by field_simp))
    (fun u hu => (abs_le.1 (bm u hu.1)).2)
  have dn := mul_exp_le_of_le_deriv (f := m) (f' := m') (ψ := fun t => (K / d) * exp (-d * t))
    (ψ' := fun t => -(K * exp (-d * t))) ht (fun u hu => dm u hu.1)
    (fun u _ => ((hasDerivAt_exp_mul (-d) u).const_mul _).congr_deriv (by field_simp))
    (fun u hu => by have := (abs_le.1 (bm u hu.1)).1; linarith)
  have up2 := up.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.2 (show -(K / d) * exp (-d * t) - -(K / d) * exp (-d * a) ≤ K / d * exp (-d * a)
      by linarith)) hm0)
  have dn2 := (mul_le_mul_of_nonneg_left
    (exp_le_exp.2 (show -(K / d * exp (-d * a)) ≤ K / d * exp (-d * t) - K / d * exp (-d * a)
      by linarith)) hm0).trans dn
  simp only [m, one_mul] at up2 dn2
  constructor <;> linarith

/-- The amplitude `α_in(σ)`. -/
def alphaIn (G q : ℝ → ℝ) (t : ℝ) : ℂ := unrot t * amp (G t - 1) (q t - 1)

theorem norm_alphaIn_sq (G q : ℝ → ℝ) (t : ℝ) :
    ‖alphaIn G q t‖ ^ 2 = 4 / 7 * (exp t * nrm (G t - 1) (q t - 1)) := by
  rw [alphaIn, norm_mul, mul_pow, norm_unrot_sq, norm_amp_sq]; ring

/-- Reconstruction of `(G - 1, q - 1)` from the amplitude. -/
theorem amp_eq_alphaIn (G q : ℝ → ℝ) (t : ℝ) :
    alphaIn G q t * Complex.exp (lam * t) = amp (G t - 1) (q t - 1) := by
  rw [alphaIn, mul_right_comm, unrot, ← Complex.exp_add]; simp

/-- **Lemma 3.2.** The amplitude of a nontrivial inner orbit converges to a nonzero limit. -/
theorem inner_spiral (hs : ∀ t, a ≤ t → InnerAt G q t) (hG : ∀ t, a ≤ t → 0 < G t)
    (hne : G a ≠ 1 ∨ q a ≠ 1) :
    ∃ Cin : ℂ, Cin ≠ 0 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ t, a ≤ t → ‖alphaIn G q t - Cin‖ ≤ C * exp (-t / 2) := by
  obtain ⟨lo, hi, hlo, hhi, hb⟩ := nrm_bounds hs hG
  set N0 := nrm (G a - 1) (q a - 1) with hN0
  have hN : 0 < N0 := by
    obtain ⟨h1, h2⟩ := sq_le_nrm (G a - 1) (q a - 1)
    rcases hne with h | h
    · have : 0 < (G a - 1) ^ 2 := by have := sub_ne_zero.2 h; positivity
      linarith
    · have : 0 < (q a - 1) ^ 2 := by have := sub_ne_zero.2 h; positivity
      linarith
  let α' := fun t => unrot t * amp (-((G t - 1) * (q t - 1))) ((G t - 1) ^ 2)
  have dα : ∀ t, a ≤ t → HasDerivAt (alphaIn G q) (α' t) t := by
    intro t ht
    have := (hasDerivAt_unrot t).mul
      (hasDerivAt_amp ((hs t ht).1.sub_const 1) ((hs t ht).2.sub_const 1))
    refine this.congr_deriv ?_
    have e : amp (G t * (1 - q t)) (G t ^ 2 - q t) =
        lam * amp (G t - 1) (q t - 1) + amp (-((G t - 1) * (q t - 1))) ((G t - 1) ^ 2) := by
      rw [← amp_lin, ← amp_add]; congr 1 <;> ring
    rw [e]; simp only [α']; ring
  have bα : ∀ t, a ≤ t → ‖α' t‖ ≤ 4 * (hi * N0) * exp (-(1 / 2) * t) := by
    intro t ht
    set ξ := G t - 1
    set k := q t - 1
    obtain ⟨h1, h2⟩ := sq_le_nrm ξ k
    have h3 := nrm_le (-(ξ * k)) (ξ ^ 2)
    have h4 : nrm (-(ξ * k)) (ξ ^ 2) ≤ 24 * nrm ξ k ^ 2 := by
      have : (-(ξ * k)) ^ 2 + (ξ ^ 2) ^ 2 = ξ ^ 2 * (ξ ^ 2 + k ^ 2) := by ring
      rw [this] at h3
      have := mul_le_mul h1 (show ξ ^ 2 + k ^ 2 ≤ 6 * nrm ξ k by linarith) (by positivity)
        (by nlinarith [sq_nonneg ξ])
      linarith
    have h5 : exp t * nrm ξ k ≤ hi * N0 := (hb t ht).2
    have h6 : 0 ≤ exp t * nrm ξ k := mul_nonneg (exp_pos _).le (nrm_nonneg _ _)
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have e1 : ‖α' t‖ ^ 2 = exp t * (4 / 7 * nrm (-(ξ * k)) (ξ ^ 2)) := by
      simp only [α']; rw [norm_mul, mul_pow, norm_unrot_sq, norm_amp_sq]
    have e2 : exp (-(1 / 2) * t) ^ 2 * exp t = 1 := by
      rw [← exp_nat_mul, ← exp_add]; convert exp_zero using 2; push_cast; ring
    rw [e1]
    have h7 : (exp t * nrm ξ k) ^ 2 ≤ (hi * N0) ^ 2 := pow_le_pow_left₀ h6 h5 2
    have h8 : exp t * nrm (-(ξ * k)) (ξ ^ 2) ≤ 24 * (hi * N0) ^ 2 * exp (-(1 / 2) * t) ^ 2 := by
      calc _ ≤ exp t * (24 * nrm ξ k ^ 2) := mul_le_mul_of_nonneg_left h4 (exp_pos _).le
        _ = 24 * (exp t * nrm ξ k) ^ 2 * exp (-(1 / 2) * t) ^ 2 := by
          linear_combination (-24 * exp t * nrm ξ k ^ 2) * e2
        _ ≤ _ := by gcongr
    have h9 : 0 ≤ (hi * N0) ^ 2 * exp (-(1 / 2) * t) ^ 2 := by positivity
    nlinarith
  obtain ⟨Cin, hlim, hrate⟩ := exists_tendsto_of_deriv_le_exp (by norm_num) dα bα
  refine ⟨Cin, ?_, 4 * (hi * N0) / (1 / 2), by positivity, fun t ht => ?_⟩
  · rintro rfl
    have : 4 / 7 * (lo * N0) ≤ ‖(0 : ℂ)‖ ^ 2 := by
      refine ge_of_tendsto (hlim.norm.pow 2) ?_
      filter_upwards [eventually_ge_atTop a] with t ht
      rw [norm_alphaIn_sq]; linarith [(hb t ht).1]
    simp at this
    have : 0 < lo * N0 := by positivity
    linarith
  · have := hrate t ht
    rwa [show -(1 / 2) * t = -t / 2 by ring] at this

end orbit

end

end WaveMapProof.Fwd
end

end
