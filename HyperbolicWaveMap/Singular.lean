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
# Holomorphic solutions of singular ODEs

A contraction solver for Briot–Bouquet equations on a disc, and its use on real triples.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

@[expose] public section

section

/-! ## Holomorphic solutions of singular ODEs

A kernel `K θ = θ^(-A)`, bounded on `(0,1]`, defines the operator
`(avg K g) z = ∫ θ in 0..1, K θ (g (θ z))`. Its values solve `z u' = (A - 1) u + g`.
A contraction argument on the disc algebra then solves `z u' = (A - 1) u + G z u`. -/

open Set Filter Topology Metric MeasureTheory
open scoped Interval

namespace WaveMapProof.Bwd

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Continuous on the closed disc of radius `r`, holomorphic inside. -/
structure Disc (r : ℝ) (g : ℂ → E) : Prop where
  cont : ContinuousOn g (closedBall 0 r)
  diff : DifferentiableOn ℂ g (ball 0 r)

/-- The averaging operator with kernel `K`. -/
def avg (K : ℝ → E →L[ℂ] E) (g : ℂ → E) (z : ℂ) : E := ∫ θ in (0:ℝ)..1, K θ (g (θ * z))

/-- A bounded kernel `K θ = θ^(-A)`. -/
structure Kernel (K : ℝ → E →L[ℂ] E) (A : E →L[ℂ] E) (M : ℝ) : Prop where
  cont : ContinuousOn K (Ioc 0 1)
  bound : ∀ θ ∈ Ioc (0:ℝ) 1, ‖K θ‖ ≤ M
  one : ∀ v, K 1 v = v
  /-- Product rule for `θ ↦ θ K θ (h θ)`. -/
  rule : ∀ (h : ℝ → E) (h' : E) (θ : ℝ), θ ∈ Ioo (0:ℝ) 1 → HasDerivAt h h' θ →
    HasDerivAt (fun s : ℝ => (s : ℂ) • K s (h s))
      (K θ (h θ) - A (K θ (h θ)) + (θ : ℂ) • K θ h') θ

lemma integrable_Ioc01 {f : ℝ → E} (hf : ContinuousOn f (Ioc 0 1)) (C : ℝ)
    (hC : ∀ θ ∈ Ioc (0:ℝ) 1, ‖f θ‖ ≤ C) : IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact IntegrableOn.of_bound (by simp) (hf.aestronglyMeasurable measurableSet_Ioc) C
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hC))

lemma norm_scale_le {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (z : ℂ) : ‖(θ : ℂ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hθ.2

lemma scale_mem_closedBall {θ r : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) {z : ℂ}
    (hz : z ∈ closedBall (0:ℂ) r) : (θ : ℂ) * z ∈ closedBall (0:ℂ) r := by
  rw [mem_closedBall_zero_iff] at *
  exact (norm_scale_le hθ z).trans hz

lemma scale_mem_ball {θ r : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) {z : ℂ}
    (hz : z ∈ ball (0:ℂ) r) : (θ : ℂ) * z ∈ ball (0:ℂ) r := by
  rw [mem_ball_zero_iff] at *
  exact (norm_scale_le hθ z).trans_lt hz

lemma Ioc_sub {θ : ℝ} (hθ : θ ∈ Ioc (0:ℝ) 1) : θ ∈ Icc (0:ℝ) 1 := ⟨hθ.1.le, hθ.2⟩

lemma mem_Ioc_of_uIoc {θ : ℝ} (hθ : θ ∈ Ι (0:ℝ) 1) : θ ∈ Ioc (0:ℝ) 1 := by
  rwa [uIoc_of_le zero_le_one] at hθ

namespace Kernel
variable {K : ℝ → E →L[ℂ] E} {A : E →L[ℂ] E} {M r : ℝ} (hK : Kernel K A M) {g g₁ g₂ : ℂ → E}
include hK

lemma M_nonneg : 0 ≤ M := (norm_nonneg _).trans (hK.bound 1 ⟨one_pos, le_rfl⟩)

lemma norm_apply_le {θ : ℝ} (hθ : θ ∈ Ioc (0:ℝ) 1) (v : E) : ‖K θ v‖ ≤ M * ‖v‖ :=
  ((K θ).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hK.bound θ hθ) (norm_nonneg _))

lemma cont_integrand (hg : ContinuousOn g (closedBall 0 r)) {z : ℂ}
    (hz : z ∈ closedBall (0:ℂ) r) : ContinuousOn (fun θ : ℝ => K θ (g (θ * z))) (Ioc 0 1) :=
  hK.cont.clm_apply (hg.comp (by fun_prop) fun θ hθ => scale_mem_closedBall (Ioc_sub hθ) hz)

lemma integrable (hg : ContinuousOn g (closedBall 0 r)) {z : ℂ}
    (hz : z ∈ closedBall (0:ℂ) r) :
    IntervalIntegrable (fun θ : ℝ => K θ (g (θ * z))) volume 0 1 := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn hg
  exact integrable_Ioc01 (hK.cont_integrand hg hz) (M * C) fun θ hθ =>
    (hK.norm_apply_le hθ _).trans (mul_le_mul_of_nonneg_left
      (hC _ (scale_mem_closedBall (Ioc_sub hθ) hz)) hK.M_nonneg)

lemma norm_avg_le {B : ℝ} (hB : ∀ z ∈ closedBall (0:ℂ) r, ‖g z‖ ≤ B) {z : ℂ}
    (hz : z ∈ closedBall (0:ℂ) r) : ‖avg K g z‖ ≤ M * B := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := M * B)
    (f := fun θ : ℝ => K θ (g (θ * z))) fun θ hθ => by
      have hθ := mem_Ioc_of_uIoc hθ
      exact (hK.norm_apply_le hθ _).trans (mul_le_mul_of_nonneg_left
        (hB _ (scale_mem_closedBall (Ioc_sub hθ) hz)) hK.M_nonneg)
  simpa [avg] using this

lemma norm_avg_sub_le {B : ℝ} (h₁ : ContinuousOn g₁ (closedBall 0 r))
    (h₂ : ContinuousOn g₂ (closedBall 0 r))
    (hB : ∀ z ∈ closedBall (0:ℂ) r, ‖g₁ z - g₂ z‖ ≤ B) {z : ℂ}
    (hz : z ∈ closedBall (0:ℂ) r) : ‖avg K g₁ z - avg K g₂ z‖ ≤ M * B := by
  have : avg K g₁ z - avg K g₂ z = avg K (fun w => g₁ w - g₂ w) z := by
    unfold avg
    rw [← intervalIntegral.integral_sub (hK.integrable h₁ hz) (hK.integrable h₂ hz)]
    simp
  rw [this]
  exact hK.norm_avg_le hB hz

lemma continuousOn_avg (hg : ContinuousOn g (closedBall 0 r)) :
    ContinuousOn (avg K g) (closedBall 0 r) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn hg
  have e : avg K g = fun z => ∫ θ in Ioc (0:ℝ) 1, K θ (g (θ * z)) := by
    funext z; exact intervalIntegral.integral_of_le zero_le_one
  rw [e]
  refine continuousOn_of_dominated (bound := fun _ => M * C)
    (fun z hz => (hK.cont_integrand hg hz).aestronglyMeasurable measurableSet_Ioc)
    (fun z hz => (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun θ hθ =>
      (hK.norm_apply_le hθ _).trans (mul_le_mul_of_nonneg_left
        (hC _ (scale_mem_closedBall (Ioc_sub hθ) hz)) hK.M_nonneg)))
    (integrableOn_const (by simp)) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun θ hθ => ?_)
  exact (K θ).continuous.comp_continuousOn
    (hg.comp (by fun_prop) fun z hz => scale_mem_closedBall (Ioc_sub hθ) hz)

/-- Differentiation under the integral. -/
lemma hasDerivAt_avg (hg : Disc r g) {z : ℂ} (hz : z ∈ ball (0:ℂ) r) :
    IntervalIntegrable (fun θ : ℝ => K θ ((θ : ℂ) • deriv g (θ * z))) volume 0 1 ∧
    HasDerivAt (avg K g) (∫ θ in (0:ℝ)..1, K θ ((θ : ℂ) • deriv g (θ * z))) z := by
  rw [mem_ball_zero_iff] at hz
  set ρ := (r + ‖z‖) / 2 with hρ
  have hρ1 : ‖z‖ < ρ := by rw [hρ]; linarith
  have hρ2 : ρ < r := by rw [hρ]; linarith
  have hsub : closedBall (0:ℂ) ρ ⊆ ball 0 r := closedBall_subset_ball hρ2
  have hd := hg.diff.deriv isOpen_ball
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) ρ).exists_bound_of_continuousOn
    (hd.continuousOn.mono hsub)
  have hnb : ball (0:ℂ) ρ ∈ 𝓝 z := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hρ1)
  have hcl : ∀ w ∈ ball (0:ℂ) ρ, w ∈ closedBall (0:ℂ) r := fun w hw =>
    ball_subset_closedBall (hsub (ball_subset_closedBall hw))
  have hmeas : ContinuousOn (fun θ : ℝ => K θ ((θ : ℂ) • deriv g (θ * z))) (Ioc 0 1) := by
    refine hK.cont.clm_apply (ContinuousOn.smul (by fun_prop) ?_)
    exact hd.continuousOn.comp (by fun_prop) fun θ hθ =>
      scale_mem_ball (Ioc_sub hθ) (mem_ball_zero_iff.2 hz)
  refine intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w (θ : ℝ) => K θ (g (θ * w)))
    (F' := fun w (θ : ℝ) => K θ ((θ : ℂ) • deriv g (θ * w))) (bound := fun _ => M * C) hnb
    ?_ (hK.integrable hg.cont (hcl z (mem_ball_zero_iff.2 hρ1))) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hnb] with w hw
    rw [uIoc_of_le zero_le_one]
    exact (hK.cont_integrand hg.cont (hcl w hw)).aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le zero_le_one]
    exact hmeas.aestronglyMeasurable measurableSet_Ioc
  · refine Eventually.of_forall fun θ hθ w hw => ?_
    have hθ := mem_Ioc_of_uIoc hθ
    refine (hK.norm_apply_le hθ _).trans (mul_le_mul_of_nonneg_left ?_ hK.M_nonneg)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hθ.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans
      (hC _ (scale_mem_closedBall (Ioc_sub hθ) (ball_subset_closedBall hw)))
  · refine Eventually.of_forall fun θ hθ w hw => ?_
    have hθ := mem_Ioc_of_uIoc hθ
    have hw' : (θ : ℂ) * w ∈ ball (0:ℂ) r :=
      hsub (scale_mem_closedBall (Ioc_sub hθ) (ball_subset_closedBall hw))
    have h1 := (hg.diff.differentiableAt (isOpen_ball.mem_nhds hw')).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => g (θ * w)) ((θ : ℂ) • deriv g (θ * w)) w :=
      h1.scomp w ((hasDerivAt_id' w).const_mul (θ : ℂ)) |>.congr_deriv (by simp)
    exact (K θ).hasFDerivAt.comp_hasDerivAt w h2

lemma disc_avg (hg : Disc r g) : Disc r (avg K g) :=
  ⟨hK.continuousOn_avg hg.cont, fun _ hz =>
    (hK.hasDerivAt_avg hg hz).2.differentiableAt.differentiableWithinAt⟩

/-- The averaged function solves `z u' = (A - 1) u + g`. -/
lemma avg_ode (hg : Disc r g) {z : ℂ} (hz : z ∈ ball (0:ℂ) r) :
    z • deriv (avg K g) z = A (avg K g z) - avg K g z + g z := by
  obtain ⟨hI, hD⟩ := hK.hasDerivAt_avg hg hz
  rw [hD.deriv, ← intervalIntegral.integral_smul]
  have hzc := ball_subset_closedBall hz
  have hI0 := hK.integrable hg.cont hzc
  have hIA : IntervalIntegrable (fun θ : ℝ => A (K θ (g (θ * z)))) volume 0 1 :=
    ⟨A.integrable_comp hI0.1, A.integrable_comp hI0.2⟩
  have hIz : IntervalIntegrable (fun θ : ℝ => z • K θ ((θ : ℂ) • deriv g (θ * z))) volume 0 1 :=
    hI.smul z
  set F : ℝ → E := fun θ => (θ : ℂ) • K θ (g (θ * z)) with hF
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn hg.cont
  have hFc : ContinuousOn F (Icc 0 1) := by
    intro θ hθ
    rcases hθ.1.eq_or_lt with h0 | h0
    · subst h0
      have hF0 : F 0 = 0 := by simp [hF]
      rw [ContinuousWithinAt, hF0]
      refine squeeze_zero_norm' (a := fun θ => θ * (M * C)) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with s hs
        rcases hs.1.eq_or_lt with h0 | h0
        · subst h0; simp [hF]
        · simp only [hF, norm_smul, Complex.norm_real, Real.norm_of_nonneg h0.le]
          exact mul_le_mul_of_nonneg_left ((hK.norm_apply_le ⟨h0, hs.2⟩ _).trans
            (mul_le_mul_of_nonneg_left (hC _ (scale_mem_closedBall hs hzc)) hK.M_nonneg)) h0.le
      · have : Continuous fun θ : ℝ => θ * (M * C) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · have hc : ContinuousOn F (Ioc 0 1) :=
        ContinuousOn.smul (by fun_prop) (hK.cont_integrand hg.cont hzc)
      refine (hc θ ⟨h0, hθ.2⟩).mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, h0, fun s hs => ⟨hs.1, hs.2.2⟩⟩
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := F) zero_le_one hFc
    (f' := fun θ => K θ (g (θ * z)) - A (K θ (g (θ * z))) + z • K θ ((θ : ℂ) • deriv g (θ * z)))
    (fun θ hθ => ?_) ((hI0.sub hIA).add hIz)
  · rw [intervalIntegral.integral_add (hI0.sub hIA) hIz, intervalIntegral.integral_sub hI0 hIA,
      A.intervalIntegral_comp_comm hI0] at key
    have e1 : F 1 - F 0 = g z := by simp [hF, hK.one]
    rw [e1] at key
    rw [← key]; unfold avg; abel
  · have hw := scale_mem_ball (Ioo_subset_Icc_self hθ) hz
    have h1 := (hg.diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z θ := by
      simpa using ((hasDerivAt_id' θ).ofReal_comp).mul_const z
    have h3 : HasDerivAt (fun s : ℝ => g (s * z)) (z • deriv g (θ * z)) θ := h1.scomp θ h2
    refine (hK.rule _ _ θ hθ h3).congr_deriv ?_
    simp only [map_smul, smul_smul, mul_comm]

end Kernel

/-! ### Fixed points -/

/-- Fixed point of a contraction on a class `P` of functions on the disc. The class must be
closed under uniform limits. -/
theorem exists_fixed_disc {r κ C : ℝ} {P : (ℂ → E) → Prop} {Φ : (ℂ → E) → ℂ → E} {u₀ : ℂ → E}
    (hκ0 : 0 ≤ κ) (hκ : κ < 1) (hC : 0 ≤ C) (h₀ : Disc r u₀ ∧ P u₀)
    (hΦ : ∀ u, Disc r u → P u → Disc r (Φ u) ∧ P (Φ u))
    (hC₀ : ∀ z ∈ closedBall (0:ℂ) r, ‖Φ u₀ z - u₀ z‖ ≤ C)
    (hlip : ∀ u v, Disc r u → P u → Disc r v → P v → ∀ d : ℝ, 0 ≤ d →
      (∀ z ∈ closedBall (0:ℂ) r, ‖u z - v z‖ ≤ d) →
      ∀ z ∈ closedBall (0:ℂ) r, ‖Φ u z - Φ v z‖ ≤ κ * d)
    (hlim : ∀ (u : ℕ → ℂ → E) (v : ℂ → E), (∀ n, Disc r (u n) ∧ P (u n)) → Disc r v →
      (∀ z ∈ closedBall (0:ℂ) r, Tendsto (fun n => u n z) atTop (𝓝 (v z))) → P v) :
    ∃ u, Disc r u ∧ P u ∧ ∀ z ∈ closedBall (0:ℂ) r, u z = Φ u z := by
  set u : ℕ → ℂ → E := fun n => Φ^[n] u₀ with hu
  have hsucc : ∀ n, u (n+1) = Φ (u n) := fun n => Function.iterate_succ_apply' Φ n u₀
  have hadm : ∀ n, Disc r (u n) ∧ P (u n) := by
    intro n
    induction n with
    | zero => exact h₀
    | succ n ih => rw [hsucc]; exact hΦ _ ih.1 ih.2
  have hgeo : ∀ n, ∀ z ∈ closedBall (0:ℂ) r, ‖u (n+1) z - u n z‖ ≤ C * κ ^ n := by
    intro n
    induction n with
    | zero => intro z hz; rw [hsucc]; simpa [hu] using hC₀ z hz
    | succ n ih =>
      intro z hz
      have := hlip _ _ (hadm (n+1)).1 (hadm (n+1)).2 (hadm n).1 (hadm n).2 _ (by positivity) ih z hz
      rw [← hsucc, ← hsucc] at this
      calc _ ≤ _ := this
        _ = _ := by ring
  have hsum : Summable fun n : ℕ => C * κ ^ n :=
    (summable_geometric_of_lt_one hκ0 hκ).mul_left C
  have hcs : ∀ z ∈ closedBall (0:ℂ) r, CauchySeq fun n => u n z := fun z hz =>
    cauchySeq_of_le_geometric κ C hκ fun n => by rw [dist_comm, dist_eq_norm]; exact hgeo n z hz
  set v : ℂ → E := fun z => limUnder atTop fun n => u n z with hv
  have htv : ∀ z ∈ closedBall (0:ℂ) r, Tendsto (fun n => u n z) atTop (𝓝 (v z)) :=
    fun z hz => (hcs z hz).tendsto_limUnder
  have hdist : ∀ n, ∀ z ∈ closedBall (0:ℂ) r, ‖u n z - v z‖ ≤ C * κ ^ n / (1 - κ) := by
    intro n z hz
    rw [← dist_eq_norm]
    exact dist_le_of_le_geometric_of_tendsto κ C hκ
      (fun n => by rw [dist_comm, dist_eq_norm]; exact hgeo n z hz) (htv z hz) n
  have hrate : Tendsto (fun n : ℕ => C * κ ^ n / (1 - κ)) atTop (𝓝 0) := by
    simpa using hsum.tendsto_atTop_zero.div_const (1 - κ)
  have hunif : TendstoUniformlyOn u v atTop (closedBall 0 r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hrate.eventually (gt_mem_nhds hε)] with n hn z hz
    rw [dist_comm, dist_eq_norm]
    exact (hdist n z hz).trans_lt hn
  have hvd : Disc r v :=
    ⟨hunif.continuousOn (Frequently.of_forall fun n => (hadm n).1.cont),
      (hunif.mono ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
        (Eventually.of_forall fun n => (hadm n).1.diff) isOpen_ball⟩
  have hvP := hlim u v hadm hvd htv
  refine ⟨v, hvd, hvP, fun z hz => ?_⟩
  have h1 : Tendsto (fun n => u (n+1) z) atTop (𝓝 (v z)) := (htv z hz).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => u (n+1) z) atTop (𝓝 (Φ v z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hrate.const_mul κ)
    rw [hsucc]
    have : 0 < 1 - κ := by linarith
    exact hlip _ _ (hadm n).1 (hadm n).2 hvd hvP _ (by positivity) (hdist n) z hz
  exact tendsto_nhds_unique h1 h2

/-- A posteriori bound for fixed points of a contraction. -/
theorem norm_sub_le_of_fixed {r κ η : ℝ} {Φ : (ℂ → E) → ℂ → E} {u v : ℂ → E} (hκ : κ < 1)
    (hu : ContinuousOn u (closedBall 0 r)) (hv : ContinuousOn v (closedBall 0 r))
    (hfu : ∀ z ∈ closedBall (0:ℂ) r, u z = Φ u z)
    (hη : ∀ z ∈ closedBall (0:ℂ) r, ‖Φ v z - v z‖ ≤ η)
    (hlip : ∀ d : ℝ, 0 ≤ d → (∀ z ∈ closedBall (0:ℂ) r, ‖u z - v z‖ ≤ d) →
      ∀ z ∈ closedBall (0:ℂ) r, ‖Φ u z - Φ v z‖ ≤ κ * d) :
    ∀ z ∈ closedBall (0:ℂ) r, ‖u z - v z‖ ≤ η / (1 - κ) := by
  intro z hz
  obtain ⟨w, hw, hmax⟩ := (isCompact_closedBall (0:ℂ) r).exists_isMaxOn ⟨z, hz⟩
    (hu.sub hv).norm
  have hle : ∀ y ∈ closedBall (0:ℂ) r, ‖u y - v y‖ ≤ ‖u w - v w‖ := fun y hy => hmax hy
  have h1 := hlip _ (norm_nonneg _) hle w hw
  have h2 : ‖u w - v w‖ ≤ κ * ‖u w - v w‖ + η := by
    calc ‖u w - v w‖ = ‖(Φ u w - Φ v w) + (Φ v w - v w)‖ := by rw [← hfu w hw]; congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 (hη w hw))
  refine (hle z hz).trans ?_
  rw [le_div_iff₀ (by linarith)]
  linarith

/-! ### Kernels given by finite sums -/

/-- `∑ i, f i θ • P i`. -/
def sumKer {n : ℕ} (f : Fin n → ℝ → ℝ) (P : Fin n → E →L[ℂ] E) (θ : ℝ) : E →L[ℂ] E :=
  ∑ i, ((f i θ : ℝ) : ℂ) • P i

lemma sumKer_apply {n : ℕ} (f : Fin n → ℝ → ℝ) (P : Fin n → E →L[ℂ] E) (θ : ℝ) (v : E) :
    sumKer f P θ v = ∑ i, ((f i θ : ℝ) : ℂ) • P i v := by
  simp [sumKer]

/-- A kernel `∑ f i • P i`, where `d/dθ (θ f i θ) = f' i θ`. -/
lemma Kernel.ofSum {n : ℕ} {f f' : Fin n → ℝ → ℝ} {P : Fin n → E →L[ℂ] E} {A : E →L[ℂ] E}
    {M : ℝ} (hc : ∀ i, ContinuousOn (f i) (Ioc 0 1))
    (hb : ∀ θ ∈ Ioc (0:ℝ) 1, ∀ v, ‖sumKer f P θ v‖ ≤ M * ‖v‖) (hM : 0 ≤ M)
    (h1 : ∀ v, sumKer f P 1 v = v)
    (hd : ∀ i, ∀ θ ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => s * f i s) (f' i θ) θ)
    (hA : ∀ θ ∈ Ioo (0:ℝ) 1, ∀ v, sumKer f' P θ v = sumKer f P θ v - A (sumKer f P θ v)) :
    Kernel (sumKer f P) A M where
  cont := continuousOn_finsetSum _ fun i _ =>
    (Complex.continuous_ofReal.comp_continuousOn (hc i)).smul continuousOn_const
  bound θ hθ := ContinuousLinearMap.opNorm_le_bound _ hM (hb θ hθ)
  one := h1
  rule h h' θ hθ hh := by
    have e : (fun s : ℝ => (s : ℂ) • sumKer f P s (h s)) =
        fun s => ∑ i, ((s * f i s : ℝ) : ℂ) • P i (h s) := by
      funext s; simp only [sumKer_apply, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
    rw [e, ← hA θ hθ]
    have := HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i (s : ℝ) => ((s * f i s : ℝ) : ℂ) • P i (h s)) fun i _ =>
      ((hd i θ hθ).ofReal_comp).smul (((P i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt θ hh)
    refine this.congr_deriv ?_
    simp only [sumKer_apply, Finset.sum_add_distrib, Finset.smul_sum, smul_smul,
      Complex.ofReal_mul, ContinuousLinearMap.coe_restrictScalars']
    exact add_comm _ _

lemma Disc.hasDerivAt {r : ℝ} {g : ℂ → E} (hg : Disc r g) {z : ℂ} (hz : z ∈ ball (0:ℂ) r) :
    HasDerivAt g (deriv g z) z :=
  (hg.diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt

lemma Disc.mono {r r' : ℝ} {g : ℂ → E} (hg : Disc r g) (h : r' ≤ r) : Disc r' g :=
  ⟨hg.cont.mono (closedBall_subset_closedBall h), hg.diff.mono (ball_subset_ball h)⟩

lemma avg_smul (K : ℝ → E →L[ℂ] E) (c : ℂ) (g : ℂ → E) (z : ℂ) :
    avg K (fun w => c • g w) z = c • avg K g z := by
  simp [avg, intervalIntegral.integral_smul]

lemma avg_congr (K : ℝ → E →L[ℂ] E) {r : ℝ} {g g' : ℂ → E}
    (h : ∀ z ∈ closedBall (0:ℂ) r, g z = g' z) {z : ℂ} (hz : z ∈ closedBall (0:ℂ) r) :
    avg K g z = avg K g' z :=
  intervalIntegral.integral_congr fun θ hθ => by
    rw [uIcc_of_le zero_le_one] at hθ
    simp only [h _ (scale_mem_closedBall hθ hz)]

/-! ### The Briot–Bouquet equation for `W = z u`: `u + z u' = A u + G z u` -/

/-- The fixed point operator. -/
def bbOp (K : ℝ → E →L[ℂ] E) (G : ℂ → E → E) (u : ℂ → E) : ℂ → E := avg K fun z => G z (u z)

/-- Hypotheses on the disc of radius `r` for `‖u‖ ≤ R`. `Re` is a closed set preserved along
the real axis. -/
structure BB (K : ℝ → E →L[ℂ] E) (A : E →L[ℂ] E) (M r R L B : ℝ) (G : ℂ → E → E)
    (Re : Set E) : Prop where
  ker : Kernel K A M
  r_pos : 0 < r
  R_nonneg : 0 ≤ R
  L_nonneg : 0 ≤ L
  contr : M * L ≤ 1/2
  inv : M * B ≤ R
  disc : ∀ u, Disc r u → (∀ z ∈ closedBall (0:ℂ) r, ‖u z‖ ≤ R) → Disc r fun z => G z (u z)
  bound : ∀ z ∈ closedBall (0:ℂ) r, ∀ u, ‖u‖ ≤ R → ‖G z u‖ ≤ B
  lip : ∀ z ∈ closedBall (0:ℂ) r, ∀ u u', ‖u‖ ≤ R → ‖u'‖ ≤ R → ‖G z u - G z u'‖ ≤ L * ‖u - u'‖
  re_closed : IsClosed Re
  re_zero : (0:E) ∈ Re
  re_G : ∀ t : ℝ, (t : ℂ) ∈ closedBall (0:ℂ) r → ∀ u ∈ Re, G t u ∈ Re
  re_avg : ∀ g, Disc r g → (∀ t : ℝ, (t : ℂ) ∈ closedBall (0:ℂ) r → g t ∈ Re) →
    ∀ t : ℝ, (t : ℂ) ∈ closedBall (0:ℂ) r → avg K g t ∈ Re

/-- Admissible `u`. -/
def Adm (r R : ℝ) (Re : Set E) (u : ℂ → E) : Prop :=
  (∀ z ∈ closedBall (0:ℂ) r, ‖u z‖ ≤ R) ∧ ∀ t : ℝ, (t : ℂ) ∈ closedBall (0:ℂ) r → u t ∈ Re

/-- A solution of the fixed point equation. -/
structure IsBBSol (K : ℝ → E →L[ℂ] E) (A : E →L[ℂ] E) (r R : ℝ) (G : ℂ → E → E) (Re : Set E)
    (u : ℂ → E) : Prop where
  disc : Disc r u
  adm : Adm r R Re u
  fix : ∀ z ∈ closedBall (0:ℂ) r, u z = bbOp K G u z
  ode : ∀ z ∈ ball (0:ℂ) r, u z + z • deriv u z = A (u z) + G z (u z)

namespace BB
variable {K : ℝ → E →L[ℂ] E} {A : E →L[ℂ] E} {M r R L B : ℝ} {G : ℂ → E → E} {Re : Set E}
  (H : BB K A M r R L B G Re)
include H

lemma op_adm {u : ℂ → E} (hd : Disc r u) (hu : Adm r R Re u) :
    Disc r (bbOp K G u) ∧ Adm r R Re (bbOp K G u) := by
  have hg := H.disc u hd hu.1
  exact ⟨H.ker.disc_avg hg,
    fun z hz => (H.ker.norm_avg_le (fun z hz => H.bound z hz _ (hu.1 z hz)) hz).trans H.inv,
    H.re_avg _ hg fun t ht => H.re_G t ht _ (hu.2 t ht)⟩

lemma op_lip {u v : ℂ → E} (hu : Disc r u) (hu' : ∀ z ∈ closedBall (0:ℂ) r, ‖u z‖ ≤ R)
    (hv : Disc r v) (hv' : ∀ z ∈ closedBall (0:ℂ) r, ‖v z‖ ≤ R) (d : ℝ) (hd0 : 0 ≤ d)
    (hd : ∀ z ∈ closedBall (0:ℂ) r, ‖u z - v z‖ ≤ d) :
    ∀ z ∈ closedBall (0:ℂ) r, ‖bbOp K G u z - bbOp K G v z‖ ≤ 1/2 * d := by
  intro z hz
  have := H.ker.norm_avg_sub_le (B := L * d) (H.disc u hu hu').cont (H.disc v hv hv').cont
    (fun z hz => (H.lip z hz _ _ (hu' z hz) (hv' z hz)).trans
      (mul_le_mul_of_nonneg_left (hd z hz) H.L_nonneg)) hz
  rw [← mul_assoc] at this
  exact this.trans (mul_le_mul_of_nonneg_right H.contr hd0)

/-- Existence of the holomorphic solution. -/
theorem exists_sol : ∃ u, IsBBSol K A r R G Re u := by
  have h0 : Disc r (fun _ : ℂ => (0:E)) ∧ Adm r R Re (fun _ => 0) :=
    ⟨⟨continuousOn_const, differentiableOn_const _⟩, fun _ _ => by simpa using H.R_nonneg,
      fun _ _ => H.re_zero⟩
  obtain ⟨u, hd, hu, hfix⟩ := exists_fixed_disc (Φ := bbOp K G) (κ := 1/2) (C := R)
    (by norm_num) (by norm_num) H.R_nonneg h0 (fun u => H.op_adm)
    (fun z hz => by simpa using (H.op_adm h0.1 h0.2).2.1 z hz)
    (fun u v hu hu' hv hv' d hd0 hd => H.op_lip hu hu'.1 hv hv'.1 d hd0 hd)
    (fun u v huv _ hlim => ⟨fun z hz => le_of_tendsto' (hlim z hz).norm fun n => (huv n).2.1 z hz,
      fun t ht => H.re_closed.mem_of_tendsto (hlim t ht) (Eventually.of_forall fun n =>
        (huv n).2.2 t ht)⟩)
  refine ⟨u, hd, hu, hfix, fun z hz => ?_⟩
  have key := H.ker.avg_ode (H.disc u hd hu.1) hz
  have heq : u =ᶠ[𝓝 z] bbOp K G u := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hfix w (ball_subset_closedBall hw)
  unfold bbOp at heq
  rw [← heq.deriv_eq, ← heq.eq_of_nhds] at key
  rw [key]; abel

/-- Stability: an approximate fixed point is close to the fixed point. -/
theorem stab {u v g : ℂ → E} {η : ℝ} (hu : IsBBSol K A r R G Re u)
    (hv : Disc r v) (hv' : ∀ z ∈ closedBall (0:ℂ) r, ‖v z‖ ≤ R)
    (hg : ContinuousOn g (closedBall 0 r))
    (hvg : ∀ z ∈ closedBall (0:ℂ) r, v z = avg K g z)
    (hη : ∀ z ∈ closedBall (0:ℂ) r, ‖G z (v z) - g z‖ ≤ η) :
    ∀ z ∈ closedBall (0:ℂ) r, ‖u z - v z‖ ≤ 2 * (M * η) := by
  intro z hz
  have := norm_sub_le_of_fixed (Φ := bbOp K G) (κ := 1/2) (η := M * η) (by norm_num)
    hu.disc.cont hv.cont hu.fix (fun z hz => by
      rw [hvg z hz]
      exact H.ker.norm_avg_sub_le (H.disc v hv hv').cont hg hη hz)
    (H.op_lip hu.disc hu.adm.1 hv hv') z hz
  linarith [show M * η / (1 - 1/2) = 2 * (M * η) by ring]

end BB

end
end WaveMapProof.Bwd
end

section

/-! ## Triples, rotation kernels and smooth Briot–Bouquet problems -/

open Set Filter Topology Metric MeasureTheory

namespace WaveMapProof.Bwd

noncomputable section

/-- Triples. -/
abbrev V3 (𝕜 : Type) := 𝕜 × 𝕜 × 𝕜

/-- Complexification. -/
def cx (v : V3 ℝ) : V3 ℂ := (v.1, v.2.1, v.2.2)

/-- Real part. -/
def re (v : V3 ℂ) : V3 ℝ := (v.1.re, v.2.1.re, v.2.2.re)

@[simp] lemma re_cx (v : V3 ℝ) : re (cx v) = v := rfl
@[simp] lemma cx_fst (v : V3 ℝ) : (cx v).1 = v.1 := rfl
@[simp] lemma cx_snd (v : V3 ℝ) : (cx v).2.1 = v.2.1 := rfl
@[simp] lemma cx_thd (v : V3 ℝ) : (cx v).2.2 = v.2.2 := rfl
@[simp] lemma re_fst (v : V3 ℂ) : (re v).1 = v.1.re := rfl
@[simp] lemma re_snd (v : V3 ℂ) : (re v).2.1 = v.2.1.re := rfl
@[simp] lemma re_thd (v : V3 ℂ) : (re v).2.2 = v.2.2.re := rfl

/-- Imaginary part as a real-linear map. -/
def imL : V3 ℂ →L[ℝ] V3 ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (v.1.im, v.2.1.im, v.2.2.im)
      map_add' := fun a b => by ext <;> simp
      map_smul' := fun c a => by ext <;> simp }

/-- Real part as a real-linear map. -/
def reL : V3 ℂ →L[ℝ] V3 ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := re
      map_add' := fun a b => by ext <;> simp
      map_smul' := fun c a => by ext <;> simp }

@[simp] lemma imL_apply (v : V3 ℂ) : imL v = (v.1.im, v.2.1.im, v.2.2.im) := rfl
@[simp] lemma reL_apply (v : V3 ℂ) : reL v = re v := rfl

/-- Triples with real entries. -/
def Re3 : Set (V3 ℂ) := {v | imL v = 0}

lemma cx_mem (v : V3 ℝ) : cx v ∈ Re3 := by simp [Re3, cx]

lemma cx_re {v : V3 ℂ} (h : v ∈ Re3) : cx (re v) = v := by
  simp only [Re3, mem_ofPred_eq, imL_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply Complex.ext <;> simp [h]

lemma mem_Re3 {v : V3 ℂ} : v ∈ Re3 ↔ cx (re v) = v :=
  ⟨cx_re, fun h => h ▸ cx_mem _⟩

lemma isClosed_Re3 : IsClosed Re3 := isClosed_eq imL.continuous continuous_const

lemma zero_mem_Re3 : (0 : V3 ℂ) ∈ Re3 := by simp [Re3]

lemma norm_cx (v : V3 ℝ) : ‖cx v‖ = ‖v‖ := by simp [cx, Prod.norm_def]

lemma norm_re_le (v : V3 ℂ) : ‖re v‖ ≤ ‖v‖ := by
  simp only [re, Prod.norm_def, Real.norm_eq_abs]
  gcongr <;> exact Complex.abs_re_le_norm _

lemma abs_le_norm3 {𝕜 : Type} [NormedField 𝕜] (v : V3 𝕜) :
    ‖v.1‖ ≤ ‖v‖ ∧ ‖v.2.1‖ ≤ ‖v‖ ∧ ‖v.2.2‖ ≤ ‖v‖ :=
  ⟨norm_fst_le v, (norm_fst_le v.2).trans (norm_snd_le v), (norm_snd_le v.2).trans (norm_snd_le v)⟩

lemma norm3_le {𝕜 : Type} [NormedField 𝕜] {v : V3 𝕜} {C : ℝ} (h1 : ‖v.1‖ ≤ C)
    (h2 : ‖v.2.1‖ ≤ C) (h3 : ‖v.2.2‖ ≤ C) : ‖v‖ ≤ C := by
  simp only [Prod.norm_def, max_le_iff]; exact ⟨h1, h2, h3⟩

/-- Build a continuous linear map on complex triples. -/
def mkL (f : V3 ℂ → V3 ℂ) (h1 : ∀ a b, f (a + b) = f a + f b)
    (h2 : ∀ (c : ℂ) a, f (c • a) = c • f a) : V3 ℂ →L[ℂ] V3 ℂ :=
  LinearMap.toContinuousLinearMap { toFun := f, map_add' := h1, map_smul' := h2 }

@[simp] lemma mkL_apply (f : V3 ℂ → V3 ℂ) (h1 h2) (v : V3 ℂ) : mkL f h1 h2 v = f v := rfl

/-- A kernel preserving real triples. -/
structure RKernel (K : ℝ → V3 ℂ →L[ℂ] V3 ℂ) (A : V3 ℂ →L[ℂ] V3 ℂ) (M : ℝ) : Prop where
  ker : Kernel K A M
  real : ∀ θ ∈ Ioc (0:ℝ) 1, ∀ v ∈ Re3, K θ v ∈ Re3

lemma ofReal_mem_closedBall {t r : ℝ} : (t : ℂ) ∈ closedBall (0:ℂ) r ↔ |t| ≤ r := by simp

lemma RKernel.re_avg {K : ℝ → V3 ℂ →L[ℂ] V3 ℂ} {A : V3 ℂ →L[ℂ] V3 ℂ} {M r : ℝ}
    (hK : RKernel K A M) (g : ℂ → V3 ℂ) (hg : Disc r g)
    (hre : ∀ t : ℝ, (t : ℂ) ∈ closedBall (0:ℂ) r → g t ∈ Re3)
    (t : ℝ) (ht : (t : ℂ) ∈ closedBall (0:ℂ) r) : avg K g t ∈ Re3 := by
  change imL _ = 0
  unfold avg
  rw [← imL.intervalIntegral_comp_comm (hK.ker.integrable hg.cont ht)]
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : V3 ℝ)),
    intervalIntegral.integral_zero]
  refine Eventually.of_forall fun θ hθ => ?_
  have hθ := mem_Ioc_of_uIoc hθ
  refine hK.real θ hθ _ ?_
  have := scale_mem_closedBall (Ioc_sub hθ) ht
  rw [← Complex.ofReal_mul] at this ⊢
  exact hre _ this

lemma RKernel.ofSum {n : ℕ} {f f' : Fin n → ℝ → ℝ} {P : Fin n → V3 ℂ →L[ℂ] V3 ℂ}
    {A : V3 ℂ →L[ℂ] V3 ℂ} (hc : ∀ i, ContinuousOn (f i) (Ioc 0 1)) {C : Fin n → ℝ}
    (hC : ∀ i, ∀ θ ∈ Ioc (0:ℝ) 1, |f i θ| ≤ C i)
    (h1 : ∀ v, sumKer f P 1 v = v)
    (hd : ∀ i, ∀ θ ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => s * f i s) (f' i θ) θ)
    (hA : ∀ θ ∈ Ioo (0:ℝ) 1, ∀ v, sumKer f' P θ v = sumKer f P θ v - A (sumKer f P θ v))
    (hP : ∀ i, ∀ v ∈ Re3, P i v ∈ Re3) :
    RKernel (sumKer f P) A (∑ i, C i * ‖P i‖) := by
  have hC0 : ∀ i, 0 ≤ C i := fun i => (abs_nonneg _).trans (hC i 1 ⟨one_pos, le_rfl⟩)
  refine ⟨Kernel.ofSum hc (fun θ hθ v => ?_) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hC0 i) (norm_nonneg _)) h1 hd hA, fun θ _ v hv => ?_⟩
  · rw [sumKer_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (hC i θ hθ) ((P i).le_opNorm v) (norm_nonneg _) (hC0 i)
  · change imL _ = 0
    rw [sumKer_apply, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hP i v hv
    change imL _ = 0 at this
    rw [Complex.coe_smul, map_smul, this, smul_zero]

/-! ### Rotation kernels -/

/-- Coefficients of `exp (-log θ • J)` for `J³ = -ω² J`. -/
def rotF (ω : ℝ) : Fin 3 → ℝ → ℝ :=
  ![fun _ => 1, fun θ => -Real.sin (ω * Real.log θ) / ω,
    fun θ => (1 - Real.cos (ω * Real.log θ)) / ω ^ 2]

def rotF' (ω : ℝ) : Fin 3 → ℝ → ℝ :=
  ![fun _ => 1, fun θ => -Real.sin (ω * Real.log θ) / ω - Real.cos (ω * Real.log θ),
    fun θ => (1 - Real.cos (ω * Real.log θ)) / ω ^ 2 + Real.sin (ω * Real.log θ) / ω]

def rotP (J : V3 ℂ →L[ℂ] V3 ℂ) : Fin 3 → V3 ℂ →L[ℂ] V3 ℂ :=
  ![ContinuousLinearMap.id ℂ _, J, J ∘L J]

def rotK (J : V3 ℂ →L[ℂ] V3 ℂ) (ω : ℝ) : ℝ → V3 ℂ →L[ℂ] V3 ℂ := sumKer (rotF ω) (rotP J)

lemma exists_rotK {J : V3 ℂ →L[ℂ] V3 ℂ} {ω : ℝ} (hω : 0 < ω)
    (hJ : ∀ v, J (J (J v)) = (-((ω : ℂ) ^ 2)) • J v) (hR : ∀ v ∈ Re3, J v ∈ Re3) :
    ∃ M, RKernel (rotK J ω) J M := by
  have hω0 := hω.ne'
  have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω0
  refine ⟨_, RKernel.ofSum (f' := rotF' ω) (C := ![1, 1 / ω, 2 / ω ^ 2]) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have hl : ContinuousOn (fun θ => ω * Real.log θ) (Ioc 0 1) :=
      continuousOn_const.mul (Real.continuousOn_log.mono fun θ hθ => hθ.1.ne')
    have hs := Real.continuous_sin.comp_continuousOn hl
    have hc := Real.continuous_cos.comp_continuousOn hl
    intro i; fin_cases i
    · exact continuousOn_const
    · exact hs.neg.div_const _
    · exact (continuousOn_const.sub hc).div_const _
  · intro i θ _
    fin_cases i
    · simp [rotF]
    · change |-Real.sin (ω * Real.log θ) / ω| ≤ 1 / ω
      rw [abs_div, abs_neg, abs_of_pos hω]
      gcongr; exact Real.abs_sin_le_one _
    · simp only [rotF]; simp [abs_div]
      gcongr
      rw [abs_le]; constructor <;>
        linarith [Real.neg_one_le_cos (ω * Real.log θ), Real.cos_le_one (ω * Real.log θ)]
  · intro v; simp [sumKer_apply, Fin.sum_univ_three, rotF, rotP]
  · intro i θ hθ
    have h0 := hθ.1.ne'
    have hl := (Real.hasDerivAt_log h0).const_mul ω
    have hi := hasDerivAt_id' θ
    fin_cases i
    · simpa [rotF, rotF'] using hi
    · refine (hi.mul (hl.sin.neg.div_const ω)).congr_deriv ?_
      simp [rotF']; field_simp; ring
    · refine (hi.mul ((hl.cos.const_sub 1).div_const (ω ^ 2))).congr_deriv ?_
      simp [rotF']; field_simp
  · intro θ _ v
    simp only [sumKer_apply, Fin.sum_univ_three, rotF, rotF', rotP]
    simp [hJ]
    match_scalars <;> field_simp <;> ring
  · intro i v hv
    fin_cases i
    · exact hv
    · exact hR v hv
    · exact hR _ (hR v hv)

/-! ### Smooth right-hand sides -/

/-- `H` is `C¹` jointly at every point `(z, u)` with `‖z‖ < r0`. -/
def Smooth2 {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] (r0 : ℝ) (H : ℂ → X → Y) : Prop :=
  ∀ z ∈ ball (0:ℂ) r0, ∀ u, ContDiffAt ℂ 1 (fun p : ℂ × X => H p.1 p.2) (z, u)

lemma Smooth2.disc {r0 r : ℝ} {H : ℂ → V3 ℂ → V3 ℂ} (hH : Smooth2 r0 H) (hr : r < r0)
    {u : ℂ → V3 ℂ} (hu : Disc r u) : Disc r fun z => H z (u z) := by
  have hm : ∀ z ∈ closedBall (0:ℂ) r, z ∈ ball (0:ℂ) r0 := fun z hz =>
    closedBall_subset_ball hr hz
  constructor
  · intro z hz
    exact ContinuousAt.comp_continuousWithinAt (f := fun z => (z, u z))
      (hH z (hm z hz) (u z)).continuousAt (continuousWithinAt_id.prodMk (hu.cont z hz))
  · intro z hz
    exact ((hH z (hm z (ball_subset_closedBall hz)) (u z)).differentiableAt
      one_ne_zero).comp_differentiableWithinAt z
      (differentiableWithinAt_id.prodMk (hu.diff z hz))

/-- Bounds and Lipschitz constant on a compact polydisc. -/
lemma Smooth2.bounds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
    [ProperSpace X] {r0 r : ℝ} {H : ℂ → X → V3 ℂ} (hH : Smooth2 r0 H) (hr : r < r0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ z ∈ closedBall (0:ℂ) r, ∀ u, ‖u‖ ≤ R → ‖H z u‖ ≤ C) ∧
      ∀ z ∈ closedBall (0:ℂ) r, ∀ u u', ‖u‖ ≤ R → ‖u'‖ ≤ R → ‖H z u - H z u'‖ ≤ C * ‖u - u'‖ := by
  set S : Set (ℂ × X) := closedBall 0 r ×ˢ closedBall 0 R with hS
  have hc : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hcd : ContDiffOn ℝ 1 (fun p : ℂ × X => H p.1 p.2) S := fun p hp =>
    ((hH p.1 (closedBall_subset_ball hr hp.1) p.2).restrict_scalars ℝ).contDiffWithinAt
  obtain ⟨K, hK⟩ := hcd.exists_lipschitzOnWith one_ne_zero
    ((convex_closedBall _ _).prod (convex_closedBall _ _)) hc
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hcd.continuousOn
  have hmem : ∀ z ∈ closedBall (0:ℂ) r, ∀ u : X, ‖u‖ ≤ R → (z, u) ∈ S := fun z hz u hu =>
    ⟨hz, mem_closedBall_zero_iff.2 hu⟩
  refine ⟨max K B, le_max_of_le_left K.2, fun z hz u hu =>
    (hB _ (hmem z hz u hu)).trans (le_max_right _ _), fun z hz u u' hu hu' => ?_⟩
  have := hK.norm_sub_le (hmem z hz u hu) (hmem z hz u' hu')
  simp only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero] at this
  rw [max_eq_right (norm_nonneg _)] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- `H` maps real arguments to real values. -/
def Real2 (H : ℂ → V3 ℂ → V3 ℂ) : Prop := ∀ (t : ℝ) (u : V3 ℝ), H t (cx u) ∈ Re3

lemma Real2.mem {H : ℂ → V3 ℂ → V3 ℂ} (h : Real2 H) (t : ℝ) {u : V3 ℂ} (hu : u ∈ Re3) :
    H t u ∈ Re3 := by rw [← cx_re hu]; exact h t _

/-- Package `BB` on triples. -/
lemma RKernel.bb {K : ℝ → V3 ℂ →L[ℂ] V3 ℂ} {A : V3 ℂ →L[ℂ] V3 ℂ} {M r0 r R L B : ℝ}
    {G : ℂ → V3 ℂ → V3 ℂ} (hK : RKernel K A M) (hG : Smooth2 r0 G) (hR : Real2 G)
    (hr0 : 0 < r) (hr : r < r0) (hR0 : 0 ≤ R) (hL : 0 ≤ L) (hc : M * L ≤ 1/2) (hi : M * B ≤ R)
    (hb : ∀ z ∈ closedBall (0:ℂ) r, ∀ u, ‖u‖ ≤ R → ‖G z u‖ ≤ B)
    (hl : ∀ z ∈ closedBall (0:ℂ) r, ∀ u u', ‖u‖ ≤ R → ‖u'‖ ≤ R →
      ‖G z u - G z u'‖ ≤ L * ‖u - u'‖) : BB K A M r R L B G Re3 :=
  ⟨hK.ker, hr0, hR0, hL, hc, hi, fun _ hu _ => hG.disc hr hu, hb, hl, isClosed_Re3, zero_mem_Re3,
    fun t _ _ hu => hR.mem t hu, hK.re_avg⟩

lemma norm_smul_sub_le {z : ℂ} {r C d : ℝ} {a b : V3 ℂ} (hz : z ∈ closedBall (0:ℂ) r)
    (h : ‖a - b‖ ≤ C * d) : ‖z • a - z • b‖ ≤ r * C * d := by
  rw [← smul_sub, norm_smul, mul_assoc]
  exact mul_le_mul (mem_closedBall_zero_iff.1 hz) h (norm_nonneg _)
    ((norm_nonneg _).trans (mem_closedBall_zero_iff.1 hz))

lemma norm_smul_le' {z : ℂ} {r C : ℝ} {a : V3 ℂ} (hz : z ∈ closedBall (0:ℂ) r)
    (h : ‖a‖ ≤ C) : ‖z • a‖ ≤ r * C := by
  rw [norm_smul]
  exact mul_le_mul (mem_closedBall_zero_iff.1 hz) h (norm_nonneg _)
    ((norm_nonneg _).trans (mem_closedBall_zero_iff.1 hz))

/-- Choose a small radius. -/
lemma exists_small {r1 C ε : ℝ} (hr1 : 0 < r1) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ r, 0 < r ∧ r ≤ r1 ∧ r * C ≤ ε := by
  refine ⟨min r1 (ε / (C + 1)), lt_min hr1 (by positivity), min_le_left _ _, ?_⟩
  calc min r1 (ε / (C + 1)) * C ≤ ε / (C + 1) * (C + 1) :=
        mul_le_mul (min_le_right _ _) (by linarith) hC (by positivity)
    _ = ε := by field_simp

/-- **Qualitative existence** for `u + z u' = A u + H z u` when `H 0 u` does not depend on `u`
in the strong sense `H z u = H z 0 + z • H₁ z u`. -/
theorem exists_bb_smooth {K : ℝ → V3 ℂ →L[ℂ] V3 ℂ} {A : V3 ℂ →L[ℂ] V3 ℂ} {M r0 : ℝ}
    {G H₁ : ℂ → V3 ℂ → V3 ℂ} (hK : RKernel K A M) (hr0 : 0 < r0)
    (hG : Smooth2 r0 G) (hH : Smooth2 r0 H₁) (hR : Real2 G)
    (hsplit : ∀ z ∈ ball (0:ℂ) r0, ∀ u, G z u = G z 0 + z • H₁ z u) :
    ∃ r R u, 0 < r ∧ r < r0 ∧ IsBBSol K A r R G Re3 u := by
  have hM := hK.ker.M_nonneg
  set r1 := r0 / 2 with hr1
  have hr1p : 0 < r1 := by positivity
  have hr1l : r1 < r0 := by rw [hr1]; linarith
  obtain ⟨C0, hC0, hb0, -⟩ := hG.bounds hr1l 0
  set B := C0 + 1 with hB
  set R := M * B with hRdef
  have hR0 : 0 ≤ R := by positivity
  obtain ⟨C, hC, hb, hl⟩ := hH.bounds hr1l R
  obtain ⟨r, hr, hrr, hsmall⟩ := exists_small (C := (M + 1) * C) (ε := 1/2) hr1p
    (by positivity) (by norm_num)
  have hsub : closedBall (0:ℂ) r ⊆ closedBall 0 r1 := closedBall_subset_closedBall hrr
  have hrl : r < r0 := hrr.trans_lt hr1l
  have hsp : ∀ z ∈ closedBall (0:ℂ) r, ∀ u, G z u = G z 0 + z • H₁ z u := fun z hz =>
    hsplit z (closedBall_subset_ball hrl hz)
  have hrC : r * C ≤ 1/2 := by nlinarith [mul_nonneg hr.le hC]
  have hbb := hK.bb hG hR hr hrl hR0 (L := r * C) (B := B) (by positivity)
    (by nlinarith [mul_nonneg hr.le hC]) le_rfl
    (fun z hz u hu => by
      rw [hsp z hz]
      have h1 := hb0 z (hsub hz) 0 (by simp)
      have h2 := norm_smul_le' hz (hb z (hsub hz) u hu)
      exact (norm_add_le _ _).trans (by rw [hB]; linarith))
    (fun z hz u u' hu hu' => by
      rw [hsp z hz u, hsp z hz u', add_sub_add_left_eq_sub]
      exact norm_smul_sub_le hz (hl z (hsub hz) u u' hu hu'))
  obtain ⟨u, hu⟩ := hbb.exists_sol
  exact ⟨r, R, u, hr, hrl, hu⟩

/-! ### Restriction to the real axis -/

/-- The real curve `t ↦ V0 + t • re (u t)`. -/
def realSol (V0 : V3 ℝ) (u : ℂ → V3 ℂ) (t : ℝ) : V3 ℝ := V0 + t • re (u t)

lemma ofReal_mem_ball {t r : ℝ} (ht : |t| < r) : (t : ℂ) ∈ ball (0:ℂ) r := by simpa using ht

lemma Disc.analyticAt_re {r : ℝ} {u : ℂ → V3 ℂ} (hu : Disc r u) {t : ℝ} (ht : |t| < r) :
    AnalyticAt ℝ (fun t : ℝ => re (u t)) t := by
  have ha : AnalyticAt ℂ u t := hu.diff.analyticAt (isOpen_ball.mem_nhds (ofReal_mem_ball ht))
  have h1 : AnalyticAt ℂ (fun z => (u z).1) t := analyticAt_fst.comp ha
  have h2 : AnalyticAt ℂ (fun z => (u z).2) t := analyticAt_snd.comp ha
  have h3 : AnalyticAt ℂ (fun z => (u z).2.1) t := analyticAt_fst.comp h2
  have h4 : AnalyticAt ℂ (fun z => (u z).2.2) t := analyticAt_snd.comp h2
  exact h1.re_ofReal.prod (h3.re_ofReal.prod h4.re_ofReal)

lemma analyticAt_realSol {r : ℝ} {u : ℂ → V3 ℂ} (hu : Disc r u) (V0 : V3 ℝ) {t : ℝ}
    (ht : |t| < r) : AnalyticAt ℝ (realSol V0 u) t :=
  analyticAt_const.add (analyticAt_id.smul (hu.analyticAt_re ht))

/-- The real solution satisfies `t • V' = re (A (t u) + t G t u)`. -/
lemma IsBBSol.real {K : ℝ → V3 ℂ →L[ℂ] V3 ℂ} {A : V3 ℂ →L[ℂ] V3 ℂ} {r R : ℝ}
    {G : ℂ → V3 ℂ → V3 ℂ} {u : ℂ → V3 ℂ} (hu : IsBBSol K A r R G Re3 u) (V0 : V3 ℝ) {t : ℝ}
    (ht : |t| < r) : ∃ d : V3 ℝ, HasDerivAt (realSol V0 u) d t ∧
      (t : ℂ) • cx d = A ((t : ℂ) • cx (re (u t))) + (t : ℂ) • G t (cx (re (u t))) := by
  have hb := ofReal_mem_ball ht
  have hre : cx (re (u t)) = u t := cx_re (hu.adm.2 t (ball_subset_closedBall hb))
  have hc : HasDerivAt (fun t : ℝ => u t) (deriv u t) t :=
    HasDerivAt.scomp t (hu.disc.hasDerivAt hb) (hasDerivAt_id' t).ofReal_comp |>.congr_deriv
      (by simp)
  have hd : HasDerivAt (fun t : ℝ => re (u t)) (re (deriv u t)) t :=
    reL.hasFDerivAt.comp_hasDerivAt t hc
  have hd2 : HasDerivAt (realSol V0 u) ((1:ℝ) • re (u t) + t • re (deriv u t)) t :=
    (((hasDerivAt_id' t).smul hd).const_add V0).congr_deriv (add_comm _ _)
  -- the derivative is real
  have hdre : cx (re (deriv u t)) = deriv u t := by
    apply cx_re
    have h1 : HasDerivAt (fun t : ℝ => imL (u t)) (imL (deriv u t)) t :=
      imL.hasFDerivAt.comp_hasDerivAt t hc
    have h2 : HasDerivAt (fun t : ℝ => imL (u t)) 0 t := by
      refine (hasDerivAt_const t (0 : V3 ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.1 ht)] with s hs
      exact hu.adm.2 s (ball_subset_closedBall (ofReal_mem_ball (abs_lt.2 hs)))
    exact h1.unique h2
  refine ⟨_, hd2, ?_⟩
  have e : cx ((1:ℝ) • re (u t) + t • re (deriv u t)) = u t + (t : ℂ) • deriv u t := by
    rw [← hdre, ← hre]; simp [cx]
  rw [e, hre, hu.ode _ hb, smul_add, map_smul]

end
end WaveMapProof.Bwd
end

end
