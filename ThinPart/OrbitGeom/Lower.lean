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

public import ThinPart.OrbitGeom.Orbits

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace OrbitGeom

open Matrix Finset ThinPart Module LieArith Shared
open scoped Classical ENNReal

noncomputable section

/-! # A lower bound for the covolume

If some point `x` is moved by at most `R` by a spanning family of elements of `Γ`, then at
most `exp (C (R + d))` elements of `Γ` move `x` by at most `4`. Hence the image in `Γ\G` of
the unit ball around `x` has volume at least `exp (-C (R + d))`. -/

open Real MeasureTheory NumberField

variable {A : Amb} {P : Arith A}

theorem dst_tri (x y z : A.G) : A.dst x z ≤ A.dst x y + A.dst y z := by
  unfold Amb.dst
  rw [show x⁻¹ * z = x⁻¹ * y * (y⁻¹ * z) by group]
  exact (opLen A.c).len_mul _ _

theorem dst_symm (x y : A.G) : A.dst y x = A.dst x y := by
  unfold Amb.dst
  rw [← (opLen A.c).len_inv, _root_.mul_inv_rev, inv_inv]

theorem dst_left (g x y : A.G) : A.dst (g * x) (g * y) = A.dst x y := GapTheory.dst_mul_left g x y

theorem displ_le_add (g x y : A.G) : displ g y ≤ displ g x + 2 * A.dst x y := by
  have h1 : displ g y ≤ A.dst y x + A.dst x (g * y) := dst_tri y x (g * y)
  have h2 : A.dst x (g * y) ≤ displ g x + A.dst (g * x) (g * y) := dst_tri x (g * x) (g * y)
  rw [dst_symm x y] at h1
  rw [dst_left] at h2
  linarith

/-- At a good point for `q ≥ 1` there is a spanning family of products of short elements. -/
theorem exists_base_of_good (r : Rat P) {q : ℕ} (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) {x : A.G}
    (hx : x ∈ r.good q R) : ∃ g : Fin P.D × Fin P.D → P.Γ,
      disc (fun i => r.σ (g i)) ≠ 0 ∧ x ∈ famSet g ((P.D * P.D : ℕ) * R) := by
  obtain ⟨L, hL⟩ := exists_linear_rep r.σ hq
  have h1 : (1 : P.Γ) ∈ P.short R x := by
    change (opLen A.c).len (x⁻¹ * (1 * x)) ≤ R
    simpa [(opLen A.c).len_one] using hR
  have hE := env_eq_of_linear hx L hL
  have hdim : finrank P.k (GapTheory.envTop P.k r.σ) ≤ P.D * P.D :=
    (Submodule.finrank_le _).trans (by rw [finrank_matrix]; simp)
  rw [GapTheory.env_eq_span_pow h1 hdim, show GapTheory.envTop P.k r.σ = ⊤ from r.span] at hE
  obtain ⟨b, hb, hd⟩ := exists_disc_ne_zero hE
  choose g hg hgb using hb
  refine ⟨g, by simpa only [hgb] using hd, fun i => ?_⟩
  exact @GapTheory.dst_smul_pow_le P.Γ A.G _ A.pdist _
    (fun g => GapTheory.dst_mul_left (g : A.G)) _ _ _ (fun _ h => h) _ _ (hg i)

/-- The unit ball around `x`. -/
def unitBall (x : A.G) : Set A.G := {y | A.dst x y ≤ 1}

theorem measurableSet_unitBall (x : A.G) : MeasurableSet (unitBall x) :=
  measurableSet_le (continuous_opLen.comp (continuous_const.mul continuous_id)).measurable
    measurable_const

theorem measure_unitBall (x : A.G) : A.μ (unitBall x) = A.μ (unitBall 1) := by
  have := A.haar.1
  rw [← measure_preimage_mul A.μ x (unitBall x)]
  congr 1; ext y
  change (opLen A.c).len (x⁻¹ * (x * y)) ≤ 1 ↔ (opLen A.c).len (1⁻¹ * y) ≤ 1
  simp

theorem measure_unitBall_pos (A : Amb) : 0 < A.μ (unitBall 1) := by
  have := A.haar.1
  have ho : IsOpen {y : A.G | (opLen A.c).len (1⁻¹ * y) < 1} :=
    isOpen_lt (continuous_opLen.comp (continuous_const.mul continuous_id)) continuous_const
  exact (ho.measure_pos A.μ ⟨1, by simp [(opLen A.c).len_one]⟩).trans_le
    (measure_mono fun y (hy : _ < (1 : ℝ)) => hy.le)

/-- The exponent in the bound for the multiplicity. -/
def multExp (n D : ℕ) (d R : ℝ) : ℝ :=
  cntE (Fintype.card (Fin D × Fin D)) d (2 * (n * d + n * (4 + R)))

theorem multExp_le (n D : ℕ) {d R : ℝ} (hd : 1 ≤ d) (hR : 0 ≤ R) :
    multExp n D d R ≤ (multExp n D 1 0 + multExp n D 0 1) * (R + d) := by
  refine affine_le (f := multExp n D) (fun d R => by unfold multExp cntE; ring) ?_ ?_ ?_ hd hR <;>
    unfold multExp cntE
  · positivity
  all_goals gcongr <;> norm_num

/-- The union of the translates of the unit ball around `x`. -/
def ballOrbit (P : Arith A) (x : A.G) : Set A.G := ⋃ γ : P.Γ, unitBall ((γ : A.G) * x)

theorem measurableSet_ballOrbit (P : Arith A) (x : A.G) : MeasurableSet (ballOrbit P x) :=
  have := GapTheory.countable_lat P.toLat
  MeasurableSet.iUnion fun _ => measurableSet_unitBall _

theorem card_near_le (Q : Compl P.pr) (r : Rat P) {g : Fin P.D × Fin P.D → P.Γ} {R : ℝ}
    {x : A.G} (hR : 0 ≤ R) (hg : disc (fun i => r.σ (g i)) ≠ 0) (hx : x ∈ famSet g R)
    (F : Finset P.Γ) (hF : ∀ γ ∈ F, displ (γ : A.G) x ≤ 4) :
    (F.card : ℝ) ≤ exp (multExp A.n P.D P.deg R) := by
  have h2 : 0 ≤ 4 + R := by positivity
  refine (card_rel_rep_le r.σ (σ_injective r) r.integral hg F _
    (trProf_nonneg P.pr h2) fun γ hγ k => tr_le_of Q r (displ_mul2 (hF γ hγ) (hx k))).trans
    (exp_le_exp.2 ?_)
  have := sum_trProf_le Q.free h2
  unfold multExp cntE cntExp Arith.deg
  gcongr

open scoped Pointwise in
/-- Bounded overlap controls the measure of a set by that of its saturation in the quotient. -/
theorem measure_le_mul_meas {Y U : Set A.G} (hY : MeasurableSet Y) (hU : MeasurableSet U)
    (hYU : ∀ γ : P.Γ, ∀ y ∈ Y, (γ : A.G) * y ∈ U) {m : ℝ}
    (hm : ∀ (y : A.G) (F : Finset P.Γ), (∀ γ ∈ F, (γ : A.G) * y ∈ Y) → (F.card : ℝ) ≤ m) :
    A.μ Y ≤ ENNReal.ofReal m * P.meas U := by
  have := A.haar.1
  have := GapTheory.countable_lat P.toLat
  have hmeas : ∀ g : P.Γ, MeasurableSet (g • Y) := fun g => hY.const_smul g
  have hpt : ∀ x : A.G, ∑' g : P.Γ, (g • Y).indicator (1 : A.G → ℝ≥0∞) x ≤
      ENNReal.ofReal m := fun x => by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    let F' := F.filter fun g : P.Γ => x ∈ g • Y
    have h1 : ∑ g ∈ F, (g • Y).indicator (1 : A.G → ℝ≥0∞) x = F'.card := by
      simp only [F', Set.indicator_apply, Pi.one_apply, ← Finset.sum_filter]
      simp
    rw [h1, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hm x (F'.image (·⁻¹)) fun g hg => by
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hg
      exact Set.mem_smul_set_iff_inv_smul_mem.1 (Finset.mem_filter.1 hh).2
    rwa [Finset.card_image_of_injective _ inv_injective] at this
  change _ ≤ _ * A.μ.restrict P.F U
  rw [Measure.restrict_apply hU]
  calc A.μ Y = ∑' g : P.Γ, A.μ (g • Y ∩ P.F) := P.dom.measure_eq_tsum Y
    _ = ∑' g : P.Γ, ∫⁻ x in U ∩ P.F, (g • Y).indicator (1 : A.G → ℝ≥0∞) x ∂A.μ :=
        tsum_congr fun g => by
          rw [lintegral_indicator_one (hmeas g), Measure.restrict_apply (hmeas g)]
          congr 1
          refine Set.Subset.antisymm (fun x hx => ⟨hx.1, ?_, hx.2⟩) fun x hx => ⟨hx.1, hx.2.2⟩
          obtain ⟨y, hy, rfl⟩ := hx.1
          exact hYU g y hy
    _ = ∫⁻ x in U ∩ P.F, ∑' g : P.Γ, (g • Y).indicator (1 : A.G → ℝ≥0∞) x ∂A.μ :=
        (lintegral_tsum fun g => (measurable_one.indicator (hmeas g)).aemeasurable).symm
    _ ≤ ∫⁻ _x in U ∩ P.F, ENNReal.ofReal m ∂A.μ := lintegral_mono hpt
    _ = _ := setLIntegral_const _ _

theorem measure_unitBall_le {x : A.G} {m : ℝ}
    (hm : ∀ F : Finset P.Γ, (∀ γ ∈ F, displ (γ : A.G) x ≤ 4) → (F.card : ℝ) ≤ m) :
    A.μ (unitBall 1) ≤ ENNReal.ofReal m * P.meas (ballOrbit P x) := by
  rw [← measure_unitBall x]
  refine measure_le_mul_meas (measurableSet_unitBall x) (measurableSet_ballOrbit P x)
    (fun γ y hy => Set.mem_iUnion.2 ⟨γ, (dst_left (γ : A.G) x y).trans_le hy⟩) fun y F hF => ?_
  rcases F.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
  · exact hm ∅ (by simp)
  have := hm (F.image fun g => g * g₀⁻¹) fun h hh => by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hh
    have h0 : A.dst x (g₀ * y) ≤ 1 := hF g₀ hg₀
    have h1 : A.dst x (g * y) ≤ 1 := hF g hg
    have h2 := dst_tri x (g * y) (((g * g₀⁻¹ : P.Γ) : A.G) * x)
    have h3 : A.dst (g * y) (((g * g₀⁻¹ : P.Γ) : A.G) * x) = A.dst x (g₀ * y) := by
      rw [dst_symm, ← dst_left ((g * g₀⁻¹ : P.Γ) : A.G) x (g₀ * y)]
      congr 1; push_cast; group
    change A.dst x _ ≤ 4
    linarith
  rwa [Finset.card_image_of_injective _ (mul_left_injective _)] at this

/-- The image in `Γ\G` of the unit ball around a point moved by at most `R` by a spanning
family has volume at least `exp (-C (R + d))`. -/
theorem exists_le_meas_ball (A : Amb) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Arith A) (r : Rat P) (g : Fin P.D × Fin P.D → P.Γ) (R : ℝ)
      (x : A.G), 0 ≤ R → disc (fun i => r.σ (g i)) ≠ 0 → x ∈ famSet g R →
      ENNReal.ofReal (exp (-(C * (R + P.deg)))) ≤ P.meas (ballOrbit P x) := by
  obtain ⟨C, hC, hCD⟩ := exists_forall_le A.n fun D => multExp A.n D 1 0 + multExp A.n D 0 1
  have hne : min (A.μ (unitBall 1)) 1 ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  set v : ℝ := (min (A.μ (unitBall 1)) 1).toReal with hv
  have hv0 : 0 < v := ENNReal.toReal_pos (lt_min (measure_unitBall_pos A) one_pos).ne' hne
  have hv1 : v ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right (A.μ (unitBall 1)) 1)
  have hL : 0 ≤ -log v := neg_nonneg.2 (log_nonpos hv0.le hv1)
  refine ⟨C + -log v, by positivity, fun P r g R x hR hg hx => ?_⟩
  obtain ⟨Q⟩ := nonempty_compl P.simple P.proj
  have hdeg : 1 ≤ P.deg := one_le_deg P.k
  have hmul := measure_unitBall_le (m := exp (C * (R + P.deg))) fun F hF =>
    (card_near_le Q r hR hg hx F hF).trans (exp_le_exp.2 ((multExp_le A.n P.D hdeg hR).trans
      (mul_le_mul_of_nonneg_right (hCD _ (dim_le Q.free A.adm.1)) (by linarith))))
  have h4 : exp (C * (R + P.deg) + -((C + -log v) * (R + P.deg))) ≤ v := by
    conv_rhs => rw [← exp_log hv0]
    rw [exp_le_exp]; nlinarith
  have h3 : ENNReal.ofReal (exp (C * (R + P.deg))) *
      ENNReal.ofReal (exp (-((C + -log v) * (R + P.deg)))) ≤ A.μ (unitBall 1) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    refine (ENNReal.ofReal_le_ofReal h4).trans ?_
    rw [hv, ENNReal.ofReal_toReal hne]
    exact min_le_left _ _
  exact (ENNReal.mul_le_mul_iff_right (by simp [exp_pos]) ENNReal.ofReal_ne_top).1 (h3.trans hmul)

/-! ### Good points -/

theorem env_eq_top_of_conj {F B Γ : Type} [Field F] [Ring B] [Algebra F B] [Group Γ]
    {τ : Γ →* B} {S T : Set Γ} (γ : Γ) (hS : GapTheory.env F τ S = GapTheory.envTop F τ)
    (hT : ∀ δ ∈ S, γ * δ * γ⁻¹ ∈ T) : GapTheory.env F τ T = GapTheory.envTop F τ := by
  refine le_antisymm GapTheory.env_le_envTop (Submodule.span_le.2 ?_)
  rintro _ ⟨δ, rfl⟩
  have h : τ (γ⁻¹ * δ * γ) ∈ GapTheory.env F τ S := hS ▸ GapTheory.mem_envTop _
  have := GapTheory.conj_mem_env γ h
  rw [← map_mul, ← map_mul, show γ * (γ⁻¹ * δ * γ) * γ⁻¹ = δ by group] at this
  exact GapTheory.env_mono (Set.image_subset_iff.2 hT) this

theorem good_mul (r : Rat P) {q : ℕ} {R : ℝ} (γ : P.Γ) {x : A.G} (hx : x ∈ r.good q R) :
    (γ : A.G) * x ∈ r.good q R :=
  env_eq_top_of_conj γ hx fun δ hδ =>
    (displ_conj (γ : A.G) δ x).trans_le (show displ (δ : A.G) x ≤ R from hδ)

theorem ballOrbit_subset_good (r : Rat P) {q : ℕ} {R : ℝ} {x : A.G} (hx : x ∈ r.good q R) :
    ballOrbit P x ⊆ r.good q (R + 2) := by
  intro y hy
  obtain ⟨γ, hγ⟩ := Set.mem_iUnion.1 hy
  have hγ' : A.dst (γ * x) y ≤ 1 := hγ
  refine le_antisymm GapTheory.env_le_envTop (le_trans (le_of_eq (good_mul r γ hx).symm)
    (GapTheory.env_mono fun δ hδ => ?_))
  have h1 : displ (δ : A.G) (γ * x) ≤ R := hδ
  change displ (δ : A.G) y ≤ R + 2
  linarith [displ_le_add (δ : A.G) (γ * x) y]

/-- **Lower bound.** If `good q R` is nonempty for some `q ≥ 1`, then `good q (R + 2)` has
volume at least `exp (-C (R + d))` in `Γ\G`, and so does `Γ\G` itself. -/
theorem exists_le_vol_of_good (A : Amb) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Arith A) (r : Rat P) (q : ℕ), 1 ≤ q → ∀ R : ℝ, 0 ≤ R →
      (r.good q R).Nonempty →
      ENNReal.ofReal (exp (-(C * (R + P.deg)))) ≤ P.meas (r.good q (R + 2)) ∧
      ENNReal.ofReal (exp (-(C * (R + P.deg)))) ≤ P.vol := by
  obtain ⟨C, hC, h⟩ := exists_le_meas_ball A
  refine ⟨C * (A.n * A.n + 1), by positivity, fun P r q hq R hR ⟨x, hx⟩ => ?_⟩
  obtain ⟨g, hg, hxg⟩ := exists_base_of_good r hq hR hx
  have hdeg : 1 ≤ P.deg := one_le_deg P.k
  have hD : (P.D : ℝ) ≤ A.n := by exact_mod_cast GapTheory.dim_le_n P
  have h1 : ((P.D * P.D : ℕ) : ℝ) * R + P.deg ≤ (A.n * A.n + 1) * (R + P.deg) := by
    have : ((P.D * P.D : ℕ) : ℝ) ≤ A.n * A.n := by push_cast; gcongr
    nlinarith [mul_le_mul_of_nonneg_right this hR,
      mul_nonneg (mul_self_nonneg (A.n : ℝ)) (zero_le_one.trans hdeg)]
  have key : ENNReal.ofReal (exp (-(C * (A.n * A.n + 1) * (R + P.deg)))) ≤
      P.meas (r.good q (R + 2)) := by
    refine (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (neg_le_neg ?_))).trans
      ((h P r g _ x (by positivity) hg hxg).trans (measure_mono (ballOrbit_subset_good r hx)))
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hC
  exact ⟨key, key.trans ((measure_mono (Set.subset_univ _)).trans_eq (Measure.restrict_apply_univ _))⟩

end

end OrbitGeom
