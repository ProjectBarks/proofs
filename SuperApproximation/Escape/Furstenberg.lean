/-
Copyright 2026 Brandon Barker.
This file contains material derived from https://github.com/openai/math
(commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/Probability/CriticalPercolation/LinearGroups/LocalFurstenbergConcentration.lean, licensed under the Apache License, Version 2.0.
Modifications: the concentration step `ae_mem_range_of_limit` was adapted to
the hypotheses used here; the rest of the file is new.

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

public import SuperApproximation.Escape.Projective

/-!
# Furstenberg's lemma on invariant measures

Let `G` act linearly on a finite-dimensional space `V` over a locally compact field, preserving
a nonzero subspace `N` and acting trivially on `V/N`. If every nonzero subspace with finite
orbit is invariant and contains `N`, and the action on `N` is unbounded with determinant `1`,
then the projective space of `V` carries no invariant probability measure.

The concentration step `ae_mem_range_of_limit` is adapted from `openai/math`
(commit a2bbc6fd79ca59f967fa6599169d1e688ca75185), file
`lean/OAI/Probability/CriticalPercolation/LinearGroups/LocalFurstenbergConcentration.lean`,
licensed under the Apache License 2.0.
-/

@[expose] public section

set_option linter.all false

namespace Calculus.Esc

open Set Function Filter MeasureTheory Module Metric TopologicalSpace
open scoped Topology ENNReal

set_option linter.unusedSectionVars false

noncomputable section

/-- A linear retraction onto a subspace. -/
def retr {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V) :
    V →ₗ[K] W :=
  (W.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype W)).choose

theorem retr_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V)
    {x : V} (hx : x ∈ W) : (retr W x : V) = x :=
  congrArg Subtype.val (LinearMap.congr_fun
    (W.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype W)).choose_spec ⟨x, hx⟩)

/-- The compression of an endomorphism to a subspace. -/
def compr {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V)
    (f : Module.End K V) : Module.End K W := retr W ∘ₗ f ∘ₗ W.subtype

theorem compr_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {W : Submodule K V}
    {f : Module.End K V} {x : W} (hx : f x ∈ W) : (compr W f x : V) = f x := retr_apply W hx

theorem compr_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V)
    (c : K) (f : Module.End K V) : compr W (c • f) = c • compr W f := by
  ext x; simp [compr]

/-- The determinant of an endomorphism on an invariant subspace. -/
def detOn {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V)
    (f : Module.End K V) : K := LinearMap.det (compr W f)

/-- The hypotheses of Furstenberg's lemma. -/
structure FurstHyp {G K V : Type*} [Group G] [NormedField K] [NormedAddCommGroup V]
    [NormedSpace K V] (τ : G →* Module.End K V) (N : Submodule K V) : Prop where
  ne_bot : N ≠ ⊥
  inv : ∀ g, ∀ x ∈ N, τ g x ∈ N
  triv : ∀ g x, τ g x - x ∈ N
  orbit : ∀ P : Submodule K V, P ≠ ⊥ → (Set.range fun g => P.map (τ g)).Finite →
    N ≤ P ∧ ∀ g, ∀ x ∈ P, τ g x ∈ P
  unb : ∀ C : ℝ, ∃ g, ∃ x ∈ N, C * ‖x‖ < ‖τ g x‖
  det : ∀ g, detOn N (τ g) = 1

namespace Proj
variable {G K V : Type*} [Group G] [NontriviallyNormedField K] [NormedAddCommGroup V]
  [NormedSpace K V] [ProperSpace K] [FiniteDimensional K V] (τ : G →* Module.End K V)

/-- If rescaled operators preserving `μ` converge to `b` and `μ` charges neither the outside
of `P` nor the kernel of `b`, then `μ` is carried by the range of `b`. -/
theorem ae_mem_range_of_limit (μ : Measure (Space K V)) [IsFiniteMeasure μ]
    (g : ℕ → G) (c : ℕ → K) (hc : ∀ n, c n ≠ 0) (b : V →ₗ[K] V) (P : Submodule K V)
    (hlim : ∀ x ∈ P, Tendsto (fun n => c n • τ (g n) x) atTop (𝓝 (b x)))
    (hμ : ∀ n, Measure.map (act τ (g n)) μ = μ)
    (hP : ∀ᵐ q ∂μ, q ∈ subspace P) (hker : μ (subspace (LinearMap.ker b)) = 0) :
    ∀ᵐ q ∂μ, q ∈ subspace (LinearMap.range b) := by
  let : MetricSpace (Space K V) := metrizableSpaceMetric _
  have hx : ∀ᵐ q ∂μ, q ∉ subspace (LinearMap.ker b) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hker
  let L : Set (Space K V) := subspace (LinearMap.range b)
  have hL : IsClosed L := closed_subspace _
  rcases L.eq_empty_or_nonempty with hLe | hLne
  · filter_upwards [hx] with q hq
    obtain ⟨v, rfl⟩ := point_surjective K V q
    refine (hq ((point_mem_subspace _ _).2 ?_)).elim
    by_contra hv
    have : point K V ⟨b v, hv⟩ ∈ L := (point_mem_subspace _ _).2 ⟨v, rfl⟩
    rw [hLe] at this; exact this
  let f : Space K V → ℝ := fun q => min 1 (infDist q L)
  have hfcont : Continuous f := continuous_const.min (continuous_infDist_pt L)
  have hfnonneg (q : Space K V) : 0 ≤ f q := le_min zero_le_one infDist_nonneg
  have hfbound (q : Space K V) : ‖f q‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hfnonneg q)]
    exact min_le_left _ _
  have hfi : Integrable f μ := (integrable_const (1:ℝ)).mono' hfcont.aestronglyMeasurable
    (Filter.Eventually.of_forall hfbound)
  have hpoint : ∀ᵐ q ∂μ, Tendsto (fun n => f (act τ (g n) q)) atTop (𝓝 0) := by
    filter_upwards [hx, hP] with q hq hqP
    obtain ⟨v, rfl⟩ := point_surjective K V q
    have hv : b (v:V) ≠ 0 := fun h => hq ((point_mem_subspace _ _).2 h)
    let w : ℕ → NZ V := fun n => ⟨c n • τ (g n) (v:V), smul_ne_zero (hc n) (rep_ne_zero τ _ v.2)⟩
    have hw : Tendsto w atTop (𝓝 ⟨b v, hv⟩) :=
      tendsto_subtype_rng.mpr (hlim v ((point_mem_subspace _ _).1 hqP))
    have hp : Tendsto (fun n => point K V (w n)) atTop (𝓝 (point K V ⟨b v, hv⟩)) :=
      (continuous_point K V).continuousAt.tendsto.comp hw
    have he (n : ℕ) : point K V (w n) = act τ (g n) (point K V v) :=
      (point_eq_iff _ _).2 ⟨c n, rfl⟩
    simp_rw [he] at hp
    have hf := hfcont.continuousAt.tendsto.comp hp
    have hin : point K V ⟨b v, hv⟩ ∈ L := (point_mem_subspace _ _).2 ⟨v, rfl⟩
    have hz : f (point K V ⟨b v, hv⟩) = 0 := by
      simp only [f, infDist_zero_of_mem hin, min_eq_right zero_le_one]
    rw [hz] at hf
    exact hf
  have hconv := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n q => f (act τ (g n) q)) (f := fun _ => (0:ℝ)) (fun _ => (1:ℝ))
    (fun n => (hfcont.comp (continuous_act τ (g n))).aestronglyMeasurable)
    (integrable_const 1) (fun n => Filter.Eventually.of_forall (fun q => hfbound _)) hpoint
  have he (n : ℕ) : (∫ q, f (act τ (g n) q) ∂μ) = ∫ q, f q ∂μ := by
    rw [← integral_map (measurable_act τ (g n)).aemeasurable hfcont.aestronglyMeasurable, hμ n]
  simp_rw [he] at hconv
  have hint : (∫ q, f q ∂μ) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (by simpa only [integral_zero] using hconv)
  have hz := (integral_eq_zero_iff_of_nonneg hfnonneg hfi).mp hint
  filter_upwards [hz] with q hq
  apply (hL.mem_iff_infDist_zero hLne).mpr
  change min 1 (infDist q L) = 0 at hq
  rcases min_choice (1:ℝ) (infDist q L) with he | he
  · rw [he] at hq
    norm_num at hq
  · exact he.symm.trans hq

theorem continuous_detOn (N : Submodule K V) :
    Continuous fun f : V →L[K] V => detOn N (f : V →ₗ[K] V) := by
  let L : (V →L[K] V) →ₗ[K] (N →L[K] N) :=
    { toFun := fun f => LinearMap.toContinuousLinearMap (compr N (f : V →ₗ[K] V))
      map_add' := fun f f' => by ext x; simp [compr]
      map_smul' := fun c f => by ext x; simp [compr] }
  exact (ContinuousLinearMap.continuous_det (𝕜 := K) (E := N)).comp
    L.continuous_of_finiteDimensional

/-- A rescaled limit of the operators `τ g ∘ π`, for a projection `π` onto `P ⊇ N`. -/
theorem exists_limit {N P : Submodule K V} (h : FurstHyp τ N) (hNP : N ≤ P) :
    ∃ (g : ℕ → G) (c : ℕ → K) (b : V →L[K] V), (∀ n, c n ≠ 0) ∧
      (∀ x ∈ P, Tendsto (fun n => c n • τ (g n) x) atTop (𝓝 (b x))) ∧
      (∀ x, b x = b (retr P x)) ∧ (∃ x ∈ P, b x ≠ 0) ∧ ∃ x ∈ N, x ≠ 0 ∧ b x = 0 := by
  let : ProperSpace (V →L[K] V) := FiniteDimensional.proper K _
  let T : G → V →L[K] V := fun g => (τ g ∘ₗ P.subtype ∘ₗ retr P).toContinuousLinearMap
  have hT : ∀ g, ∀ x ∈ P, T g x = τ g x := fun g x hx => by
    change τ g (retr P x) = _; rw [retr_apply P hx]
  have hbig : ∀ n : ℕ, ∃ g, (n : ℝ) + 1 ≤ ‖T g‖ := fun n => by
    obtain ⟨g, x, hx, hlt⟩ := h.unb ((n : ℝ) + 1)
    refine ⟨g, ?_⟩
    rw [← hT g x (hNP hx)] at hlt
    exact (lt_of_mul_lt_mul_right (hlt.trans_le ((T g).le_opNorm x)) (norm_nonneg _)).le
  choose g hg using hbig
  have hT0 : ∀ n, T (g n) ≠ 0 := fun n h0 => by
    have := hg n; rw [h0, norm_zero] at this; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  obtain ⟨t, ht⟩ := NormedField.exists_one_lt_norm K
  choose c hc hlt hge hcb using fun n => rescale_to_shell ht zero_lt_one (hT0 n)
  have hr : 0 < 1 / ‖t‖ := div_pos zero_lt_one (lt_trans zero_lt_one ht)
  let S : Set (V →L[K] V) := closedBall 0 1 ∩ {f | 1 / ‖t‖ ≤ ‖f‖}
  have hS : IsCompact S :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hmem : ∀ n, c n • T (g n) ∈ S := fun n =>
    ⟨mem_closedBall_zero_iff.2 (hlt n).le, hge n⟩
  obtain ⟨b, hb, φ, hφ, hlim⟩ := hS.tendsto_subseq hmem
  have hcn : ∀ n, ‖c n‖ ≤ 1 / ((n : ℝ) + 1) := fun n => by
    have h1 := (hlt n).le
    rw [norm_smul] at h1
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hg n) (norm_nonneg _)).trans h1
  have hc0 : Tendsto (fun n => c (φ n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => hcn (φ n))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have hpt : ∀ x, Tendsto (fun n => c (φ n) • T (g (φ n)) x) atTop (𝓝 (b x)) := fun x =>
    ((continuous_id.clm_apply continuous_const).tendsto b).comp hlim
  have hptP : ∀ x ∈ P, Tendsto (fun n => c (φ n) • τ (g (φ n)) x) atTop (𝓝 (b x)) :=
    fun x hx => by simpa only [hT _ x hx] using hpt x
  have hbN : ∀ x, b x ∈ N := fun x => by
    have h1 := (hpt x).sub (hc0.smul_const (retr P x : V))
    rw [zero_smul, sub_zero] at h1
    refine N.isClosed_of_finiteDimensional.mem_of_tendsto h1 (Eventually.of_forall fun n => ?_)
    rw [← smul_sub]
    exact N.smul_mem _ (h.triv _ _)
  have hbr : ∀ x, b x = b (retr P x) := fun x =>
    tendsto_nhds_unique (hpt x) (hptP _ (retr P x).2)
  refine ⟨fun n => g (φ n), fun n => c (φ n), b, fun n => hc _, hptP, hbr, ?_, ?_⟩
  · by_contra hne
    push Not at hne
    have hb0 : b = 0 := by
      ext x
      rw [hbr, hne _ (retr P x).2]; rfl
    have := hb.2
    rw [hb0] at this
    simp only [mem_ofPred_eq, norm_zero] at this
    exact hr.not_ge this
  · have : Nontrivial N := Submodule.nontrivial_iff_ne_bot.2 h.ne_bot
    have hd : ∀ n, detOn N ((c (φ n) • T (g (φ n)) : V →L[K] V) : V →ₗ[K] V) =
        c (φ n) ^ finrank K N := fun n => by
      have e : compr N ((c (φ n) • T (g (φ n)) : V →L[K] V) : V →ₗ[K] V) =
          c (φ n) • compr N (τ (g (φ n))) := by
        rw [← compr_smul]
        ext x
        change (retr N (c (φ n) • T (g (φ n)) x) : V) = retr N (c (φ n) • τ (g (φ n)) x)
        rw [hT _ x (hNP x.2)]
      have := h.det (g (φ n))
      rw [detOn] at this ⊢
      rw [e, LinearMap.det_smul, this, mul_one]
    have h1 := ((continuous_detOn N).tendsto b).comp hlim
    have h2 : Tendsto (fun n => c (φ n) ^ finrank K N) atTop (𝓝 0) := by
      simpa [zero_pow (finrank_pos (R := K) (M := N)).ne'] using hc0.pow (finrank K N)
    have h0 : detOn N (b : V →ₗ[K] V) = 0 :=
      tendsto_nhds_unique h1 (h2.congr fun n => (hd n).symm)
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0)
    refine ⟨x, x.2, fun e => hx0 (Subtype.ext e), ?_⟩
    have := compr_apply (f := (b : V →ₗ[K] V)) (x := x) (hbN x)
    rw [LinearMap.mem_ker.1 hx] at this
    exact this.symm

/-- **Furstenberg's lemma.** Under `FurstHyp` there is no invariant probability measure on
the projective space. -/
theorem no_invariant_measure {N : Submodule K V} (h : FurstHyp τ N)
    (μ : Measure (Space K V)) [IsProbabilityMeasure μ]
    (hμ : ∀ g, Measure.map (act τ g) μ = μ) : False := by
  obtain ⟨P, hP0, hPμ, hnull⟩ := exists_minimal_positive_subspace μ
  obtain ⟨hNP, hPinv⟩ := h.orbit P hP0 (finite_orbit τ μ hμ hPμ hnull)
  have hPm := measurable_subspace P
  let ν := μ.restrict (subspace P)
  have hν : ∀ g, Measure.map (act τ g) ν = ν := fun g => by
    have e : act τ g ⁻¹' subspace P = subspace P := by
      rw [preimage_act_subspace]
      congr 1
      ext x
      rw [mem_map_rep, inv_inv]
      exact ⟨fun hx => by simpa [rep_inv_apply] using hPinv g⁻¹ _ hx, hPinv g x⟩
    change Measure.map _ (μ.restrict _) = μ.restrict _
    conv_rhs => rw [← hμ g]
    rw [Measure.restrict_map (measurable_act τ g) hPm, e]
  obtain ⟨g, c, b, hc, hlim, hbr, ⟨x, hxP, hbx⟩, ⟨y, hyN, hy0, hby⟩⟩ := exists_limit τ h hNP
  let B : V →ₗ[K] V := b
  have hker : ν (subspace (LinearMap.ker B)) = 0 := by
    rw [Measure.restrict_apply (measurable_subspace _), ← subspace_inf]
    refine hnull _ (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_right fun e => ?_))
    have hx : x ∈ LinearMap.ker B ⊓ P := by rw [e]; exact hxP
    exact hbx hx.1
  have hae := ae_mem_range_of_limit τ ν g c hc B P hlim (fun n => hν _)
    (ae_restrict_mem hPm) hker
  have hR : LinearMap.range B ≤ P.map B := by
    rintro _ ⟨z, rfl⟩; exact ⟨_, (retr P z).2, (hbr z).symm⟩
  have hlt : finrank K (LinearMap.range B) < finrank K P := by
    refine (Submodule.finrank_mono hR).trans_lt (lt_of_le_of_ne (Submodule.finrank_map_le _ _)
      fun e => ?_)
    have h1 := LinearMap.finrank_range_add_finrank_ker (B ∘ₗ P.subtype)
    rw [LinearMap.range_comp, Submodule.range_subtype, e] at h1
    have h2 : LinearMap.ker (B ∘ₗ P.subtype) = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    have h3 : (⟨y, hNP hyN⟩ : P) ∈ LinearMap.ker (B ∘ₗ P.subtype) := hby
    rw [h2] at h3
    exact hy0 (congrArg Subtype.val ((Submodule.mem_bot K).1 h3))
  have h0 : ν (subspace (LinearMap.range B)) = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans (hnull _ hlt).le) bot_le
  have hν0 : ν ≠ 0 := fun e => hPμ (by
    rw [← Measure.restrict_apply_univ (μ := μ), show μ.restrict (subspace P) = ν from rfl, e]; rfl)
  have : (ae ν).NeBot := ae_neBot.2 hν0
  have hnot : ∀ᵐ q ∂ν, q ∉ subspace (LinearMap.range B) := measure_eq_zero_iff_ae_notMem.1 h0
  obtain ⟨q, hq, hq'⟩ := (hae.and hnot).exists
  exact hq' hq

end Proj
end
end Calculus.Esc
