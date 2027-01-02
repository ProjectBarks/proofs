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

public import ThinPart.GapTheory.Growth

@[expose] public section

set_option linter.all false

/-!
# Averaging over random motions and Schur's test (Lemma 2.4)

A `Walk` is a symmetric random motion `mv ω : X → X`, `ω` drawn from a probability measure `φ`,
commuting with the action of `Γ` and preserving the integral of invariant functions.  The model
case is right translation on a unimodular group.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open MeasureTheory Set
open scoped ENNReal

/-- A symmetric random motion commuting with `Γ`. -/
structure Walk (Γ X Ω : Type*) [Group Γ] [MulAction Γ X] [MeasurableSpace X]
    [MeasurableSpace Ω] (ν : Measure X) where
  φ : Measure Ω
  prob : IsProbabilityMeasure φ
  mv : Ω → X → X
  inv : Ω → Ω
  meas_mv : Measurable fun p : Ω × X => mv p.1 p.2
  inv_pres : ∀ h : Ω → ℝ≥0∞, Measurable h → ∫⁻ ω, h (inv ω) ∂φ = ∫⁻ ω, h ω ∂φ
  mv_inv : ∀ ω x, mv (inv ω) (mv ω x) = x
  inv_mv : ∀ ω x, mv ω (mv (inv ω) x) = x
  comm : ∀ (ω : Ω) (γ : Γ) (x : X), mv ω (γ • x) = γ • mv ω x
  pres : ∀ (ω : Ω) (f : X → ℝ≥0∞), Measurable f → (∀ (γ : Γ) x, f (γ • x) = f x) →
    ∫⁻ x, f (mv ω x) ∂ν = ∫⁻ x, f x ∂ν

variable {Γ X Ω Z : Type*} [Group Γ] [MulAction Γ X] [MeasurableSpace X] [MeasurableSpace Ω]
  [MulAction Γ Z] {ν : Measure X}

/-- Weighted Cauchy–Schwarz for lower integrals. -/
theorem sq_lintegral_le_weighted {μ : Measure Ω} {u w : Ω → ℝ≥0∞} (hu : Measurable u)
    (hw : Measurable w) (hw0 : ∀ ω, w ω ≠ 0) (hwt : ∀ ω, w ω ≠ ∞) :
    (∫⁻ ω, u ω ∂μ) ^ 2 ≤ (∫⁻ ω, w ω ∂μ) * ∫⁻ ω, u ω ^ 2 / w ω ∂μ := by
  have hv : Measurable fun ω => u ω ^ 2 / w ω := (hu.pow_const 2).div hw
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ) hw.aemeasurable hv.aemeasurable
    (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hsq : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := fun a => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hpt : ∀ ω, w ω ^ (1 / 2 : ℝ) * (u ω ^ 2 / w ω) ^ (1 / 2 : ℝ) = u ω := fun ω => by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_div_cancel (hw0 ω) (hwt ω),
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  simp only [hpt] at h
  calc (∫⁻ ω, u ω ∂μ) ^ 2 ≤ ((∫⁻ ω, w ω ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, u ω ^ 2 / w ω ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, hsq, hsq]

/-- Sum over a countable set of labels. -/
theorem tsum_eq_tsum_subtype {P : Z → Prop} {f : Z → ℝ≥0∞} (hf : ∀ z, ¬ P z → f z = 0) :
    ∑' z, f z = ∑' z : {z // P z}, f z := by
  symm
  refine tsum_subtype_eq_of_support_subset (s := {z | P z}) fun z hz => ?_
  by_contra h; exact hz (hf z h)

theorem measurable_tsum_supp {P : Z → Prop} (hP : {z | P z}.Countable) {f : Z → X → ℝ≥0∞}
    (hf : ∀ z, Measurable (f z)) (h0 : ∀ z, ¬ P z → ∀ x, f z x = 0) :
    Measurable fun x => ∑' z, f z x := by
  have : Countable {z // P z} := hP
  have e : ∀ x, ∑' z, f z x = ∑' z : {z // P z}, f z x := fun x =>
    tsum_eq_tsum_subtype fun z hz => h0 z hz _
  simp_rw [e]
  exact Measurable.tsum fun z => hf z

theorem EquivFam.tsum {f : Z → X → ℝ≥0∞} (hf : EquivFam Γ f) (γ : Γ) (x : X) :
    ∑' z, f z (γ • x) = ∑' z, f z x := by
  rw [← (MulAction.toPerm γ : Equiv.Perm Z).tsum_eq]
  exact tsum_congr fun z => hf γ z x

namespace Walk

variable (W : Walk Γ X Ω ν)

/-- Averaging along the walk. -/
noncomputable def avg (u : X → ℝ≥0∞) (x : X) : ℝ≥0∞ := ∫⁻ ω, u (W.mv ω x) ∂W.φ

instance : IsProbabilityMeasure W.φ := W.prob

theorem meas_mv_left (x : X) : Measurable fun ω => W.mv ω x :=
  W.meas_mv.comp (measurable_id.prodMk measurable_const)

theorem meas_mv_right (ω : Ω) : Measurable (W.mv ω) :=
  W.meas_mv.comp (measurable_const.prodMk measurable_id)

theorem meas_avg {u : X → ℝ≥0∞} (hu : Measurable u) : Measurable (W.avg u) :=
  Measurable.lintegral_prod_right (f := fun x ω => u (W.mv ω x))
    (hu.comp (W.meas_mv.comp measurable_swap))

theorem avg_equiv {f : Z → X → ℝ≥0∞} (hf : EquivFam Γ f) : EquivFam Γ fun z => W.avg (f z) := by
  intro γ z x; simp only [avg, W.comm]; exact lintegral_congr fun ω => hf γ z _

/-- Fubini for families. -/
theorem mass_lintegral [SFinite ν] {P : Z → Prop} (hP : {z | P z}.Countable) {f : Z → X → Ω → ℝ≥0∞}
    (hf : ∀ z, Measurable fun p : X × Ω => f z p.1 p.2) (h0 : ∀ z, ¬ P z → ∀ x ω, f z x ω = 0) :
    mass ν (fun z x => ∫⁻ ω, f z x ω ∂W.φ) = ∫⁻ ω, mass ν (fun z x => f z x ω) ∂W.φ := by
  have hc : Countable {z // P z} := hP
  unfold mass
  have e1 : ∀ x, ∑' z, ∫⁻ ω, f z x ω ∂W.φ = ∑' z : {z // P z}, ∫⁻ ω, f z x ω ∂W.φ := fun x =>
    tsum_eq_tsum_subtype fun z hz => by simp [h0 z hz]
  have e2 : ∀ x ω, ∑' z, f z x ω = ∑' z : {z // P z}, f z x ω := fun x ω =>
    tsum_eq_tsum_subtype fun z hz => h0 z hz _ _
  simp_rw [e1, e2]
  have : ∀ x, ∑' z : {z // P z}, ∫⁻ ω, f z x ω ∂W.φ = ∫⁻ ω, ∑' z : {z // P z}, f z x ω ∂W.φ :=
    fun x => (lintegral_tsum (f := fun (z : {z // P z}) ω => f z x ω) fun z =>
      (show Measurable fun ω => f z x ω from (hf z).comp measurable_prodMk_left).aemeasurable).symm
  simp_rw [this]
  exact lintegral_lintegral_swap (f := fun x ω => ∑' z : {z // P z}, f z x ω)
    (Measurable.tsum (f := fun (z : {z // P z}) (p : X × Ω) => f z p.1 p.2) fun z => hf z).aemeasurable

theorem meas_mass [SFinite ν] {P : Z → Prop} (hP : {z | P z}.Countable) {f : Z → X → Ω → ℝ≥0∞}
    (hf : ∀ z, Measurable fun p : X × Ω => f z p.1 p.2) (h0 : ∀ z, ¬ P z → ∀ x ω, f z x ω = 0) :
    Measurable fun ω => mass ν fun z x => f z x ω := by
  have : Countable {z // P z} := hP
  unfold mass
  have e2 : ∀ x ω, ∑' z, f z x ω = ∑' z : {z // P z}, f z x ω := fun x ω =>
    tsum_eq_tsum_subtype fun z hz => h0 z hz _ _
  simp_rw [e2]
  exact (Measurable.tsum (f := fun (z : {z // P z}) (p : Ω × X) => f z p.2 p.1)
    fun z => (hf z).comp measurable_swap).lintegral_prod_right

/-- The average preserves the mass of equivariant families. -/
theorem mass_avg [SFinite ν] {P : Z → Prop} (hP : {z | P z}.Countable) {f : Z → X → ℝ≥0∞}
    (hf : ∀ z, Measurable (f z)) (he : EquivFam Γ f) (h0 : ∀ z, ¬ P z → ∀ x, f z x = 0) :
    mass ν (fun z => W.avg (f z)) = mass ν f := by
  unfold avg
  rw [W.mass_lintegral hP (f := fun z x ω => f z (W.mv ω x))
    (fun z => (hf z).comp (W.meas_mv.comp measurable_swap)) fun z hz x ω => h0 z hz _]
  have : ∀ ω, mass ν (fun z x => f z (W.mv ω x)) = mass ν f := fun ω =>
    W.pres ω _ (measurable_tsum_supp hP hf h0) he.tsum
  simp [this]

/-- **Schur's test in ratio form.**  Let `ρ z x y` be a positive weight on pairs, equivariant
for `Γ`, with `ρ z y x = (ρ z x y)⁻¹` and with average at most `l` over one step of the walk.
Then the average contracts squared `L²` norms by `l²`. -/
theorem schur [SFinite ν] {P : Z → Prop} (hP : {z | P z}.Countable) (ρ : Z → X → X → ℝ≥0∞) {l : ℝ≥0∞}
    (hρm : ∀ z, Measurable fun p : X × Ω => ρ z p.1 (W.mv p.2 p.1))
    (hρ0 : ∀ z x y, ρ z x y ≠ 0) (hρt : ∀ z x y, ρ z x y ≠ ∞)
    (hρs : ∀ z x y, (ρ z x y)⁻¹ = ρ z y x)
    (hρe : ∀ (γ : Γ) z x y, ρ (γ • z) (γ • x) (γ • y) = ρ z x y)
    (hl : ∀ z, P z → ∀ x, ∫⁻ ω, ρ z x (W.mv ω x) ∂W.φ ≤ l) (hlt : l ≠ ∞)
    {f : Z → X → ℝ≥0∞} (hf : ∀ z, Measurable (f z)) (he : EquivFam Γ f)
    (h0 : ∀ z, ¬ P z → ∀ x, f z x = 0) (hft : ∀ z x, f z x ≠ ∞) :
    mass ν (fun z x => W.avg (f z) x ^ 2) ≤ l ^ 2 * mass ν fun z x => f z x ^ 2 := by
  set g : Z → X → Ω → ℝ≥0∞ := fun z x ω => f z (W.mv ω x) ^ 2 / ρ z x (W.mv ω x) with hg
  have hfm : ∀ z, Measurable fun p : X × Ω => f z (W.mv p.2 p.1) := fun z =>
    (hf z).comp (W.meas_mv.comp measurable_swap)
  have hgm : ∀ z, Measurable fun p : X × Ω => g z p.1 p.2 := fun z =>
    ((hfm z).pow_const 2).div (hρm z)
  have hg0 : ∀ z, ¬ P z → ∀ x ω, g z x ω = 0 := fun z hz x ω => by simp [hg, h0 z hz]
  have hkm : ∀ z, Measurable fun p : X × Ω => f z p.1 ^ 2 * ρ z p.1 (W.mv p.2 p.1) := fun z =>
    (((hf z).comp measurable_fst).pow_const 2).mul (hρm z)
  have hk0 : ∀ z, ¬ P z → ∀ x ω, f z x ^ 2 * ρ z x (W.mv ω x) = 0 := fun z hz x ω => by
    simp [h0 z hz]
  have hpt : ∀ z x, W.avg (f z) x ^ 2 ≤ l * ∫⁻ ω, g z x ω ∂W.φ := by
    intro z x
    by_cases hz : P z
    · have h1 : Measurable fun ω => f z (W.mv ω x) := (hf z).comp (W.meas_mv_left x)
      have h2 : Measurable fun ω => ρ z x (W.mv ω x) :=
        (hρm z).comp (measurable_prodMk_left (x := x))
      refine (sq_lintegral_le_weighted (μ := W.φ) h1 h2 (fun _ => hρ0 _ _ _)
        (fun _ => hρt _ _ _)).trans ?_
      gcongr; exact hl z hz x
    · simp [avg, h0 z hz]
  have hstep : ∀ ω, mass ν (fun z x => g z x ω) =
      mass ν fun z y => f z y ^ 2 * ρ z y (W.mv (W.inv ω) y) := by
    intro ω
    have hm : Measurable fun y => ∑' z, f z y ^ 2 * ρ z y (W.mv (W.inv ω) y) :=
      measurable_tsum_supp hP (f := fun z y => f z y ^ 2 * ρ z y (W.mv (W.inv ω) y))
        (fun z => ((hf z).pow_const 2).mul (show Measurable fun y => ρ z y (W.mv (W.inv ω) y) from
          (hρm z).comp measurable_prodMk_right))
        fun z hz y => by simp [h0 z hz]
    have hinv : ∀ (γ : Γ) y, ∑' z, f z (γ • y) ^ 2 * ρ z (γ • y) (W.mv (W.inv ω) (γ • y)) =
        ∑' z, f z y ^ 2 * ρ z y (W.mv (W.inv ω) y) :=
      EquivFam.tsum (f := fun z y => f z y ^ 2 * ρ z y (W.mv (W.inv ω) y))
        fun γ z y => by simp only [he γ z y, W.comm, hρe]
    unfold mass
    rw [← W.pres ω _ hm hinv]
    simp only [hg, W.mv_inv, div_eq_mul_inv, hρs]
  calc mass ν (fun z x => W.avg (f z) x ^ 2)
      ≤ ∫⁻ x, l * ∑' z, ∫⁻ ω, g z x ω ∂W.φ ∂ν := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum fun z => hpt z x
    _ = l * ∫⁻ ω, mass ν (fun z x => g z x ω) ∂W.φ := by
        rw [lintegral_const_mul' _ _ hlt, ← W.mass_lintegral hP hgm hg0]; rfl
    _ = l * ∫⁻ ω, mass ν (fun z y => f z y ^ 2 * ρ z y (W.mv ω y)) ∂W.φ := by
        simp_rw [hstep]
        rw [W.inv_pres (fun ω => mass ν fun z y => f z y ^ 2 * ρ z y (W.mv ω y))
          (meas_mass hP hkm hk0)]
    _ = l * mass ν fun z y => f z y ^ 2 * ∫⁻ ω, ρ z y (W.mv ω y) ∂W.φ := by
        rw [← W.mass_lintegral hP hkm hk0]
        simp_rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (hft _ _))]
    _ ≤ l * ∫⁻ x, l * ∑' z, f z x ^ 2 ∂ν := by
        gcongr
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun z => ?_
        by_cases hz : P z
        · rw [mul_comm l]; exact mul_le_mul_right (hl z hz x) _
        · simp [h0 z hz]
    _ = _ := by rw [lintegral_const_mul' _ _ hlt, ← mul_assoc, ← sq]; rfl

/-- An `L²` gap for the average along a walk of bounded step gives a `GapOp`. -/
noncomputable def gapOp [PDist X] [SFinite ν] {P : Z → Prop} (hP : {z | P z}.Countable)
    {r : ℝ} {q : ℝ≥0∞} (hr : ∀ᵐ ω ∂W.φ, ∀ x, dst x (W.mv ω x) ≤ r)
    (hgap : ∀ Y : Z → Set X, (∀ z, MeasurableSet (Y z)) → EquivSets Γ Y →
      (∀ z, (Y z).Nonempty → P z) → mass ν (indFam Y) ≠ ∞ →
      mass ν (fun z x => W.avg (indFam Y z) x ^ 2) ≤ q * mass ν (indFam Y)) :
    GapOp Γ ν P r q where
  op := W.avg
  meas _ := W.meas_avg
  equiv _ := W.avg_equiv
  supp u x hx := by
    by_contra h
    push Not at h
    apply hx
    have : (fun ω => u (W.mv ω x)) =ᵐ[W.φ] 0 := hr.mono fun ω hω => by
      by_contra h'; exact (h _ h').not_ge (hω x)
    rw [avg, lintegral_congr_ae this]; simp
  mass_ge Y hm he hY := (W.mass_avg hP (fun z => measurable_one.indicator (hm z)) he.indFam
    fun z hz x => indicator_of_notMem (fun hx => hz (hY z ⟨x, hx⟩)) _).ge
  gap := hgap

theorem indFam_sq (Y : Z → Set X) : (fun z x => indFam Y z x ^ 2) = indFam Y := by
  funext z x; by_cases h : x ∈ Y z <;> simp [indFam, h]

/-- Schur's test gives a `GapOp`. -/
noncomputable def gapOpOfSchur [PDist X] [SFinite ν] {P : Z → Prop}
    (hP : {z | P z}.Countable) {r : ℝ} (hr : ∀ᵐ ω ∂W.φ, ∀ x, dst x (W.mv ω x) ≤ r)
    (ρ : Z → X → X → ℝ≥0∞) {l : ℝ≥0∞}
    (hρm : ∀ z, Measurable fun p : X × Ω => ρ z p.1 (W.mv p.2 p.1))
    (hρ0 : ∀ z x y, ρ z x y ≠ 0) (hρt : ∀ z x y, ρ z x y ≠ ∞)
    (hρs : ∀ z x y, (ρ z x y)⁻¹ = ρ z y x)
    (hρe : ∀ (γ : Γ) z x y, ρ (γ • z) (γ • x) (γ • y) = ρ z x y)
    (hl : ∀ z, P z → ∀ x, ∫⁻ ω, ρ z x (W.mv ω x) ∂W.φ ≤ l) (hlt : l ≠ ∞) :
    GapOp Γ ν P r (l ^ 2) :=
  W.gapOp hP hr fun Y hm he hY _ => by
    have := W.schur hP ρ hρm hρ0 hρt hρs hρe hl hlt (f := indFam Y)
      (fun z => measurable_one.indicator (hm z)) he.indFam
      (fun z hz x => indicator_of_notMem (fun hx => hz (hY z ⟨x, hx⟩)) _)
      (fun z x => by by_cases h : x ∈ Y z <;> simp [indFam, h])
    rwa [indFam_sq] at this

end Walk

/-- A measure-preserving measurable equivalence commuting with `Γ` preserves integrals of
invariant functions over a fundamental domain. -/
theorem setLIntegral_comp_of_comm [Countable Γ] [MeasurableConstSMul Γ X] {μ : Measure X}
    [SMulInvariantMeasure Γ X μ] {D : Set X} (hD : IsFundamentalDomain Γ D μ) (e : X ≃ᵐ X)
    (he : MeasurePreserving e μ μ) (hc : ∀ (γ : Γ) x, e (γ • x) = γ • e x) (f : X → ℝ≥0∞)
    (hf : ∀ (γ : Γ) x, f (γ • x) = f x) : ∫⁻ x in D, f (e x) ∂μ = ∫⁻ x in D, f x ∂μ := by
  have hD' : IsFundamentalDomain Γ (e '' D) μ :=
    hD.image_of_equiv e.toEquiv he.symm.quasiMeasurePreserving (Equiv.refl Γ) hc
  rw [hD.setLIntegral_eq hD' f hf, ← he.setLIntegral_comp_emb e.measurableEmbedding]

end GapTheory
