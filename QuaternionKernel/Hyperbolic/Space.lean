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

public import QuaternionKernel.Hyperbolic.Measure
public import QuaternionKernel.Hyperbolic.Iwasawa
public import QuaternionKernel.Hyperbolic.Axis

/-!
# Hyperbolic space as a metric space

`Hyp 𝕜` is the hyperbolic plane (`𝕜 = ℝ`) or hyperbolic 3-space (`𝕜 = ℂ`) in upper half-space
coordinates. `SL2 𝕜` acts on it by isometries preserving the measure `Hyp.vol 𝕜`.
-/

@[expose] public section

namespace QuaternionKernel.Hyperbolic

open RCLike Real MeasureTheory Set
open scoped ComplexConjugate ENNReal

noncomputable section

variable {𝕜 : Type} [RCLike 𝕜]

/-! ## Continuity of the section -/

theorem continuous_of_entries {X : Type} [TopologicalSpace X] {f : X → SL2 𝕜}
    (h : ∀ i j, Continuous fun x => f x i j) : Continuous f :=
  continuous_induced_rng.2 (continuous_pi fun i => continuous_pi fun j => h i j)

theorem continuous_transl : Continuous (transl : ℝ → SL2 𝕜) := by
  have h1 : Continuous fun s : ℝ => ((exp (s / 2) : ℝ) : 𝕜) :=
    continuous_ofReal.comp (continuous_exp.comp (continuous_id.div_const 2))
  have h2 : Continuous fun s : ℝ => ((exp (-(s / 2)) : ℝ) : 𝕜) :=
    continuous_ofReal.comp (continuous_exp.comp (continuous_id.div_const 2).neg)
  refine continuous_of_entries fun i j => ?_
  fin_cases i <;> fin_cases j
  · simpa [transl, dg_00 (ofReal_exp_ne_zero (𝕜 := 𝕜) _)] using h1
  · simpa [transl] using continuous_const
  · simpa [transl] using continuous_const
  · simpa [transl, dg_11 (ofReal_exp_ne_zero (𝕜 := 𝕜) _), exp_neg] using h2

theorem continuous_unip : Continuous (unip : 𝕜 → SL2 𝕜) := by
  refine continuous_of_entries fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp only [unip, Fin.zero_eta, Fin.mk_one, mk2_00, mk2_01,
    mk2_10, mk2_11] <;> fun_prop

theorem continuous_sect : Continuous (sect : SL2 𝕜 → SL2 𝕜) :=
  (continuous_unip.comp continuous_hor).mul
    (continuous_transl.comp (continuous_ht.log fun g => (ht_pos g).ne'))

/-! ## The space -/

/-- A point of hyperbolic space: horizontal coordinate `z` and height `exp t`. -/
@[ext] structure Hyp (𝕜 : Type) where
  z : 𝕜
  t : ℝ

namespace Hyp

/-- The upper triangular matrix sending the origin to `x`. -/
def lift (x : Hyp 𝕜) : SL2 𝕜 := aff x.z x.t

/-- The point `g • o`. -/
def pt (g : SL2 𝕜) : Hyp 𝕜 := ⟨hor g, log (ht g)⟩

theorem lift_pt (g : SL2 𝕜) : lift (pt g) = sect g := rfl

@[simp] theorem pt_lift (x : Hyp 𝕜) : pt (lift x) = x := by ext <;> simp [pt, lift]

@[simp] theorem hdist_lift_pt_left (g h : SL2 𝕜) : hdist (lift (pt g)) h = hdist g h :=
  hdist_sect_left g h

@[simp] theorem hdist_lift_pt_right (g h : SL2 𝕜) : hdist g (lift (pt h)) = hdist g h :=
  hdist_sect_right g h

theorem pt_eq_pt_iff {g h : SL2 𝕜} : pt g = pt h ↔ hdist g h = 0 := by
  constructor
  · intro e; rw [← hdist_lift_pt_left, e]; simp
  · intro e
    obtain ⟨-, hC, hB⟩ := rows_of_hdist_eq_zero e
    simp only [pt, hor, ht, hC, hB]

theorem pt_mul_congr (g : SL2 𝕜) {h h' : SL2 𝕜} (e : pt h = pt h') : pt (g * h) = pt (g * h') := by
  rw [pt_eq_pt_iff] at *; rwa [hdist_mul_left]

@[simp] theorem pt_mul_lift_pt (g h : SL2 𝕜) : pt (g * lift (pt h)) = pt (g * h) :=
  pt_mul_congr g (pt_lift _)

instance : MulAction (SL2 𝕜) (Hyp 𝕜) where
  smul g x := pt (g * lift x)
  one_smul x := show pt (1 * lift x) = x by rw [one_mul, pt_lift]
  mul_smul g h x := show pt (g * h * lift x) = pt (g * lift (pt (h * lift x))) by
    rw [pt_mul_lift_pt, mul_assoc]

theorem smul_def (g : SL2 𝕜) (x : Hyp 𝕜) : g • x = pt (g * lift x) := rfl

@[simp] theorem smul_pt (g h : SL2 𝕜) : g • pt h = pt (g * h) := pt_mul_lift_pt g h

/-- The origin. -/
def o : Hyp 𝕜 := pt 1

@[simp] theorem smul_o (g : SL2 𝕜) : g • (o : Hyp 𝕜) = pt g := by rw [o, smul_pt, mul_one]

@[simp] theorem lift_smul_o (x : Hyp 𝕜) : lift x • (o : Hyp 𝕜) = x := by rw [smul_o, pt_lift]

instance : Inhabited (Hyp 𝕜) := ⟨o⟩

theorem exists_smul_eq (x y : Hyp 𝕜) : ∃ g : SL2 𝕜, g • x = y :=
  ⟨lift y * (lift x)⁻¹, by rw [mul_smul, inv_smul_eq_iff.2 (lift_smul_o x).symm, lift_smul_o]⟩

theorem smul_o_eq_o_iff {g : SL2 𝕜} : g • (o : Hyp 𝕜) = o ↔ IsK g := by
  rw [smul_o, o, pt_eq_pt_iff, hdist_one_right, disp_eq_zero_iff]

/-! ## Metric and topology -/

instance : MetricSpace (Hyp 𝕜) where
  dist x y := hdist (lift x) (lift y)
  dist_self x := hdist_self _
  dist_comm x y := hdist_comm _ _
  dist_triangle x y z := hdist_triangle _ _ _
  eq_of_dist_eq_zero {x y} h := by rw [← pt_lift x, ← pt_lift y, pt_eq_pt_iff]; exact h

theorem dist_def (x y : Hyp 𝕜) : dist x y = hdist (lift x) (lift y) := rfl

@[simp] theorem dist_pt (g h : SL2 𝕜) : dist (pt g) (pt h) = hdist g h := by simp [dist_def]

@[simp] theorem dist_o_pt (g : SL2 𝕜) : dist o (pt g) = disp g := by simp [o]

@[simp] theorem dist_pt_o (g : SL2 𝕜) : dist (pt g) o = disp g := by simp [o]

@[simp] theorem dist_smul_smul (g : SL2 𝕜) (x y : Hyp 𝕜) : dist (g • x) (g • y) = dist x y := by
  rw [smul_def, smul_def, dist_pt, hdist_mul_left]; rfl

theorem continuous_pt : Continuous (pt : SL2 𝕜 → Hyp 𝕜) := by
  refine continuous_iff_continuousAt.2 fun g => Metric.tendsto_nhds.2 fun ε hε => ?_
  have := (continuous_hdist_left g).continuousAt.eventually_lt continuousAt_const
    (show hdist g g < ε by simpa)
  filter_upwards [this] with h hh
  rwa [dist_pt, hdist_comm]

@[simp] theorem ht_lift (x : Hyp 𝕜) : ht (lift x) = exp x.t := ht_aff _ _
@[simp] theorem hor_lift (x : Hyp 𝕜) : hor (lift x) = x.z := hor_aff _ _

theorem continuous_t : Continuous (t : Hyp 𝕜 → ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  simpa [dist_def, Real.dist_eq] using abs_log_ht_sub_le (lift x) (lift y)

theorem norm_sub_le_of_dist_le {x y : Hyp 𝕜} {r : ℝ} (h : dist y x ≤ r) :
    ‖y.z - x.z‖ ≤ √(2 * (cosh r - 1)) * exp (x.t + r) := by
  have hr : 0 ≤ r := dist_nonneg.trans h
  have H := coords_of_hdist_le (g := lift y) (h := lift x) h
  have ht' : y.t ≤ x.t + r := by
    have := (abs_log_ht_sub_le (lift y) (lift x)).trans h
    simp only [ht_lift, log_exp] at this
    linarith [(abs_le.1 this).2]
  simp only [ht_lift, hor_lift] at H
  have hc : 0 ≤ 2 * (cosh r - 1) := by linarith [one_le_cosh r]
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, sq_sqrt hc, ← normSq_eq_def']
  have e1 : exp y.t * exp x.t ≤ exp (x.t + r) ^ 2 := by
    rw [← exp_add, sq, ← exp_add]; exact exp_le_exp.2 (by linarith)
  have e2 := mul_le_mul_of_nonneg_left e1 hc
  nlinarith [sq_nonneg (exp y.t - exp x.t)]

theorem continuous_z : Continuous (z : Hyp 𝕜 → 𝕜) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous fun r : ℝ => √(2 * (cosh r - 1)) * exp (x.t + r) := by fun_prop
  have hd : Filter.Tendsto (fun y : Hyp 𝕜 => dist y x) (nhds x) (nhds 0) := by
    simpa using (continuous_id.dist (continuous_const (y := x))).tendsto x
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => norm_sub_le_of_dist_le le_rfl) ?_
  simpa [Function.comp_def] using (hc.tendsto 0).comp hd

theorem continuous_lift : Continuous (lift : Hyp 𝕜 → SL2 𝕜) :=
  (continuous_unip.comp continuous_z).mul (continuous_transl.comp continuous_t)

instance : ContinuousSMul (SL2 𝕜) (Hyp 𝕜) :=
  ⟨continuous_pt.comp (continuous_fst.mul (continuous_lift.comp continuous_snd))⟩

theorem preimage_closedBall (g : SL2 𝕜) (r : ℝ) :
    pt ⁻¹' Metric.closedBall (pt g) r = ballG g r := by
  ext h; simp [hdist_comm h]

theorem isCompact_closedBall (x : Hyp 𝕜) (r : ℝ) : IsCompact (Metric.closedBall x r) := by
  have : Metric.closedBall x r = pt '' ballG (lift x) r := by
    rw [← preimage_closedBall, pt_lift,
      image_preimage_eq _ fun y => ⟨lift y, pt_lift y⟩]
  rw [this]; exact (isCompact_ballG _ r).image continuous_pt

instance : ProperSpace (Hyp 𝕜) := ⟨isCompact_closedBall⟩

/-! ## Measure -/

instance : MeasurableSpace (Hyp 𝕜) := borel _
instance : BorelSpace (Hyp 𝕜) := ⟨rfl⟩

theorem measurable_pt : Measurable (pt : SL2 𝕜 → Hyp 𝕜) := continuous_pt.measurable
theorem measurable_lift : Measurable (lift : Hyp 𝕜 → SL2 𝕜) := continuous_lift.measurable

instance : MeasurableConstSMul (SL2 𝕜) (Hyp 𝕜) :=
  ⟨fun g => (continuous_const_smul g).measurable⟩

/-- The invariant measure on hyperbolic space, normalized by `vol 𝕜 (closedBall o 1) = 1`. -/
def vol (𝕜 : Type) [RCLike 𝕜] : Measure (Hyp 𝕜) := (haarG 𝕜).map pt

theorem vol_apply {s : Set (Hyp 𝕜)} (hs : MeasurableSet s) : vol 𝕜 s = haarG 𝕜 (pt ⁻¹' s) :=
  Measure.map_apply measurable_pt hs

instance : SMulInvariantMeasure (SL2 𝕜) (Hyp 𝕜) (vol 𝕜) where
  measure_preimage_smul g s hs := by
    rw [vol_apply hs, vol_apply (measurable_const_smul g hs), ← measure_preimage_mul (haarG 𝕜) g (pt ⁻¹' s)]
    congr 1; ext h; simp

theorem vol_closedBall (x : Hyp 𝕜) (r : ℝ) :
    vol 𝕜 (Metric.closedBall x r) = haarG 𝕜 (ballG 1 r) := by
  rw [vol_apply Metric.isClosed_closedBall.measurableSet, ← pt_lift x, preimage_closedBall,
    measure_ballG]

theorem vol_unitBall : vol 𝕜 (Metric.closedBall o 1) = 1 := by rw [vol_closedBall, haarG_unitBall]

theorem vol_closedBall_pos (x : Hyp 𝕜) {r : ℝ} (hr : 0 < r) : 0 < vol 𝕜 (Metric.closedBall x r) := by
  rw [vol_closedBall]; exact haarG_ballG_pos 1 hr

theorem vol_closedBall_ne_top (x : Hyp 𝕜) (r : ℝ) : vol 𝕜 (Metric.closedBall x r) ≠ ∞ := by
  rw [vol_closedBall]; exact haarG_ballG_ne_top 1 r

instance : IsFiniteMeasureOnCompacts (vol 𝕜) := ⟨fun K hK => by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (o : Hyp 𝕜)
  exact (measure_mono hr).trans_lt (vol_closedBall_ne_top o r).lt_top⟩

instance : (vol 𝕜).IsOpenPosMeasure := ⟨fun U hU ⟨x, hx⟩ => by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU x hx
  have : Metric.closedBall x (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hsub
  exact ((vol_closedBall_pos x (half_pos hr)).trans_le (measure_mono this)).ne'⟩

instance : SigmaFinite (vol 𝕜) := inferInstance

/-- `vol (closedBall x r) ≤ C exp (e r)`. -/
theorem exists_vol_le (𝕜 : Type) [RCLike 𝕜] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Hyp 𝕜) (r : ℝ), 0 ≤ r →
      vol 𝕜 (Metric.closedBall x r) ≤ ENNReal.ofReal (C * exp (growth 𝕜 * r)) := by
  obtain ⟨C, hC, H⟩ := exists_haarG_ballG_le 𝕜
  exact ⟨C, hC, fun x r hr => by rw [vol_closedBall]; exact H 1 r hr⟩

/-! ## Homogeneity and geodesics -/

/-- Two-point homogeneity. -/
theorem exists_smul_eq_of_dist_eq {a b c d : Hyp 𝕜} (H : dist a b = dist c d) :
    ∃ g : SL2 𝕜, g • a = c ∧ g • b = d := by
  obtain ⟨g, h1, h2⟩ := exists_mul_of_hdist_eq H
  exact ⟨g, (pt_eq_pt_iff.2 h1).trans (pt_lift c), (pt_eq_pt_iff.2 h2).trans (pt_lift d)⟩

theorem exists_stab_smul_eq {x y : Hyp 𝕜} (H : dist o x = dist o y) :
    ∃ k : SL2 𝕜, IsK k ∧ k • x = y := by
  have e : ∀ x : Hyp 𝕜, dist o x = disp (lift x) := fun x => by rw [← dist_o_pt, pt_lift]
  rw [e, e] at H
  obtain ⟨k, hk, h⟩ := exists_isK_of_disp_eq H
  exact ⟨k, hk, (pt_eq_pt_iff.2 h).trans (pt_lift y)⟩

/-- The point with parameter `s` on the geodesic `h • standard axis`. -/
def axis (h : SL2 𝕜) (s : ℝ) : Hyp 𝕜 := pt (axisPt h s)

@[simp] theorem dist_axis (h : SL2 𝕜) (s t : ℝ) : dist (axis h s) (axis h t) = |t - s| := by
  simp [axis]

theorem continuous_axis (h : SL2 𝕜) : Continuous (axis h) :=
  continuous_pt.comp (continuous_const.mul continuous_transl)

/-- `h diag(u, u⁻¹) h⁻¹` translates the axis through `h` by `tlen u`. -/
theorem smul_axis {g h : SL2 𝕜} {u : 𝕜} (hu : u ≠ 0) (hg : g = h * dg u * h⁻¹) (s : ℝ) :
    g • axis h s = axis h (s + tlen u) := by
  rw [axis, smul_pt]; exact pt_eq_pt_iff.2 (hdist_conj_axisPt hu hg s)

theorem abs_tlen_le_dist {g h : SL2 𝕜} {u : 𝕜} (hu : u ≠ 0) (hg : g = h * dg u * h⁻¹)
    (x : Hyp 𝕜) : |tlen u| ≤ dist x (g • x) := by
  rw [← pt_lift x, smul_pt, dist_pt]; exact abs_tlen_le_hdist_conj hu hg _

theorem dist_smul_le {g h : SL2 𝕜} {u : 𝕜} {x : Hyp 𝕜} {s ρ : ℝ} (hu : u ≠ 0)
    (hg : g = h * dg u * h⁻¹) (hx : dist x (axis h s) ≤ ρ) :
    dist x (g • x) ≤ |tlen u| + 2 * ρ := by
  rw [← pt_lift x] at hx ⊢
  rw [axis, dist_pt] at hx
  rw [smul_pt, dist_pt]; exact hdist_conj_le hu hg hx

end Hyp

end

end QuaternionKernel.Hyperbolic
