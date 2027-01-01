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

public import QuaternionKernel.Hyperbolic.Cover

/-!
# Topology and Haar measure on `SL(2, 𝕜)`

`haarG 𝕜` is the left Haar measure normalized so that the ball of radius `1` has mass `1`.
-/

@[expose] public section

namespace QuaternionKernel.Hyperbolic

open RCLike Real MeasureTheory Set
open scoped ComplexConjugate ENNReal

noncomputable section

variable {𝕜 : Type} [RCLike 𝕜]

/-! ## Entries are controlled by the displacement -/

theorem normSq_entry_le_frob (g : SL2 𝕜) (i j : Fin 2) : normSq (g i j) ≤ frob g := by
  have := normSq_nonneg (g 0 0)
  have := normSq_nonneg (g 0 1)
  have := normSq_nonneg (g 1 0)
  have := normSq_nonneg (g 1 1)
  unfold frob rowA rowC
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem frob_le_two_exp_disp (g : SL2 𝕜) : frob g ≤ 2 * exp (disp g) := by
  linarith [frob_half_le_exp_disp g]

theorem norm_entry_le_of_disp_le {g : SL2 𝕜} {r : ℝ} (h : disp g ≤ r) (i j : Fin 2) :
    ‖g i j‖ ≤ 2 * exp r := by
  have h1 := (normSq_entry_le_frob g i j).trans (frob_le_two_exp_disp g)
  have h2 : exp (disp g) ≤ exp r := exp_le_exp.2 h
  have h3 : 1 ≤ exp r := one_le_exp ((disp_nonneg g).trans h)
  rw [normSq_eq_def'] at h1
  nlinarith [norm_nonneg (g i j)]

theorem disp_le_of_norm_entry_le {g : SL2 𝕜} {M : ℝ} (hM : 1 ≤ M)
    (h : ∀ i j, ‖g i j‖ ≤ M) : disp g ≤ 2 * log M + 2 := by
  have hM0 : 0 < M := one_pos.trans_le hM
  have hsq : ∀ i j, normSq (g i j) ≤ M ^ 2 := fun i j => by
    rw [normSq_eq_def']; exact pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
  have hf : frob g ≤ 4 * M ^ 2 := by
    unfold frob rowA rowC; linarith [hsq 0 0, hsq 0 1, hsq 1 0, hsq 1 1]
  rw [disp_le_iff (by have := log_nonneg hM; linarith), cosh_eq]
  have : exp (2 * log M + 2) = M ^ 2 * exp 2 := by
    rw [exp_add, show 2 * log M = ((2 : ℕ) : ℝ) * log M by norm_num, exp_nat_mul, exp_log hM0]
  rw [this]
  have h4 : (4 : ℝ) ≤ exp 2 := by
    have : exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
    rw [this]; nlinarith [exp_one_gt_d9]
  nlinarith [exp_pos (-(2 * log M + 2)), sq_nonneg M]

/-! ## Continuity -/

theorem continuous_entry (i j : Fin 2) : Continuous fun g : SL2 𝕜 => g i j :=
  (continuous_apply j).comp (Matrix.SpecialLinearGroup.continuous_apply _ continuous_id i)

theorem continuous_rowA : Continuous (rowA : SL2 𝕜 → ℝ) :=
  (continuous_normSq.comp (continuous_entry 0 0)).add (continuous_normSq.comp (continuous_entry 0 1))

theorem continuous_rowC : Continuous (rowC : SL2 𝕜 → ℝ) :=
  (continuous_normSq.comp (continuous_entry 1 0)).add (continuous_normSq.comp (continuous_entry 1 1))

theorem continuous_rowB : Continuous (rowB : SL2 𝕜 → 𝕜) :=
  ((continuous_entry 0 0).mul (continuous_conj.comp (continuous_entry 1 0))).add
    ((continuous_entry 0 1).mul (continuous_conj.comp (continuous_entry 1 1)))

theorem continuous_frob : Continuous (frob : SL2 𝕜 → ℝ) := continuous_rowA.add continuous_rowC

theorem continuous_disp : Continuous (disp : SL2 𝕜 → ℝ) :=
  continuousOn_arcosh.comp_continuous (continuous_frob.div_const 2) one_le_frob_half

theorem continuous_hdist : Continuous fun p : SL2 𝕜 × SL2 𝕜 => hdist p.1 p.2 :=
  continuous_disp.comp (continuous_fst.inv.mul continuous_snd)

theorem continuous_hdist_left (a : SL2 𝕜) : Continuous (hdist a) :=
  continuous_disp.comp (continuous_const.mul continuous_id)

theorem continuous_ht : Continuous (ht : SL2 𝕜 → ℝ) :=
  continuous_rowC.inv₀ fun g => (rowC_pos g).ne'

theorem continuous_hor : Continuous (hor : SL2 𝕜 → 𝕜) :=
  continuous_rowB.mul (continuous_ofReal.comp continuous_ht)

/-! ## Balls -/

/-- The closed ball `{g | hdist a g ≤ r}`. -/
def ballG (a : SL2 𝕜) (r : ℝ) : Set (SL2 𝕜) := {g | hdist a g ≤ r}

@[simp] theorem mem_ballG {a g : SL2 𝕜} {r : ℝ} : g ∈ ballG a r ↔ hdist a g ≤ r := Iff.rfl

theorem isClosed_ballG (a : SL2 𝕜) (r : ℝ) : IsClosed (ballG a r) :=
  isClosed_le (continuous_hdist_left a) continuous_const

theorem properSpace_rclike : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜

theorem isCompact_ballG_one (r : ℝ) : IsCompact (ballG (1 : SL2 𝕜) r) := by
  have := properSpace_rclike (𝕜 := 𝕜)
  have hc : IsCompact (Set.matrix (m := Fin 2) (n := Fin 2)
      (Metric.closedBall (0 : 𝕜) (2 * exp r))) := (isCompact_closedBall _ _).matrix
  have := Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := 𝕜)
    |>.isCompact_preimage hc
  refine this.of_isClosed_subset (isClosed_ballG 1 r) fun (g : SL2 𝕜) hg i j => ?_
  have hg' : disp g ≤ r := by rw [← hdist_one_left]; exact hg
  simpa using norm_entry_le_of_disp_le hg' i j

theorem preimage_ballG (a b : SL2 𝕜) (r : ℝ) : (a * ·) ⁻¹' ballG (a * b) r = ballG b r := by
  ext g; simp

theorem isCompact_ballG (a : SL2 𝕜) (r : ℝ) : IsCompact (ballG a r) := by
  have : ballG a r = (a * ·) '' ballG 1 r := by
    rw [← preimage_ballG a 1, mul_one, image_preimage_eq _ (mul_left_surjective a)]
  rw [this]; exact (isCompact_ballG_one r).image (continuous_const.mul continuous_id)

theorem ballG_one_mem_nhds {r : ℝ} (hr : 0 < r) : ballG (1 : SL2 𝕜) r ∈ nhds 1 := by
  refine Filter.mem_of_superset ((isOpen_lt continuous_disp continuous_const).mem_nhds
    (show disp (1 : SL2 𝕜) < r by simpa)) fun g hg => ?_
  rw [mem_ballG, hdist_one_left]; exact le_of_lt hg

/-! ## Instances -/

instance : LocallyCompactSpace (SL2 𝕜) :=
  (isCompact_ballG_one (𝕜 := 𝕜) 1).locallyCompactSpace_of_mem_nhds_of_group
    (ballG_one_mem_nhds one_pos)

instance : SecondCountableTopology (SL2 𝕜) := by
  have := properSpace_rclike (𝕜 := 𝕜)
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) 𝕜) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → 𝕜))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2)
    (R := 𝕜)).isInducing.secondCountableTopology

instance : MeasurableSpace (SL2 𝕜) := borel _

instance : BorelSpace (SL2 𝕜) := ⟨rfl⟩

theorem measurableSet_ballG (a : SL2 𝕜) (r : ℝ) : MeasurableSet (ballG a r) :=
  (isClosed_ballG a r).measurableSet

theorem measurable_disp : Measurable (disp : SL2 𝕜 → ℝ) := continuous_disp.measurable

theorem measurable_hdist : Measurable fun p : SL2 𝕜 × SL2 𝕜 => hdist p.1 p.2 :=
  continuous_hdist.measurable

/-! ## Haar measure -/

/-- The unit ball as a compact set with nonempty interior. -/
def unitBallG (𝕜 : Type) [RCLike 𝕜] : TopologicalSpace.PositiveCompacts (SL2 𝕜) :=
  ⟨⟨ballG 1 1, isCompact_ballG 1 1⟩, ⟨1, mem_interior_iff_mem_nhds.2 (ballG_one_mem_nhds one_pos)⟩⟩

/-- Left Haar measure on `SL(2, 𝕜)`, with `haarG 𝕜 (ballG 1 1) = 1`. -/
def haarG (𝕜 : Type) [RCLike 𝕜] : Measure (SL2 𝕜) := Measure.haarMeasure (unitBallG 𝕜)

instance : (haarG 𝕜).IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
instance : SigmaFinite (haarG 𝕜) := Measure.sigmaFinite_haarMeasure

theorem haarG_unitBall : haarG 𝕜 (ballG 1 1) = 1 := Measure.haarMeasure_self

section Any

variable (μ : Measure (SL2 𝕜)) [μ.IsMulLeftInvariant]

theorem measure_ballG (a : SL2 𝕜) (r : ℝ) : μ (ballG a r) = μ (ballG 1 r) := by
  rw [← measure_preimage_mul μ a, ← preimage_ballG a 1, mul_one]

/-- Upper bound for the volume of balls, for any left-invariant measure. -/
theorem exists_measure_ballG_le (𝕜 : Type) [RCLike 𝕜] :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (SL2 𝕜)) [μ.IsMulLeftInvariant] (a : SL2 𝕜) (r : ℝ),
      0 ≤ r → μ (ballG a r) ≤ ENNReal.ofReal (C * exp (growth 𝕜 * r)) * μ (ballG 1 3) := by
  obtain ⟨C, hC, H⟩ := exists_cover_ball 𝕜
  refine ⟨C, hC, fun μ _ a r hr => ?_⟩
  obtain ⟨S, hS, hcov⟩ := H r hr
  rw [measure_ballG]
  calc μ (ballG 1 r) ≤ μ (⋃ c ∈ S, ballG c 3) := measure_mono fun g hg => by
        rw [mem_ballG, hdist_one_left] at hg
        obtain ⟨c, hc, hd⟩ := hcov g hg
        exact mem_biUnion hc (show hdist c g ≤ 3 by rwa [hdist_comm])
    _ ≤ ∑ c ∈ S, μ (ballG c 3) := measure_biUnion_finset_le _ _
    _ = (S.card : ℝ≥0∞) * μ (ballG 1 3) := by simp [measure_ballG μ]
    _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hS

end Any

theorem haarG_ballG_pos (a : SL2 𝕜) {r : ℝ} (hr : 0 < r) : 0 < haarG 𝕜 (ballG a r) := by
  rw [measure_ballG]; exact Measure.measure_pos_of_mem_nhds _ (ballG_one_mem_nhds hr)

theorem haarG_ballG_ne_top (a : SL2 𝕜) (r : ℝ) : haarG 𝕜 (ballG a r) ≠ ∞ :=
  (isCompact_ballG a r).measure_ne_top

/-- `vol (ball a r) ≤ C exp (e r)`. -/
theorem exists_haarG_ballG_le (𝕜 : Type) [RCLike 𝕜] :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : SL2 𝕜) (r : ℝ), 0 ≤ r →
      haarG 𝕜 (ballG a r) ≤ ENNReal.ofReal (C * exp (growth 𝕜 * r)) := by
  obtain ⟨C, hC, H⟩ := exists_measure_ballG_le 𝕜
  have hpos := haarG_ballG_pos (1 : SL2 𝕜) (r := 3) (by norm_num)
  have htop := haarG_ballG_ne_top (1 : SL2 𝕜) 3
  refine ⟨C * (haarG 𝕜 (ballG 1 3)).toReal, mul_pos hC (ENNReal.toReal_pos hpos.ne' htop),
    fun a r hr => (H _ a r hr).trans_eq ?_⟩
  rw [mul_right_comm, ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop]

end

end QuaternionKernel.Hyperbolic
