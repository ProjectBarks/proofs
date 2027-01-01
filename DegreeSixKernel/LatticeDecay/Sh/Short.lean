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
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Blichfeldt's principle -/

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

open MeasureTheory Set

open scoped ENNReal

variable {ι : Type} [Fintype ι]

/-- The inclusion `ℤ^ι → ℝ^ι`. -/
def castV (z : ι → ℤ) : ι → ℝ := fun i => (z i : ℝ)

omit [Fintype ι] in
theorem castV_sub (z w : ι → ℤ) : castV (z - w) = castV z - castV w := by
  funext i; simp [castV]

omit [Fintype ι] in
theorem castV_injective : Function.Injective (castV (ι := ι)) := fun z w h => by
  funext i; simpa [castV] using congrFun h i

/-- The unit cube. -/
def cube (ι : Type) : Set (ι → ℝ) := Set.pi univ fun _ => Ico 0 1

theorem volume_cube : volume (cube ι) = 1 := by
  simp [cube, volume_pi, Measure.pi_pi, Real.volume_Ico]

theorem measurableSet_cube : MeasurableSet (cube ι) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

/-- Unfolding the volume of a measurable set along the translates of the unit cube. -/
theorem volume_eq_tsum_cube {s : Set (ι → ℝ)} (hs : MeasurableSet s) :
    volume s = ∑' z : ι → ℤ, volume ((fun x => castV z + x) ⁻¹' s ∩ cube ι) := by
  have h1 : ∀ z : ι → ℤ, volume ((fun x => castV z + x) ⁻¹' s ∩ cube ι) =
      volume (s ∩ (fun x => -castV z + x) ⁻¹' cube ι) := by
    intro z
    rw [← measure_preimage_add volume (castV z) (s ∩ (fun x => -castV z + x) ⁻¹' cube ι)]
    congr 2; ext x; simp
  simp_rw [h1]
  rw [← measure_iUnion, ← inter_iUnion]
  · congr 1
    refine (inter_eq_left.2 fun x _ => mem_iUnion.2 ⟨fun i => ⌊x i⌋, fun i _ => ?_⟩).symm
    simp only [castV, Pi.add_apply, Pi.neg_apply, mem_Ico]
    constructor <;> linarith [Int.floor_le (x i), Int.lt_floor_add_one (x i)]
  · intro z w hzw
    refine Disjoint.mono inter_subset_right inter_subset_right (Set.disjoint_left.2 ?_)
    intro x hz hw
    refine hzw (funext fun i => ?_)
    have a := hz i (mem_univ i); have b := hw i (mem_univ i)
    simp only [castV, Pi.add_apply, Pi.neg_apply, mem_Ico] at a b
    have : ⌊x i⌋ = z i := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
    rw [← this, Int.floor_eq_iff]; constructor <;> linarith
  · exact fun z => hs.inter (measurable_const_add _ measurableSet_cube)

/-- **Blichfeldt's principle.** -/
theorem exists_sub_of_volume_lt {s : Set (ι → ℝ)} (hs : MeasurableSet s) (h : 1 < volume s) :
    ∃ z : ι → ℤ, z ≠ 0 ∧ ∃ x ∈ s, ∃ y ∈ s, castV z = x - y := by
  by_contra! H
  refine h.not_ge ?_
  rw [volume_eq_tsum_cube hs, ← measure_iUnion, ← volume_cube (ι := ι)]
  · exact measure_mono (iUnion_subset fun _ => inter_subset_right)
  · intro z w hzw
    refine Set.disjoint_left.2 fun x hz hw => ?_
    exact H (z - w) (sub_ne_zero.2 hzw) _ hz.1 _ hw.1 (by rw [castV_sub, add_sub_add_right_eq_sub])
  · exact fun z => (measurable_const_add _ hs).inter measurableSet_cube

/-- A linear map of determinant one sends some nonzero integer vector into the ball of
radius `2`. -/
theorem exists_short (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) [Nonempty ι] (hT : LinearMap.det T = 1) :
    ∃ z : ι → ℤ, z ≠ 0 ∧ ‖T (castV z)‖ ≤ 2 := by
  have hs : MeasurableSet (T ⁻¹' Metric.closedBall 0 1) :=
    T.continuous_of_finiteDimensional.measurable Metric.isClosed_closedBall.measurableSet
  have hv : 1 < volume (T ⁻¹' Metric.closedBall 0 1) := by
    rw [Measure.addHaar_preimage_linearMap _ (by simp [hT]), Real.volume_pi_closedBall _ zero_le_one,
      hT]
    simp only [inv_one, abs_one, ENNReal.ofReal_one, one_mul, mul_one]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (one_lt_pow₀ one_lt_two Fintype.card_ne_zero)
  obtain ⟨z, hz, x, hx, y, hy, e⟩ := exists_sub_of_volume_lt hs hv
  refine ⟨z, hz, ?_⟩
  rw [e, map_sub, ← one_add_one_eq_two]
  rw [mem_preimage, mem_closedBall_zero_iff] at hx hy
  exact (norm_sub_le _ _).trans (add_le_add hx hy)

/-- Finitely many integer vectors have bounded size. -/
theorem finite_castV_le (R : ℝ) : {z : ι → ℤ | ‖castV z‖ ≤ R}.Finite := by
  refine (Set.Finite.pi (t := fun _ : ι => Icc (-⌈R⌉) ⌈R⌉) fun _ => finite_Icc _ _).subset fun z hz => ?_
  have key : ∀ i, |(z i : ℝ)| ≤ ⌈R⌉ := fun i =>
    ((norm_le_pi_norm (castV z) i).trans hz).trans (Int.le_ceil R)
  refine fun i _ => ⟨?_, ?_⟩
  · exact_mod_cast (abs_le.1 (key i)).1
  · exact_mod_cast (abs_le.1 (key i)).2

end

end LatticeDecay.Sh
end
