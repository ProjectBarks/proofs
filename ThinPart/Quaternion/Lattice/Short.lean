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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import Mathlib

@[expose] public section

set_option linter.all false

/-!
# Short vectors in a sublattice of finite index

Blichfeldt's principle for a colouring of `ℤ^ι` by finitely many colours: if a set has volume
larger than the number of colours, two distinct points of the same colour differ by a
difference of two points of the set.
-/

namespace GapTheory.QF.Lattice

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

/-- **Coloured Blichfeldt principle.** -/
theorem exists_pair_of_volume_lt {Q : Type} [Fintype Q] (c : (ι → ℤ) → Q)
    {s : Set (ι → ℝ)} (hs : MeasurableSet s) (h : (Fintype.card Q : ℝ≥0∞) < volume s) :
    ∃ z w : ι → ℤ, z ≠ w ∧ c z = c w ∧ ∃ x ∈ s, ∃ y ∈ s, castV (z - w) = x - y := by
  classical
  by_contra! H
  refine h.not_ge ?_
  let P : (ι → ℤ) → Set (ι → ℝ) := fun z => (fun x => castV z + x) ⁻¹' s ∩ cube ι
  have hP : ∀ z, MeasurableSet (P z) := fun z =>
    (measurable_const_add _ hs).inter measurableSet_cube
  have hq : ∀ q : Q, ∑' z : {z // c z = q}, volume (P z) ≤ 1 := by
    intro q
    rw [← measure_iUnion (f := fun z : {z // c z = q} => P z) (fun z w hzw => ?_)
      (fun z => hP z), ← volume_cube (ι := ι)]
    · exact measure_mono (iUnion_subset fun _ => inter_subset_right)
    · refine Set.disjoint_left.2 fun x hz hw => ?_
      refine H z w (fun e => hzw (Subtype.ext e)) (z.2.trans w.2.symm) _ hz.1 _ hw.1 ?_
      rw [castV_sub, add_sub_add_right_eq_sub]
  calc volume s = ∑' z, volume (P z) := volume_eq_tsum_cube hs
    _ = ∑' p : Σ q, {z // c z = q}, volume (P p.2) :=
        ((Equiv.sigmaFiberEquiv c).tsum_eq fun z => volume (P z)).symm
    _ = ∑' q, ∑' z : {z // c z = q}, volume (P z) := tsum_sigma (fun q (z : {z // c z = q}) => volume (P z))
    _ ≤ ∑' _ : Q, 1 := tsum_le_tsum hq
    _ = Fintype.card Q := by simp

/-- If `T` is an invertible linear map of `ℝ^ι` and `#Q |det T| < (2r)^n`, two distinct
integer vectors of the same colour have difference sent by `T` into the ball of radius `2r`. -/
theorem exists_short_pair {Q : Type} [Fintype Q] (c : (ι → ℤ) → Q)
    (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (hT : LinearMap.det T ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    (h : Fintype.card Q * |LinearMap.det T| < (2 * r) ^ Fintype.card ι) :
    ∃ z w : ι → ℤ, z ≠ w ∧ c z = c w ∧ ‖T (castV (z - w))‖ ≤ 2 * r := by
  have hd : 0 < |LinearMap.det T| := abs_pos.2 hT
  have hs : MeasurableSet (T ⁻¹' Metric.closedBall 0 r) :=
    T.continuous_of_finiteDimensional.measurable Metric.isClosed_closedBall.measurableSet
  have hv : (Fintype.card Q : ℝ≥0∞) < volume (T ⁻¹' Metric.closedBall 0 r) := by
    rw [Measure.addHaar_preimage_linearMap _ hT, Real.volume_pi_closedBall _ hr,
      ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg _), abs_inv,
      inv_mul_eq_div, lt_div_iff₀ hd]
    exact h
  obtain ⟨z, w, hzw, hc, x, hx, y, hy, e⟩ := exists_pair_of_volume_lt c hs hv
  refine ⟨z, w, hzw, hc, ?_⟩
  rw [e, map_sub, two_mul]
  rw [mem_preimage, mem_closedBall_zero_iff] at hx hy
  exact (norm_sub_le _ _).trans (add_le_add hx hy)

/-- The same for the kernel of an additive map to a finite group. -/
theorem exists_short_ker {Q : Type} [AddCommGroup Q] [Fintype Q] (c : (ι → ℤ) →+ Q)
    (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (hT : LinearMap.det T ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    (h : Fintype.card Q * |LinearMap.det T| < (2 * r) ^ Fintype.card ι) :
    ∃ z : ι → ℤ, z ≠ 0 ∧ c z = 0 ∧ ‖T (castV z)‖ ≤ 2 * r := by
  obtain ⟨z, w, hzw, hc, hn⟩ := exists_short_pair c T hT hr h
  exact ⟨z - w, sub_ne_zero.2 hzw, by rw [map_sub, hc, sub_self], hn⟩

/-- A radius that works uniformly for all data of covolume at most `v`. -/
theorem exists_radius [Nonempty ι] (v : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ v < (2 * r) ^ Fintype.card ι := by
  refine ⟨|v| + 1, by positivity, ?_⟩
  calc v ≤ |v| := le_abs_self v
    _ < 2 * (|v| + 1) := by linarith [abs_nonneg v]
    _ ≤ _ := le_self_pow₀ (by linarith [abs_nonneg v]) Fintype.card_ne_zero

/-- Finitely many integer vectors have bounded size. -/
theorem finite_castV_le (R : ℝ) : {z : ι → ℤ | ‖castV z‖ ≤ R}.Finite := by
  refine (Set.Finite.pi (t := fun _ : ι => Icc (-⌈R⌉) ⌈R⌉) fun _ => finite_Icc _ _).subset fun z hz => ?_
  have key : ∀ i, |(z i : ℝ)| ≤ ⌈R⌉ := fun i =>
    ((norm_le_pi_norm (castV z) i).trans hz).trans (Int.le_ceil R)
  refine fun i _ => ⟨?_, ?_⟩
  · exact_mod_cast (abs_le.1 (key i)).1
  · exact_mod_cast (abs_le.1 (key i)).2

end GapTheory.QF.Lattice
