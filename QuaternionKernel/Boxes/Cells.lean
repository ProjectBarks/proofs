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

public import QuaternionKernel.Boxes.Balance

/-!
# Counting points of a fixed lattice in a box
-/

@[expose] public section

namespace QuaternionKernel.Boxes

open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Module MeasureTheory Finset
open Metric

set_option linter.style.openClassical false
open scoped Classical

section Generic

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] (b : Basis ι ℝ E)

/-- The translate of the fundamental domain attached to the point `l`. -/
noncomputable def cell (l : E) : Set E := (fun x => x + -l) ⁻¹' ZSpan.fundamentalDomain b

omit [Fintype ι] in
theorem mem_cell {l x : E} : x ∈ cell b l ↔ x - l ∈ ZSpan.fundamentalDomain b := by
  simp [cell, sub_eq_add_neg]

theorem floor_eq_of_mem_cell {l x : E} (hl : l ∈ Submodule.span ℤ (Set.range b))
    (hx : x ∈ cell b l) : (ZSpan.floor b x : E) = l := by
  have h1 := ZSpan.fract_eq_self.mpr ((mem_cell b).mp hx)
  have h2 : ZSpan.fract b x = x - l := by
    rw [← h1, ← ZSpan.fract_zSpan_add b (x - l) hl, add_sub_cancel]
  rw [ZSpan.fract_apply] at h2
  exact sub_right_injective h2

theorem mem_cell_floor (x : E) : x ∈ cell b (ZSpan.floor b x) :=
  (mem_cell b).mpr (ZSpan.fract_mem_fundamentalDomain b x)

theorem norm_sub_le_of_mem_cell {l x : E} (hx : x ∈ cell b l) : ‖x - l‖ ≤ ∑ i, ‖b i‖ := by
  have := ZSpan.norm_fract_le b (x - l)
  rwa [ZSpan.fract_eq_self.mpr ((mem_cell b).mp hx)] at this

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem measure_cells (S : Finset E) (hS : ∀ l ∈ S, l ∈ Submodule.span ℤ (Set.range b)) :
    μ (⋃ l ∈ S, cell b l) = S.card * μ (ZSpan.fundamentalDomain b) := by
  rw [measure_biUnion_finset]
  · simp [cell]
  · intro l hl m hm hlm
    refine Set.disjoint_left.mpr fun x h1 h2 => hlm ?_
    rw [← floor_eq_of_mem_cell b (hS l hl) h1, floor_eq_of_mem_cell b (hS m hm) h2]
  · exact fun l _ => (ZSpan.fundamentalDomain_measurableSet b).preimage (measurable_add_const _)

/-- Comparison of the number of lattice points in `A` with volumes of an inner set `I` and an
outer set `O`. -/
theorem lattice_count_bounds (S : Finset E) (A I O : Set E)
    (hS : ∀ l, l ∈ S ↔ l ∈ Submodule.span ℤ (Set.range b) ∧ l ∈ A)
    (hI : ∀ x ∈ I, ∀ l, ‖x - l‖ ≤ ∑ i, ‖b i‖ → l ∈ A)
    (hO : ∀ l ∈ A, ∀ x, ‖x - l‖ ≤ ∑ i, ‖b i‖ → x ∈ O) :
    μ I ≤ S.card * μ (ZSpan.fundamentalDomain b) ∧
      S.card * μ (ZSpan.fundamentalDomain b) ≤ μ O := by
  rw [← measure_cells b μ S fun l hl => ((hS l).mp hl).1]
  constructor
  · refine measure_mono fun x hx => ?_
    have hc := mem_cell_floor b x
    exact Set.mem_biUnion ((hS _).mpr ⟨(ZSpan.floor b x).2,
      hI x hx _ (norm_sub_le_of_mem_cell b hc)⟩) hc
  · refine measure_mono (Set.iUnion₂_subset fun l hl x hx => ?_)
    exact hO l ((hS l).mp hl).2 x (norm_sub_le_of_mem_cell b hx)

end Generic

variable {K : Type*} [Field K] [NumberField K]

/-- The closed box with center `o` and radii `r`. -/
noncomputable def closedBox (o : mixedSpace K) (r : InfinitePlace K → ℝ) : Set (mixedSpace K) :=
  (Set.univ.pi fun w : {w : InfinitePlace K // IsReal w} => closedBall (o.1 w) (r w)) ×ˢ
  (Set.univ.pi fun w : {w : InfinitePlace K // IsComplex w} => closedBall (o.2 w) (r w))

omit [NumberField K] in
theorem mem_closedBox {o x : mixedSpace K} {r : InfinitePlace K → ℝ} :
    x ∈ closedBox o r ↔ ∀ w, normAtPlace w (x - o) ≤ r w := by
  simp only [closedBox, Set.mem_prod, Set.mem_univ_pi, mem_closedBall, dist_eq_norm]
  constructor
  · rintro ⟨h1, h2⟩ w
    obtain hw | hw := isReal_or_isComplex w
    · rw [normAtPlace_apply_of_isReal hw]; exact h1 ⟨w, hw⟩
    · rw [normAtPlace_apply_of_isComplex hw]; exact h2 ⟨w, hw⟩
  · intro h
    exact ⟨fun w => by simpa [normAtPlace_apply_of_isReal w.2] using h w,
      fun w => by simpa [normAtPlace_apply_of_isComplex w.2] using h w⟩

theorem volume_closedBox (o : mixedSpace K) {r : InfinitePlace K → ℝ} (hr : ∀ w, 0 ≤ r w) :
    volume (closedBox o r) =
      ENNReal.ofReal ((convexBodyLTFactor K : ℝ) * ∏ w, r w ^ mult w) := by
  have h : volume (closedBox o r) = volume (convexBodyLT K fun w => (r w).toNNReal) := by
    simp only [closedBox, convexBodyLT, Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi,
      Real.volume_closedBall, Complex.volume_closedBall, Real.volume_ball, Complex.volume_ball,
      Real.coe_toNNReal _ (hr _)]
  rw [h, convexBodyLT_volume, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_prod_of_nonneg (f := fun w => r w ^ mult w) fun w _ => pow_nonneg (hr w) _]
  congr 1
  simp only [ENNReal.ofNNReal_finsetProd, ENNReal.coe_pow]
  refine prod_congr rfl fun w _ => ?_
  rw [ENNReal.ofReal_pow (hr w)]; rfl

end QuaternionKernel.Boxes
