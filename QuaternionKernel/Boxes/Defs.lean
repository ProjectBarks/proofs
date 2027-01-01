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

public import Mathlib

/-!
# Boxes in the mixed space of a number field

A box is a product of closed intervals at the real places and closed discs at the complex places.
-/

@[expose] public section

namespace QuaternionKernel.Boxes

open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Module MeasureTheory Finset
set_option linter.style.openClassical false
open scoped Classical

variable {K : Type*} [Field K]

theorem normAtPlace_le_norm [NumberField K] (w : InfinitePlace K) (x : mixedSpace K) :
    normAtPlace w x ≤ ‖x‖ := by
  rw [norm_eq_sup'_normAtPlace]
  exact le_sup' (fun w => normAtPlace w x) (mem_univ w)

theorem norm_le_of_normAtPlace_le [NumberField K] {x : mixedSpace K} {r : ℝ}
    (h : ∀ w, normAtPlace w x ≤ r) : ‖x‖ ≤ r := by
  rw [norm_eq_sup'_normAtPlace]
  exact sup'_le _ _ fun w _ => h w

theorem normAtPlace_sub_le (w : InfinitePlace K) (x y : mixedSpace K) :
    normAtPlace w (x - y) ≤ normAtPlace w x + normAtPlace w y := by
  rw [sub_eq_add_neg, ← normAtPlace_neg w y]; exact normAtPlace_add_le _ _ _

theorem normAtPlace_sub_comm (w : InfinitePlace K) (x y : mixedSpace K) :
    normAtPlace w (x - y) = normAtPlace w (y - x) := by
  rw [← normAtPlace_neg, neg_sub]

theorem normAtPlace_sub_le_sub_add_sub (w : InfinitePlace K) (x y z : mixedSpace K) :
    normAtPlace w (x - z) ≤ normAtPlace w (x - y) + normAtPlace w (y - z) := by
  simpa using normAtPlace_add_le w (x - y) (y - z)

/-- The coordinate of a point of the mixed space at the place `w`, as a complex number. -/
noncomputable def coord (w : InfinitePlace K) (x : mixedSpace K) : ℂ :=
  open scoped Classical in
  if hw : IsReal w then (x.1 ⟨w, hw⟩ : ℂ) else x.2 ⟨w, not_isReal_iff_isComplex.mp hw⟩

@[simp] theorem coord_mixedEmbedding (w : InfinitePlace K) (x : K) :
    coord w (mixedEmbedding K x) = w.embedding x := by
  unfold coord; split_ifs with hw
  · simp
  · simp

@[simp] theorem coord_mixedSpaceOfRealSpace (w : InfinitePlace K) (x : realSpace K) :
    coord w (mixedSpaceOfRealSpace x) = x w := by
  unfold coord; split_ifs <;> simp [mixedSpaceOfRealSpace_apply]

theorem coord_mul (w : InfinitePlace K) (x y : mixedSpace K) :
    coord w (x * y) = coord w x * coord w y := by
  unfold coord; split_ifs <;> simp

theorem coord_sub (w : InfinitePlace K) (x y : mixedSpace K) :
    coord w (x - y) = coord w x - coord w y := by
  unfold coord; split_ifs <;> simp

theorem norm_coord (w : InfinitePlace K) (x : mixedSpace K) : ‖coord w x‖ = normAtPlace w x := by
  unfold coord; split_ifs with hw
  · rw [normAtPlace_apply_of_isReal hw, Complex.norm_real]
  · rw [normAtPlace_apply_of_isComplex (not_isReal_iff_isComplex.mp hw)]

/-- A box in the mixed space: at each place `w`, the closed ball of radius `radius w` around the
coordinate of `center`. -/
structure Box (K : Type*) [Field K] where
  /-- The center of the box. -/
  center : mixedSpace K
  /-- The radius of the box at each infinite place. -/
  radius : InfinitePlace K → ℝ
  radius_pos : ∀ w, 0 < radius w

namespace Box

/-- Membership of a point of the mixed space in the box. -/
def MemPt (B : Box K) (x : mixedSpace K) : Prop :=
  ∀ w, normAtPlace w (x - B.center) ≤ B.radius w

/-- Membership of an element of `K` in the box. -/
def Mem (B : Box K) (x : K) : Prop :=
  ∀ w, normAtPlace w (mixedEmbedding K x - B.center) ≤ B.radius w

theorem mem_iff_coord (B : Box K) (x : K) :
    B.Mem x ↔ ∀ w, ‖w.embedding x - coord w B.center‖ ≤ B.radius w := by
  simp only [Mem, ← norm_coord, coord_sub, coord_mixedEmbedding]

/-- The box centered at `0` with all radii equal to `r`. -/
def ball (r : ℝ) (hr : 0 < r) : Box K := ⟨0, fun _ => r, fun _ => hr⟩

@[simp] theorem mem_ball {r : ℝ} {hr : 0 < r} {x : K} :
    (ball r hr : Box K).Mem x ↔ ∀ w : InfinitePlace K, w x ≤ r := by
  simp [Mem, ball]

/-- The box with center `γ_w c_w` and radius `|γ_w| r_w` at each place `w`. -/
noncomputable def scaled (γ : K) (hγ : γ ≠ 0) (c r : InfinitePlace K → ℝ) (hr : ∀ w, 0 < r w) :
    Box K :=
  ⟨mixedEmbedding K γ * mixedSpaceOfRealSpace c, fun w => w γ * r w,
    fun w => mul_pos (pos_iff.mpr hγ) (hr w)⟩

@[simp] theorem radius_scaled (γ : K) (hγ : γ ≠ 0) (c r : InfinitePlace K → ℝ)
    (hr : ∀ w, 0 < r w) (w : InfinitePlace K) : (scaled γ hγ c r hr).radius w = w γ * r w := rfl

theorem mem_scaled {γ : K} {hγ : γ ≠ 0} {c r : InfinitePlace K → ℝ} {hr : ∀ w, 0 < r w}
    {x : K} : (scaled γ hγ c r hr).Mem x ↔ ∀ w, ‖w.embedding (x / γ) - c w‖ ≤ r w := by
  refine forall_congr' fun w => ?_
  have : mixedEmbedding K x - (scaled γ hγ c r hr).center =
      mixedEmbedding K γ * (mixedEmbedding K (x / γ) - mixedSpaceOfRealSpace c) := by
    simp only [scaled]
    rw [mul_sub, ← map_mul, mul_div_cancel₀ _ hγ]
  rw [this, map_mul, normAtPlace_apply, radius_scaled, mul_le_mul_iff_right₀ (pos_iff.mpr hγ),
    ← norm_coord, coord_sub, coord_mixedEmbedding, coord_mixedSpaceOfRealSpace]

variable [NumberField K]

theorem finite_mem (B : Box K) : {z : 𝓞 K | B.Mem z}.Finite := by
  set R := ‖B.center‖ + ∑ w, B.radius w
  have hfin := ZSpan.setFinite_inter (latticeBasis K) (Metric.isBounded_closedBall (x := 0) (r := R))
  have hinj : Function.Injective fun z : 𝓞 K => mixedEmbedding K z :=
    (mixedEmbedding_injective K).comp RingOfIntegers.coe_injective
  refine (hfin.preimage hinj.injOn).subset fun z hz => ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    refine norm_le_of_normAtPlace_le fun w => ?_
    have h1 := normAtPlace_add_le w (mixedEmbedding K z - B.center) B.center
    rw [sub_add_cancel] at h1
    have h2 := single_le_sum (f := B.radius) (fun w _ => (B.radius_pos w).le) (mem_univ w)
    have h3 := normAtPlace_le_norm w B.center
    have h4 := hz w
    simp only [R]; linarith
  · rw [SetLike.mem_coe, mem_span_latticeBasis]
    exact ⟨z, rfl⟩

/-- The points of the coset `z₀ + I` lying in the box. -/
noncomputable def pts (B : Box K) (I : Ideal (𝓞 K)) (z₀ : 𝓞 K) : Finset (𝓞 K) :=
  B.finite_mem.toFinset.filter fun z => z - z₀ ∈ I

@[simp] theorem mem_pts {B : Box K} {I : Ideal (𝓞 K)} {z₀ z : 𝓞 K} :
    z ∈ B.pts I z₀ ↔ z - z₀ ∈ I ∧ B.Mem z := by
  unfold pts
  rw [mem_filter, Set.Finite.mem_toFinset]
  exact and_comm

/-- The product of the radii, weighted by the multiplicities of the places. -/
noncomputable def vol (B : Box K) : ℝ := ∏ w, B.radius w ^ mult w

theorem vol_pos (B : Box K) : 0 < B.vol := prod_pos fun w _ => pow_pos (B.radius_pos w) _

@[simp] theorem vol_ball {r : ℝ} {hr : 0 < r} : (ball r hr : Box K).vol = r ^ finrank ℚ K := by
  simp [vol, ball, prod_pow_eq_pow_sum, sum_mult_eq]

end Box

variable (K) [NumberField K]

/-- The covolume of the ring of integers in the mixed space. -/
noncomputable def covol : ℝ := (volume (ZSpan.fundamentalDomain (latticeBasis K))).toReal

theorem covol_pos : 0 < covol K := by
  exact ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero _)
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne

/-- The constant in the size of a box: the volume of the unit box divided by the covolume of
the ring of integers. -/
noncomputable def sizeConst : ℝ := (convexBodyLTFactor K : ℝ) / covol K

theorem sizeConst_pos : 0 < sizeConst K :=
  div_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (convexBodyLTFactor_ne_zero K))) (covol_pos K)

namespace Box

variable {K}

/-- The size of a box with respect to an ideal: its volume divided by the covolume of the ideal. -/
noncomputable def size (B : Box K) (I : Ideal (𝓞 K)) : ℝ :=
  sizeConst K * B.vol / Ideal.absNorm I

theorem size_pos (B : Box K) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : 0 < B.size I :=
  div_pos (mul_pos (sizeConst_pos K) B.vol_pos)
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)))

theorem size_nonneg (B : Box K) (I : Ideal (𝓞 K)) : 0 ≤ B.size I :=
  div_nonneg (mul_pos (sizeConst_pos K) B.vol_pos).le (Nat.cast_nonneg _)

theorem size_mul (B : Box K) (J I : Ideal (𝓞 K)) :
    B.size (J * I) = B.size I / Ideal.absNorm J := by
  rw [size, size, map_mul, Nat.cast_mul, div_div, mul_comm (Ideal.absNorm J : ℝ)]

end Box

end QuaternionKernel.Boxes
