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

public import QuaternionKernel.Boxes.Estimate

/-!
# Lemma 7: lattice points in boxes
-/

@[expose] public section

namespace QuaternionKernel.Boxes

open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Module MeasureTheory Finset
open scoped nonZeroDivisors

set_option linter.style.openClassical false
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

/-- Multiplication by `g` carries the ideal `I` onto the ideal `J`. -/
structure Carries (g : K) (I J : Ideal (𝓞 K)) : Prop where
  ne_zero : g ≠ 0
  fwd : ∀ a ∈ I, ∃ c ∈ J, algebraMap (𝓞 K) K c = g * algebraMap (𝓞 K) K a
  bwd : ∀ c ∈ J, ∃ a ∈ I, algebraMap (𝓞 K) K c = g * algebraMap (𝓞 K) K a
  norm_eq : anorm K g * Ideal.absNorm I = Ideal.absNorm J

theorem carries_of_mul_eq {I J : Ideal (𝓞 K)} {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : Ideal.span {x} * I = Ideal.span {y} * J) : Carries ((x : K) / y) I J := by
  have hx' : (x : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hx
  have hy' : (y : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hy
  refine ⟨div_ne_zero hx' hy', fun a ha => ?_, fun c hc => ?_, ?_⟩
  · have : x * a ∈ Ideal.span {y} * J := h ▸ Ideal.mem_span_singleton_mul.mpr ⟨a, ha, rfl⟩
    obtain ⟨c, hc, e⟩ := Ideal.mem_span_singleton_mul.mp this
    refine ⟨c, hc, ?_⟩
    have e' : (y : K) * c = x * a := by exact_mod_cast congrArg (fun t : 𝓞 K => (t : K)) e
    field_simp; linear_combination e'
  · have : y * c ∈ Ideal.span {x} * I := h ▸ Ideal.mem_span_singleton_mul.mpr ⟨c, hc, rfl⟩
    obtain ⟨a, ha, e⟩ := Ideal.mem_span_singleton_mul.mp this
    refine ⟨a, ha, ?_⟩
    have e' : (x : K) * a = y * c := by exact_mod_cast congrArg (fun t : 𝓞 K => (t : K)) e
    field_simp; linear_combination -e'
  · have e := congrArg (fun t => (Ideal.absNorm t : ℝ)) h
    simp only [map_mul, Nat.cast_mul] at e
    have hy0 : anorm K y ≠ 0 := (anorm_pos hy').ne'
    have : anorm K ((x : K) / y) = anorm K x / anorm K y := by
      rw [eq_div_iff hy0, ← anorm_mul, div_mul_cancel₀ _ hy']
    rw [this, div_mul_eq_mul_div, div_eq_iff hy0, anorm_coe, anorm_coe, e, mul_comm]

theorem Carries.unit_mul {g : K} {I J : Ideal (𝓞 K)} (h : Carries g I J) (u : (𝓞 K)ˣ) :
    Carries ((u : K) * g) I J := by
  refine ⟨mul_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero) h.ne_zero,
    fun a ha => ?_, fun c hc => ?_, by rw [anorm_mul, anorm_unit, one_mul, h.norm_eq]⟩
  · obtain ⟨c, hc, e⟩ := h.fwd a ha
    exact ⟨u * c, J.mul_mem_left _ hc, by rw [map_mul, e, mul_assoc]⟩
  · obtain ⟨a, ha, e⟩ := h.bwd (↑u⁻¹ * c) (J.mul_mem_left _ hc)
    refine ⟨a, ha, ?_⟩
    rw [mul_assoc, ← e, ← map_mul, Units.mul_inv_cancel_left]

theorem mem_span_idealBasis {J : (Ideal (𝓞 K))⁰} {l : mixedSpace K} :
    l ∈ Submodule.span ℤ (Set.range (fractionalIdealLatticeBasis K (FractionalIdeal.mk0 K J))) ↔
      ∃ c ∈ (J : Ideal (𝓞 K)), mixedEmbedding K c = l := by
  rw [mem_span_fractionalIdealLatticeBasis]
  constructor
  · rintro ⟨_, hc0, rfl⟩
    obtain ⟨c, hc, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hc0
    exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, FractionalIdeal.mem_coeIdeal_of_mem _ hc, rfl⟩

theorem covol_idealBasis (J : (Ideal (𝓞 K))⁰) :
    (volume (ZSpan.fundamentalDomain
      (fractionalIdealLatticeBasis K (FractionalIdeal.mk0 K J)))).toReal =
      Ideal.absNorm (J : Ideal (𝓞 K)) * covol K := by
  rw [volume_fundamentalDomain_fractionalIdealLatticeBasis, ENNReal.toReal_mul, covol]
  congr 1
  change (ENNReal.ofReal (FractionalIdeal.absNorm ((J : Ideal (𝓞 K)) :
    FractionalIdeal (𝓞 K)⁰ K))).toReal = _
  rw [FractionalIdeal.coeIdeal_absNorm]; simp

omit [NumberField K] in
theorem normAtPlace_carry (g : K) (z z₀ : 𝓞 K) (o : mixedSpace K) (w : InfinitePlace K) :
    normAtPlace w (mixedEmbedding K (g * ((z - z₀ : 𝓞 K) : K)) -
      mixedEmbedding K g * (o - mixedEmbedding K z₀)) =
      w g * normAtPlace w (mixedEmbedding K z - o) := by
  rw [← normAtPlace_apply w g, ← map_mul]
  congr 1
  rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_sub, map_mul, map_sub]
  ring

/-- The count for all ideals in the class of a fixed ideal `J`. -/
theorem exists_count_of_carries (J : (Ideal (𝓞 K))⁰) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (g : K) (B : Box K) (I : Ideal (𝓞 K)) (z₀ : 𝓞 K), I ≠ ⊥ →
      Carries g I J → |((B.pts I z₀).card : ℝ) - B.size I| ≤
        E * (B.size I ^ (1 - 1 / (finrank ℚ K : ℝ)) + 1) := by
  obtain ⟨C, hC, hbal⟩ := exists_unit_balance_family K
  obtain ⟨E, hE, hcount⟩ := exists_fixed_lattice_count
    (fractionalIdealLatticeBasis K (FractionalIdeal.mk0 K J)) (zero_le_one.trans hC)
  refine ⟨E, hE, fun g₀ B I z₀ hI h₀ => ?_⟩
  obtain ⟨u, hu⟩ := hbal (fun w => w g₀ * B.radius w)
    fun w => mul_pos (pos_iff.mpr h₀.ne_zero) (B.radius_pos w)
  have h := h₀.unit_mul u
  set g : K := (u : K) * g₀
  have hprod : ∀ g : K, ∏ w : InfinitePlace K, (w g * B.radius w) ^ mult w = anorm K g * B.vol :=
    fun g => by simp only [mul_pow, prod_mul_distrib, ← anorm_eq_prod, Box.vol]
  set f : 𝓞 K → mixedSpace K := fun z => mixedEmbedding K (g * ((z - z₀ : 𝓞 K) : K))
  have hf : Function.Injective f := fun a b e => by
    have := mul_left_cancel₀ h.ne_zero (mixedEmbedding_injective K e)
    simpa using RingOfIntegers.coe_injective this
  have hmem : ∀ z : 𝓞 K, f z ∈ closedBox (mixedEmbedding K g * (B.center - mixedEmbedding K z₀))
      (fun w => w g * B.radius w) ↔ B.Mem z := fun z => by
    rw [mem_closedBox]
    refine forall_congr' fun w => ?_
    simp only [f]
    rw [normAtPlace_carry, mul_le_mul_iff_right₀ (pos_iff.mpr h.ne_zero)]
  have key := hcount (mixedEmbedding K g * (B.center - mixedEmbedding K z₀))
    (fun w => w g * B.radius w) ((B.pts I z₀).image f)
    (fun w => mul_pos (pos_iff.mpr h.ne_zero) (B.radius_pos w))
    (fun w => by
      have := (hu w).2
      simp only [hprod] at this ⊢
      rw [anorm_mul, anorm_unit, one_mul]
      simpa only [g, map_mul, mul_assoc] using this)
    (fun l => by
      rw [mem_image, mem_span_idealBasis]
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨hz1, hz2⟩ := Box.mem_pts.mp hz
        obtain ⟨c, hc, e⟩ := h.fwd _ hz1
        exact ⟨⟨c, hc, congrArg (mixedEmbedding K) e⟩, (hmem z).mpr hz2⟩
      · rintro ⟨⟨c, hc, rfl⟩, hl⟩
        obtain ⟨a, ha, e⟩ := h.bwd c hc
        have : f (a + z₀) = mixedEmbedding K c := by simp only [f, add_sub_cancel_right]; exact congrArg (mixedEmbedding K) e.symm
        rw [← this] at hl ⊢
        exact ⟨a + z₀, Box.mem_pts.mpr ⟨by simpa using ha, (hmem _).mp hl⟩, rfl⟩)
  rw [card_image_of_injective _ hf, covol_idealBasis, hprod] at key
  have hI0 : (Ideal.absNorm I : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hI)
  have hg0 : anorm K g ≠ 0 := (anorm_pos h.ne_zero).ne'
  have : (convexBodyLTFactor K : ℝ) / (Ideal.absNorm (J : Ideal (𝓞 K)) * covol K) *
      (anorm K g * B.vol) = B.size I := by
    rw [← h.norm_eq, Box.size, sizeConst]
    field_simp
  rwa [this] at key

variable (K)

/-- **Lemma 7.** The number of points of a coset of a nonzero ideal `I` in a box differs from
the size `Y` of the box by `O(Y^(1 - 1/d) + 1)`. -/
theorem exists_abs_card_pts_sub_size_le :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (B : Box K) (I : Ideal (𝓞 K)) (z₀ : 𝓞 K), I ≠ ⊥ →
      |((B.pts I z₀).card : ℝ) - B.size I| ≤
        E * (B.size I ^ (1 - 1 / (finrank ℚ K : ℝ)) + 1) := by
  choose E hE hc using fun c : ClassGroup (𝓞 K) => exists_count_of_carries (classRep K c)
  refine ⟨∑ c, E c, sum_nonneg fun c _ => hE c, fun B I z₀ hI => ?_⟩
  let I' : (Ideal (𝓞 K))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp (mk0_classRep (ClassGroup.mk0 I')).symm
  refine (hc _ _ B I z₀ hI (carries_of_mul_eq hx hy hxy)).trans ?_
  have := B.size_nonneg I
  exact mul_le_mul_of_nonneg_right (single_le_sum (fun c _ => hE c) (mem_univ _)) (by positivity)

end QuaternionKernel.Boxes
