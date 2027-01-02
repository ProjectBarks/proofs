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

public import ThinPart.LieArith.ClassNumber
public import ThinPart.LieArith.Geom

@[expose] public section

set_option linter.all false

/-!
# A uniform upper bound for class number times regulator

For every `ε > 0` there is `C` such that every number field `K` of degree `n` satisfies
`h_K R_K ≤ C ^ n |d_K| ^ (1/2 + ε)`.

The proof is elementary. Let `M = 2^(n+1) √|d_K|` and fix an integral ideal `J`. For every
choice of weighted logarithms `Y_w` with `∑ Y_w = log (M N J)` Minkowski's theorem gives
`β ∈ J \ {0}` with `m_w log |β|_w ≤ Y_w`. Writing `(β) = I J`, the differences are nonnegative
and add up to `log (M / N I)`. Hence the logarithmic space is covered by the translates, under
the unit lattice, of simplices indexed by the ideals `I` of norm at most `M` in the class of
`J⁻¹`.
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open NumberField NumberField.InfinitePlace NumberField.Units
  NumberField.Units.dirichletUnitTheorem Module Finset Real MeasureTheory Set
open scoped nonZeroDivisors ENNReal Pointwise

noncomputable section

/-! ### Covering a fundamental domain -/

/-- If the translates of finitely many sets cover space, the covolume is at most the sum of
their volumes. -/
theorem covolume_le_of_cover {ι κ : Type*} [Fintype ι] (L : Submodule ℤ (ι → ℝ))
    [DiscreteTopology L] [IsZLattice ℝ L] (A : Finset κ) (S : κ → Set (ι → ℝ))
    (b : κ → ℝ) (hb : ∀ k ∈ A, 0 ≤ b k) (hS : ∀ k ∈ A, volume (S k) ≤ ENNReal.ofReal (b k))
    (hcov : ∀ y, ∃ k ∈ A, ∃ l ∈ L, y - l ∈ S k) :
    ZLattice.covolume L ≤ ∑ k ∈ A, b k := by
  have : MeasurableVAdd L (ι → ℝ) := inferInstanceAs (MeasurableVAdd L.toAddSubgroup (ι → ℝ))
  have : VAddInvariantMeasure L (ι → ℝ) volume :=
    inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (ι → ℝ) volume)
  have hF := ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ L) volume
  set F := ZSpan.fundamentalDomain ((Free.chooseBasis ℤ L).ofZLatticeBasis ℝ)
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hF]
  have h0 : 0 ≤ ∑ k ∈ A, b k := sum_nonneg hb
  refine ENNReal.toReal_le_of_le_ofReal h0 ?_
  rw [ENNReal.ofReal_sum_of_nonneg hb]
  calc volume F ≤ volume (⋃ k ∈ A, ⋃ l : L, (l +ᵥ S k) ∩ F) := by
        refine measure_mono fun y hy => ?_
        obtain ⟨k, hk, l, hl, hyl⟩ := hcov y
        simp only [mem_iUnion]
        exact ⟨k, hk, ⟨l, hl⟩, ⟨y - l, hyl, by simp [Submodule.vadd_def]⟩, hy⟩
    _ ≤ ∑ k ∈ A, volume (⋃ l : L, (l +ᵥ S k) ∩ F) := measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ A, ENNReal.ofReal (b k) := sum_le_sum fun k hk => by
        refine (measure_iUnion_le _).trans ?_
        rw [← hF.measure_eq_tsum]
        exact hS k hk

/-! ### Volume of a simplex -/

/-- The simplex `{y | c ≤ y ∧ ∑ (y i - c i) ≤ a}`. -/
def simplex {ι : Type*} [Fintype ι] (c : ι → ℝ) (a : ℝ) : Set (ι → ℝ) :=
  {y | (∀ i, c i ≤ y i) ∧ ∑ i, (y i - c i) ≤ a}

theorem volume_simplex_le {ι : Type*} [Fintype ι] {ε : ℝ} (hε : 0 < ε) (c : ι → ℝ) (a : ℝ) :
    volume (simplex c a) ≤ ENNReal.ofReal (exp (ε * a) * (1 / (1 - exp (-ε))) ^ Fintype.card ι) := by
  classical
  -- cover by unit cubes
  let N := ⌊a⌋₊ + 1
  let Q : Finset (ι → ℕ) :=
    (Fintype.piFinset fun _ : ι => range N).filter fun k => ((∑ i, k i : ℕ) : ℝ) ≤ a
  let cube : (ι → ℕ) → Set (ι → ℝ) := fun k =>
    Icc (fun i => c i + k i) (fun i => c i + k i + 1)
  have hsub : simplex c a ⊆ ⋃ k ∈ Q, cube k := by
    rintro y ⟨hy, hsum⟩
    have hnn : ∀ i, 0 ≤ y i - c i := fun i => sub_nonneg.2 (hy i)
    have hle : ((∑ i, ⌊y i - c i⌋₊ : ℕ) : ℝ) ≤ a := by
      push_cast
      exact (sum_le_sum fun i _ => Nat.floor_le (hnn i)).trans hsum
    simp only [mem_iUnion]
    refine ⟨fun i => ⌊y i - c i⌋₊, mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, hle⟩,
      fun i => ?_, fun i => ?_⟩
    · rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.floor_mono ((single_le_sum (f := fun i => y i - c i) (fun i _ => hnn i)
        (mem_univ i)).trans hsum)
    · have := Nat.floor_le (hnn i); simp only; linarith
    · have := Nat.lt_floor_add_one (y i - c i); simp only; linarith
  have hcube : ∀ k, volume (cube k) = 1 := fun k => by
    simp [cube, Real.volume_Icc_pi]
  have hq0 : 0 ≤ exp (-ε) := (exp_pos _).le
  have hq1 : exp (-ε) < 1 := exp_lt_one_iff.2 (by linarith)
  have hgeom : ∑ j ∈ range N, exp (-ε) ^ j ≤ 1 / (1 - exp (-ε)) := by
    rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
    linarith [pow_nonneg hq0 N]
  have hcard : (Q.card : ℝ) ≤ exp (ε * a) * (1 / (1 - exp (-ε))) ^ Fintype.card ι := by
    calc (Q.card : ℝ) = ∑ _k ∈ Q, (1 : ℝ) := by simp
      _ ≤ ∑ k ∈ Q, exp (ε * a) * ∏ i, exp (-ε) ^ k i := sum_le_sum fun k hk => by
          rw [prod_pow_eq_pow_sum, ← exp_nat_mul, ← exp_add, one_le_exp_iff]
          have := (mem_filter.1 hk).2
          nlinarith
      _ ≤ ∑ k ∈ Fintype.piFinset fun _ : ι => range N, exp (ε * a) * ∏ i, exp (-ε) ^ k i :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = exp (ε * a) * (∑ j ∈ range N, exp (-ε) ^ j) ^ Fintype.card ι := by
          rw [← mul_sum, ← prod_univ_sum (fun _ : ι => range N) fun _ j => exp (-ε) ^ j]
          simp
      _ ≤ _ := by gcongr
  calc volume (simplex c a) ≤ volume (⋃ k ∈ Q, cube k) := measure_mono hsub
    _ ≤ ∑ k ∈ Q, volume (cube k) := measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal Q.card := by simp [hcube]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hcard

/-! ### Covering the logarithmic space -/

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical

/-- The weighted logarithm `m_w log |x|_w`. -/
def lg (w : InfinitePlace K) (x : 𝓞 K) : ℝ := mult w * log (ab w x)

theorem lg_mul (w : InfinitePlace K) {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) :
    lg w (x * y) = lg w x + lg w y := by
  rw [lg, lg, lg, ab_mul, log_mul (ab_pos w hx).ne' (ab_pos w hy).ne', mul_add]

/-- Extend a point of the logarithmic space to all places with prescribed sum `T`. -/
def ext' (T : ℝ) (y : logSpace K) (w : InfinitePlace K) : ℝ :=
  if h : w = w₀ then T - ∑ i, y i else y ⟨w, h⟩

theorem ext'_coe (T : ℝ) (y : logSpace K) (i : {w : InfinitePlace K // w ≠ w₀}) :
    ext' T y i = y i := dif_neg i.2

theorem ext'_w₀ (T : ℝ) (y : logSpace K) : ext' T y w₀ = T - ∑ i, y i := dif_pos rfl

theorem sum_ext' (T : ℝ) (y : logSpace K) : ∑ w, ext' T y w = T := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, ext'_w₀]
  simp only [ext'_coe]; ring

/-- The threshold `2 ^ (n+1) √|d_K|`. -/
def thr (K : Type*) [Field K] [NumberField K] : ℝ := 2 ^ (finrank ℚ K + 1) * √(dsc K)

theorem thr_pos : 0 < thr K := by
  have := dsc_pos (K := K); unfold thr; positivity

theorem norm_pos' (I : (Ideal (𝓞 K))⁰) : (0 : ℝ) < Ideal.absNorm (I : Ideal (𝓞 K)) :=
  Nat.cast_pos.2 (Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (nonZeroDivisors.coe_ne_zero I)))

/-- Minkowski's theorem in logarithmic coordinates. -/
theorem exists_lg_le (J : (Ideal (𝓞 K))⁰) (y : logSpace K) :
    ∃ (I : (Ideal (𝓞 K))⁰) (β : 𝓞 K), β ≠ 0 ∧ ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹ ∧
      (I : Ideal (𝓞 K)) * J = Ideal.span {β} ∧
      ∀ w, lg w β ≤ ext' (log (thr K) + log (Ideal.absNorm (J : Ideal (𝓞 K)))) y w := by
  set T := log (thr K) + log (Ideal.absNorm (J : Ideal (𝓞 K)))
  have hm : ∀ w : InfinitePlace K, (mult w : ℝ) ≠ 0 := fun w =>
    Nat.cast_ne_zero.2 mult_pos.ne'
  have hprod : ∏ w, exp (ext' T y w / mult w) ^ mult w =
      thr K * Ideal.absNorm (J : Ideal (𝓞 K)) := by
    simp only [← exp_nat_mul, mul_div_cancel₀ _ (hm _)]
    rw [← exp_sum, sum_ext', exp_add, exp_log thr_pos, exp_log (norm_pos' J)]
  have hlt : 2 ^ finrank ℚ K * Ideal.absNorm (J : Ideal (𝓞 K)) * √(dsc K) <
      ∏ w, exp (ext' T y w / mult w) ^ mult w := by
    rw [hprod, thr, pow_succ]
    have h1 := norm_pos' J
    have h2 : 0 < 2 ^ finrank ℚ K * (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) * √(dsc K) := by
      have := dsc_pos (K := K); positivity
    nlinarith
  obtain ⟨β, hβ, hβ0, hle⟩ := exists_short J _ (fun w => (exp_pos _).le) hlt
  obtain ⟨I₀, hI⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hβ)
  have hI0 : I₀ ≠ 0 := by
    rintro rfl
    rw [mul_zero, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] at hI
    exact hβ0 hI
  let I : (Ideal (𝓞 K))⁰ := ⟨I₀, mem_nonZeroDivisors_iff_ne_zero.mpr hI0⟩
  have hIJ : (I : Ideal (𝓞 K)) * J = Ideal.span {β} := by rw [mul_comm, ← hI]
  refine ⟨I, β, hβ0, ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨β, hβ0, hIJ⟩, hIJ, fun w => ?_⟩
  have := log_le_log (ab_pos w hβ0) (hle w).le
  rw [log_exp, le_div_iff₀ (Nat.cast_pos.2 mult_pos), mul_comm] at this
  exact this

theorem log_nm_of_mul {I J : (Ideal (𝓞 K))⁰} {β : 𝓞 K}
    (h : (I : Ideal (𝓞 K)) * J = Ideal.span {β}) :
    log (nm β) = log (Ideal.absNorm (I : Ideal (𝓞 K))) +
      log (Ideal.absNorm (J : Ideal (𝓞 K))) := by
  rw [nm, ← h, map_mul, Nat.cast_mul, log_mul (norm_pos' I).ne' (norm_pos' J).ne']

/-- The factor per coordinate in the volume bound. -/
def cubeFactor (s : ℝ) : ℝ := 1 / (1 - exp (-s))

theorem one_le_cubeFactor {s : ℝ} (hs : 0 < s) : 1 ≤ cubeFactor s := by
  have h1 : exp (-s) < 1 := exp_lt_one_iff.2 (by linarith)
  rw [cubeFactor, one_le_div (by linarith)]
  linarith [exp_pos (-s)]

variable (K) in
/-- The nonzero ideals of norm at most `thr K`. -/
def smallIdeals : Finset (Ideal (𝓞 K))⁰ :=
  ((Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) ⌊thr K⌋₊).preimage
    (f := fun I : (Ideal (𝓞 K))⁰ => (I : Ideal (𝓞 K))) Subtype.val_injective.injOn).toFinset

theorem mem_smallIdeals {I : (Ideal (𝓞 K))⁰}
    (h : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ thr K) : I ∈ smallIdeals K := by
  simp only [smallIdeals, Set.Finite.mem_toFinset]
  exact Nat.le_floor h

/-- The regulator is bounded by a weighted sum over the small ideals in any one class. -/
theorem regulator_le_class {s : ℝ} (hs : 0 < s) (C : ClassGroup (𝓞 K)) :
    regulator K ≤ ∑ I ∈ (smallIdeals K).filter (fun I => ClassGroup.mk0 I = C),
      cubeFactor s ^ finrank ℚ K * thr K ^ s * wt s (I : Ideal (𝓞 K)) := by
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  set A := (smallIdeals K).filter (fun I => ClassGroup.mk0 I = C)
  have hgen : ∀ I : (Ideal (𝓞 K))⁰, ∃ γ : 𝓞 K,
      ClassGroup.mk0 I = C → γ ≠ 0 ∧ (I : Ideal (𝓞 K)) * J = Ideal.span {γ} := fun I => by
    by_cases h : ClassGroup.mk0 I = C
    · obtain ⟨γ, hγ⟩ := (ClassGroup.mk0_eq_mk0_inv_iff (I := I) (J := J)).mp (by rw [hJ, inv_inv, h])
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose γ hγ using hgen
  let a : (Ideal (𝓞 K))⁰ → ℝ := fun I => log (thr K) - log (Ideal.absNorm (I : Ideal (𝓞 K)))
  let c : (Ideal (𝓞 K))⁰ → logSpace K := fun I i => lg i (γ I)
  have hG := one_le_cubeFactor hs
  have hT := thr_pos (K := K)
  refine covolume_le_of_cover (unitLattice K) A (fun I => simplex (c I) (a I)) _
    (fun I _ => by have := wt_nonneg s (I : Ideal (𝓞 K)); positivity) (fun I _ => ?_)
    (fun y => ?_)
  · refine (volume_simplex_le hs _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    have e : exp (s * a I) = thr K ^ s * wt s (I : Ideal (𝓞 K)) := by
      simp only [a]
      rw [mul_sub, exp_sub, mul_comm s, mul_comm s, ← rpow_def_of_pos hT,
        ← rpow_def_of_pos (norm_pos' I), div_eq_mul_inv, wt]
    rw [e, mul_comm, mul_assoc]
    have := wt_nonneg s (I : Ideal (𝓞 K))
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hG ((Fintype.card_subtype_le _).trans card_place_le)) (by positivity)
  · obtain ⟨I, β, hβ0, hIC, hIJ, hle⟩ := exists_lg_le J y
    rw [hJ, inv_inv] at hIC
    set T := log (thr K) + log (Ideal.absNorm (J : Ideal (𝓞 K)))
    have hsum : ∑ w, lg w β = log (nm β) := (log_nm hβ0).symm
    have hnm := log_nm_of_mul hIJ
    have ha : T - log (nm β) = a I := by simp only [T, a]; rw [hnm]; ring
    have ha0 : 0 ≤ a I := by
      rw [← ha, ← sum_ext' T y, ← hsum]
      exact sub_nonneg.2 (sum_le_sum fun w _ => hle w)
    have hIA : I ∈ A := mem_filter.2 ⟨mem_smallIdeals
      ((log_le_log_iff (norm_pos' I) hT).1 (sub_nonneg.1 ha0)), hIC⟩
    obtain ⟨hγ0, hγI⟩ := hγ I hIC
    obtain ⟨u, rfl⟩ := Ideal.span_singleton_eq_span_singleton.1 (hγI.symm.trans hIJ)
    refine ⟨I, hIA, logEmbedding K (Additive.ofMul u), ⟨_, trivial, rfl⟩, ?_⟩
    have hd : ∀ i, (y - logEmbedding K (Additive.ofMul u)) i - c I i = y i - lg i.1 (γ I * (u : 𝓞 K)) :=
      fun i => by
        rw [lg_mul _ hγ0 u.ne_zero]
        change y i - lg i.1 (u : 𝓞 K) - lg i.1 (γ I) = _
        ring
    refine ⟨fun i => ?_, ?_⟩
    · rw [← sub_nonneg, hd, sub_nonneg, ← ext'_coe T y i]
      exact hle i
    · simp only [hd]
      rw [sum_sub_distrib, ← ha]
      have h0 := hle w₀
      rw [ext'_w₀] at h0
      rw [← hsum, Fintype.sum_eq_add_sum_subtype_ne _ w₀]
      linarith

theorem classNumber_mul_regulator_le_sum {s : ℝ} (hs : 0 < s) :
    (classNumber K : ℝ) * regulator K ≤
      cubeFactor s ^ finrank ℚ K * thr K ^ s *
        ∑ I ∈ smallIdeals K, wt s (I : Ideal (𝓞 K)) := by
  rw [mul_sum, ← sum_fiberwise (smallIdeals K) (fun I => ClassGroup.mk0 I)]
  calc (classNumber K : ℝ) * regulator K = ∑ _C : ClassGroup (𝓞 K), regulator K := by
        simp [classNumber]
    _ ≤ _ := sum_le_sum fun C _ => regulator_le_class hs C

/-- **Upper bound for class number times regulator, uniform in the degree.** -/
theorem classNumber_mul_regulator_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type*) [Field K] [NumberField K],
      (classNumber K : ℝ) * regulator K ≤ C ^ finrank ℚ K * |(discr K : ℝ)| ^ (1 / 2 + ε) := by
  set s : ℝ := 1 + 2 * ε
  have hs : 1 < s := by simp only [s]; linarith
  have hs0 : 0 < s := by linarith
  have hG := one_le_cubeFactor hs0
  have h4 : (1 : ℝ) ≤ 4 ^ s := one_le_rpow (by norm_num) hs0.le
  refine ⟨cubeFactor s * 4 ^ s * exp (2 * rzeta s), by positivity, fun K _ _ => ?_⟩
  have hT := thr_pos (K := K)
  have hD := dsc_pos (K := K)
  refine (classNumber_mul_regulator_le_sum hs0).trans ?_
  have hsum : ∑ I ∈ smallIdeals K, wt s (I : Ideal (𝓞 K)) ≤
      exp (2 * rzeta s) ^ finrank ℚ K := by
    rw [← sum_image (f := wt s) (g := fun I : (Ideal (𝓞 K))⁰ => (I : Ideal (𝓞 K)))
      Subtype.val_injective.injOn]
    refine sum_wt_le hs _ fun I hI => ?_
    obtain ⟨J, -, rfl⟩ := mem_image.1 hI
    exact nonZeroDivisors.coe_ne_zero J
  have hthr : thr K ^ s ≤ (4 ^ s) ^ finrank ℚ K * |(discr K : ℝ)| ^ (1 / 2 + ε) := by
    rw [thr, mul_rpow (by positivity) (sqrt_nonneg _), sqrt_eq_rpow, ← rpow_mul hD.le]
    have e1 : 1 / 2 * s = 1 / 2 + ε := by simp only [s]; ring
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hD.le _)
    rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 4), mul_comm s, rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4)]
    have hle4 : (2 : ℝ) ^ (finrank ℚ K + 1) ≤ 4 ^ finrank ℚ K := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ one_le_two (by have := finrank_pos (R := ℚ) (M := K); omega)
    exact rpow_le_rpow (by positivity) hle4 hs0.le
  calc _ ≤ cubeFactor s ^ finrank ℚ K *
        ((4 ^ s) ^ finrank ℚ K * |(discr K : ℝ)| ^ (1 / 2 + ε)) *
        exp (2 * rzeta s) ^ finrank ℚ K :=
        mul_le_mul (mul_le_mul_of_nonneg_left hthr (by positivity)) hsum
          (sum_nonneg fun _ _ => wt_nonneg _ _) (by positivity)
    _ = _ := by rw [mul_pow, mul_pow]; ring

end

end LieArith
