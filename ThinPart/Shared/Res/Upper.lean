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

import all Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
import all Mathlib.Algebra.Homology.Factorizations.CM5a
import all Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.FunLike
import all Mathlib.Algebra.QuadraticAlgebra.Discriminant
import all Mathlib.Algebra.Ring.FunLike
import all Mathlib.Algebra.Ring.InjSurj
import all Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import all Mathlib.AlgebraicTopology.SimplexCategory.Truncated
import all Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import all Mathlib.Analysis.Calculus.FDeriv.Defs
import all Mathlib.Analysis.Complex.Exponential
import all Mathlib.Analysis.Normed.Algebra.Exponential
import all Mathlib.Analysis.Normed.Algebra.Logarithm
import all Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.CategoryTheory.Abelian.FreydMitchell
import all Mathlib.CategoryTheory.Abelian.Preradical.Basic
import all Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import all Mathlib.CategoryTheory.Presentable.Comma
import all Mathlib.Combinatorics.Enumerative.Bell
import all Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import all Mathlib.Computability.AkraBazzi.SumTransform
import all Mathlib.Condensed.Light.Sequence
import all Mathlib.Control.Functor.Multivariate
import all Mathlib.Data.Vector.Basic
import all Mathlib.FieldTheory.RatFunc.Luroth
import all Mathlib.Lean.GoalsLocation
import all Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import all Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import all Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import all Mathlib.MeasureTheory.VectorMeasure.Variation.Semivariation
import all Mathlib.NumberTheory.Chebyshev
import all Mathlib.NumberTheory.FLT.Three
import all Mathlib.NumberTheory.LSeries.WienerIkehara
import all Mathlib.NumberTheory.NumberField.Discriminant.Defs
import all Mathlib.NumberTheory.Padics.PadicNumbers
import all Mathlib.Order.Types.Arithmetic
import all Mathlib.Order.Types.Defs
import all Mathlib.RingTheory.ClassGroup.Basic
import all Mathlib.RingTheory.Flat.Rank
import all Mathlib.SetTheory.Ordinal.Basic
import all Mathlib.SetTheory.Ordinal.Exponential
import all Mathlib.SetTheory.Ordinal.Notation
import all Mathlib.Topology.Defs.Filter
import all TauCeti.Analysis.Complex.CanonicalFactor
public import ThinPart.Shared.Res.Growth
public import ThinPart.Shared.Res.Abel

@[expose] public section

set_option linter.all false

/-!
# An upper bound for `ζ(1+u)`

`log ζ(1+u) ≤ log (1/u) + v log |disc K| + C [K:ℚ]` for `0 < u ≤ v ≤ 1`, with `C` depending
only on `v`.
-/

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 400000

noncomputable section

namespace Shared.Res

open MeasureTheory Set Real Filter Topology Module NumberField NumberField.mixedEmbedding
  NumberField.InfinitePlace Shared.Zf
open scoped Classical ENNReal

variable {K : Type} [Field K] [NumberField K] {u v : ℝ}

/-! ### Theta series -/

theorem gaussian_smul (t : ℝ) (x : mixedSpace K) :
    gaussian (t • x) = exp (-π * (t ^ 2 * ∑ w, normAtPlace w x ^ 2)) := by
  simp only [gaussian, normAtPlace_smul, mul_pow, sq_abs, Finset.mul_sum]

theorem gaussian_smul_toMixed (t : ℝ) (v : euclidean.mixedSpace K) :
    gaussian (t • euclidean.toMixed K v) = bell t v := by
  rw [gaussian_smul, sum_normAtPlace_sq, bell]; ring_nf

/-- The excess of a theta series over the density does not decrease under dilation. -/
theorem mul_theta_le {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) {x : mixedSpace K}
    (hx : mixedEmbedding.norm x ≠ 0) {t : ℝ} (ht : 1 ≤ t) :
    theta J x ≤ t ^ finrank ℚ K * theta J (t • x) := by
  have ht0 : 0 < t := by linarith
  obtain ⟨L, _, _, e, he, -⟩ := exists_lattice hJ hx
  have hc := ZLattice.covolume_pos L volume
  have key : ∀ t : ℝ, 0 < t → t ^ finrank ℚ K * ZLattice.covolume L * theta J (t • x) =
      ∑' w : dualLattice L, bell t⁻¹ (w : euclidean.mixedSpace K) := fun t ht => by
    rw [tsum_bell_dualLattice L ht, euclidean.finrank]
    simp only [theta, mul_smul_comm, he, gaussian_smul_toMixed]
    rw [e.tsum_eq fun v => bell t v.1]
  have h1 := key 1 one_pos
  rw [one_smul, one_pow, one_mul] at h1
  refine le_of_mul_le_mul_left ?_ hc
  rw [h1, mul_left_comm, ← mul_assoc, key t ht0]
  refine (summable_bell _ (by positivity)).tsum_le_tsum (fun w => ?_)
    (summable_bell _ (by positivity))
  unfold bell
  gcongr

theorem lintegral_cone_smul {t : ℝ} (ht : 0 < t) (ht2 : t ^ finrank ℚ K = 2)
    {f : mixedSpace K → ℝ≥0∞} (hf : Measurable f) :
    2 * ∫⁻ x in fundamentalCone K, f (t • x) = ∫⁻ x in fundamentalCone K, f x := by
  have hm : Measurable fun x : mixedSpace K => t • x := measurable_const_smul t
  have hpre : (fun x : mixedSpace K => t • x) ⁻¹' fundamentalCone K = fundamentalCone K :=
    Set.ext fun x => fundamentalCone.smul_mem_iff_mem ht.ne'
  have := setLIntegral_map (μ := volume) (measurableSet_fundamentalCone K) hf hm
  rw [hpre, Measure.map_addHaar_smul _ ht.ne', mixedEmbedding.finrank, ht2,
    abs_of_pos (by norm_num), Measure.restrict_smul, lintegral_smul_measure] at this
  rw [← this, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two]
  norm_num

theorem mel_eq (C : ClassGroup (𝓞 K)) (hu : 0 < u) :
    ENNReal.ofReal (integerCovolume K * (idealOfClass C).absNorm) *
      mel (volume.restrict (fundamentalCone K))
        (fun x => integerCovolume K * (idealOfClass C).absNorm * mixedEmbedding.norm x)
        (theta (idealOfClass C)) u = .ofReal (heckeIntegral C (1 + u)) := by
  set a := integerCovolume K * (idealOfClass C).absNorm
  have pos : 0 < a := mul_pos (integerCovolume_pos K) (absNorm_idealOfClass_pos C)
  have hσ : 1 < 1 + u := by linarith
  have h1 := ofReal_integral_eq_lintegral_ofReal (integrableOn_theta C hσ)
    (theta_mellin_nonneg (idealOfClass_ne_bot C))
  rw [add_sub_cancel_left] at h1
  rw [heckeIntegral, add_sub_cancel_left, ENNReal.ofReal_mul (rpow_nonneg pos.le _), h1, mel, li,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul pos.le, ← ENNReal.ofReal_mul (rpow_nonneg pos.le _),
    mul_rpow pos.le (mixedEmbedding.norm_nonneg x), rpow_add pos, rpow_one]
  congr 1; ring

theorem heckeIntegral_nonneg (C : ClassGroup (𝓞 K)) (σ : ℝ) : 0 ≤ heckeIntegral C σ :=
  mul_nonneg (rpow_nonneg (mul_pos (integerCovolume_pos K) (absNorm_idealOfClass_pos C)).le _)
    (integral_nonneg_of_ae (theta_mellin_nonneg (idealOfClass_ne_bot C)))

theorem heckeIntegral_le (C : ClassGroup (𝓞 K)) (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) :
    heckeIntegral C (1 + u) ≤ 54 / u * heckeIntegral C (1 + v) := by
  set a := integerCovolume K * (idealOfClass C).absNorm with ha
  have pos : 0 < a := mul_pos (integerCovolume_pos K) (absNorm_idealOfClass_pos C)
  obtain ⟨κ, hκ, uniform⟩ := exists_volume_cone_le K
  have hJ := idealOfClass_ne_bot C
  obtain ⟨t, ht, ht2⟩ : ∃ t : ℝ, 1 ≤ t ∧ t ^ finrank ℚ K = 2 :=
    ⟨(2 : ℝ) ^ (finrank ℚ K : ℝ)⁻¹, one_le_rpow one_le_two (by positivity),
      rpow_inv_natCast_pow zero_le_two finrank_pos.ne'⟩
  have ht0 : 0 < t := by linarith
  have hn : ∀ x : mixedSpace K, mixedEmbedding.norm (t • x) = 2 * mixedEmbedding.norm x :=
    fun x => by rw [mixedEmbedding.norm_smul, abs_of_pos ht0, ht2]
  have H : Th (volume.restrict (fundamentalCone K)) (fun x => a * mixedEmbedding.norm x)
      (theta (idealOfClass C)) (κ / a) (fun x => t • x) :=
    { my := by fun_prop
      mθ := measurable_theta _
      mT := measurable_const_smul t
      hκ := div_pos hκ pos
      uniform := fun s => by simp only [← le_div_iff₀' pos, uniform, mul_comm_div]
      near := ae_restrict_of_forall_mem (measurableSet_fundamentalCone K) fun x hx => by
        have h0 := fundamentalCone.norm_pos_of_mem hx
        have h1 := (theta_sub_density hJ hx.2).1
        rw [sub_nonneg, ← inv_div √_, ← integerCovolume] at h1
        have h2 : 1 ≤ a * mixedEmbedding.norm x * theta (idealOfClass C) x := by
          have h3 := (div_le_iff₀ (mul_pos (absNorm_idealOfClass_pos C) h0)).1 h1
          have h4 := mul_le_mul_of_nonneg_left h3 (integerCovolume_pos K).le
          rw [mul_inv_cancel₀ (integerCovolume_pos K).ne'] at h4
          rw [ha]; linarith
        refine ⟨mul_pos pos h0, one_le_theta hJ hx.2, h2, by rw [hn]; ring, ?_,
          one_le_theta hJ (by rw [hn]; positivity)⟩
        rw [hn, ← ht2]
        have := mul_le_mul_of_nonneg_left (mul_theta_le hJ hx.2 ht) (mul_pos pos h0).le
        linarith
      dil := fun f hf => lintegral_cone_smul ht0 ht2 hf.ennreal_ofReal }
  have h := H.mel_le hu huv hv (fun h => by
    have := mel_eq C hu
    rw [← ha, h, ENNReal.mul_top (by simpa using pos)] at this
    exact ENNReal.top_ne_ofReal this)
  have h2 : ENNReal.ofReal (heckeIntegral C (1 + u)) ≤
      .ofReal (54 / u * heckeIntegral C (1 + v)) := by
    rw [ENNReal.ofReal_mul (by positivity), ← mel_eq C hu, ← mel_eq C (hu.trans_le huv),
      mul_left_comm]
    exact mul_le_mul_right h _
  refine (ENNReal.ofReal_le_ofReal_iff ?_).1 h2
  exact mul_nonneg (by positivity) (heckeIntegral_nonneg C _)

/-! ### The Gamma factor -/

theorem exists_ratio_le {Γ : ℂ → ℂ} (h : Differentiable ℂ fun s => (Γ s)⁻¹)
    (hne : ∀ s : ℝ, 0 < s → Γ s ≠ 0) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ s ∈ Icc (1 : ℝ) 2, ∀ t ∈ Icc (1 : ℝ) 2, ‖Γ s‖ ≤ c * ‖Γ t‖ := by
  have hc : ContinuousOn (fun s : ℝ => ‖Γ s‖) (Icc 1 2) := by
    have : ContinuousOn (fun s : ℝ => ((Γ s)⁻¹)⁻¹) (Icc 1 2) :=
      (h.continuous.comp Complex.continuous_ofReal).continuousOn.inv₀ fun s hs =>
        inv_ne_zero (hne s (by linarith [hs.1]))
    simpa using this.norm
  have hne' : (Icc (1 : ℝ) 2).Nonempty := nonempty_Icc.2 one_le_two
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne' hc
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne' hc
  have p0 : 0 < ‖Γ t₀‖ := norm_pos_iff.2 (hne t₀ (by linarith [ht₀.1]))
  refine ⟨‖Γ s₀‖ / ‖Γ t₀‖, (one_le_div p0).2 (hmax ht₀), fun s hs t ht => ?_⟩
  calc ‖Γ s‖ ≤ ‖Γ s₀‖ := hmax hs
    _ = ‖Γ s₀‖ / ‖Γ t₀‖ * ‖Γ t₀‖ := by field_simp
    _ ≤ _ := by gcongr; exact hmin ht

theorem exists_gamma_ratio_le : ∃ c : ℝ, 0 ≤ c ∧ ∀ (K : Type) [Field K] [NumberField K]
    (u v : ℝ), 0 < u → u ≤ v → v ≤ 1 →
    ‖gammaFactor K (1 + v : ℝ)‖ ≤
      exp (v * log |(discr K : ℝ)| + c * finrank ℚ K) * ‖gammaFactor K (1 + u : ℝ)‖ := by
  obtain ⟨a, ha, hA⟩ := exists_ratio_le Complex.differentiable_Gammaℝ_inv fun s hs =>
    Complex.Gammaℝ_ne_zero_of_re_pos hs
  obtain ⟨b, hb, hB⟩ := exists_ratio_le Complex.differentiable_Gammaℂ_inv fun s hs => by
    have real := Complex.Gammaℝ_ne_zero_of_re_pos (s := s) hs
    have next := Complex.Gammaℝ_ne_zero_of_re_pos (s := s + 1) (by simp; linarith)
    rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]; exact mul_ne_zero real next
  have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  refine ⟨log (a * b), log_nonneg hab, fun K _ _ u v hu huv hv => ?_⟩
  have su : 1 + u ∈ Icc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have sv : 1 + v ∈ Icc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have places := card_add_two_mul_card_eq_rank K
  have hl := log_discr_nonneg K
  have hd : √|(discr K : ℝ)| ^ (1 + v) ≤ exp (v * log |(discr K : ℝ)|) *
      √|(discr K : ℝ)| ^ (1 + u) := by
    rw [rpow_def_of_pos (sqrt_discr_pos K), rpow_def_of_pos (sqrt_discr_pos K),
      log_sqrt (abs_nonneg _), ← exp_add, exp_le_exp]
    nlinarith [mul_nonneg hl hu.le]
  have hc : a ^ nrRealPlaces K * b ^ nrComplexPlaces K ≤ exp (log (a * b) * finrank ℚ K) := by
    rw [mul_comm (log _), exp_nat_mul, exp_log (by linarith)]
    calc _ ≤ (a * b) ^ nrRealPlaces K * (a * b) ^ nrComplexPlaces K := by
          gcongr
          · exact le_mul_of_one_le_right (by linarith) hb
          · exact le_mul_of_one_le_left (by linarith) ha
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hab (by omega)
  simp only [gammaFactor, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos
    (sqrt_discr_pos K), Complex.ofReal_re, exp_add]
  calc _ ≤ (exp (v * log |(discr K : ℝ)|) * √|(discr K : ℝ)| ^ (1 + u)) *
        (a * ‖Complex.Gammaℝ (1 + u : ℝ)‖) ^ nrRealPlaces K *
        (b * ‖Complex.Gammaℂ (1 + u : ℝ)‖) ^ nrComplexPlaces K := by
        gcongr
        · exact hA _ sv _ su
        · exact hB _ sv _ su
    _ = exp (v * log |(discr K : ℝ)|) * (a ^ nrRealPlaces K * b ^ nrComplexPlaces K) *
        (√|(discr K : ℝ)| ^ (1 + u) * ‖Complex.Gammaℝ (1 + u : ℝ)‖ ^ nrRealPlaces K *
          ‖Complex.Gammaℂ (1 + u : ℝ)‖ ^ nrComplexPlaces K) := by rw [mul_pow, mul_pow]; ring
    _ ≤ _ := by gcongr

/-! ### `ζ` at a fixed point -/

/-- `∑ log n / n^(1+v)`. -/
def zlog (v : ℝ) : ℝ := dser (fun n => log n) v

theorem summable_zlog (hv : 0 < v) :
    Summable fun n : ℕ => log n / (n : ℝ) ^ (1 + v) := summable_log_div hv

theorem zlog_nonneg (v : ℝ) : 0 ≤ zlog v :=
  tsum_nonneg fun n => div_nonneg (log_natCast_nonneg n) (by positivity)

theorem A_le_zlog (hv : 0 < v) (hvt : v ≤ u) :
    A K u ≤ finrank ℚ K * zlog v * exp (-(1 / 2) * (u - v)) := by
  refine hasSum_le (fun n => ?_) (hasSum_A (hv.trans_le hvt))
    (((summable_zlog hv).hasSum.mul_left (finrank ℚ K : ℝ)).mul_right _)
  rcases lt_or_ge n 2 with hn | hn
  · rw [mangoldt_eq_zero (fun h => by have := h.two_le; omega), zero_div]
    have := log_natCast_nonneg n; positivity
  have hn0 : (0 : ℝ) < n := by positivity
  have hl : 1 / 2 ≤ log n := by
    have := log_le_log two_pos (show (2 : ℝ) ≤ n by exact_mod_cast hn)
    linarith [log_two_gt_d9]
  have e : (n : ℝ) ^ (1 + u) = (n : ℝ) ^ (1 + v) * exp (log n * (u - v)) := by
    rw [← rpow_def_of_pos hn0, ← rpow_add hn0]; ring_nf
  rw [e, neg_mul, exp_neg, ← div_eq_mul_inv, mul_div_assoc', div_div]
  refine div_le_div₀ (by positivity) mangoldt_le (by positivity) ?_
  gcongr

theorem exists_zeta_le (hv : 0 < v) : ∃ t, v ≤ t ∧ zeta K t ≤ 2 := by
  have h1 := one_le_zeta (K := K) hv
  obtain ⟨t, ht⟩ := exists_nat_gt (2 * zeta K v)
  refine ⟨v + t, by simp, ?_⟩
  have hvt : 0 < v + t := by positivity
  have a1 := (hasSum_dedekindZeta_ofReal K (σ := 1 + (v + t)) (by linarith)).1
  have a2 := (hasSum_dedekindZeta_ofReal K (σ := 1 + v) (by linarith)).1
  have hz := zeta_pos (K := K) hv
  have key : zeta K (v + t) ≤ 1 + zeta K v / zeta K v := by
    refine hasSum_le (fun n => ?_) a1 ((hasSum_ite_eq 1 (1 : ℝ)).add (a2.div_const (zeta K v)))
    have p : 0 ≤ idealCount K n / (n : ℝ) ^ (1 + v) / zeta K v := by positivity
    split_ifs with hn
    · subst hn
      have : idealCount K 1 = 1 := by
        rw [idealCount, Nat.card_eq_one_iff_unique]
        exact ⟨⟨fun a b => Subtype.ext ((Ideal.absNorm_eq_one_iff.1 a.2).trans
          (Ideal.absNorm_eq_one_iff.1 b.2).symm)⟩, ⟨⟨⊤, by simp⟩⟩⟩
      simp only [this, Nat.cast_one, one_rpow, div_one] at p ⊢
      linarith
    rw [zero_add]
    rcases n.eq_zero_or_pos with rfl | hn0
    · rw [Nat.cast_zero, zero_rpow (by linarith), div_zero]; exact p
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have e : (n : ℝ) ^ (1 + (v + t)) = (n : ℝ) ^ (1 + v) * (n : ℝ) ^ t := by
      rw [← add_assoc, rpow_add (by linarith), rpow_natCast]
    rw [e, ← div_div]
    refine div_le_div_of_nonneg_left (by positivity) hz ?_
    have : (t : ℝ) ≤ 2 ^ t := by exact_mod_cast Nat.lt_two_pow_self.le
    exact (by linarith : zeta K v ≤ 2 ^ t).trans (pow_le_pow_left₀ zero_le_two hn2 t)
  rwa [div_self hz.ne', one_add_one_eq_two] at key

theorem log_zeta_le_zlog (hv : 0 < v) :
    log (zeta K v) ≤ 1 + 2 * (finrank ℚ K * zlog v) := by
  obtain ⟨t, ht, h2⟩ := exists_zeta_le (K := K) hv
  set c := finrank ℚ K * zlog v
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (zlog_nonneg v)
  have := incr_le (f := fun s => -log (zeta K s)) (f' := A K)
    (g := fun s => -(2 * c) * exp (-(1 / 2) * (s - v)))
    (g' := fun s => c * exp (-(1 / 2) * (s - v))) ht
    (fun s hs => by
      have hs0 := hv.trans_le hs.1
      have hz := zeta_pos (K := K) hs0
      convert ((hasDerivAt_zeta hs0).log hz.ne').neg using 1
      field_simp)
    (fun s hs => by
      convert ((((hasDerivAt_id' s).sub_const v).const_mul (-(1 / 2))).exp).const_mul
        (-(2 * c)) using 1
      ring)
    fun s hs => A_le_zlog hv hs.1
  simp only [sub_self, mul_zero, exp_zero, mul_one] at this
  have h3 : log (zeta K t) ≤ 1 := by
    linarith [log_le_sub_one_of_pos (zeta_pos (K := K) (hv.trans_le ht))]
  nlinarith [exp_pos (-(1 / 2) * (t - v))]

/-! ### Conclusion -/

theorem sum_heckeIntegral_eq (hu : 0 < u) : ∑ C : ClassGroup (𝓞 K), heckeIntegral C (1 + u) =
    (Units.torsionOrder K * (π / 2) ^ nrComplexPlaces K : ℝ) *
      (‖gammaFactor K (1 + u : ℝ)‖ * zeta K u) := by
  have h := congrArg norm (sum_heckeIntegral K (σ := 1 + u) (by linarith))
  have h0 : 0 ≤ ∑ C : ClassGroup (𝓞 K), heckeIntegral C (1 + u) :=
    Finset.sum_nonneg fun C _ => heckeIntegral_nonneg C _
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg h0,
    Complex.norm_of_nonneg (by positivity)] at h
  exact h

theorem le_of_sums {ι : Type*} [Fintype ι] {f g : ι → ℝ} {c r x y : ℝ} (hc : 0 < c)
    (h : ∀ i, f i ≤ r * g i) (hf : ∑ i, f i = c * x) (hg : ∑ i, g i = c * y) : x ≤ r * y := by
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  rw [← Finset.mul_sum, hf, hg, mul_left_comm] at this
  exact le_of_mul_le_mul_left this hc

theorem zeta_le_of_gamma (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) :
    ‖gammaFactor K (1 + u : ℝ)‖ * zeta K u ≤
      54 / u * (‖gammaFactor K (1 + v : ℝ)‖ * zeta K v) := by
  have := Units.torsionOrder_pos K
  have pos : 0 < (Units.torsionOrder K * (π / 2) ^ nrComplexPlaces K : ℝ) := by positivity
  exact le_of_sums pos (fun C => heckeIntegral_le C hu huv hv) (sum_heckeIntegral_eq hu)
    (sum_heckeIntegral_eq (hu.trans_le huv))

/-- **Upper bound for `ζ(1+u)`.** -/
theorem exists_log_zeta_le (hv0 : 0 < v) (hv : v ≤ 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (K : Type) [Field K] [NumberField K] (u : ℝ), 0 < u → u ≤ v →
      log (zeta K u) ≤ (-log u) + v * log |(discr K : ℝ)| + C * finrank ℚ K := by
  obtain ⟨c, hc, hG⟩ := exists_gamma_ratio_le
  have hz := zlog_nonneg v
  refine ⟨c + 2 * zlog v + 55, by positivity, fun K _ _ u hu huv => ?_⟩
  have h1 := zeta_le_of_gamma (K := K) hu huv hv
  have g0 : 0 < ‖gammaFactor K (1 + u : ℝ)‖ :=
    norm_pos_iff.2 (gammaFactor_ne_zero K (by simp; linarith))
  have zu := zeta_pos (K := K) hu
  have zv := zeta_pos (K := K) hv0
  have h2 : zeta K u ≤ 54 / u * (exp (v * log |(discr K : ℝ)| + c * finrank ℚ K) * zeta K v) := by
    refine le_of_mul_le_mul_left (h1.trans ?_) g0
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hG K u v hu huv hv) zv.le) (show 0 ≤ 54 / u by positivity)
    linarith
  have h3 := log_le_log zu h2
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) zv.ne', log_exp,
    log_div (by norm_num) hu.ne'] at h3
  have h4 : log 54 ≤ 54 := by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 54 by norm_num)]
  have h5 := log_zeta_le_zlog (K := K) hv0
  have hd : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  linarith

end Shared.Res
end
