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

public import TernaryKernel.Ray.ZSum
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Approximation
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
public import TauCeti.NumberTheory.RamificationInertia.NumberField
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.FinitePlace
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.InfinitePlace
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Reciprocity
public import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.Basic
public import TauCeti.NumberTheory.NumberField.Kummer.Ramification
public import TauCeti.GroupTheory.Abelianization.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegersExtension
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence
public import TauCeti.NumberTheory.LocalField.Norm.Basic
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeExtension
public import TauCeti.RingTheory.DedekindDomain.SelmerGroup
public import TauCeti.FieldTheory.Kummer.Cyclic
public import TauCeti.NumberTheory.Chebyshev.Mertens
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.IdealZetaSum
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Cancellation
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.PrimeSum
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates

/-!
# An upper bound for the density of a ray class

 The primes whose ray class lies in a subgroup `H` of the ray class group have upper
Dirichlet density at most `1 / [Cl : H]`. This uses only that the `L`-functions of nontrivial
ray class characters stay bounded near `s = 1`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

noncomputable section

namespace TorusLib.Ray

open NumberField IsDedekindDomain Filter TauCeti TauCeti.GlobalNumberFields
open scoped Topology

variable {K : Type} [Field K] [NumberField K]

theorem summable_idealTerm_of_unitary (w : UnitaryIdealWeight K) {s : ℝ} (hs : 1 < s) :
    Summable (idealTerm K w.1.toIdealArithmeticFunction s) :=
  summable_idealTerm_of_bounded_of_one_lt_re
    (MultiplicativeIdealWeight.norm_toIdealArithmeticFunction_le_one w.norm_le_one)
    (by simpa using hs)

/-- The real part of the prime sum of a weight with cancellation is bounded above near `1`. -/
theorem exists_re_primeSum_le {w : UnitaryIdealWeight K} (hw : HasCancellation w) :
    ∃ B : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1, (w.1.primeSum s).re ≤ B := by
  have hc : ContinuousAt (fun s : ℝ => ‖continuedLFunctionOfWeight w s‖) 1 :=
    (differentiableAt_continuedLFunctionOfWeight hw (s := ((1 : ℝ) : ℂ))
      (by simp)).continuousAt.comp Complex.continuous_ofReal.continuousAt |>.norm
  set C := ‖continuedLFunctionOfWeight w ((1 : ℝ) : ℂ)‖ + 1
  refine ⟨C + 2 * Module.finrank ℚ K, ?_⟩
  filter_upwards [(hc.eventually_le_const (lt_add_one _)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s hC (hs : 1 < s)
  rw [continuedLFunctionOfWeight_eq_LSeries w (by simpa using hs),
    UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
    ← w.1.exp_tsum_prime_pow_eq_LSeries (summable_idealTerm_of_unitary w hs),
    ← MultiplicativeIdealWeight.primePowSum_def, Complex.norm_exp] at hC
  have h1 : (w.1.primePowSum s).re ≤ C := by
    have := Real.add_one_le_exp (w.1.primePowSum s).re
    linarith
  have h2 := (Complex.re_le_norm (w.1.primeSum s - w.1.primePowSum s)).trans
    ((norm_sub_rev _ _).trans_le (MultiplicativeIdealWeight.norm_primePowSum_sub_primeSum_le
      w.norm_le_one hs))
  rw [Complex.sub_re] at h2
  linarith

theorem div_cpow_eq (a : ℂ) (s : ℝ) (v : Plc K) :
    a / (Ideal.absNorm v.asIdeal : ℂ) ^ (s : ℂ) = a * (zw s v : ℂ) := by
  rw [zw, Real.rpow_neg (Nat.cast_nonneg _), Complex.ofReal_inv,
    Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, div_eq_mul_inv]

theorem hasSum_re_primeSum (w : UnitaryIdealWeight K) {s : ℝ} (hs : 1 < s) :
    HasSum (fun v : Plc K => (w.1 v.asIdeal).re * zw s v) (w.1.primeSum s).re := by
  have h := (w.1.summable_div_of_summable_idealTerm (summable_idealTerm_of_unitary w hs)).hasSum
  rw [MultiplicativeIdealWeight.primeSum_def]
  refine (Complex.hasSum_re h).congr_fun fun v => ?_
  rw [div_cpow_eq, Complex.re_mul_ofReal]

variable {𝔪 : Modulus K}

/-- The primes prime to `𝔪` whose ray class lies in `H`. -/
def rayPrimes (H : Subgroup (RayClassGroup 𝔪)) : Set (Plc K) :=
  {v | ∃ h : v.asIdeal ∈ integralIdealsPrimeTo 𝔪, idealClass 𝔪 ⟨v.asIdeal, h⟩ ∈ H}

open Classical in
/-- **Upper bound for the density of primes in a subgroup of the ray class group.** -/
theorem exists_zs_rayPrimes_le (H : Subgroup (RayClassGroup 𝔪)) :
    ∃ M : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), H.index * zs (rayPrimes H) s ≤ lam s + M := by
  let Q := RayClassGroup 𝔪 ⧸ H
  have : NeZero (Monoid.exponent Q : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  let χ' : (Q →* ℂˣ) → RayClassCharacter 𝔪 := fun χ => χ.comp (QuotientGroup.mk' H)
  have hne : ∀ χ : Q →* ℂˣ, χ ≠ 1 → χ' χ ≠ 1 := fun χ hχ h => hχ <| MonoidHom.ext fun q => by
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
    exact DFunLike.congr_fun h c
  have hB : ∀ χ : Q →* ℂˣ, ∃ B : ℝ, χ ≠ 1 →
      ∀ᶠ s : ℝ in 𝓝[>] 1, ((χ' χ).toUnitaryIdealWeight.1.primeSum s).re ≤ B := fun χ => by
    by_cases hχ : χ = 1
    · exact ⟨0, fun h => absurd hχ h⟩
    · obtain ⟨B, hB⟩ := exists_re_primeSum_le
        (RayClassCharacter.hasCancellation_toUnitaryIdealWeight (hne χ hχ))
      exact ⟨B, fun _ => hB⟩
  choose B hB using hB
  have hB' : ∀ᶠ s : ℝ in 𝓝[>] 1, ∀ χ : Q →* ℂˣ, χ ≠ 1 →
      ((χ' χ).toUnitaryIdealWeight.1.primeSum s).re ≤ B χ :=
    eventually_all.2 fun χ => by
      by_cases hχ : χ = 1
      · exact Eventually.of_forall fun _ h => absurd hχ h
      · exact (hB χ hχ).mono fun _ h _ => h
  obtain ⟨M, hM⟩ := exists_abs_zall_sub_lam_le K
  refine ⟨M + ∑ χ ∈ Finset.univ.erase (1 : Q →* ℂˣ), B χ, ?_⟩
  filter_upwards [hB', hM, self_mem_nhdsWithin] with s hs hMs (hs1 : 1 < s)
  let P : (Q →* ℂˣ) → ℝ := fun χ => ((χ' χ).toUnitaryIdealWeight.1.primeSum s).re
  have hsum : HasSum (fun v : Plc K => ∑ χ : Q →* ℂˣ,
      ((χ' χ).toUnitaryIdealWeight.1 v.asIdeal).re * zw s v) (∑ χ, P χ) :=
    hasSum_sum fun χ _ => hasSum_re_primeSum _ hs1
  have hpt : ∀ v : Plc K, H.index * (rayPrimes H).indicator (zw s) v ≤
      ∑ χ : Q →* ℂˣ, ((χ' χ).toUnitaryIdealWeight.1 v.asIdeal).re * zw s v := fun v => by
    simp only [RayClassCharacter.val_toUnitaryIdealWeight]
    rw [← Finset.sum_mul, ← Complex.re_sum]
    by_cases hv : v.asIdeal.IsPrimeTo 𝔪.support
    · simp only [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hv,
        RayClassCharacter.onIdeals_apply, χ', MonoidHom.comp_apply, QuotientGroup.mk'_apply]
      rw [CommGroup.sum_monoidHom_apply_eq_ite]
      by_cases hH : v ∈ rayPrimes H
      · obtain ⟨h, hH'⟩ := id hH
        rw [Set.indicator_of_mem hH]
        split_ifs with hc
        · simp [Subgroup.index, Q]
        · exact absurd ((QuotientGroup.eq_one_iff _).2 hH') hc
      · rw [Set.indicator_of_notMem hH, mul_zero]
        split_ifs
        · exact mul_nonneg (by simp) (zw_nonneg s v)
        · simp
    · simp only [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo _ hv]
      rw [Set.indicator_of_notMem (s := rayPrimes H) fun ⟨h, _⟩ => hv
        (NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mp h)]
      simp
  have h1 : H.index * zs (rayPrimes H) s ≤ ∑ χ, P χ := by
    rw [zs_eq]
    exact hasSum_le hpt (((summable_zw hs1).indicator _).hasSum.mul_left _) hsum
  have h2 : P 1 ≤ zall K s := by
    rw [zall, zs, NumberField.Set.primeIdealZetaSum_univ]
    exact hasSum_le (fun v => mul_le_of_le_one_left (zw_nonneg s v)
      ((Complex.re_le_norm _).trans ((χ' 1).toUnitaryIdealWeight.norm_le_one _)))
      (hasSum_re_primeSum _ hs1) (summable_zw hs1).hasSum
  have h3 : ∑ χ ∈ Finset.univ.erase (1 : Q →* ℂˣ), P χ ≤ ∑ χ ∈ Finset.univ.erase 1, B χ :=
    Finset.sum_le_sum fun χ hχ => hs χ (Finset.ne_of_mem_erase hχ)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Q →* ℂˣ))] at h1
  linarith [(abs_le.1 hMs).2]

end TorusLib.Ray
end
