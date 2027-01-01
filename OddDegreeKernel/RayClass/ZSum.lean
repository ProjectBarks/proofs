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

public import OddDegreeKernel.Prelude
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.IdealZetaSum
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import all TauCeti.Algebra.Algebra.Tower
import all TauCeti.Algebra.Group.Subgroup.FiniteFiltration
import all TauCeti.Algebra.Order.Field.Basic
import all TauCeti.Algebra.Ring.Action.End
import all TauCeti.Algebra.Ring.Subgroup
import all TauCeti.Algebra.Squarefree
import all TauCeti.Analysis.Analytic.OfScalars
import all TauCeti.Analysis.PSeries
import all TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds
import all TauCeti.Analysis.SpecialFunctions.Complex.Log.Taylor
import all TauCeti.Analysis.SpecialFunctions.Log.Base
import all TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import all TauCeti.Analysis.SpecialFunctions.Log.OneDivSub
import all TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import all TauCeti.Analysis.SpecialFunctions.Pow.EulerFactor
import all TauCeti.Analysis.SpecialFunctions.Pow.Real
import all TauCeti.Analysis.SpecialFunctions.Sqrt
import all TauCeti.Analysis.SpecificLimits.WeightedGeometric
import all TauCeti.Data.ZMod.Divisibility
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Basic
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Basic
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Basic
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Data
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Basic
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Tail
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.IdealZetaSum
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Weight
import all TauCeti.NumberTheory.LSeries.Conjugate
import all TauCeti.NumberTheory.LegendreSymbol.Frobenius
import all TauCeti.NumberTheory.NumberField.AutomorphismAction
import all TauCeti.NumberTheory.NumberField.DirichletDensityBounds
import all TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import all TauCeti.NumberTheory.NumberField.Frobenius
import all TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import all TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import all TauCeti.NumberTheory.NumberField.IntegralSqrt
import all TauCeti.NumberTheory.NumberField.PrimeIdeal
import all TauCeti.NumberTheory.NumberField.ResidueDegree
import all TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import all TauCeti.NumberTheory.Padics.HeightOneSpectrum
import all TauCeti.NumberTheory.RamificationInertia.Galois
import all TauCeti.NumberTheory.RamificationInertia.Inert
import all TauCeti.NumberTheory.RamificationInertia.Tower
import all TauCeti.Order.Northcott.Basic
import all TauCeti.RingTheory.AdjoinRoot.Basic
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import all TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import all TauCeti.RingTheory.DedekindDomain.PrimesAbove
import all TauCeti.RingTheory.Frobenius
import all TauCeti.RingTheory.Ideal.LiesOver
import all TauCeti.RingTheory.Ideal.Norm.AbsNorm
import all TauCeti.RingTheory.Ideal.Operations
import all TauCeti.RingTheory.Ideal.PrimesOver
import all TauCeti.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm
import all TauCeti.RingTheory.Ideal.RamificationGroup
import all TauCeti.RingTheory.Norm.Congruence
import all TauCeti.RingTheory.RamificationInertia.Bijective
import all TauCeti.RingTheory.Regular.Pair
import all TauCeti.RingTheory.UniqueFactorizationDomain.FactorSet
import all TauCeti.RingTheory.Unramified.AlgEquiv
import all TauCeti.RingTheory.Valuation.Center
import all TauCeti.RingTheory.Valuation.Discrete.Normalize
import all TauCeti.RingTheory.Valuation.Discrete.Order
import all TauCeti.Topology.Algebra.Order.Field

/-!
Elementary calculus of the prime zeta sums `∑_{v ∈ A} N(v)^{-s}`, normalized by
`log (1 / (s - 1))`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

noncomputable section

namespace CoverPart.Ray

open NumberField IsDedekindDomain Filter Real
open scoped Topology

/-- The finite places of a number field. -/
abbrev Plc (K : Type) [Field K] [NumberField K] : Type := HeightOneSpectrum (𝓞 K)

/-- `log (1 / (s - 1))`. -/
abbrev lam (s : ℝ) : ℝ := log (1 / (s - 1))

theorem tendsto_lam : Tendsto lam (𝓝[>] 1) atTop := by
  have h : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun s : ℝ => s - 1) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_id.sub continuous_const).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun s hs => sub_pos.2 (Set.mem_Ioi.1 hs)
  change Tendsto (fun s : ℝ => log (1 / (s - 1))) _ _
  simp only [one_div]
  exact tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h)

variable {K : Type} [Field K] [NumberField K]

/-- `N(v)^{-s}`. -/
def zw (s : ℝ) (v : Plc K) : ℝ := (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)

/-- `∑_{v ∈ A} N(v)^{-s}`. -/
abbrev zs (A : Set (Plc K)) (s : ℝ) : ℝ := NumberField.Set.primeIdealZetaSum A s

variable (K) in
/-- The sum over all places. -/
abbrev zall (s : ℝ) : ℝ := zs (Set.univ : Set (Plc K)) s

theorem zw_nonneg (s : ℝ) (v : Plc K) : 0 ≤ zw s v := by unfold zw; positivity

theorem zw_le_one {s : ℝ} (hs : 0 ≤ s) (v : Plc K) : zw s v ≤ 1 :=
  rpow_le_one_of_one_le_of_nonpos (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot))
    (neg_nonpos.2 hs)

theorem summable_zw {s : ℝ} (hs : 1 < s) : Summable (zw (K := K) s) :=
  TauCeti.summable_absNorm_rpow_primes_of_one_lt hs

theorem zs_eq (A : Set (Plc K)) (s : ℝ) : zs A s = ∑' v, A.indicator (zw s) v := by
  rw [zs, NumberField.Set.primeIdealZetaSum_def, ← tsum_subtype]; rfl

theorem zs_nonneg (A : Set (Plc K)) (s : ℝ) : 0 ≤ zs A s := by
  rw [zs_eq]; exact tsum_nonneg fun v => Set.indicator_nonneg (fun v _ => zw_nonneg s v) v

theorem zs_mono {A B : Set (Plc K)} (h : A ⊆ B) {s : ℝ} (hs : 1 < s) : zs A s ≤ zs B s :=
  NumberField.Set.primeIdealZetaSum_mono_set_of_one_lt h hs

theorem zs_le_zall (A : Set (Plc K)) {s : ℝ} (hs : 1 < s) : zs A s ≤ zall K s :=
  zs_mono (Set.subset_univ A) hs

theorem sum_zw_le_zs {A : Set (Plc K)} {F : Finset (Plc K)} (h : ∀ v ∈ F, v ∈ A) {s : ℝ}
    (hs : 1 < s) : ∑ v ∈ F, zw s v ≤ zs A s := by
  rw [zs_eq, Finset.sum_congr rfl fun v hv => (Set.indicator_of_mem (h v hv) (zw s)).symm]
  exact ((summable_zw hs).indicator A).sum_le_tsum F fun v _ =>
    Set.indicator_nonneg (fun v _ => zw_nonneg s v) v

theorem zs_finset_le (F : Finset (Plc K)) {s : ℝ} (hs : 0 ≤ s) : zs (F : Set (Plc K)) s ≤ F.card := by
  rw [zs_eq, tsum_eq_sum (s := F) fun v hv => Set.indicator_of_notMem hv _]
  simpa using Finset.sum_le_card_nsmul F (fun v => (F : Set (Plc K)).indicator (zw s) v) 1
    fun v hv => by rw [Set.indicator_of_mem (Finset.mem_coe.2 hv)]; exact zw_le_one hs v

/-- A pointwise comparison of indicators gives a comparison of sums. -/
theorem zs_le_add_sum {ι : Type*} (A B : Set (Plc K)) (I : Finset ι) (C : ι → Set (Plc K))
    (h : ∀ v ∈ A, v ∈ B ∨ ∃ i ∈ I, v ∈ C i) {s : ℝ} (hs : 1 < s) :
    zs A s ≤ zs B s + ∑ i ∈ I, zs (C i) s := by
  classical
  have hS := fun A : Set (Plc K) => (summable_zw hs).indicator A
  have hnn : ∀ (A : Set (Plc K)) v, 0 ≤ A.indicator (zw s) v := fun A v =>
    Set.indicator_nonneg (fun v _ => zw_nonneg s v) v
  simp only [zs_eq]
  rw [← Summable.tsum_finsetSum fun i _ => hS (C i),
    ← (hS B).tsum_add (summable_sum fun i _ => hS (C i))]
  refine (hS A).tsum_le_tsum (fun v => ?_) ((hS B).add (summable_sum fun i _ => hS (C i)))
  by_cases hv : v ∈ A
  · rw [Set.indicator_of_mem hv]
    rcases h v hv with hB | ⟨i, hi, hC⟩
    · rw [Set.indicator_of_mem hB]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hnn _ v)
    · refine le_add_of_nonneg_of_le (hnn B v) ?_
      have := Finset.single_le_sum (f := fun i => (C i).indicator (zw s) v)
        (fun i _ => hnn _ v) hi
      simpa [Set.indicator_of_mem hC] using this
  · rw [Set.indicator_of_notMem hv]
    exact add_nonneg (hnn B v) (Finset.sum_nonneg fun i _ => hnn _ v)

variable (K) in
/-- The all-prime sum is `log (1/(s-1)) + O(1)`. -/
theorem exists_abs_zall_sub_lam_le : ∃ M : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), |zall K s - lam s| ≤ M := by
  obtain ⟨M, hM⟩ := (TauCeti.primeIdealZetaSum_univ_sub_log_one_div_sub_one_isBigO (K := K)).bound
  exact ⟨M, hM.mono fun s hs => by simpa [lam] using hs⟩

/-- If `zs A s ≤ c lam s + M` eventually for every `c > 0`, then `A` has density zero. -/
theorem hasDirichletDensity_zero_of_le {A : Set (Plc K)}
    (h : ∀ c : ℝ, 0 < c → ∃ M : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), zs A s ≤ c * lam s + M) :
    NumberField.Set.HasDirichletDensity A 0 := by
  rw [NumberField.Set.hasDirichletDensity_iff_tendsto_div_log_one_div_sub_one]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [tendsto_lam.eventually_gt_atTop 0] with s hs
    exact ha.trans_le (div_nonneg (zs_nonneg A s) hs.le)
  · obtain ⟨M, hM⟩ := h (a / 2) (half_pos ha)
    filter_upwards [hM, tendsto_lam.eventually_gt_atTop (max 0 (2 * M / a))] with s hs hl
    have hl0 : 0 < lam s := (le_max_left _ _).trans_lt hl
    have hl1 : 2 * M / a < lam s := (le_max_right _ _).trans_lt hl
    rw [div_lt_iff₀ ha] at hl1
    rw [div_lt_iff₀ hl0]
    linarith

/-- Conversely, a set without density zero has frequently positive ratio. -/
theorem exists_frequently_le_zs {A : Set (Plc K)}
    (h : ¬ NumberField.Set.HasDirichletDensity A 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ s in 𝓝[>] (1 : ℝ), c * lam s ≤ zs A s := by
  by_contra hc
  push Not at hc
  exact h (hasDirichletDensity_zero_of_le fun c hc' =>
    ⟨0, (hc c hc').mono fun s hs => by linarith⟩)

end CoverPart.Ray
end
