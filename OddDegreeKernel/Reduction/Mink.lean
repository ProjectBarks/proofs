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

public import OddDegreeKernel.Reduction.Basic
public import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
import all TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import all TauCeti.Algebra.Group.Pi.Finset
import all TauCeti.Algebra.Module.Equiv.Basic
import all TauCeti.Algebra.Module.ZLattice.AdaptedBasis
import all TauCeti.Algebra.Module.ZLattice.Basic
import all TauCeti.Algebra.Module.ZLattice.Covolume
import all TauCeti.Algebra.Module.ZLattice.Dual
import all TauCeti.Algebra.Module.ZLattice.GaugeBasis
import all TauCeti.Algebra.Module.ZLattice.Rank
import all TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import all TauCeti.Algebra.Order.BigOperators.Factorial
import all TauCeti.Analysis.Convex.Body
import all TauCeti.Analysis.Convex.Combination
import all TauCeti.Analysis.Convex.Gauge.Basic
import all TauCeti.Analysis.Convex.Join
import all TauCeti.Analysis.Convex.L1Ball
import all TauCeti.Analysis.Convex.Star
import all TauCeti.Analysis.Convex.Topology
import all TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import all TauCeti.Analysis.InnerProductSpace.Nondegenerate
import all TauCeti.Analysis.Matrix.PosSemidef.Basic
import all TauCeti.Analysis.SpecificLimits.SqLeMulDoubling
import all TauCeti.Data.Finset.Pi
import all TauCeti.LinearAlgebra.Basis.Triangular
import all TauCeti.LinearAlgebra.BilinearForm.Basic
import all TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import all TauCeti.LinearAlgebra.Determinant.Prod
import all TauCeti.LinearAlgebra.Dimension.Submodule
import all TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import all TauCeti.LinearAlgebra.Matrix.BilinearForm
import all TauCeti.LinearAlgebra.Matrix.Block
import all TauCeti.LinearAlgebra.Matrix.Module
import all TauCeti.LinearAlgebra.Matrix.PosSemidef
import all TauCeti.LinearAlgebra.Matrix.Symmetric
import all TauCeti.LinearAlgebra.Pi
import all TauCeti.LinearAlgebra.QuadraticForm.Basic
import all TauCeti.Logic.Equiv.Pi
import all TauCeti.MeasureTheory.Constructions.Pi
import all TauCeti.MeasureTheory.Group.FundamentalDomain
import all TauCeti.MeasureTheory.Group.GeometryOfNumbers.SuccessiveMinima
import all TauCeti.MeasureTheory.MeasurableSpace.Pi
import all TauCeti.MeasureTheory.Measure.IntegerSlabs
import all TauCeti.MeasureTheory.Measure.Lebesgue.Weighted.Crosspolytope
import all TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
import all TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-! Minkowski's second theorem for the norm `‖Ψ x‖` on `ℤⁿ`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset Submodule MeasureTheory

noncomputable section

variable {n : ℕ}

/-- The length `‖Ψ x‖`. -/
def len (Ψ : Mat n ℝ) (x : Fin n → ℝ) : ℝ := ‖Ψ *ᵥ x‖

lemma len_nonneg (Ψ : Mat n ℝ) (x : Fin n → ℝ) : 0 ≤ len Ψ x := norm_nonneg _

lemma len_add (Ψ : Mat n ℝ) (x y : Fin n → ℝ) : len Ψ (x + y) ≤ len Ψ x + len Ψ y := by
  unfold len; rw [mulVec_add]; exact norm_add_le _ _

lemma len_sub (Ψ : Mat n ℝ) (x y : Fin n → ℝ) : len Ψ (x - y) ≤ len Ψ x + len Ψ y := by
  unfold len; rw [mulVec_sub]; exact norm_sub_le _ _

lemma len_smul (Ψ : Mat n ℝ) (c : ℝ) (x : Fin n → ℝ) : len Ψ (c • x) = |c| * len Ψ x := by
  unfold len; rw [mulVec_smul, norm_smul, Real.norm_eq_abs]

lemma len_sum {ι : Type} (Ψ : Mat n ℝ) (s : Finset ι) (f : ι → Fin n → ℝ) :
    len Ψ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, len Ψ (f i) := by
  unfold len; rw [mulVec_sum]; exact norm_sum_le _ _

lemma finite_len_le {Ψ : Mat n ℝ} (hΨ : IsUnit Ψ.det) (R : ℝ) :
    {z : Fin n → ℤ | len Ψ (cv ℝ z) ≤ R}.Finite := by
  obtain ⟨c, hc, hb⟩ := exists_bd Ψ⁻¹
  refine (Set.Finite.pi (t := fun _ : Fin n => Set.Icc (-⌈(n : ℝ) * (c * R)⌉) ⌈(n : ℝ) * (c * R)⌉)
    fun _ => Set.finite_Icc _ _).subset fun z hz => ?_
  intro i _
  have h1 : VBd R (Ψ *ᵥ cv ℝ z) := fun k => (vbd_norm _ k).trans hz
  have h2 := hb.mulVec h1 i
  rw [mulVec_mulVec, nonsing_inv_mul _ hΨ, one_mulVec] at h2
  have h3 := abs_le.1 (h2.trans (Int.le_ceil _))
  simp only [cv] at h3
  exact ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩

lemma exists_min_len {Ψ : Mat n ℝ} (hΨ : IsUnit Ψ.det) (p : (Fin n → ℤ) → Prop)
    (hp : ∃ z, p z) : ∃ z, p z ∧ ∀ w, p w → len Ψ (cv ℝ z) ≤ len Ψ (cv ℝ w) := by
  obtain ⟨z₀, h₀⟩ := hp
  have hf : {z | p z ∧ len Ψ (cv ℝ z) ≤ len Ψ (cv ℝ z₀)}.Finite :=
    (finite_len_le hΨ (len Ψ (cv ℝ z₀))).subset fun z hz => hz.2
  obtain ⟨z, hz, hmin⟩ := Set.exists_min_image _ (fun z => len Ψ (cv ℝ z)) hf ⟨z₀, h₀, le_rfl⟩
  refine ⟨z, hz.1, fun w hw => ?_⟩
  by_cases h : len Ψ (cv ℝ w) ≤ len Ψ (cv ℝ z₀)
  · exact hmin w ⟨hw, h⟩
  · exact hz.2.trans (not_le.1 h).le

lemma greedy {Ψ : Mat n ℝ} (hΨ : IsUnit Ψ.det) (m : ℕ) (hm : m ≤ n) :
    ∃ a : Fin m → Fin n → ℤ, LinearIndependent ℝ (fun i => Ψ *ᵥ cv ℝ (a i)) ∧
      ∀ (j : Fin m) (w : Fin n → ℤ), len Ψ (cv ℝ w) < len Ψ (cv ℝ (a j)) →
        Ψ *ᵥ cv ℝ w ∈ span ℝ ((fun i => Ψ *ᵥ cv ℝ (a i)) '' Set.Iio j) := by
  induction m with
  | zero => exact ⟨Fin.elim0, linearIndependent_empty_type, fun j => j.elim0⟩
  | succ m ih =>
    obtain ⟨a, ha, hgap⟩ := ih (by omega)
    set f : (Fin n → ℤ) → Fin n → ℝ := fun z => Ψ *ᵥ cv ℝ z with hf
    set V := span ℝ (Set.range fun i => f (a i)) with hV
    have hex : ∃ z, f z ∉ V := by
      by_contra hc
      push Not at hc
      have htop : V = ⊤ := by
        rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin n)).span_eq, span_le]
        rintro _ ⟨i, rfl⟩
        have : (Pi.basisFun ℝ (Fin n)) i = ∑ k, (Ψ⁻¹ *ᵥ Pi.single i 1) k • f (Pi.single k 1) := by
          have e : ∀ k, f (Pi.single k 1) = Ψ *ᵥ Pi.single k 1 := fun k => by
            simp only [hf]; congr 1; ext l; simp [cv, Pi.single_apply]
          simp only [e, ← mulVec_smul, ← mulVec_sum]
          have : ∑ k, (Ψ⁻¹ *ᵥ Pi.single i 1) k • (Pi.single k 1 : Fin n → ℝ) =
              Ψ⁻¹ *ᵥ Pi.single i 1 := by
            ext l; simp [Finset.sum_apply, Pi.single_apply]
          rw [this, mulVec_mulVec, mul_nonsing_inv _ hΨ, one_mulVec]; simp
        rw [SetLike.mem_coe, this]
        exact sum_mem fun k _ => smul_mem _ _ (hc _)
      have := finrank_range_le_card (R := ℝ) (fun i => f (a i))
      rw [Set.finrank, ← hV, htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at this
      omega
    obtain ⟨z, hz, hmin⟩ := exists_min_len hΨ _ hex
    refine ⟨Fin.snoc a z, ?_, fun j w hw => ?_⟩
    · have : (fun i => Ψ *ᵥ cv ℝ ((Fin.snoc a z : Fin (m + 1) → _) i)) =
          Fin.snoc (fun i => f (a i)) (f z) := by
        ext1 i; induction i using Fin.lastCases <;> simp [hf]
      rw [this]; exact ha.finSnoc hz
    · induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last] at hw
        have : f w ∈ V := by by_contra h; exact absurd (hmin w h) (not_le.2 hw)
        refine span_mono ?_ this
        rintro _ ⟨i, rfl⟩
        exact ⟨i.castSucc, Fin.castSucc_lt_last i, by simp [hf]⟩
      | cast j =>
        simp only [Fin.snoc_castSucc] at hw
        refine span_mono ?_ (hgap j w hw)
        rintro _ ⟨i, hi, rfl⟩
        exact ⟨i.castSucc, Fin.castSucc_lt_castSucc_iff.2 hi, by simp⟩

/-- Minkowski's second theorem. -/
theorem exists_short {Ψ : Mat n ℝ} (hΨ : |Ψ.det| = 1) :
    ∃ a : Fin n → Fin n → ℤ, (Matrix.of fun i j => a j i).det ≠ 0 ∧
      ∏ i, len Ψ (cv ℝ (a i)) ≤ 1 := by
  have hu := isUnit_det_of_abs hΨ
  obtain ⟨a, ha, hgap⟩ := greedy hu n le_rfl
  refine ⟨a, fun h0 => ?_, ?_⟩
  · have h1 : LinearIndependent ℝ (castM ℝ (Matrix.of fun i j => a j i)).col := by
      have := ha.map' (toLin' Ψ⁻¹) (LinearMap.ker_eq_bot.2 fun x y hxy => by
        have := congrArg (Ψ *ᵥ ·) hxy
        simpa [mulVec_mulVec, mul_nonsing_inv _ hu] using this)
      convert this using 1
      ext1 j
      simp only [Function.comp, toLin'_apply, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
      rfl
    have := (linearIndependent_col_iff_isUnit.1 h1)
    rw [isUnit_iff_isUnit_det, castM_det, h0] at this
    simp at this
  · let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
      (Pi.basisFun ℝ (Fin n)).map (Matrix.toLinearEquiv' Ψ (invertibleOfIsUnitDet Ψ hu))
    have hb : ∀ i, b i = Ψ *ᵥ Pi.single i 1 := fun i => by
      show Ψ *ᵥ (Pi.basisFun ℝ (Fin n) i) = _
      simp
    let L := span ℤ (Set.range b)
    have hcov : ZLattice.covolume L = 1 := by
      rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume
        (ZSpan.isAddFundamentalDomain b volume), ZSpan.volume_real_fundamentalDomain]
      have : Matrix.of b = Ψᵀ := by ext i j; simp [hb]
      rw [this, det_transpose, hΨ]
    have hmem : ∀ v, v ∈ L ↔ ∃ z, v = Ψ *ᵥ cv ℝ z := fun v => by
      have key : ∀ z : Fin n → ℤ, Ψ *ᵥ cv ℝ z = ∑ i, z i • b i := fun z => by
        ext k
        simp [hb, mulVec, dotProduct, cv, Finset.sum_apply, mul_comm]
      constructor
      · intro hv
        obtain ⟨z, hz⟩ := (mem_span_range_iff_exists_fun ℤ).1 hv
        exact ⟨z, by rw [key, hz]⟩
      · rintro ⟨z, rfl⟩
        rw [key]
        exact sum_mem fun i _ => zsmul_mem (subset_span (Set.mem_range_self i)) _
    have h := ZLattice.prod_mul_measure_le_two_pow_mul_covolume L volume (n := n)
      (K := Metric.closedBall 0 1) (convex_closedBall _ _) (fun x hx => by simpa using hx)
      (Module.finrank_fin_fun ℝ).symm (a := fun i => Ψ *ᵥ cv ℝ (a i))
      (g := fun i => len Ψ (cv ℝ (a i)))
      (fun i => (hmem _).2 ⟨a i, rfl⟩) ha (fun i => len_nonneg Ψ _) (fun j v hv hlt => by
        obtain ⟨z, rfl⟩ := (hmem v).1 hv
        rw [gauge_closedBall zero_le_one, div_one] at hlt
        exact hgap j z hlt)
    rw [hcov, Real.volume_pi_closedBall _ zero_le_one] at h
    simp only [mul_one, Fintype.card_fin, ENNReal.ofReal_one] at h
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat] at h
    refine ENNReal.ofReal_le_one.1 ((ENNReal.mul_le_mul_iff_right (a := 2 ^ n) (by simp)
      (ENNReal.pow_ne_top (by simp))).1 ?_)
    rwa [mul_one, mul_comm]

end
end Inputs.BB
