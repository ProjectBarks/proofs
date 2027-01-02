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

public import ThinPart.OrbitGeom.BallVol
public import ThinPart.GapTheory.GroupWalk

@[expose] public section

set_option linter.all false

/-!
# The operator length on the adjoint group

`opLen c` is the length function `log (max ‖g‖ ‖g⁻¹‖)` on the adjoint group, for the operator
norm attached to the sup norm. It is continuous, its balls are compact and grow at most
exponentially, and it is controlled by the Riemannian distance. Hence the thin part for the
Riemannian distance lies in the thin set for the operator length.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace OrbitGeom

open Matrix Finset ThinPart MeasureTheory Filter Topology Set
open scoped ENNReal

variable {n : ℕ} {c : Bracket n ℝ}

/-- A matrix as a continuous linear map. -/
noncomputable def opL : Mat n ℝ →ₗ[ℝ] (Vec n ℝ →L[ℝ] Vec n ℝ) :=
  (LinearMap.toContinuousLinearMap : (Vec n ℝ →ₗ[ℝ] Vec n ℝ) ≃ₗ[ℝ] _).toLinearMap ∘ₗ
    toLin'.toLinearMap

/-- The operator norm of a matrix for the sup norm. -/
noncomputable def opNorm (A : Mat n ℝ) : ℝ := ‖opL A‖

theorem opNorm_nonneg (A : Mat n ℝ) : 0 ≤ opNorm A := norm_nonneg _

theorem norm_mulVec_le (A : Mat n ℝ) (u : Vec n ℝ) : ‖A *ᵥ u‖ ≤ opNorm A * ‖u‖ :=
  (opL A).le_opNorm u

theorem opNorm_le {A : Mat n ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ u, ‖A *ᵥ u‖ ≤ b * ‖u‖) :
    opNorm A ≤ b := ContinuousLinearMap.opNorm_le_bound _ hb h

theorem opNorm_mul_le (A B : Mat n ℝ) : opNorm (A * B) ≤ opNorm A * opNorm B :=
  opNorm_le (mul_nonneg (opNorm_nonneg A) (opNorm_nonneg B)) fun u => by
    rw [← mulVec_mulVec, mul_assoc]
    exact (norm_mulVec_le A _).trans
      (mul_le_mul_of_nonneg_left (norm_mulVec_le B u) (opNorm_nonneg A))

theorem opNorm_one_le : opNorm (1 : Mat n ℝ) ≤ 1 := opNorm_le zero_le_one (by simp)

theorem continuous_opNorm : Continuous (opNorm : Mat n ℝ → ℝ) :=
  (opL : Mat n ℝ →ₗ[ℝ] _).continuous_of_finiteDimensional.norm

/-- The larger of the operator norms of `g` and `g⁻¹`, at least one. -/
noncomputable def opSize (g : AdjointGroup c) : ℝ := max 1 (max (opNorm (mat g)) (opNorm (mat g⁻¹)))

theorem one_le_opSize (g : AdjointGroup c) : 1 ≤ opSize g := le_max_left _ _

theorem opSize_pos (g : AdjointGroup c) : 0 < opSize g := zero_lt_one.trans_le (one_le_opSize g)

theorem opNorm_le_opSize (g : AdjointGroup c) : opNorm (mat g) ≤ opSize g :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem opSize_inv (g : AdjointGroup c) : opSize g⁻¹ = opSize g := by
  rw [opSize, opSize, inv_inv, max_comm (opNorm _)]

theorem opSize_le {g : AdjointGroup c} {b : ℝ} (hb : 1 ≤ b) (h1 : opNorm (mat g) ≤ b)
    (h2 : opNorm (mat g⁻¹) ≤ b) : opSize g ≤ b := max_le hb (max_le h1 h2)

theorem opSize_mul_le (g h : AdjointGroup c) : opSize (g * h) ≤ opSize g * opSize h := by
  refine opSize_le (one_le_mul_of_one_le_of_one_le (one_le_opSize g) (one_le_opSize h)) ?_ ?_
  · exact (opNorm_mul_le _ _).trans (mul_le_mul (opNorm_le_opSize g) (opNorm_le_opSize h)
      (opNorm_nonneg _) (opSize_pos g).le)
  · rw [_root_.mul_inv_rev, mul_comm (opSize g)]
    exact (opNorm_mul_le _ _).trans (mul_le_mul (opNorm_le_opSize h⁻¹ |>.trans_eq (opSize_inv h))
      ((opNorm_le_opSize g⁻¹).trans_eq (opSize_inv g)) (opNorm_nonneg _) (opSize_pos h).le)

variable (c) in
/-- The operator length `log (max ‖g‖ ‖g⁻¹‖)`. -/
noncomputable def opLen : GapTheory.Len (AdjointGroup c) where
  len g := Real.log (opSize g)
  len_one := by
    rw [show opSize (1 : AdjointGroup c) = 1 from
      le_antisymm (opSize_le le_rfl opNorm_one_le (by rw [inv_one]; exact opNorm_one_le))
        (one_le_opSize _), Real.log_one]
  len_inv g := by rw [opSize_inv]
  len_mul g h := by
    rw [← Real.log_mul (opSize_pos g).ne' (opSize_pos h).ne']
    exact Real.log_le_log (opSize_pos _) (opSize_mul_le g h)

theorem exp_opLen (g : AdjointGroup c) : Real.exp ((opLen c).len g) = opSize g :=
  Real.exp_log (opSize_pos g)

theorem norm_mulVec_le_opLen (g : AdjointGroup c) (u : Vec n ℝ) :
    ‖mat g *ᵥ u‖ ≤ Real.exp ((opLen c).len g) * ‖u‖ := by
  rw [exp_opLen]
  exact (norm_mulVec_le _ u).trans
    (mul_le_mul_of_nonneg_right (opNorm_le_opSize g) (norm_nonneg _))

theorem opLen_le {g : AdjointGroup c} {r : ℝ} (hr : 0 ≤ r)
    (h1 : ∀ u, ‖mat g *ᵥ u‖ ≤ Real.exp r * ‖u‖) (h2 : ∀ u, ‖mat g⁻¹ *ᵥ u‖ ≤ Real.exp r * ‖u‖) :
    (opLen c).len g ≤ r :=
  (Real.log_le_iff_le_exp (opSize_pos g)).2 (opSize_le (Real.one_le_exp hr)
    (opNorm_le (Real.exp_pos r).le h1) (opNorm_le (Real.exp_pos r).le h2))

theorem continuous_opLen : Continuous (opLen c).len :=
  (continuous_const.max ((continuous_opNorm.comp continuous_mat).max
    (continuous_opNorm.comp (continuous_mat.comp continuous_inv)))).log
    fun g => (opSize_pos g).ne'

theorem mem_entBall_of_opLen_le {g : AdjointGroup c} {r : ℝ} (h : (opLen c).len g ≤ r) :
    g ∈ entBall c r :=
  ⟨entLe_of_norm fun u => (norm_mulVec_le_opLen g u).trans (by gcongr),
    entLe_of_norm fun u => (norm_mulVec_le_opLen g⁻¹ u).trans (by
      rw [(opLen c).len_inv]; gcongr)⟩

theorem isCompact_opLen_le (hc : IsSemisimple c) (r : ℝ) :
    IsCompact {g : AdjointGroup c | (opLen c).len g ≤ r} :=
  (isCompact_entLe hc (Real.exp r)).of_isClosed_subset
    (isClosed_le continuous_opLen continuous_const) fun _ h => (mem_entBall_of_opLen_le h).1

/-- Balls for the operator length grow at most exponentially. -/
theorem exists_measure_opLen_le (hc : IsSemisimple c) (μ : Measure (AdjointGroup c))
    [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : AdjointGroup c) (r : ℝ), 0 ≤ r →
      μ {h | (opLen c).len (g⁻¹ * h) ≤ r} ≤ ENNReal.ofReal (Real.exp (C * (r + 1))) := by
  obtain ⟨C, hC, h⟩ := exists_measure_entBall_le hc μ
  refine ⟨C, hC, fun g r hr => ?_⟩
  refine (measure_mono (s := _) (t := (fun x => g⁻¹ * x) ⁻¹' entBall c r)
    fun _ hh => mem_entBall_of_opLen_le hh).trans ?_
  rw [measure_preimage_mul]; exact h r hr

/-- In a discrete subgroup, only finitely many elements move a point by a bounded amount. -/
theorem finite_opLen_le (hc : IsSemisimple c) (Γ : Subgroup (AdjointGroup c))
    [DiscreteTopology Γ] (R : ℝ) (x : AdjointGroup c) :
    {g : Γ | (opLen c).len (x⁻¹ * (g * x)) ≤ R}.Finite := by
  have hcl : IsClosed (Γ : Set (AdjointGroup c)) := Subgroup.isClosed_of_discreteTopology
  have hcomp : IsCompact ((fun y => x⁻¹ * (y * x)) ⁻¹' {g | (opLen c).len g ≤ R}) :=
    ((Homeomorph.mulRight x).trans (Homeomorph.mulLeft x⁻¹)).isCompact_preimage.2
      (isCompact_opLen_le hc R)
  exact (hcl.isClosedEmbedding_subtypeVal.isCompact_preimage hcomp).finite_of_discrete

/-! ### Comparison with the Riemannian distance -/

variable {K : Subgroup (AdjointGroup c)} {Q : Mat n ℝ}

theorem exists_opLen_le_of_dist_le (hc : IsSemisimple c) (hK : IsMaxCompact K)
    (hQ : IsInvMetric c K Q) : ∃ C : ℝ, 0 < C ∧ ∀ (g h : AdjointGroup c) (r : ℝ), 0 ≤ r →
      ThinPart.dist c K Q g h ≤ ENNReal.ofReal r → (opLen c).len (g⁻¹ * h) ≤ C * (r + 1) := by
  obtain ⟨C, hC, H⟩ := exists_norm_le_of_dist_le hc hK hQ
  refine ⟨C, hC, fun g h r hr hd => opLen_le (by positivity) (fun u => (H g h r hr hd u).1)
    fun u => ?_⟩
  rw [_root_.mul_inv_rev, inv_inv]; exact (H g h r hr hd u).2

/-- The thin part for the Riemannian distance lies in the thin set for the operator length. -/
theorem exists_thinPart_subset (hc : IsSemisimple c) (hK : IsMaxCompact K)
    (hQ : IsInvMetric c K Q) : ∃ C : ℝ, 0 < C ∧ ∀ (Γ : Subgroup (AdjointGroup c)) (R : ℝ),
      0 ≤ R → thinPart c K Q Γ R ⊆ @GapTheory.thinSet Γ _ _ (opLen c).toPDist _ (C * (R + 1)) := by
  obtain ⟨C, hC, h⟩ := exists_opLen_le_of_dist_le hc hK hQ
  refine ⟨2 * C, by positivity, ?_⟩
  rintro Γ R hR x ⟨δ, hδ, hne, hd⟩
  refine ⟨⟨δ, hδ⟩, fun e => hne (congrArg Subtype.val e), ?_⟩
  exact (h x (δ * x) (2 * R) (by positivity) hd).trans (by nlinarith)

end OrbitGeom
