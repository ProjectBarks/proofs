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

public import CubicKernel.Base
public import CubicKernel.Group.SL3
public import CubicKernel.Interface

@[expose] public section

/-! # Topology and bi-invariant Haar measure on SL3(R) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.Sh

noncomputable section

open MeasureTheory Measure Filter Topology
open scoped ENNReal NNReal

/-- `SL₃(ℝ)`. -/
abbrev GR := Matrix.SpecialLinearGroup (Fin 3) ℝ

/-- The matrix of `g`. -/
abbrev mt (g : GR) : Matrix (Fin 3) (Fin 3) ℝ := g.1

theorem cont_mt : Continuous mt := continuous_subtype_val

theorem cont_ent (i j : Fin 3) : Continuous fun g : GR ↦ mt g i j :=
  (cont_mt.matrix_elem i j)

theorem cont_mk {X : Type*} [TopologicalSpace X] {f : X → GR}
    (h : Continuous fun x ↦ mt (f x)) : Continuous f := continuous_induced_rng.2 h

/-- Frobenius size of `g - 1`. -/
def nrm (g : GR) : ℝ := ∑ i, ∑ j, |mt g i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j|

theorem nrm_nonneg (g : GR) : 0 ≤ nrm g :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem ent_le_nrm (g : GR) (i j : Fin 3) :
    |mt g i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ nrm g :=
  (Finset.single_le_sum (f := fun j ↦ |mt g i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
  (Finset.single_le_sum (f := fun i ↦ ∑ j, |mt g i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j|)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))

theorem nrm_le {g : GR} {r : ℝ}
    (h : ∀ i j, |mt g i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ r) : nrm g ≤ 9 * r := by
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h i j).trans ?_
  simp; linarith

theorem nrm_one : nrm 1 = 0 := by simp [nrm, mt]

theorem cont_nrm : Continuous nrm :=
  continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    ((cont_ent i j).sub continuous_const).abs

/-- The closed ball of radius `r` around `1`. -/
def ball (r : ℝ) : Set GR := {g | nrm g ≤ r}

theorem isClosed_ball (r : ℝ) : IsClosed (ball r) := isClosed_le cont_nrm continuous_const

theorem isCompact_ball (r : ℝ) : IsCompact (ball r) := by
  have hc : IsCompact (Set.matrix (m := Fin 3) (n := Fin 3) (Metric.closedBall (0 : ℝ) (r + 1))) :=
    (isCompact_closedBall _ _).matrix
  refine (Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage hc).of_isClosed_subset
    (isClosed_ball r) fun g hg i j ↦ ?_
  have h1 := (ent_le_nrm g i j).trans hg
  have h2 : |(1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 1 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (mt g i j) ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)]

theorem ball_mem_nhds {r : ℝ} (hr : 0 < r) : ball r ∈ 𝓝 (1 : GR) :=
  mem_of_superset ((isOpen_lt cont_nrm continuous_const).mem_nhds
    (show nrm 1 < r by rwa [nrm_one])) fun g hg ↦ le_of_lt (α := ℝ) hg

theorem exists_ball {K : Set GR} (hK : IsCompact K) : ∃ r, K ⊆ ball r :=
  (hK.bddAbove_image cont_nrm.continuousOn).imp fun r hr g hg ↦ hr ⟨g, hg, rfl⟩

instance : LocallyCompactSpace GR :=
  (isCompact_ball 1).locallyCompactSpace_of_mem_nhds_of_group (ball_mem_nhds one_pos)

instance : SecondCountableTopology GR := by
  have : SecondCountableTopology (Matrix (Fin 3) (Fin 3) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 3 → Fin 3 → ℝ))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 3)
    (R := ℝ)).isInducing.secondCountableTopology

instance : T2Space GR :=
  (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 3) (R := ℝ)).isEmbedding.t2Space

instance : MeasurableSpace GR := borel _
instance : BorelSpace GR := ⟨rfl⟩

/-- A tent bump of radius `r`. -/
def tent (r : ℝ) (g : GR) : ℝ := max (r - nrm g) 0

theorem tent_nonneg (r : ℝ) (g : GR) : 0 ≤ tent r g := le_max_right _ _

theorem cont_tent (r : ℝ) : Continuous (tent r) :=
  (continuous_const.sub cont_nrm).max continuous_const

theorem tent_supp {r : ℝ} {g : GR} (h : tent r g ≠ 0) : g ∈ ball r := by
  by_contra h'
  exact h (max_eq_right (sub_nonpos.2 (not_le.1 h').le))

theorem tent_pos {r : ℝ} {g : GR} (h : nrm g < r) : 0 < tent r g :=
  lt_max_of_lt_left (sub_pos.2 h)

theorem supp_of_ball {f : GR → ℝ} {r : ℝ} (h : ∀ g, f g ≠ 0 → g ∈ ball r) :
    HasCompactSupport f := HasCompactSupport.intro (isCompact_ball r) fun g hg ↦ by
  by_contra h'; exact hg (h g h')

theorem supp_tent (r : ℝ) : HasCompactSupport (tent r) := supp_of_ball fun _ ↦ tent_supp

/-- Haar measure. -/
def haar : Measure GR := Measure.haar

instance : haar.IsHaarMeasure := by unfold haar; infer_instance

theorem int_of {f : GR → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) : Integrable f haar :=
  hf.integrable_of_hasCompactSupport hs

theorem integral_tent_pos {r : ℝ} (hr : 0 < r) : 0 < ∫ g, tent r g ∂haar :=
  (cont_tent r).integral_pos_of_hasCompactSupport_nonneg_nonzero (supp_tent r)
    (tent_nonneg r) (x := 1) (tent_pos (by rwa [nrm_one])).ne'

/-- The modular function, measured on a test function. -/
theorem exists_mod (g : GR) : ∃ c : ℝ, ∀ f : GR → ℝ, ∫ x, f (x * g) ∂haar = c * ∫ x, f x ∂haar := by
  refine ⟨haarScalarFactor (haar.map (· * g)) haar, fun f ↦ ?_⟩
  have := isMulLeftInvariant_eq_smul (haar.map (· * g)) haar
  have h2 : ∫ x, f x ∂(haar.map (· * g)) = ∫ x, f (x * g) ∂haar :=
    (MeasurableEquiv.mulRight g).measurableEmbedding.integral_map f
  rw [← h2]
  conv_lhs => rw [this]
  rw [integral_smul_nnreal_measure]; rfl

/-- The modular function. -/
def modf (g : GR) : ℝ := (∫ x, tent 1 (x * g) ∂haar) / ∫ x, tent 1 x ∂haar

theorem int_right (g : GR) (f : GR → ℝ) : ∫ x, f (x * g) ∂haar = modf g * ∫ x, f x ∂haar := by
  obtain ⟨c, hc⟩ := exists_mod g
  rw [modf, hc, hc, mul_div_cancel_right₀ _ (integral_tent_pos one_pos).ne']

/-- The modular function as a homomorphism. -/
def modHom : GR →* ℝ where
  toFun := modf
  map_one' := by simp [modf, (integral_tent_pos one_pos).ne']
  map_mul' g h := by
    change modf _ = modf g * modf h
    rw [modf, show (fun x ↦ tent 1 (x * (g * h))) = fun x ↦ (fun y ↦ tent 1 (y * h)) (x * g) by
      simp [mul_assoc], int_right g fun y ↦ tent 1 (y * h), mul_div_assoc]; rfl

theorem modf_one (g : GR) : modf g = 1 := by
  have : g ∈ modHom.toHomUnits.ker :=
    (Abelianization.commutator_subset_ker _ : _ ≤ _)
      ((CubicKernel.Layers.sl3_commutator_eq_top (F := ℝ)).ge trivial)
  simpa [modHom] using congrArg Units.val (MonoidHom.mem_ker.1 this)

theorem integral_right (g : GR) (f : GR → ℝ) : ∫ x, f (x * g) ∂haar = ∫ x, f x ∂haar := by
  rw [int_right, modf_one, one_mul]

theorem integral_left (g : GR) (f : GR → ℝ) : ∫ x, f (g * x) ∂haar = ∫ x, f x ∂haar :=
  integral_mul_left_eq_self f g

end

end CubicKernel.Core.Sh
