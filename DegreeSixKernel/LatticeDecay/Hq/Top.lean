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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LatticeDecay.Hq.Grp
public import DegreeSixKernel.LatticeDecay.Sh.Haar
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Topology and size on `SL₃(ℍ)` -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace LatticeDecay.Hq

open Matrix TauCeti Quaternion Filter Topology LatticeDecay.Sh
open scoped Quaternion

noncomputable section
/-- A real basis of `ℍ³`. -/
abbrev bs := Module.Free.chooseBasis ℝ (Fin 3 → ℍ)

/-- The index type of `bs`. -/
abbrev Ix := Module.Free.ChooseBasisIndex ℝ (Fin 3 → ℍ)

/-- The real matrix of a quaternionic matrix. -/
def rm : MH →ₗ[ℝ] Matrix Ix Ix ℝ where
  toFun A := LinearMap.toMatrix bs bs (act A)
  map_add' A B := by
    rw [← map_add]; congr 1; exact LinearMap.ext fun w ↦ add_mulVec A B w
  map_smul' r A := by
    rw [RingHom.id_apply, ← map_smul]; congr 1; exact LinearMap.ext fun w ↦ smul_mulVec r A w

theorem cont_rm : Continuous rm := rm.continuous_of_finiteDimensional

theorem det_rm (A : MH) : (rm A).det = rdet A := LinearMap.det_toMatrix bs _

theorem cont_rdet : Continuous rdet := by
  rw [show (rdet : MH → ℝ) = fun A ↦ (rm A).det from funext fun A ↦ (det_rm A).symm]
  exact cont_rm.matrix_det

/-- Recover a quaternionic matrix from its real matrix. -/
def unrm : Matrix Ix Ix ℝ →ₗ[ℝ] MH where
  toFun B := Matrix.of fun i j ↦ Matrix.toLin bs bs B (Pi.single j 1) i
  map_add' A B := by ext i j <;> simp
  map_smul' r A := by ext i j <;> simp

theorem unrm_rm (A : MH) : unrm (rm A) = A := by
  refine Matrix.ext fun i j ↦ ?_
  change Matrix.toLin bs bs (LinearMap.toMatrix bs bs (act A)) (Pi.single j 1) i = _
  rw [Matrix.toLin_toMatrix, act_apply, mulVec_single_one]; rfl

theorem rm_mul (A B : MH) : rm (A * B) = rm A * rm B := by
  change LinearMap.toMatrix bs bs (act (A * B)) = _
  rw [map_mul, LinearMap.toMatrix_mul]; rfl

theorem rm_one : rm 1 = 1 := by
  change LinearMap.toMatrix bs bs (act 1) = _
  rw [map_one, LinearMap.toMatrix_one]

/-- The inverse, as a function on all matrices. -/
def minv (A : MH) : MH := unrm (rm A)⁻¹

theorem mt_inv (g : SLH) : mt g⁻¹ = minv (mt g) := by
  rw [minv, inv_eq_left_inv (by rw [← rm_mul, mt_inv_mul, rm_one]), unrm_rm]

theorem cont_minv : ContinuousOn minv {A | rdet A = 1} := by
  refine unrm.continuous_of_finiteDimensional.comp_continuousOn fun A hA ↦ ?_
  have hA' : (rm A).det = 1 := (det_rm A).trans hA
  have : ContinuousAt Inv.inv (rm A) := continuousAt_matrix_inv _ (by
    rw [hA', Ring.inverse_eq_inv']; exact continuousAt_inv₀ one_ne_zero)
  exact (this.comp cont_rm.continuousAt).continuousWithinAt

theorem cont_mt : Continuous mt := Units.continuous_val.comp continuous_subtype_val

theorem rdet_mt (g : SLH) : rdet (mt g) = 1 := mem_slH.1 g.2

/-- Continuity into `SL₃(ℍ)` is continuity of the matrix. -/
theorem cont_of_mt {X : Type*} [TopologicalSpace X] {f : X → SLH}
    (h : Continuous fun x ↦ mt (f x)) : Continuous f := by
  refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨h, ?_⟩)
  change Continuous fun x ↦ mt (f x)⁻¹
  simp only [mt_inv]
  exact cont_minv.comp_continuous h fun x ↦ rdet_mt _

theorem isEmbedding_emb : IsEmbedding fun g : SLH ↦ Units.embedProduct MH (g : GH) :=
  Units.isEmbedding_embedProduct.comp IsEmbedding.subtypeVal

instance : SecondCountableTopology SLH :=
  have : SecondCountableTopology MH := inferInstanceAs (SecondCountableTopology (Fin 3 → Fin 3 → ℍ))
  have : SecondCountableTopology MHᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  isEmbedding_emb.isInducing.secondCountableTopology

/-- Preimages of compact sets of matrices are compact. -/
theorem isCompact_pre {K : Set MH} (hK : IsCompact K) : IsCompact (mt ⁻¹' K) := by
  set K' := K ∩ {A | rdet A = 1}
  have hK' : IsCompact K' := hK.inter_right (isClosed_eq cont_rdet continuous_const)
  let φ : MH → MH × MHᵐᵒᵖ := fun A ↦ (A, MulOpposite.op (minv A))
  have hφ : ContinuousOn φ K' := continuousOn_id.prodMk
    (MulOpposite.continuous_op.comp_continuousOn (cont_minv.mono Set.inter_subset_right))
  have e : (fun g : SLH ↦ Units.embedProduct MH (g : GH)) '' (mt ⁻¹' K) =
      φ '' K' ∩ Set.range (Units.embedProduct MH) := by
    ext p
    constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨⟨mt g, ⟨hg, rdet_mt g⟩, ?_⟩, _, rfl⟩
      simp only [φ, ← mt_inv]; rfl
    · rintro ⟨⟨A, hA, rfl⟩, u, hu⟩
      have hu' : (u : MH) = A := congrArg Prod.fst hu
      exact ⟨⟨u, mem_slH.2 (hu' ▸ hA.2)⟩, show (u : MH) ∈ K from hu' ▸ hA.1, hu⟩
  rw [isEmbedding_emb.isCompact_iff, e]
  exact (hK'.image_of_continuousOn hφ).inter_right
    Units.isClosedEmbedding_embedProduct.isClosed_range

/-- The entries of a matrix. -/
def ent (A : MH) : Fin 3 × Fin 3 → ℍ := fun p ↦ A p.1 p.2

/-- Size of `g`. -/
def sz (g : SLH) : ℝ := ‖ent (mt g - 1)‖

theorem cont_ent {X : Type*} [TopologicalSpace X] {f : X → MH} (h : Continuous f) :
    Continuous fun x ↦ ent (f x) := continuous_pi fun p ↦ h.matrix_elem p.1 p.2

theorem cont_sz : Continuous sz := (cont_ent (cont_mt.sub continuous_const)).norm

theorem sz_nonneg (g : SLH) : 0 ≤ sz g := norm_nonneg _

theorem ent_le_sz (g : SLH) (i j : Fin 3) : ‖mt g i j - (1 : MH) i j‖ ≤ sz g :=
  norm_le_pi_norm (ent (mt g - 1)) (i, j)

theorem sz_le {g : SLH} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i j, ‖mt g i j - (1 : MH) i j‖ ≤ r) :
    sz g ≤ r := (pi_norm_le_iff_of_nonneg hr).2 fun p ↦ h p.1 p.2

theorem norm_one_le (i j : Fin 3) : ‖(1 : MH) i j‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem ent_le {g : SLH} {r : ℝ} (h : sz g ≤ r) (i j : Fin 3) : ‖mt g i j‖ ≤ r + 1 := by
  linarith [norm_sub_norm_le (mt g i j) ((1 : MH) i j), ent_le_sz g i j, norm_one_le i j]

theorem sz_le_of {g : SLH} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i j, ‖mt g i j‖ ≤ r) : sz g ≤ r + 1 :=
  sz_le (by linarith) fun i j ↦ (norm_sub_le _ _).trans (add_le_add (h i j) (norm_one_le i j))

theorem isCompact_sz (r : ℝ) : IsCompact {g : SLH | sz g ≤ r} :=
  (isCompact_pre (isCompact_closedBall (0 : ℍ) (r + 1)).matrix).of_isClosed_subset
    (isClosed_le cont_sz continuous_const) fun _ hg i j ↦ mem_closedBall_zero_iff.2 (ent_le hg i j)

instance : Amb SLH where
  ms := borel _
  borel := @BorelSpace.mk _ _ (borel _) rfl
  nrm := sz
  nrm_one := by
    refine le_antisymm (sz_le le_rfl fun i j ↦ by simp) (sz_nonneg _)
  cont_nrm := cont_sz
  compact := isCompact_sz
  perf φ g := hom_eq_one φ g

theorem sz_tv {i j : Fin 3} (h : i ≠ j) (c : ℍ) : sz (tv h c) ≤ ‖c‖ := by
  refine sz_le (norm_nonneg _) fun a b ↦ ?_
  rw [mt_tv, Matrix.add_apply, add_sub_cancel_left, Matrix.single_apply]
  split_ifs <;> simp

theorem cont_tv {i j : Fin 3} (h : i ≠ j) : Continuous (tv h) :=
  cont_of_mt (show Continuous fun c : ℍ ↦ (1 : MH) + Matrix.single i j c from
    continuous_const.add (continuous_matrix fun a b ↦ by
      change Continuous fun c : ℍ ↦ Matrix.single i j c a b
      simp only [Matrix.single_apply]
      split_ifs
      exacts [continuous_id, continuous_const]))

end

end LatticeDecay.Hq
end
