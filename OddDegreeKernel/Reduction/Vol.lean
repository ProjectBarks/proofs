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

public import OddDegreeKernel.Reduction.Frame
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Congruence
import all TauCeti.Analysis.Matrix.Frobenius
import all TauCeti.Analysis.Matrix.PosDef
import all TauCeti.LinearAlgebra.Matrix.Congruence
import all TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import all TauCeti.LinearAlgebra.Matrix.TensorProduct
import all TauCeti.LinearAlgebra.Matrix.Trace.Partial
import all TauCeti.LinearAlgebra.Matrix.Triangular
import all TauCeti.MeasureTheory.Measure.Haar.OfBasis
import all TauCeti.MeasureTheory.Measure.SelfAdjointMatrix
import all TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic
import all TauCeti.MeasureTheory.Measure.SymmetricMatrix.Congruence
import all TauCeti.MeasureTheory.Measure.SymmetricMatrix.Lebesgue
import all TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef
import all TauCeti.Order.Preorder.Finite
import all TauCeti.Topology.Algebra.IsOpenUnits
import all TauCeti.Topology.Instances.Matrix

/-! Cone volumes: invariance and a covering bound. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset

noncomputable section

variable {n : ℕ}

open MeasureTheory

/-- The cone over `E`. -/
def cone (E : Set (Mat n ℝ)) : Set (SymIdx n → ℝ) :=
  {c | 0 < (symOf c).det ∧ (symOf c).det ≤ 1 ∧
    ((symOf c).det ^ (-(1 / (n : ℝ)))) • symOf c ∈ E}

lemma coneVol_eq (E : Set (Mat n ℝ)) : coneVol E = (volume (cone E)).toReal := rfl

/-- Coordinates of a symmetric matrix. -/
def coord (M : Mat n ℝ) : SymIdx n → ℝ := fun p => M p.1.1 p.1.2

lemma symm_symOf (c : SymIdx n → ℝ) : (symOf c)ᵀ = symOf c := by
  ext i j
  simp only [transpose_apply, symOf, of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h.le, not_le.2 h]
  · simp
  · simp [h.le, not_le.2 h]

lemma coord_symOf (c : SymIdx n → ℝ) : coord (symOf c) = c := by
  ext ⟨⟨i, j⟩, h⟩; simp [coord, symOf, h]

lemma symOf_coord {M : Mat n ℝ} (hM : Mᵀ = M) : symOf (coord M) = M := by
  ext i j
  simp only [symOf, of_apply, coord]
  split_ifs
  · rfl
  · exact congrFun (congrFun hM i) j

/-- Congruence in coordinates. -/
def congL (P : Mat n ℝ) : (SymIdx n → ℝ) →ₗ[ℝ] (SymIdx n → ℝ) :=
  (TauCeti.symmetricCoordinates n).toLinearEquiv.toLinearMap ∘ₗ
    symmetricCongruenceLinearMap Pᵀ ∘ₗ (TauCeti.symmetricCoordinates n).symm.toLinearEquiv.toLinearMap

lemma coe_symm_coord (c : SymIdx n → ℝ) :
    ((TauCeti.symmetricCoordinates n).symm c : Mat n ℝ) = symOf c := by
  ext i j
  rcases le_total i j with h | h
  · rw [TauCeti.coe_symmetricCoordinates_symm_apply_of_le n c h]; simp [symOf, h]
  · rw [TauCeti.coe_symmetricCoordinates_symm_apply_of_ge n c h]
    have := congrFun (congrFun (symm_symOf c) i) j
    rw [transpose_apply] at this
    rw [← this]; simp [symOf, h]

lemma symOf_congL (P : Mat n ℝ) (c : SymIdx n → ℝ) : symOf (congL P c) = pb P (symOf c) := by
  have : congL P c = coord (pb P (symOf c)) := by
    ext p
    simp only [congL, LinearMap.comp_apply, LinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_toLinearEquiv, TauCeti.symmetricCoordinates_apply,
      coe_symmetricCongruenceLinearMap_apply, coe_symm_coord, transpose_transpose]
    rfl
  rw [this, symOf_coord (isSymm_pb _ (symm_symOf c))]

lemma det_pb_of_abs {P : Mat n ℝ} (hP : |P.det| = 1) (M : Mat n ℝ) : (pb P M).det = M.det := by
  rw [det_pb, ← sq_abs, hP]; simp

lemma volume_cone_preimage {P : Mat n ℝ} (hP : |P.det| = 1) (E : Set (Mat n ℝ)) :
    volume (cone (pb P ⁻¹' E)) = volume (cone E) := by
  have : cone (pb P ⁻¹' E) = congL P ⁻¹' cone E := by
    ext c
    simp only [cone, Set.mem_setOf_eq, Set.mem_preimage, symOf_congL, det_pb_of_abs hP, pb_smul]
  have hd : LinearMap.det (congL P) = P.det ^ (n + 1) := by
    have := LinearMap.det_conj (symmetricCongruenceLinearMap Pᵀ)
      (TauCeti.symmetricCoordinates n).toLinearEquiv
    rw [det_symmetricCongruenceLinearMap, det_transpose] at this
    exact this
  rw [this, Measure.addHaar_preimage_linearMap _ (by
    rw [hd]; exact pow_ne_zero _ (isUnit_det_of_abs hP).ne_zero), hd, abs_inv, abs_pow, hP]
  simp

/-! ### Covering -/

/-- Volume bound for a set covered through a parametrization by the same number of
coordinates. -/
lemma volume_le_of_cover {ι : Type} [Fintype ι] (S : Set (ι → ℝ)) (rel : (ι → ℝ) → (ι → ℝ) → Prop)
    (w h : ι → ℝ) {R : ℝ} (hw : ∀ k, 0 ≤ w k) (hh : ∀ k, 0 < h k) (hR : 0 ≤ R)
    (hcov : ∀ c ∈ S, ∃ p, rel p c ∧ ∀ k, |p k| ≤ w k)
    (hlip : ∀ p c p' c', rel p c → rel p' c' → (∀ k, |p k - p' k| ≤ h k) →
      ∀ k, |c k - c' k| ≤ R) :
    volume S ≤ ENNReal.ofReal ((∏ k, (2 * w k / h k + 1)) * (2 * R) ^ Fintype.card ι) := by
  classical
  let idx : (ι → ℝ) → ι → ℕ := fun p k => ⌊(p k + w k) / h k⌋₊
  let box : Finset (ι → ℕ) := Fintype.piFinset fun k => range (⌊2 * w k / h k⌋₊ + 1)
  let good : (ι → ℕ) → (ι → ℝ) → Prop := fun b c => ∃ p : ι → ℝ, rel p c ∧ (∀ k, |p k| ≤ w k) ∧ idx p = b
  have hnn : ∀ p : ι → ℝ, (∀ k, |p k| ≤ w k) → ∀ k, 0 ≤ (p k + w k) / h k := fun p hp k =>
    div_nonneg (by linarith [(abs_le.1 (hp k)).1]) (hh k).le
  have hsub : S ⊆ ⋃ b ∈ box, Metric.closedBall (Classical.epsilon (good b)) R := fun c hc => by
    obtain ⟨p, hp, hpw⟩ := hcov c hc
    refine Set.mem_iUnion₂.2 ⟨idx p, Fintype.mem_piFinset.2 fun k => mem_range.2
      (Nat.lt_succ_of_le (Nat.floor_mono ?_)), ?_⟩
    · exact div_le_div_of_nonneg_right (by linarith [(abs_le.1 (hpw k)).2]) (hh k).le
    · obtain ⟨p', hp', hpw', e⟩ := Classical.epsilon_spec (p := good (idx p)) ⟨c, p, hp, hpw, rfl⟩
      rw [Metric.mem_closedBall, dist_pi_le_iff hR]
      intro k
      rw [Real.dist_eq]
      refine hlip p c p' _ hp hp' (fun k => ?_) k
      have e' : ⌊(p' k + w k) / h k⌋₊ = ⌊(p k + w k) / h k⌋₊ := congrFun e k
      have a1 := Nat.floor_le (hnn p hpw k); have a2 := Nat.lt_floor_add_one ((p k + w k) / h k)
      have b1 := Nat.floor_le (hnn p' hpw' k)
      have b2 := Nat.lt_floor_add_one ((p' k + w k) / h k)
      rw [e'] at b1 b2
      have : |(p k + w k) / h k - (p' k + w k) / h k| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      rwa [← sub_div, abs_div, abs_of_pos (hh k), div_le_one (hh k), add_sub_add_right_eq_sub] at this
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [Real.volume_pi_closedBall _ hR, sum_const, nsmul_eq_mul]
  have hcard : (box.card : ℝ) ≤ ∏ k, (2 * w k / h k + 1) := by
    simp only [box, Fintype.card_piFinset, card_range]
    push_cast
    refine prod_le_prod₀ (fun _ _ => by positivity) fun k _ => ?_
    have := hw k; have := hh k
    gcongr; exact Nat.floor_le (by positivity)
  rw [ENNReal.ofReal_mul' (by positivity)]
  gcongr
  rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcard

end
end Inputs.BB
