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

public import OddDegreeKernel.Reduction.UnipCount
public import OddDegreeKernel.Reduction.Frame
import all OddDegreeKernel.Reduction.UnipCount

/-! Unipotent isometries act freely on pairs with distinct eigenvalues. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset

noncomputable section

variable {n : ℕ}

/-- `u` is upper unitriangular. -/
def UTri {R : Type} [CommRing R] (u : Mat n R) : Prop := ∀ i j, j ≤ i → u i j = (1 : Mat n R) i j

lemma utri_of_upper {u : Mat n ℤ} (h : Upper (u - 1)) : UTri u := fun i j hij =>
  sub_eq_zero.1 (h i j hij)

lemma UTri.mul {R : Type} [CommRing R] {u v : Mat n R} (hu : UTri u) (hv : UTri v) :
    UTri (u * v) := fun i j hij => by
  rw [Matrix.mul_apply, sum_eq_single i]
  · rw [hu i i le_rfl, hv i j hij, one_apply_eq, one_mul]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [hu i l h.le, one_apply_ne hl.symm, zero_mul]
    · rw [hv l j (hij.trans h.le), one_apply_ne (hij.trans_lt h).ne', mul_zero]
  · simp

lemma UTri.cast {u : Mat n ℤ} (hu : UTri u) : UTri (castM ℝ u) := fun i j hij => by
  rw [← castM_one, castM_apply, castM_apply, hu i j hij]

lemma utri_inv {u : Mat n ℤ} (hu : Upper (u - 1)) : ∃ w, UTri w ∧ u * w = 1 ∧ w * u = 1 := by
  have h : Upper (1 - u) := fun i j hij => by
    rw [← neg_sub, Matrix.neg_apply, hu i j hij, neg_zero]
  have e : u = 1 - (1 - u) := by abel
  refine ⟨geom (1 - u), fun i j hij => ?_, ?_, ?_⟩
  · rw [geom, Matrix.sum_apply, sum_eq_single 0]
    · rw [pow_zero]
    · intro k _ hk
      have : j.1 ≤ i.1 := hij
      exact h.pow k i j (by omega)
    · intro h0; exact absurd (mem_range.2 i.pos) h0
  · have := geom_mul h; rwa [← e] at this
  · have := geom_mul' h; rwa [← e] at this

/-- Eigenvalues of a unitriangular matrix are one. -/
lemma UTri.eig {w : Mat n ℝ} (hw : UTri w) {v : Fin n → ℝ} (hv : v ≠ 0) {t : ℝ}
    (h : w *ᵥ v = t • v) : t = 1 := by
  classical
  have hne : (univ.filter fun i => v i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv; exact ⟨i, by simpa using hi⟩
  set i := (univ.filter fun i => v i ≠ 0).max' hne
  have hi : v i ≠ 0 := (mem_filter.1 (max'_mem _ hne)).2
  have e := congrFun h i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at e
  rw [sum_eq_single i, hw i i le_rfl, one_apply_eq] at e
  · exact (mul_right_cancel₀ hi e).symm
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h' | h'
    · rw [hw i l h'.le, one_apply_ne hl.symm, zero_mul]
    · have : v l = 0 := by
        by_contra h0
        exact not_le.2 h' (le_max' _ l (by simpa using h0))
      rw [this, mul_zero]
  · simp

lemma eq_diagonal_of_commute {D : Mat n ℝ} {r : Fin n → ℝ} (hr : Function.Injective r)
    (h : D * diagonal r = diagonal r * D) : D = diagonal fun i => D i i := by
  ext i j
  rw [diagonal_apply]
  split_ifs with e
  · rw [e]
  · have := congrFun (congrFun h i) j
    rw [mul_diagonal, diagonal_mul, mul_comm (r i)] at this
    exact (mul_eq_mul_left_iff.1 this).resolve_left (hr.ne (Ne.symm e))

/-- A unitriangular matrix commuting with a diagonalizable one with distinct eigenvalues is
the identity. -/
lemma UTri.eq_one {w T F : Mat n ℝ} {r : Fin n → ℝ} (hw : UTri w) (hF : IsUnit F.det)
    (hr : Function.Injective r) (hT : T * F = F * diagonal r) (hc : w * T = T * w) : w = 1 := by
  have hT' : F⁻¹ * T = diagonal r * F⁻¹ := by
    calc F⁻¹ * T = F⁻¹ * (T * F) * F⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hF, Matrix.mul_one]
      _ = _ := by rw [hT, ← Matrix.mul_assoc, nonsing_inv_mul _ hF, Matrix.one_mul]
  have hD := eq_diagonal_of_commute (D := F⁻¹ * w * F) hr (by
    calc F⁻¹ * w * F * diagonal r = F⁻¹ * (w * T) * F := by
          rw [Matrix.mul_assoc, ← hT]; simp only [Matrix.mul_assoc]
      _ = (F⁻¹ * T) * w * F := by rw [hc]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hT']; simp only [Matrix.mul_assoc])
  set d := fun i => (F⁻¹ * w * F) i i
  have hwF : w * F = F * diagonal d := by
    rw [← hD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hF, Matrix.one_mul]
  have hd : d = fun _ => 1 := funext fun i => by
    refine hw.eig (v := cl F i) (fun h0 => hF.ne_zero (det_eq_zero_of_column_eq_zero i
      fun k => congrFun h0 k)) ?_
    rw [← mulVec_cl, hwF]; ext k; simp [cl, mul_comm]
  rw [hd, diagonal_one, Matrix.mul_one] at hwF
  have := congrArg (· * F⁻¹) hwF
  simpa [Matrix.mul_assoc, mul_nonsing_inv _ hF] using this

/-- The operator attached to a pair is conjugated by a change of basis. -/
lemma op_conj {N M P Q : Mat n ℝ} (hPQ : P * Q = 1) (hN : N * N = 1) (hP : pb P N = N) :
    N * M * P = P * (N * pb P M) := by
  have : N * Pᵀ = Q * N := by
    calc N * Pᵀ = N * Pᵀ * N * N := by rw [Matrix.mul_assoc _ N N, hN, Matrix.mul_one]
      _ = N * Pᵀ * N * (P * Q) * N := by rw [hPQ, Matrix.mul_one]
      _ = N * pb P N * Q * N := by simp only [pb, Matrix.mul_assoc]
      _ = _ := by rw [hP, hN, Matrix.one_mul]
  calc N * M * P = (P * Q) * N * M * P := by rw [hPQ, Matrix.one_mul]
    _ = P * (N * Pᵀ) * M * P := by rw [this]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [pb, Matrix.mul_assoc]

/-- Unipotent isometries act freely. -/
theorem eq_of_pb_eq {ν : ℕ} {M F : Mat n ℝ} {ε : Fin n → Bool} {r : Fin n → ℝ}
    (hF : Frame (anu n ν ℝ) M F ε r) (hr : Function.Injective r) {u v : Mat n ℤ}
    (hu : Iso (Anu n ν) u) (hv : Iso (Anu n ν) v) (hu' : Upper (u - 1)) (hv' : Upper (v - 1))
    (e : pb (castM ℝ u) M = pb (castM ℝ v) M) : u = v := by
  obtain ⟨w, hw, h1, h2⟩ := utri_inv hv'
  have hN : anu n ν ℝ * anu n ν ℝ = 1 := anu_mul_self ν
  have iu : pb (castM ℝ u) (anu n ν ℝ) = anu n ν ℝ := by rw [anu, ← castM_pb, hu.2]
  have iv : pb (castM ℝ v) (anu n ν ℝ) = anu n ν ℝ := by rw [anu, ← castM_pb, hv.2]
  have c1 : castM ℝ v * castM ℝ w = 1 := by rw [← castM_mul, h1, castM_one]
  have c2 : castM ℝ w * castM ℝ v = 1 := by rw [← castM_mul, h2, castM_one]
  have iw : pb (castM ℝ w) (anu n ν ℝ) = anu n ν ℝ := by
    conv_lhs => rw [← iv]
    rw [pb_pb, c1, pb_one]
  have iz : pb (castM ℝ (u * w)) (anu n ν ℝ) = anu n ν ℝ := by rw [castM_mul, ← pb_pb, iu, iw]
  have mz : pb (castM ℝ (u * w)) M = M := by rw [castM_mul, ← pb_pb, e, pb_pb, c1, pb_one]
  have hz : IsUnit (castM ℝ (u * w)).det := by
    rw [castM_det, det_of_upper fun i j hij => by
      rw [Matrix.sub_apply, (utri_of_upper hu').mul hw i j hij, sub_self]]
    simp
  have key := op_conj (M := M) (mul_nonsing_inv _ hz) hN iz
  rw [mz] at key
  have := ((utri_of_upper hu').mul hw).cast.eq_one hF.isUnit hr
    (hF.conj (T := anu n ν ℝ * M) (by rw [← Matrix.mul_assoc, hN, Matrix.one_mul])) key.symm
  have := castM_injective ℝ (this.trans (castM_one ℝ).symm)
  rw [← Matrix.mul_one u, ← h2, ← Matrix.mul_assoc, this, Matrix.one_mul]

end
end Inputs.BB
