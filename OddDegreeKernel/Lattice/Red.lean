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

public import OddDegreeKernel.Lattice.Base
public import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Existence
import all OddDegreeKernel.Lattice.Base
import all TauCeti.Algebra.Module.Submodule.Int
import all TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Basic
import all TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Decomposition
import all TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Existence
import all TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Unique
import all TauCeti.LinearAlgebra.Matrix.Range

/-! # Reduction of lattice bases -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace DirectPart.K
open Matrix Finset LayerPart.Sh Inputs.BB
open Inputs (castM)
noncomputable section
variable {n : ℕ}

/-- Every nonsingular integer matrix is upper triangular times unimodular. -/
theorem exists_upper {A : MZ n} (hA : A.det ≠ 0) :
    ∃ H U U' : MZ n, (∀ i j, j < i → H i j = 0) ∧ (∀ i, 0 < H i i) ∧ U * U' = 1 ∧
      (U.det = 1 ∨ U.det = -1) ∧ A = H * U := by
  obtain ⟨k, H, U, h⟩ := exists_isHermiteDecomposition A
  have hk : k = n := by rw [← h.rank_eq, rank_of_det_ne_zero hA, Fintype.card_fin]
  subst hk
  refine ⟨H, (↑U⁻¹ : MZ k), U, fun i j hij => h.isHermiteNormalForm.isUpperTriangular hij,
    h.isHermiteNormalForm.diag_pos, h.inv_mul, ?_, ?_⟩
  · exact Int.isUnit_iff.1 (isUnit_det_of_right_inverse h.inv_mul)
  · have := h.eq_hermitePad_mul
    rwa [hermitePad_self] at this

/-- Rounding in an adapted flag: `v` has lower triangular rows. -/
theorem exists_round {v : MZ n} (hv : ∀ i j, i < j → v i j = 0) (hd : ∀ i, 0 < v i i)
    (j : Fin n) :
    ∃ (w : Fin n → ℤ) (t : Fin n → ℝ), w j = 1 ∧ (∀ i, j < i → w i = 0) ∧
      (∀ i, |t i| ≤ 1) ∧ (∀ i, j < i → t i = 0) ∧
      ∀ l : Fin n, (w l : ℝ) = ∑ i, t i * v i l := by
  have key : ∀ d : ℕ, d ≤ j → ∃ (w : Fin n → ℤ) (t : Fin n → ℝ), w j = 1 ∧
      (∀ i, j < i → w i = 0) ∧ (∀ i, |t i| ≤ 1) ∧ (∀ i, j < i → t i = 0) ∧
      (∀ i : Fin n, i.1 + d < j.1 → t i = 0) ∧
      ∀ l : Fin n, j.1 ≤ l.1 + d → (w l : ℝ) = ∑ i, t i * v i l := by
    intro d
    induction d with
    | zero =>
      intro _
      have h1 : (1 : ℝ) ≤ v j j := by exact_mod_cast hd j
      refine ⟨Pi.single j 1, Pi.single j (1 / v j j), by simp, fun i hi => by
        simp [hi.ne'], fun i => ?_, fun i hi => by simp [hi.ne'], fun i hi => ?_,
        fun l hl => ?_⟩
      · by_cases hi : i = j
        · subst hi
          rw [Pi.single_eq_same, abs_of_pos (by positivity), div_le_one (by positivity)]
          exact h1
        · simp [hi]
      · have : i ≠ j := fun h => by subst h; omega
        simp [this]
      · rw [sum_eq_single j (fun i _ hi => by simp [hi]) (by simp), Pi.single_eq_same]
        rcases (show j ≤ l from hl).eq_or_lt with rfl | hl
        · rw [Pi.single_eq_same]; field_simp; simp
        · rw [hv j l hl]; simp [hl.ne']
    | succ d ih =>
      intro hdj
      obtain ⟨w, t, w1, w2, t1, t2, t3, e⟩ := ih (by omega)
      let m : Fin n := ⟨j.1 - (d + 1), by omega⟩
      have hmv : m.1 = j.1 - (d + 1) := rfl
      have hmj : m < j := by rw [Fin.lt_def]; omega
      have h1 : (1 : ℝ) ≤ v m m := by exact_mod_cast hd m
      set r : ℝ := ∑ i, t i * v i m with hr
      set z : ℤ := ⌈r⌉ with hz
      have z1 : r ≤ z := Int.le_ceil r
      have z2 : (z : ℝ) < r + 1 := Int.ceil_lt_add_one r
      set c : ℝ := (z - r) / v m m with hc
      have c0 : 0 ≤ c := div_nonneg (by linarith) (by linarith)
      have c1 : c ≤ 1 := by rw [hc, div_le_one (by linarith)]; linarith
      have esum : ∀ l, ∑ i, Function.update t m c i * (v i l : ℝ) =
          ∑ i, t i * v i l + c * v m l := by
        intro l
        have : Function.update t m c = t + Pi.single m c := by
          ext i; by_cases hi : i = m
          · subst hi; simp [t3 m (by omega)]
          · simp [hi]
        rw [this]
        simp only [Pi.add_apply, add_mul, sum_add_distrib]
        rw [sum_eq_single m (f := fun i => (Pi.single m c : Fin n → ℝ) i * v i l)
          (fun i _ hi => by simp [hi]) (by simp), Pi.single_eq_same]
      refine ⟨Function.update w m z, Function.update t m c, ?_, fun i hi => ?_,
        fun i => ?_, fun i hi => ?_, fun i hi => ?_, fun l hl => ?_⟩
      · rw [Function.update_of_ne hmj.ne', w1]
      · rw [Function.update_of_ne (hmj.trans hi).ne', w2 i hi]
      · by_cases hi : i = m
        · subst hi
          rw [Function.update_self, abs_of_nonneg c0]; exact c1
        · rw [Function.update_of_ne hi]; exact t1 i
      · rw [Function.update_of_ne (hmj.trans hi).ne', t2 i hi]
      · have : i ≠ m := fun h => by subst h; omega
        rw [Function.update_of_ne this]; exact t3 i (by omega)
      · rw [esum]
        by_cases hl' : l = m
        · subst hl'
          rw [Function.update_self, ← hr, hc, div_mul_cancel₀ _ (by linarith)]; ring
        · have hne : l.1 ≠ m.1 := fun h => hl' (Fin.ext h)
          have hml : m < l := by rw [Fin.lt_def]; omega
          rw [Function.update_of_ne hl', hv m l hml, e l (by omega)]; simp
  obtain ⟨w, t, a, b, c, d, -, e⟩ := key j.1 le_rfl
  exact ⟨w, t, a, b, c, d, fun l => e l (by omega)⟩

lemma det_lower {W : MZ n} (h1 : ∀ i, W i i = 1) (h2 : ∀ i j, i < j → W i j = 0) :
    W.det = 1 := by
  rw [det_of_lowerTriangular W fun i j hij => h2 i j hij]
  simp [h1]

/-- A reduced basis: row `i` of `γ g` has size at most `n λ i`, with `λ` monotone and
`∏ λ ≤ 1`. -/
theorem exists_reduced [NeZero n] (g : GR n) :
    ∃ (γ : GZ n) (l : Fin n → ℝ), Monotone l ∧ (∀ i, 0 < l i) ∧ ∏ i, l i ≤ 1 ∧
      ∀ i k, |mt (inc γ * g) i k| ≤ n * l i := by
  have hg : |(mt g)ᵀ.det| = 1 := by rw [det_transpose, g.2, abs_one]
  obtain ⟨a, ha, hp⟩ := exists_short hg
  have ha' : (Matrix.of a : MZ n).det ≠ 0 := by
    rwa [← det_transpose]
  let f : Fin n → ℝ := fun i => len (mt g)ᵀ (cv ℝ (a i))
  have hf0 : ∀ i, 0 < f i := fun i => by
    refine (len_nonneg _ _).lt_of_ne fun h => ha' ?_
    have h0 : (mt g)ᵀ *ᵥ cv ℝ (a i) = 0 := norm_eq_zero.1 h.symm
    have := eq_zero_of_mulVec_eq_zero (isUnit_det_of_abs hg).ne_zero h0
    refine det_eq_zero_of_row_eq_zero i fun j => ?_
    simpa [cv] using congrFun this j
  set σ := Tuple.sort f with hσ
  let l : Fin n → ℝ := fun i => f (σ i)
  have hl : Monotone l := Tuple.monotone_sort f
  let A : MZ n := Matrix.of fun i => a (σ i)
  have hA : A.det ≠ 0 := by
    have : A = (Matrix.of a).submatrix σ id := rfl
    rw [this, det_permute]
    exact mul_ne_zero (Units.ne_zero _) ha'
  let A' : MZ n := A.submatrix Fin.rev id
  have hA' : A'.det ≠ 0 := by
    have : A' = A.submatrix Fin.revPerm id := rfl
    rw [this, det_permute]
    exact mul_ne_zero (Units.ne_zero _) hA
  obtain ⟨H, U, U', hH, hHd, hU, hUd, eA⟩ := exists_upper hA'
  let L : MZ n := H.submatrix Fin.rev Fin.rev
  let B : MZ n := U.submatrix Fin.rev id
  have eB : A = L * B := by
    ext i j
    have := congrFun (congrFun eA i.rev) j
    simp only [A', submatrix_apply, Fin.rev_rev, id] at this
    rw [this, Matrix.mul_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp Fin.revPerm fun k => H i.rev k * U k j).symm
  choose w t w1 w2 t1 t2 e using exists_round (v := L)
    (fun i j h => hH _ _ (Fin.rev_lt_rev.2 h)) fun i => hHd _
  let W : MZ n := Matrix.of w
  have hW : W.det = 1 := det_lower w1 w2
  have hcast : castM ℝ W = Matrix.of t * castM ℝ L := by
    ext i j
    rw [Matrix.mul_apply]
    exact e i j
  have eG : castM ℝ (W * B) * mt g = Matrix.of t * (castM ℝ A * mt g) := by
    rw [castM_mul, hcast, eB, castM_mul]; simp only [Matrix.mul_assoc]
  have hG : ∀ i k, |(castM ℝ (W * B) * mt g) i k| ≤ n * l i := by
    intro i k
    rw [eG, Matrix.mul_apply]
    calc _ ≤ ∑ j, |Matrix.of t i j * (castM ℝ A * mt g) j k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, l i := sum_le_sum fun j _ => by
        rw [abs_mul, of_apply]
        by_cases hj : i < j
        · rw [t2 i j hj, abs_zero, zero_mul]; exact (hf0 _).le
        · have h1 : |(castM ℝ A * mt g) j k| ≤ l j := by
            have := vbd_norm ((mt g)ᵀ *ᵥ cv ℝ (a (σ j))) k
            rw [mulVec_transpose] at this
            show _ ≤ len _ _
            rw [len, mulVec_transpose]
            exact this
          have h2 := mul_le_mul (t1 i j) (h1.trans (hl (not_lt.1 hj))) (abs_nonneg _)
            zero_le_one
          rwa [one_mul] at h2
      _ = n * l i := by simp
  have hBd : B.det = 1 ∨ B.det = -1 := by
    have : B = U.submatrix Fin.revPerm id := rfl
    rw [this, det_permute]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))) with h | h <;>
      rcases hUd with h' | h' <;> simp [h, h']
  have hp' : ∏ i, l i ≤ 1 := (Equiv.prod_comp σ f).trans_le hp
  have hl0 : ∀ i, 0 < l i := fun i => hf0 _
  rcases hBd with h | h
  · exact ⟨⟨W * B, by rw [det_mul, hW, h, one_mul]⟩, l, hl, hl0, hp', hG⟩
  · let S : MZ n := diagonal fun i => if i = 0 then -1 else 1
    have hS : S.det = -1 := by simp [S]
    refine ⟨⟨S * (W * B), by rw [det_mul, det_mul, hW, h, hS]; rfl⟩, l, hl, hl0, hp',
      fun i k => ?_⟩
    show |(castM ℝ (S * (W * B)) * mt g) i k| ≤ _
    have eS : castM ℝ S = diagonal fun i => if i = 0 then -1 else 1 := by
      rw [castM, diagonal_map (by simp)]
      congr 1; ext i; split_ifs <;> simp
    rw [castM_mul, eS, Matrix.mul_assoc, diagonal_mul]
    split_ifs <;> simpa using hG i k

end
end DirectPart.K
