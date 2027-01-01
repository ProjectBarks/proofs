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
public import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import all OddDegreeKernel.Lattice.Base
import all TauCeti.Algebra.BigOperators.Fin
import all TauCeti.Algebra.BigOperators.Finset.PartialSum
import all TauCeti.Algebra.GCDMonoid.Fin2Tuple
import all TauCeti.Algebra.Group.Subgroup.Centralizer
import all TauCeti.Algebra.Group.Torsion
import all TauCeti.Data.Fin.Basic
import all TauCeti.LinearAlgebra.Basis.Exact
import all TauCeti.LinearAlgebra.Matrix.Diagonal
import all TauCeti.LinearAlgebra.Matrix.Divisibility
import all TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import all TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import all TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Diagonal
import all TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int
import all TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import all TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Equivalence
import all TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import all TauCeti.Logic.Equiv.Fin.Basic

/-! # Surjectivity of reduction `SLₙ(ℤ) → SLₙ(ℤ/q)` -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace DirectPart.K

noncomputable section

open Matrix Finset
open Matrix.SpecialLinearGroup (transvection diag2nUnit diag2nUnit_decompose diag2nUnit_coe)

/-- `SLₙ(ℤ/q)`. -/
abbrev GQ (n q : ℕ) := Matrix.SpecialLinearGroup (Fin n) (ZMod q)

variable {n q : ℕ}

/-- Reduction modulo `q`. -/
def red (q : ℕ) : GZ n →* GQ n q := Matrix.SpecialLinearGroup.map (Int.castRingHom _)

theorem red_apply (γ : GZ n) : (red q γ).1 = (mz γ).map (Int.castRingHom (ZMod q)) := rfl

theorem tv_mem {i j : Fin n} (h : i ≠ j) (c : ZMod q) : transvection h c ∈ (red q).range := by
  obtain ⟨c, rfl⟩ := ZMod.intCast_surjective c
  exact ⟨transvection h c, Matrix.SpecialLinearGroup.map_transvection _ h c⟩

theorem diag2_mem {i j : Fin n} (h : i ≠ j) (a : (ZMod q)ˣ) :
    diag2nUnit h a ∈ (red q).range := by
  rw [diag2nUnit_decompose]
  repeat apply mul_mem
  all_goals exact tv_mem _ _

theorem diag_mem_aux (i₀ : Fin n) (s : Finset (Fin n)) (hs : i₀ ∉ s) :
    ∀ (x : GQ n q) (d : Fin n → ZMod q), x.1 = diagonal d → (∀ i, i ≠ i₀ → i ∉ s → d i = 1) →
      x ∈ (red q).range := by
  induction s using Finset.induction_on with
  | empty =>
    intro x d hx hd
    have h1 : ∏ i, d i = 1 := by rw [← det_diagonal, ← hx]; exact x.2
    rw [prod_eq_single i₀ (fun i _ hi ↦ hd i hi (by simp)) (by simp)] at h1
    have : x = 1 := Subtype.ext (by
      rw [hx]; change _ = (1 : Matrix (Fin n) (Fin n) (ZMod q)); rw [← diagonal_one]
      congr 1; funext i
      by_cases hi : i = i₀
      · rw [hi, h1]
      · exact hd i hi (by simp))
    rw [this]; exact one_mem _
  | insert j s hj ih =>
    intro x d hx hd
    have hji : j ≠ i₀ := fun e ↦ hs (e ▸ mem_insert_self _ _)
    have h1 : ∏ i, d i = 1 := by rw [← det_diagonal, ← hx]; exact x.2
    have hu : IsUnit (d j) := isUnit_of_dvd_one (h1 ▸ dvd_prod_of_mem d (mem_univ j))
    set a := hu.unit
    have ha : (a : ZMod q) = d j := rfl
    have hy := diag2_mem hji a⁻¹
    refine ((red q).range.mul_mem_cancel_left hy).1 (ih (fun h ↦ hs (mem_insert_of_mem h)) _
      (fun r ↦ (if r = j then ((a⁻¹ : (ZMod q)ˣ) : ZMod q) else if r = i₀ then
        ((a⁻¹⁻¹ : (ZMod q)ˣ) : ZMod q) else 1) * d r) ?_ fun i hi his ↦ ?_)
    · change (diag2nUnit hji a⁻¹).1 * x.1 = _
      rw [diag2nUnit_coe, hx, diagonal_mul_diagonal]
    · by_cases hij : i = j
      · subst hij; simp [← ha]
      · simp [hij, hi, hd i hi (by simp [hij, his])]

theorem diag_mem (x : GQ n q) (d : Fin n → ZMod q) (hx : x.1 = diagonal d) :
    x ∈ (red q).range := by
  rcases isEmpty_or_nonempty (Fin n) with h | ⟨⟨i₀⟩⟩
  · rw [show x = 1 from Subtype.ext (Subsingleton.elim _ _)]; exact one_mem _
  · exact diag_mem_aux i₀ (univ.erase i₀) (by simp) x d hx fun i hi h ↦ absurd (by simp [hi]) h

theorem exists_diag (A : MZ n) (hA : A.det ≠ 0) :
    ∃ (L R : GZ n) (d : Fin n → ℤ), mz L * A * mz R = diagonal d := by
  rcases lt_or_gt_of_ne hA with h | h
  · have hn : 0 < n := Nat.pos_of_ne_zero fun e ↦ by subst e; simp at h
    let f : Fin n → ℤ := fun i ↦ if i = ⟨0, hn⟩ then -1 else 1
    have hf : (diagonal f).det = -1 := by simp [f]
    obtain ⟨L, R, d, -, -, e⟩ := exists_smith_normal_form_of_det_pos (diagonal f * A)
      (by rw [det_mul, hf]; linarith)
    refine ⟨⟨diagonal f * mz L * diagonal f, by rw [det_mul, det_mul, hf, det_mz]; rfl⟩, R,
      fun i ↦ f i * d i, ?_⟩
    change diagonal f * mz L * diagonal f * A * mz R = _
    rw [← diagonal_mul_diagonal, ← e]
    simp only [Matrix.mul_assoc]
  · obtain ⟨L, R, d, -, -, e⟩ := exists_smith_normal_form_of_det_pos A h
    exact ⟨L, R, d, e⟩

/-- Reduction modulo `q` is surjective. -/
theorem red_surj (hq : q ≠ 0) : Function.Surjective (red (n := n) q) := by
  intro x
  have : NeZero q := ⟨hq⟩
  by_cases hq1 : q = 1
  · subst hq1; exact ⟨1, Subtype.ext (Subsingleton.elim _ _)⟩
  have : Fact (1 < q) := ⟨by omega⟩
  let A : MZ n := x.1.map fun c ↦ (c.val : ℤ)
  have hA : A.map (Int.castRingHom (ZMod q)) = x.1 := by ext i j; simp [A]
  have hA0 : A.det ≠ 0 := fun h ↦ by
    have : Int.castRingHom (ZMod q) A.det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hA]; exact x.2
    simp [h] at this
  obtain ⟨L, R, d, e⟩ := exists_diag A hA0
  have hm : red q L * x * red q R ∈ (red q).range := by
    refine diag_mem _ (fun i ↦ (d i : ZMod q)) ?_
    change (mz L).map _ * x.1 * (mz R).map _ = _
    rw [← hA, ← Matrix.map_mul, ← Matrix.map_mul, e, diagonal_map (map_zero _)]
    rfl
  exact ((red q).range.mul_mem_cancel_left ⟨L, rfl⟩).1
    (((red q).range.mul_mem_cancel_right ⟨R, rfl⟩).1 hm)

end

end DirectPart.K
