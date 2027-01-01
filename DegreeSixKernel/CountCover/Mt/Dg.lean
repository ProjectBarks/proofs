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
public import DegreeSixKernel.KernelCore.Diag
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Diagonalization of a matrix with distinct eigenvalues -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.all false

noncomputable section
namespace CountCover.Mt

open DegreeSixKernel KernelCore KernelCore.Ord WithZero Polynomial KernelCore.Dg
namespace Dg
section Gen

open Matrix Finset IsLocalRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

theorem aeval_mulVec {U : Matrix n n R} {w : n → R} {a : R} (h : U *ᵥ w = a • w) (f : R[X]) :
    aeval U f *ᵥ w = f.eval a • w := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mulVec, hp, hq, eval_add, add_smul]
  | monomial m c =>
    have : ∀ m, U ^ m *ᵥ w = a ^ m • w := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
    rw [aeval_monomial, ← mulVec_mulVec, this, eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mulVec, one_mulVec, smul_smul]

theorem exists_eigvec {K : Type*} [Field K] {U : Matrix n n K} {a : K}
    (h : U.charpoly.eval a = 0) : ∃ w, w ≠ 0 ∧ U *ᵥ w = a • w := by
  rw [eval_charpoly] at h
  obtain ⟨w, hw, e⟩ := exists_mulVec_eq_zero_iff.2 h
  refine ⟨w, hw, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at e
  rw [← e]; ext i; simp [mulVec_diagonal]

variable [IsLocalRing R]

/-- The Lagrange projector polynomial. -/
def lag (r : n → R) (c : n → R) (i : n) : R[X] := C (c i) * prodX (univ.erase i) r

theorem dvd_lag1 (r c : n → R) (i : n) :
    prodX univ r ∣ (X - C (r i)) * lag r c i := ⟨C (c i), by rw [prodX_eq r i, lag]; ring⟩

theorem dvd_lag2 (r c : n → R) (i : n) (hc : c i * (prodX (univ.erase i) r).eval (r i) = 1) :
    prodX univ r ∣ lag r c i * (lag r c i - 1) := by
  have hd : X - C (r i) ∣ lag r c i - 1 := dvd_iff_isRoot.2 (by simp [lag, hc])
  rw [prodX_eq r i, mul_comm (X - _)]
  exact mul_dvd_mul (dvd_mul_left _ _) hd

theorem dvd_lag3 (r c : n → R) {i j : n} (h : i ≠ j) :
    prodX univ r ∣ lag r c i * lag r c j := by
  rw [prodX_eq r j]
  exact mul_dvd_mul ((dvd_prod_of_mem (fun l => X - C (r l))
    (mem_erase.2 ⟨Ne.symm h, mem_univ _⟩)).mul_left _) (dvd_mul_left _ _)

theorem eval_lag (r c : n → R) (i : n) :
    (lag r c i).eval (r i) = c i * (prodX (univ.erase i) r).eval (r i) := by simp [lag]

theorem map_aeval_mat {S : Type*} [CommRing S] (f : R →+* S) (U : Matrix n n R) (p : R[X]) :
    f.mapMatrix (aeval U p) = aeval (f.mapMatrix U) (p.map f) :=
  map_aeval_eq_aeval_map (RingHom.ext fun x => Matrix.ext fun i j => by
    simp [Matrix.algebraMap_matrix_apply]; split_ifs <;> simp) _ _

/-- Diagonalization over a local ring. -/
theorem exists_diag_of_prodX {U : Matrix n n R} {r : n → R}
    (hU : U.charpoly = prodX univ r) (hu : ∀ i j, i ≠ j → IsUnit (r i - r j)) (i₀ : n) :
    ∃ g : SpecialLinearGroup n R, U * (g : Matrix n n R) = (g : Matrix n n R) * diagonal r := by
  have hQ : ∀ i, IsUnit ((prodX (univ.erase i) r).eval (r i)) := fun i => by
    simp only [eval_prodX]
    exact IsUnit.prod_iff.2 fun j hj => hu i j (ne_of_mem_erase hj).symm
  let c : n → R := fun i => ((hQ i).unit⁻¹ : Rˣ)
  have hc : ∀ i, c i * (prodX (univ.erase i) r).eval (r i) = 1 := fun i => (hQ i).val_inv_mul
  have hzero : ∀ f, prodX univ r ∣ f → aeval U f = 0 := fun f ⟨g, hg⟩ => by
    rw [hg, map_mul, ← hU, aeval_self_charpoly, zero_mul]
  let E : n → Matrix n n R := fun i => aeval U (lag r c i)
  have hUE : ∀ i, U * E i = r i • E i := fun i => by
    have := hzero _ (dvd_lag1 r c i)
    rw [map_mul, map_sub, aeval_X, aeval_C, sub_mul, sub_eq_zero,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at this
    exact this
  have hEE : ∀ i j, E i * E j = if i = j then E i else 0 := fun i j => by
    split_ifs with h
    · subst h
      have := hzero _ (dvd_lag2 r c i (hc i))
      rwa [map_mul, map_sub, map_one, mul_sub, mul_one, sub_eq_zero] at this
    · simp only [E, ← map_mul]
      exact hzero _ (dvd_lag3 r c h)
  -- each `E i` has a unit entry
  have hent : ∀ i, ∃ a b, IsUnit (E i a b) := fun i => by
    let φ := (residue R).mapMatrix (m := n)
    obtain ⟨w, hw, e⟩ := exists_eigvec (U := φ U) (a := residue R (r i)) (by
      change (U.map (residue R)).charpoly.eval _ = 0
      rw [charpoly_map, hU, eval_map_apply, prodX_eq r i]; simp)
    have h1 : φ (E i) *ᵥ w = w := by
      have : φ (E i) = aeval (φ U) ((lag r c i).map (residue R)) := map_aeval_mat _ _ _
      rw [this, aeval_mulVec e, eval_map_apply, eval_lag, hc]; simp
    by_contra hno
    push Not at hno
    apply hw
    rw [← h1, show φ (E i) = 0 from Matrix.ext fun a b =>
      (residue_eq_zero_iff _).2 (hno a b), zero_mulVec]
  choose a b hab using hent
  let P : Matrix n n R := Matrix.of fun x i => E i x (b i)
  let W : Matrix n n R := Matrix.of fun i y => ((hab i).unit⁻¹ : Rˣ) * E i (a i) y
  have hWP : W * P = 1 := by
    ext i j
    have : (W * P) i j = ((hab i).unit⁻¹ : Rˣ) * (E i * E j) (a i) (b j) := by
      simp only [W, P, Matrix.mul_apply, of_apply, mul_sum, mul_assoc]
    rw [this, hEE]
    split_ifs with h
    · subst h; rw [one_apply_eq, (hab i).val_inv_mul]
    · rw [one_apply_ne h]; simp
  have hUP : U * P = P * diagonal r := by
    ext x i
    rw [mul_diagonal, mul_comm]
    exact congrFun (congrFun (hUE i) x) (b i)
  have hd : W.det * P.det = 1 := by rw [← det_mul, hWP, det_one]
  let D1 : n → R := Function.update 1 i₀ W.det
  refine ⟨⟨P * diagonal D1, ?_⟩, ?_⟩
  · change (P * diagonal D1).det = 1
    rw [det_mul, det_diagonal, prod_update_of_mem (mem_univ _), mul_comm]
    simpa using hd
  · change U * (P * diagonal D1) = P * diagonal D1 * diagonal r
    rw [← mul_assoc, hUP, mul_assoc, mul_assoc, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]

end Gen
theorem sl_inv_mul {v : Place} {d : ℕ} (k : SLn d (Kv v)) :
    ((k⁻¹ : SLn d (Kv v)) : Mat d (Kv v)) * k = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul]; simp
end Dg

end CountCover.Mt

end
end
