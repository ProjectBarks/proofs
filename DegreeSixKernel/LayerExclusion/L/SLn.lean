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
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Elements of `SL_n`. The decomposition of `diag2n` follows TauCeti `LinearAlgebra/Matrix/SpecialLinearGroup/Diagonal/Basic.lean` (Apache 2.0)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.L

noncomputable section
open Matrix Finset

open Matrix.SpecialLinearGroup (transvection transvection_add transvection_inv
  transvection_coeff_zero diag2n diag2n_coe diagonal_transvection_induction')

/-- `SL_n(R)`. -/
abbrev SLg (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R] := SpecialLinearGroup n R

section Ring

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The matrix of an element of `SL_n`. -/
abbrev mat (g : SLg n R) : Matrix n n R := g.1

theorem sl_ext {g h : SLg n R} (H : mat g = mat h) : g = h := Subtype.ext H

@[simp] theorem mat_mul (g h : SLg n R) : mat (g * h) = mat g * mat h := rfl
@[simp] theorem mat_one : mat (1 : SLg n R) = 1 := rfl
@[simp] theorem mat_pow (g : SLg n R) (k : ℕ) : mat (g ^ k) = mat g ^ k :=
  Matrix.SpecialLinearGroup.coe_pow g k
@[simp] theorem mat_inv_mul (g : SLg n R) : mat g⁻¹ * mat g = 1 := by rw [← mat_mul]; simp
@[simp] theorem mat_mul_inv (g : SLg n R) : mat g * mat g⁻¹ = 1 := by rw [← mat_mul]; simp

theorem mat_inv_eq {g : SLg n R} {A : Matrix n n R} (h : mat g * A = 1) : mat g⁻¹ = A := by
  rw [← one_mul A, ← mat_inv_mul g, mul_assoc, h, mul_one]

/-! ### Elementary transvections -/

/-- The transvection `1 + c E_ij`. -/
abbrev tv {i j : n} (h : i ≠ j) (c : R) : SLg n R := transvection h c

theorem mat_tv {i j : n} (h : i ≠ j) (c : R) : mat (tv h c) = 1 + single i j c := rfl

/-- `[x_ij(c), x_jk(d)] = x_ik(cd)`. -/
theorem tv_comm {i j k : n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (c d : R) :
    tv hij c * tv hjk d * (tv hij c)⁻¹ * (tv hjk d)⁻¹ = tv hik (c * d) := by
  have : tv hij c * tv hjk d = tv hik (c * d) * (tv hjk d * tv hij c) := by
    apply sl_ext
    simp only [mat_mul, mat_tv, mul_add, add_mul, mul_one, one_mul, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ hij.symm, single_mul_single_of_ne _ _ _ _ hjk.symm,
      single_mul_single_of_ne _ _ _ _ hik.symm, single_mul_single_of_ne _ _ _ _ hik,
      single_mul_single_of_ne _ _ _ _ hij, single_mul_single_of_ne _ _ _ _ hjk, add_zero]
    abel
  rw [this]; group

/-! ### Diagonal elements -/

/-- The diagonal element with entries `d`. -/
def dg (d : n → Rˣ) (h : ∏ i, d i = 1) : SLg n R :=
  ⟨diagonal fun i => d i, by rw [det_diagonal, ← Units.coe_prod, h, Units.val_one]⟩

@[simp] theorem mat_dg (d : n → Rˣ) (h : ∏ i, d i = 1) :
    mat (dg d h) = diagonal fun i => (d i : R) := rfl

/-- `g` is diagonal with entries `d`. -/
def IsDg (g : SLg n R) (d : n → R) : Prop := mat g = diagonal d

theorem IsDg.inv {g : SLg n R} {d : n → Rˣ} (h : IsDg g fun i => d i) :
    IsDg g⁻¹ fun i => ((d i)⁻¹ : Rˣ) :=
  mat_inv_eq (by rw [h, diagonal_mul_diagonal]; simp)

theorem IsDg.mul_tv {g : SLg n R} {d : n → R} (hg : IsDg g d) {i j : n} (h : i ≠ j) {c c' : R}
    (hc : d i * c = c' * d j) : g * tv h c = tv h c' * g := by
  apply sl_ext
  rw [mat_mul, mat_mul, mat_tv, mat_tv, hg, mul_add, add_mul, mul_one, one_mul]
  congr 1
  ext a b
  rw [diagonal_mul, mul_diagonal, single_apply, single_apply]
  split_ifs with hab
  · obtain ⟨rfl, rfl⟩ := hab; exact hc
  · simp

theorem IsDg.conj_apply {g : SLg n R} {d : n → Rˣ} (hg : IsDg g fun i => d i) (k : SLg n R)
    (i j : n) : (mat (g⁻¹ * k * g) - 1) i j = ((d i)⁻¹ * d j : Rˣ) * (mat k - 1) i j := by
  have : mat (g⁻¹ * k * g) - 1 = mat g⁻¹ * (mat k - 1) * mat g := by
    rw [mul_sub, sub_mul, mul_one, mat_inv_mul]; rfl
  rw [this, hg.inv, hg, mul_diagonal, diagonal_mul, Units.val_mul]; ring

end Ring
/-! ### Generation -/

section Field

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

theorem diag2n_eq {i j : n} (hij : i ≠ j) (a : K) (ha : a ≠ 0) :
    diag2n hij a ha = tv hij a * tv hij.symm (-a⁻¹) * tv hij a * tv hij (-1) *
      tv hij.symm 1 * tv hij (-1) := by
  apply sl_ext
  simp only [mat_mul, mat_tv]
  rw [show mat (diag2n hij a ha) = _ from diag2n_coe hij a ha]
  ext p q
  simp only [Matrix.mul_add, mul_one, Matrix.add_mul, one_mul, Matrix.single_mul_single_same,
    mul_neg, mul_inv_cancel₀ ha,
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, add_zero, neg_mul, inv_mul_cancel₀ ha,
    neg_neg, ne_eq, hij, not_false_eq_true,
    Matrix.single_mul_single_of_ne, Matrix.add_apply]
  by_cases hpi : p = i <;> by_cases hpj : p = j <;>
    by_cases hqi : q = i <;> by_cases hqj : q = j
  all_goals simp_all [Matrix.one_apply, Matrix.single_apply, Matrix.diagonal_apply, eq_comm]

theorem eq_top_of_tv_mem [Nontrivial n] {H : Subgroup (SLg n K)}
    (h : ∀ i j (hij : i ≠ j) (c : K), tv hij c ∈ H) : H = ⊤ :=
  eq_top_iff.2 fun g _ => diagonal_transvection_induction' (· ∈ H) g
    (fun i j hij c hc => by
      rw [diag2n_eq]
      repeat apply mul_mem
      all_goals exact h _ _ _ _) h fun _ _ => mul_mem

theorem tv_nsmul {i j : n} (h : i ≠ j) (c : K) (m : ℕ) : tv h (m * c) = tv h c ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← ih, ← transvection_add]; congr 1; push_cast; ring

/-- `SL_n` over a field of characteristic zero has no proper subgroup of finite index. -/
theorem eq_top_of_finiteIndex [CharZero K] [Nontrivial n] (H : Subgroup (SLg n K))
    [H.FiniteIndex] : H = ⊤ := by
  refine top_unique (le_trans (le_of_eq (eq_top_of_tv_mem (H := H.normalCore)
    fun i j hij c => ?_).symm) H.normalCore_le)
  have h0 : H.normalCore.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have h0' : (H.normalCore.index : K) ≠ 0 := Nat.cast_ne_zero.2 h0
  have := Subgroup.pow_index_mem H.normalCore (tv hij (c / H.normalCore.index))
  rwa [← tv_nsmul, mul_div_cancel₀ _ h0'] at this

end Field

end

end LayerExclusion.L
end
