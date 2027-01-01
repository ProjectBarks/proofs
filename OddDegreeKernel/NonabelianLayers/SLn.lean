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

public import OddDegreeKernel.Prelude

/-! # Elements of `SL_{1+ι}`. The decomposition of `diag2n` follows TauCeti `LinearAlgebra/Matrix/SpecialLinearGroup/Diagonal/Basic.lean` (Apache 2.0). -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.NA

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

/-! ### Rank-one transvections -/

/-- `1 + u w` for `w ⬝ᵥ u = 0`. -/
def rk1 (u w : n → R) (h : w ⬝ᵥ u = 0) : SLg n R :=
  ⟨1 + vecMulVec u w, by
    rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, h, add_zero]⟩

theorem mat_rk1 (u w : n → R) (h : w ⬝ᵥ u = 0) : mat (rk1 u w h) = 1 + vecMulVec u w := rfl

theorem rk1_conj {u w u' w' : n → R} {h : w ⬝ᵥ u = 0} {h' : w' ⬝ᵥ u' = 0} {g : SLg n R}
    (hu : mat g *ᵥ u' = u) (hw : w ᵥ* mat g = w') : rk1 u w h * g = g * rk1 u' w' h' := by
  apply sl_ext
  rw [mat_mul, mat_mul, mat_rk1, mat_rk1, add_mul, mul_add, one_mul, mul_one, vecMulVec_mul,
    mul_vecMulVec, hu, hw]

theorem tv_eq_rk1 {i j : n} (h : i ≠ j) (c : R) :
    tv h c = rk1 (Pi.single i 1) (Pi.single j c) (by simp [h]) := by
  apply sl_ext
  rw [mat_tv, mat_rk1]
  congr 1
  ext a b
  simp only [single_apply, vecMulVec_apply, Pi.single_apply]
  by_cases ha : a = i <;> by_cases hb : b = j <;> simp_all [eq_comm]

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

/-! ### The unipotent row and the torus -/

section Row

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Extension of a vector by `a` at the root. -/
def ext0 (a : R) (x : ι → R) : Option ι → R := fun o => o.elim a x

omit [Fintype ι] [DecidableEq ι] [CommRing R] in
@[simp] theorem ext0_none (a : R) (x : ι → R) : ext0 a x none = a := rfl
omit [Fintype ι] [DecidableEq ι] [CommRing R] in
@[simp] theorem ext0_some (a : R) (x : ι → R) (i : ι) : ext0 a x (some i) = x i := rfl

theorem dot_ext0 (a b : R) (x y : ι → R) : ext0 a x ⬝ᵥ ext0 b y = a * b + x ⬝ᵥ y := by
  simp [dotProduct]

/-- The root vector. -/
def e0 : Option ι → R := ext0 1 0

theorem dot_e0 (x : ι → R) : ext0 0 x ⬝ᵥ e0 = 0 := by simp [e0, dot_ext0]

/-- The unipotent element `[[1, x], [0, I]]`. -/
def un (x : ι → R) : SLg (Option ι) R := rk1 e0 (ext0 0 x) (dot_e0 x)

theorem mat_un (x : ι → R) : mat (un x) = 1 + vecMulVec e0 (ext0 0 x) := rfl

theorem un_add (x y : ι → R) : un (x + y) = un x * un y := by
  apply sl_ext
  rw [mat_mul, mat_un, mat_un, mat_un, mul_add, add_mul, add_mul, one_mul, one_mul, mul_one,
    vecMulVec_mul_vecMulVec, dot_e0, zero_smul, vecMulVec_zero, add_zero, add_assoc,
    ← vecMulVec_add]
  congr 2
  ext (_ | i) <;> simp [add_comm]

@[simp] theorem un_zero : un (0 : ι → R) = 1 := by
  apply sl_ext
  rw [mat_un, show ext0 (0 : R) (0 : ι → R) = 0 by ext (_ | i) <;> rfl]; simp

theorem un_inv (x : ι → R) : (un x)⁻¹ = un (-x) :=
  inv_eq_of_mul_eq_one_right (by rw [← un_add, add_neg_cancel, un_zero])

theorem ext0_single (i : ι) (c : R) : ext0 0 (Pi.single i c) = Pi.single (some i) c := by
  ext (_ | j)
  · simp
  · simp [Pi.single_apply]

theorem e0_eq : (e0 : Option ι → R) = Pi.single none 1 := by
  ext (_ | j) <;> simp [e0]

theorem un_single (i : ι) (c : R) : un (Pi.single i c) = tv (Option.some_ne_none i).symm c := by
  rw [tv_eq_rk1]; apply sl_ext; rw [mat_un, mat_rk1, ext0_single, e0_eq]

theorem un_sub_one_apply (x : ι → R) (i : ι) : (mat (un x) - 1) none (some i) = x i := by
  simp [mat_un, vecMulVec_apply, e0]

theorem un_sub_one_cases (x : ι → R) (a b : Option ι) :
    (mat (un x) - 1) a b = 0 ∨ ∃ i, (mat (un x) - 1) a b = x i := by
  rw [mat_un, add_sub_cancel_left, vecMulVec_apply]
  rcases a with _ | a <;> rcases b with _ | b <;> simp [e0]

/-- The entries of the torus element with tail `u`. -/
def tord (u : ι → Rˣ) : Option ι → Rˣ := fun o => o.elim (∏ i, u i)⁻¹ u

omit [DecidableEq ι] in
@[simp] theorem tord_none (u : ι → Rˣ) : tord u none = (∏ i, u i)⁻¹ := rfl
omit [DecidableEq ι] in
@[simp] theorem tord_some (u : ι → Rˣ) (i : ι) : tord u (some i) = u i := rfl

/-- The diagonal torus. -/
def tor : (ι → Rˣ) →* SLg (Option ι) R where
  toFun u := dg (tord u) (by simp)
  map_one' := sl_ext (by
    rw [mat_dg, mat_one, ← diagonal_one]; congr 1; ext (_ | i) <;> simp)
  map_mul' u w := sl_ext (by
    rw [mat_mul, mat_dg, mat_dg, mat_dg, diagonal_mul_diagonal]; congr 1
    ext (_ | i) <;> simp [prod_mul_distrib, mul_comm])

theorem isDg_tor (u : ι → Rˣ) : IsDg (tor u) fun o => tord u o := rfl

theorem un_mul_dg {g : SLg (Option ι) R} {d : Option ι → Rˣ} (hg : IsDg g fun o => d o)
    (x : ι → R) : un x * g = g * un fun i => ((d none)⁻¹ * d (some i) : Rˣ) * x i := by
  apply sl_ext
  rw [mat_mul, mat_mul, mat_un, mat_un, add_mul, mul_add, one_mul, mul_one, hg]
  congr 1
  ext a b
  rw [mul_diagonal, diagonal_mul, vecMulVec_apply, vecMulVec_apply]
  rcases a with _ | a <;> rcases b with _ | b <;> simp [e0]
  linear_combination (-(x b * d (some b))) * Units.mul_inv (d none)

theorem exists_tor_eq {g : SLg (Option ι) R} {d : Option ι → Rˣ} (hg : IsDg g fun o => d o) :
    g = tor fun i => d (some i) := by
  have h : ∏ o, d o = 1 := Units.ext (by
    rw [Units.coe_prod, ← det_diagonal, ← hg]; exact g.2)
  rw [Fintype.prod_option] at h
  apply sl_ext
  rw [hg, isDg_tor]
  congr 1
  ext (_ | i)
  · rw [tord_none, eq_inv_of_mul_eq_one_left h]
  · rfl

end Row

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

end LayerPart.NA
