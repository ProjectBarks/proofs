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

public import TernaryKernel.Layers.Pre
public import Mathlib

/-!
# Structure of `SL₃` over a field

Transvections generate `SL₃(F)`, the group is perfect, and every normal subgroup is central
or everything.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib

open Matrix Matrix.SpecialLinearGroup
open scoped commutatorElement

/-- `SL₃(R)`. -/
abbrev SL3 (R : Type*) [CommRing R] := Matrix.SpecialLinearGroup (Fin 3) R

/-- `M₃(R)`. -/
abbrev M3 (R : Type*) := Matrix (Fin 3) (Fin 3) R

section Ring

variable {R : Type*} [CommRing R]

/-- The matrix of an element of `SL₃`. -/
abbrev mat (g : SL3 R) : M3 R := g.1

theorem sl_ext {g h : SL3 R} (H : mat g = mat h) : g = h := Subtype.ext H

@[simp] theorem mat_mul (g h : SL3 R) : mat (g * h) = mat g * mat h := rfl
@[simp] theorem mat_one : mat (1 : SL3 R) = 1 := rfl
@[simp] theorem mat_pow (g : SL3 R) (n : ℕ) : mat (g ^ n) = mat g ^ n := coe_pow _ _
@[simp] theorem mat_mk (A : M3 R) (h : A.det = 1) : mat (⟨A, h⟩ : SL3 R) = A := rfl
@[simp] theorem mat_inv_mul (g : SL3 R) : mat g⁻¹ * mat g = 1 := by rw [← mat_mul]; simp
@[simp] theorem mat_mul_inv (g : SL3 R) : mat g * mat g⁻¹ = 1 := by rw [← mat_mul]; simp
theorem det_mat (g : SL3 R) : (mat g).det = 1 := g.2

theorem mat_inv_eq {g : SL3 R} {A : M3 R} (h : mat g * A = 1) : mat g⁻¹ = A := by
  rw [← one_mul A, ← mat_inv_mul g, mul_assoc, h, mul_one]

/-- The transvection `1 + c E_ij`. -/
abbrev tv {i j : Fin 3} (h : i ≠ j) (c : R) : SL3 R := transvection h c

theorem mat_tv {i j : Fin 3} (h : i ≠ j) (c : R) : mat (tv h c) = 1 + single i j c := rfl

theorem tv_apply {i j : Fin 3} (h : i ≠ j) (c : R) (a b : Fin 3) :
    mat (tv h c) a b = (if a = b then 1 else 0) + if i = a ∧ j = b then c else 0 := by
  simp [mat_tv, Matrix.one_apply, single_apply]

theorem tv_mul_apply {i j : Fin 3} (h : i ≠ j) (c : R) (A : M3 R) (a b : Fin 3) :
    (mat (tv h c) * A) a b = A a b + if a = i then c * A j b else 0 := by
  rw [mat_tv, add_mul, one_mul, Matrix.add_apply]
  split_ifs with ha
  · subst ha; simp
  · simp [single_mul_apply_of_ne _ _ _ _ _ ha]

theorem mul_tv_apply {i j : Fin 3} (h : i ≠ j) (c : R) (A : M3 R) (a b : Fin 3) :
    (A * mat (tv h c)) a b = A a b + if b = j then A a i * c else 0 := by
  rw [mat_tv, mul_add, mul_one, Matrix.add_apply]
  split_ifs with hb
  · subst hb; simp
  · simp [mul_single_apply_of_ne _ _ _ _ _ hb]

theorem tv_add {i j : Fin 3} (h : i ≠ j) (c d : R) : tv h (c + d) = tv h c * tv h d :=
  transvection_add h c d

theorem tv_inv {i j : Fin 3} (h : i ≠ j) (c : R) : (tv h c)⁻¹ = tv h (-c) := transvection_inv h c

theorem tv_zero {i j : Fin 3} (h : i ≠ j) : tv h (0 : R) = 1 := transvection_coeff_zero h

theorem tv_injective {i j : Fin 3} (h : i ≠ j) : Function.Injective (tv (R := R) h) := by
  intro c d e
  simpa [tv_apply, h] using congrArg (fun g => mat g i j) e

theorem tv_nsmul {i j : Fin 3} (h : i ≠ j) (c : R) (n : ℕ) : tv h (n * c) = tv h c ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← ih, ← tv_add]; congr 1; push_cast; ring

/-- The third index. -/
def third (i j : Fin 3) : Fin 3 := -(i + j)

theorem third_ne : ∀ i j : Fin 3, i ≠ j → i ≠ third i j ∧ third i j ≠ j := by decide

theorem eq_or_third : ∀ i j k : Fin 3, i ≠ j → k = i ∨ k = j ∨ k = third i j := by decide

/-- `[x_ij(c), x_jk(d)] = x_ik(cd)`. -/
theorem tv_comm {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (c d : R) :
    tv hij c * tv hjk d = tv hik (c * d) * (tv hjk d * tv hij c) := by
  apply sl_ext
  simp only [mat_mul]
  simp only [mat_tv, mul_add, add_mul, mul_one, one_mul, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ hij.symm, single_mul_single_of_ne _ _ _ _ hjk.symm,
    single_mul_single_of_ne _ _ _ _ hik.symm, single_mul_single_of_ne _ _ _ _ hik,
    single_mul_single_of_ne _ _ _ _ hij, single_mul_single_of_ne _ _ _ _ hjk, add_zero]
  abel

theorem tv_comm' {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (c d : R) :
    tv hij c * tv hjk d * (tv hij c)⁻¹ * (tv hjk d)⁻¹ = tv hik (c * d) := by
  rw [tv_comm hij hjk hik]; group

/-- Transvections in a common row or column commute. -/
theorem tv_commute {i j k l : Fin 3} (hij : i ≠ j) (hkl : k ≠ l) (h1 : j ≠ k) (h2 : l ≠ i)
    (c d : R) : Commute (tv hij c) (tv hkl d) := by
  apply sl_ext
  simp [mat_tv, mul_add, add_mul, single_mul_single_of_ne _ _ _ _ h1,
    single_mul_single_of_ne _ _ _ _ h2, add_right_comm]

theorem tv_comm_rev {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (c d : R) :
    tv hjk d * tv hij c = tv hik (-(c * d)) * (tv hij c * tv hjk d) := by
  rw [tv_comm hij hjk hik, ← mul_assoc, ← tv_add, neg_add_cancel, tv_zero, one_mul]

/-- A diagonal element of `SL₃`. -/
def dg (d : Fin 3 → R) (h : d 0 * d 1 * d 2 = 1) : SL3 R :=
  ⟨diagonal d, by rw [det_diagonal, Fin.prod_univ_three, h]⟩

@[simp] theorem mat_dg (d : Fin 3 → R) (h : d 0 * d 1 * d 2 = 1) : mat (dg d h) = diagonal d := rfl

theorem dg_mul_tv (d : Fin 3 → R) (hd : d 0 * d 1 * d 2 = 1) {i j : Fin 3} (h : i ≠ j)
    {c c' : R} (hc : d i * c = c' * d j) : dg d hd * tv h c = tv h c' * dg d hd := by
  apply sl_ext
  ext a b
  rw [mat_mul, mat_mul, mul_tv_apply, tv_mul_apply, mat_dg]
  congr 1
  by_cases ha : a = i <;> by_cases hb : b = j
  · subst ha hb; simpa using hc
  · subst ha; simp [hb, diagonal_apply_ne _ (Ne.symm hb)]
  · subst hb; simp [ha, diagonal_apply_ne _ ha]
  · simp [ha, hb]

/-- The unipotent element `[[1, x], [0, I₂]]`. -/
def un (x : R × R) : SL3 R :=
  ⟨!![1, x.1, x.2; 0, 1, 0; 0, 0, 1], by simp [det_fin_three]⟩

@[simp] theorem mat_un (x : R × R) : mat (un x) = !![1, x.1, x.2; 0, 1, 0; 0, 0, 1] := rfl

theorem un_add (x y : R × R) : un (x + y) = un x * un y := by
  apply sl_ext
  simp [Matrix.mul_fin_three, add_comm]

@[simp] theorem un_zero : un (0 : R × R) = 1 := by
  apply sl_ext; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem un_inv (x : R × R) : (un x)⁻¹ = un (-x) :=
  inv_eq_of_mul_eq_one_right (by rw [← un_add, add_neg_cancel, un_zero])

theorem un_injective : Function.Injective (un (R := R)) := fun x y h =>
  Prod.ext (congrArg (fun g => mat g 0 1) h) (congrArg (fun g => mat g 0 2) h)

theorem un_eq_tv (x : R × R) : un x = tv (i := 0) (j := 1) (by decide) x.1 *
    tv (i := 0) (j := 2) (by decide) x.2 := by
  apply sl_ext
  ext i j
  rw [mat_mul, tv_mul_apply, tv_apply]
  fin_cases i <;> fin_cases j <;> simp [tv_apply]

theorem un_left (c : R) : un (c, 0) = tv (i := 0) (j := 1) (by decide) c := by
  rw [un_eq_tv]; simp

theorem un_right (c : R) : un (0, c) = tv (i := 0) (j := 2) (by decide) c := by
  rw [un_eq_tv]; simp

/-- `un` as a homomorphism. -/
def unHom : Multiplicative (R × R) →* SL3 R where
  toFun x := un x.toAdd
  map_one' := un_zero
  map_mul' := un_add

theorem dg_mul_un (d : Fin 3 → R) (hd : d 0 * d 1 * d 2 = 1) {x y : R × R}
    (h1 : d 0 * x.1 = y.1 * d 1) (h2 : d 0 * x.2 = y.2 * d 2) :
    dg d hd * un x = un y * dg d hd := by
  rw [un_eq_tv, un_eq_tv, ← mul_assoc, dg_mul_tv d hd _ h1, mul_assoc, dg_mul_tv d hd _ h2,
    mul_assoc]

/-- Every transvection is a commutator. -/
theorem tv_mem_commutator {i j : Fin 3} (h : i ≠ j) (c : R) : tv h c ∈ commutator (SL3 R) := by
  have := tv_comm' (third_ne i j h).1 (third_ne i j h).2 h c 1
  rw [mul_one] at this
  rw [← this]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end Ring

section Field

variable {F : Type*} [Field F]

/-- The Weyl element in the plane `(i, j)`. -/
def wl {i j : Fin 3} (h : i ≠ j) (a : F) : SL3 F := tv h a * tv h.symm (-a⁻¹) * tv h a

theorem mat_wl_mul {i j : Fin 3} (h : i ≠ j) {a : F} (ha : a ≠ 0) (A : M3 F) (r s : Fin 3) :
    (mat (wl h a) * A) r s = if r = i then a * A j s else if r = j then -a⁻¹ * A i s
      else A r s := by
  simp only [wl, mat_mul, mul_assoc, tv_mul_apply]
  by_cases hi : r = i
  · subst hi; simp [h, h.symm]; field_simp; ring
  · by_cases hj : r = j
    · subst hj; simp [h, h.symm]; field_simp; ring
    · simp [hi, hj]

theorem mat_wl {i j : Fin 3} (h : i ≠ j) {a : F} (ha : a ≠ 0) (r s : Fin 3) :
    mat (wl h a) r s = if r = i then (if j = s then a else 0)
      else if r = j then (if i = s then -a⁻¹ else 0) else if r = s then 1 else 0 := by
  have := mat_wl_mul h ha 1 r s
  rw [mul_one] at this
  rw [this]; simp [Matrix.one_apply]

theorem diag2n_eq_wl {i j : Fin 3} (h : i ≠ j) {a : F} (ha : a ≠ 0) :
    diag2n h a ha = wl h a * wl h (-1) := by
  apply sl_ext
  ext r s
  rw [mat_mul, mat_wl_mul h ha]
  simp only [mat_wl h (neg_ne_zero.2 (one_ne_zero (α := F))), diag2n_coe, diagonal_apply]
  have h' := h.symm
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;> simp_all

/-- A subgroup containing every transvection is everything. -/
theorem eq_top_of_tv_mem {H : Subgroup (SL3 F)}
    (hH : ∀ (i j : Fin 3) (h : i ≠ j) (c : F), tv h c ∈ H) : H = ⊤ := by
  have hw : ∀ (i j : Fin 3) (h : i ≠ j) (a : F), wl h a ∈ H := fun i j h a =>
    mul_mem (mul_mem (hH _ _ _ _) (hH _ _ _ _)) (hH _ _ _ _)
  refine eq_top_iff.2 fun g _ => diagonal_transvection_induction' (· ∈ H) g ?_ hH
    fun _ _ => mul_mem
  intro i j h c hc
  rw [diag2n_eq_wl]; exact mul_mem (hw _ _ _ _) (hw _ _ _ _)

/-- `SL₃(F)` is perfect. -/
theorem sl3_commutator_eq_top : commutator (SL3 F) = ⊤ :=
  eq_top_of_tv_mem fun _ _ => tv_mem_commutator

theorem wl_one_conj {i j : Fin 3} (h : i ≠ j) (c : F) :
    wl h (1 : F) * tv h c = tv h.symm (-c) * wl h 1 := by
  apply sl_ext
  ext r s
  rw [mat_mul, mat_mul, mat_wl_mul h one_ne_zero, tv_mul_apply]
  simp only [mat_wl h (one_ne_zero (α := F)), tv_apply]
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;> simp_all

variable {N : Subgroup (SL3 F)} [N.Normal]

theorem conj_mem' {g : SL3 F} (hg : g ∈ N) {x y : SL3 F} (e : x * g = y * x) : y ∈ N := by
  rw [← mul_inv_eq_iff_eq_mul.2 e]; exact ‹N.Normal›.conj_mem g hg x

theorem comm_mem' {g x y : SL3 F} (hg : g ∈ N) (e : g * x = y * (x * g)) : y ∈ N := by
  have : y = g * (x * g⁻¹ * x⁻¹) := by
    rw [← mul_inv_eq_iff_eq_mul.2 e]; group
  rw [this]; exact mul_mem hg (‹N.Normal›.conj_mem _ (inv_mem hg) x)

/-- A normal subgroup containing one nontrivial transvection contains all transvections in
that position. -/
theorem tv_mem_all {i j : Fin 3} {h : i ≠ j} {c : F} (hc : c ≠ 0) (hm : tv h c ∈ N) (d : F) :
    tv h d ∈ N := by
  obtain ⟨h1, h2⟩ := third_ne i j h
  have e1 : tv h1 (d / c) ∈ N := comm_mem' hm (x := tv h2.symm (d / c / c)) (by
    rw [tv_comm h h2.symm h1, mul_div_cancel₀ _ hc])
  have e2 := comm_mem' e1 (tv_comm h1 h2 h (d / c) c)
  rwa [div_mul_cancel₀ _ hc] at e2

theorem tv_mem_same_row {i j k : Fin 3} {h : i ≠ j} (hik : i ≠ k) (hjk : j ≠ k)
    (hm : tv h (1 : F) ∈ N) (d : F) : tv hik d ∈ N := by
  simpa using comm_mem' hm (tv_comm h hjk hik 1 d)

theorem tv_mem_same_col {i j k : Fin 3} {h : i ≠ j} (hkj : k ≠ j) (hki : k ≠ i)
    (hm : tv h (1 : F) ∈ N) (d : F) : tv hkj d ∈ N := by
  simpa using comm_mem' hm (tv_comm_rev hki h hkj (-d) 1)

/-- A normal subgroup containing one nontrivial transvection is everything. -/
theorem eq_top_of_one_tv {i j : Fin 3} {h : i ≠ j} {c : F} (hc : c ≠ 0) (hm : tv h c ∈ N) :
    N = ⊤ := by
  have row : ∀ (a b : Fin 3) (hab : a ≠ b), tv hab (1 : F) ∈ N →
      ∀ (e : Fin 3) (hae : a ≠ e) (d : F), tv hae d ∈ N := by
    intro a b hab hm e hae d
    by_cases hbe : b = e
    · subst hbe; exact tv_mem_all one_ne_zero hm d
    · exact tv_mem_same_row hae hbe hm d
  have m1 := tv_mem_all hc hm 1
  refine eq_top_of_tv_mem fun a b hab d => ?_
  by_cases hai : a = i
  · subst hai; exact row _ _ h m1 b hab d
  by_cases haj : a = j
  · subst haj
    exact row _ _ h.symm (conj_mem' (tv_mem_all hc hm (-1)) (by
      simpa using wl_one_conj h (-1 : F))) b hab d
  · exact row _ _ haj (tv_mem_same_col haj hai m1 1) b hab d

/-- The upper unipotent group normally generates `SL₃(F)`. -/
theorem normalClosure_un : Subgroup.normalClosure (Set.range (un (R := F))) = ⊤ := by
  refine eq_top_of_one_tv (h := (show (0 : Fin 3) ≠ 1 by decide)) one_ne_zero ?_
  refine Subgroup.subset_normalClosure ⟨(1, 0), ?_⟩
  rw [un_eq_tv]; simp

/-- `g` preserves the line `F e₀`. -/
def FixLine (g : SL3 F) : Prop := mat g 1 0 = 0 ∧ mat g 2 0 = 0

theorem FixLine.mulVec {g : SL3 F} (h : FixLine g) :
    mat g *ᵥ Pi.single 0 1 = mat g 0 0 • Pi.single 0 1 := by
  ext r; fin_cases r <;> simp [h.1, h.2]

theorem fixLine_of_mulVec {g : SL3 F} {c : F}
    (h : mat g *ᵥ Pi.single 0 1 = c • Pi.single 0 1) : FixLine g :=
  ⟨by simpa using congrFun h 1, by simpa using congrFun h 2⟩

theorem FixLine.ne_zero {g : SL3 F} (h : FixLine g) : mat g 0 0 ≠ 0 := fun h0 => by
  have := det_eq_zero_of_column_eq_zero (A := mat g) 0 fun r => by
    fin_cases r
    exacts [h0, h.1, h.2]
  rw [det_mat] at this; exact one_ne_zero this

theorem FixLine.inv {g : SL3 F} (h : FixLine g) : FixLine g⁻¹ := by
  refine fixLine_of_mulVec (c := (mat g 0 0)⁻¹) ?_
  have := congrArg (fun v => (mat g 0 0)⁻¹ • (mat g⁻¹ *ᵥ v)) h.mulVec
  simp only [mulVec_mulVec, mat_inv_mul, one_mulVec, mulVec_smul, smul_smul,
    inv_mul_cancel₀ h.ne_zero, one_smul] at this
  exact this.symm

theorem mat_un_eq (x : F × F) : mat (un x) = 1 + vecMulVec (Pi.single 0 1) ![0, x.1, x.2] := by
  ext r s; fin_cases r <;> fin_cases s <;> simp [vecMulVec_apply]

theorem vecMul_col0 {g : SL3 F} (h : FixLine g) (x : F × F) :
    (![0, x.1, x.2] ᵥ* mat g) 0 = 0 := by
  simp [vecMul, dotProduct, Fin.sum_univ_three, h.1, h.2]

/-- Conjugating `un x` by an element preserving `F e₀`. -/
theorem FixLine.conj_un {g : SL3 F} (h : FixLine g) (x : F × F) :
    ∃ y, g * un x = un y * g := by
  set w := ![0, x.1, x.2] ᵥ* mat g⁻¹
  refine ⟨(mat g 0 0 * w 1, mat g 0 0 * w 2), ?_⟩
  rw [← mul_inv_eq_iff_eq_mul]
  apply sl_ext
  rw [mat_mul, mat_mul, mat_un_eq, mat_un_eq, mul_add, add_mul, mul_one, mat_mul_inv,
    mul_vecMulVec, vecMulVec_mul, h.mulVec, smul_vecMulVec, ← vecMulVec_smul]
  congr 2
  ext s; fin_cases s
  · exact (congrArg (mat g 0 0 * ·) (vecMul_col0 h.inv x)).trans (mul_zero _)
  · rfl
  · rfl

theorem eq_top_of_un {x : F × F} (hx : x ≠ 0) (hm : un x ∈ N) : N = ⊤ := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rw [un_eq_tv] at hm
  by_cases h1 : x.1 = 0
  · have h2 : x.2 ≠ 0 := fun h2 => hx (Prod.ext h1 h2)
    rw [h1, tv_zero, one_mul] at hm
    exact eq_top_of_one_tv h2 hm
  · refine eq_top_of_one_tv h1 (comm_mem' hm (x := tv h12 1) (y := tv h02 x.1) ?_)
    have c1 := (tv_commute h02 h12 (by decide) (by decide) x.2 (1 : F)).eq
    have c2 := (tv_commute h01 h02 (by decide) (by decide) x.1 x.2).eq
    rw [mul_assoc, c1, ← mul_assoc, tv_comm h01 h12 h02, mul_one]
    simp only [mul_assoc]

theorem lift_comm {g u a b : SL3 F} (hg : g ∈ N) {c : F} (e : mat g = c • mat u)
    (H : u * a = b * (a * u)) : b ∈ N :=
  comm_mem' hg (x := a) (sl_ext (by
    have := congrArg mat H
    rw [mat_mul, mat_mul, mat_mul] at this ⊢
    rw [e, smul_mul_assoc, this, mul_smul_comm, mul_smul_comm]))

theorem eq_top_of_scalar_tv {g : SL3 F} (hg : g ∈ N) {c a : F} (ha : a ≠ 0)
    (e : mat g = c • mat (un (a, 0))) : N = ⊤ := by
  rw [un_left] at e
  have := tv_comm_rev (show (2 : Fin 3) ≠ 0 by decide) (show (0 : Fin 3) ≠ 1 by decide)
    (show (2 : Fin 3) ≠ 1 by decide) 1 a
  rw [one_mul] at this
  exact eq_top_of_one_tv (neg_ne_zero.2 ha) (lift_comm hg e this)

/-- The case of a scalar multiple of `un x`. -/
theorem eq_top_of_scalar_un {g : SL3 F} (hg : g ∈ N) {c : F} {x : F × F}
    (hx : x ≠ 0) (e : mat g = c • mat (un x)) : N = ⊤ := by
  obtain ⟨a, b⟩ := x
  by_cases h2 : b = 0
  · subst h2
    exact eq_top_of_scalar_tv hg (fun h1 => hx (by rw [h1]; rfl)) e
  by_cases h1 : a = 0
  · subst h1
    rw [un_right b] at e
    have := tv_comm_rev (show (1 : Fin 3) ≠ 0 by decide) (show (0 : Fin 3) ≠ 2 by decide)
      (show (1 : Fin 3) ≠ 2 by decide) 1 b
    rw [one_mul] at this
    exact eq_top_of_one_tv (neg_ne_zero.2 h2) (lift_comm hg e this)
  set w := tv (show (1 : Fin 3) ≠ 2 by decide) (b / a)
  have e' : w * un (a, b) = un (a, 0) * w := by
    apply sl_ext
    ext r s
    simp only [w, mat_mul, tv_mul_apply, mul_tv_apply, mat_un]
    fin_cases r <;> fin_cases s <;> simp
    field_simp
  refine eq_top_of_scalar_tv (c := c) (‹N.Normal›.conj_mem g hg w) h1 ?_
  rw [mat_mul, mat_mul, e, mul_smul_comm, smul_mul_assoc, ← mat_mul, e', mat_mul, mul_assoc,
    mat_mul_inv, mul_one]

theorem mem_center_of_smul {g : SL3 F} {c : F} (e : mat g = c • (1 : M3 F)) :
    g ∈ Subgroup.center (SL3 F) := by
  have hs : scalar (Fin 3) c = mat g := by rw [e, scalar_apply, smul_one_eq_diagonal]
  refine mem_center_iff.2 ⟨c, ?_, hs⟩
  have := det_mat g
  rw [← hs] at this
  simpa using this

/-- A normal subgroup with a noncentral element preserving `F e₀` is everything. -/
theorem eq_top_of_fixLine {g : SL3 F} (hg : g ∈ N) (h : FixLine g)
    (hnc : g ∉ Subgroup.center (SL3 F)) : N = ⊤ := by
  by_cases hall : ∀ x : F × F, g * un x = un x * g
  swap
  · push Not at hall
    obtain ⟨x, hx⟩ := hall
    obtain ⟨y, hy⟩ := h.conj_un x
    refine eq_top_of_un (x := y - x) (fun h0 => hx (by rwa [sub_eq_zero.1 h0] at hy))
      (comm_mem' hg (x := un x) ?_)
    rw [hy, ← mul_assoc, ← un_add, sub_add_cancel]
  have ent : ∀ (j : Fin 3) (hj : (0 : Fin 3) ≠ j), (∀ c, ∃ x : F × F, un x = tv hj c) →
      ∀ s : Fin 3, (if s = j then mat g 0 0 else 0) = mat g j s ∨ s = 0 := by
    intro j hj hx s
    by_cases hs : s = 0
    · exact Or.inr hs
    obtain ⟨x, hx⟩ := hx 1
    have := congrArg (fun z => mat z 0 s) (hall x)
    simp only [hx, mat_mul, mul_tv_apply, tv_mul_apply, mul_one, one_mul, ite_true,
      add_right_inj] at this
    exact Or.inl this
  have e1 := ent 1 (by decide) fun c => ⟨(c, 0), un_left c⟩
  have e2 := ent 2 (by decide) fun c => ⟨(0, c), un_right c⟩
  have a11 : mat g 0 0 = mat g 1 1 := by simpa using e1 1
  have a12 : 0 = mat g 1 2 := by simpa using e1 2
  have a21 : 0 = mat g 2 1 := by simpa using e2 1
  have a22 : mat g 0 0 = mat g 2 2 := by simpa using e2 2
  have hc := h.ne_zero
  have e : mat g = mat g 0 0 • mat (un (mat g 0 1 / mat g 0 0, mat g 0 2 / mat g 0 0)) := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [h.1, h.2, mul_div_cancel₀ _ hc, ← a11, ← a12, ← a21, ← a22]
  by_cases hx : ((mat g 0 1 / mat g 0 0, mat g 0 2 / mat g 0 0) : F × F) = 0
  · rw [hx, un_zero, mat_one] at e; exact absurd (mem_center_of_smul e) hnc
  · exact eq_top_of_scalar_un hg hx e

/-- An element of `SL₃` with prescribed first two columns. -/
theorem exists_cols {v w : Fin 3 → F} (hvw : LinearIndependent F ![v, w]) :
    ∃ k : SL3 F, mat k *ᵥ Pi.single 0 1 = v ∧ mat k *ᵥ Pi.single 1 1 = w := by
  obtain ⟨z, hz⟩ : ∃ z : Fin 3 → F, (Matrix.of fun r => ![v r, w r, z r]).det ≠ 0 := by
    by_contra! H
    have h0 := H ![1, 0, 0]
    have h1 := H ![0, 1, 0]
    have h2 := H ![0, 0, 1]
    simp [det_fin_three] at h0 h1 h2
    have key : ∀ s t : F, s * v 0 + t * w 0 = 0 → s * v 1 + t * w 1 = 0 →
        s * v 2 + t * w 2 = 0 → s = 0 ∧ t = 0 := fun s t k0 k1 k2 =>
      LinearIndependent.pair_iff.1 hvw s t (funext fun r => by
        fin_cases r
        exacts [k0, k1, k2])
    have k0 := (key (w 0) (-v 0) (by ring) (by linear_combination -h2)
      (by linear_combination h1)).2
    have k1 := (key (w 1) (-v 1) (by linear_combination h2) (by ring)
      (by linear_combination -h0)).2
    have k2 := (key (w 2) (-v 2) (by linear_combination -h1) (by linear_combination h0)
      (by ring)).2
    rw [neg_eq_zero] at k0 k1 k2
    exact one_ne_zero (key 1 0 (by simp [k0]) (by simp [k1]) (by simp [k2])).1
  set A : M3 F := Matrix.of fun r => ![v r, w r, z r]
  let B : M3 F := Matrix.of fun r => ![v r, w r, z r / A.det]
  have hB : B.det = 1 := by
    have : B.det = A.det / A.det := by simp [A, B, det_fin_three]; ring
    rw [this, div_self hz]
  exact ⟨⟨B, hB⟩, by ext r; rw [mulVec_single_one]; rfl, by ext r; rw [mulVec_single_one]; rfl⟩

theorem exists_indep {g : SL3 F} (hg : g ∉ Subgroup.center (SL3 F)) :
    ∃ v : Fin 3 → F, LinearIndependent F ![v, mat g *ᵥ v] := by
  by_contra! H
  apply hg
  have dep : ∀ v : Fin 3 → F, v ≠ 0 → ∃ c : F, mat g *ᵥ v = c • v := fun v hv => by
    by_contra! H'
    exact H v ((LinearIndependent.pair_iff' hv).2 fun c => (H' c).symm)
  choose c hc using fun i : Fin 3 => dep (Pi.single i 1) (by simp)
  obtain ⟨d, hd⟩ := dep (fun _ => 1) (fun h => one_ne_zero (congrFun h 0))
  have hsum : (fun _ => (1 : F)) = ∑ i : Fin 3, (Pi.single i 1 : Fin 3 → F) := by
    ext r; simp [Finset.sum_apply]
  rw [hsum, mulVec_sum] at hd
  simp only [hc] at hd
  have hcd : ∀ i, c i = d := fun i => by
    simpa [Finset.sum_apply, Pi.single_apply] using congrFun hd i
  refine mem_center_of_smul (c := d) ?_
  ext r s
  have := congrFun (hc s) r
  rw [mulVec_single_one, hcd] at this
  simpa [Pi.single_apply, Matrix.one_apply] using this

theorem moves_entry {u : SL3 F} {φ : Fin 3 → F}
    (hu : mat u = 1 + vecMulVec (Pi.single 0 1) φ) (r s : Fin 3) :
    mat (u * tv (show (1 : Fin 3) ≠ 2 by decide) (-1)) r s =
      ((if r = s then 1 else 0) + if r = 0 then φ s else 0) +
      if s = 2 then -((if r = 1 then 1 else 0) + if r = 0 then φ 1 else 0) else 0 := by
  rw [mat_mul, mul_tv_apply, hu]
  simp [Matrix.one_apply, vecMulVec_apply, Pi.single_apply]

theorem eq_top_of_moves_aux {u : SL3 F} {φ : Fin 3 → F}
    (hu : mat u = 1 + vecMulVec (Pi.single 0 1) φ)
    (hy : u * tv (show (1 : Fin 3) ≠ 2 by decide) (-1) ∈ N) : N = ⊤ := by
  refine eq_top_of_fixLine hy ⟨by simp [moves_entry hu], by simp [moves_entry hu]⟩ fun hc => ?_
  obtain ⟨c, -, hc⟩ := mem_center_iff.1 hc
  have h12 := moves_entry hu 1 2
  rw [show mat (u * tv (show (1 : Fin 3) ≠ 2 by decide) (-1)) = scalar (Fin 3) c from hc.symm]
    at h12
  simp at h12

theorem eq_top_of_moves {g : SL3 F} (hg : g ∈ N)
    (hcol : mat g *ᵥ Pi.single 1 1 = Pi.single 0 1) : N = ⊤ := by
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hu : mat (g * tv h12 1 * g⁻¹) = 1 + vecMulVec (Pi.single 0 1) (mat g⁻¹ 2) := by
    have : mat (tv h12 (1 : F)) = 1 + vecMulVec (Pi.single 1 1) (Pi.single 2 1) := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [tv_apply, vecMulVec_apply]
    rw [mat_mul, mat_mul, this, mul_add, add_mul, mul_one, mat_mul_inv, mul_vecMulVec,
      vecMulVec_mul, hcol, single_one_vecMul]
    rfl
  refine eq_top_of_moves_aux hu (comm_mem' hg (x := tv h12 1) ?_)
  rw [← tv_inv]; group

/-- Every normal subgroup of `SL₃(F)` is central or everything. -/
theorem normal_le_center_or_eq_top (N : Subgroup (SL3 F)) [N.Normal] :
    N ≤ Subgroup.center (SL3 F) ∨ N = ⊤ := by
  by_cases hN : N ≤ Subgroup.center (SL3 F)
  · exact Or.inl hN
  right
  obtain ⟨g, hg, hnc⟩ := IsConcreteLE.not_le_iff_exists.1 hN
  obtain ⟨v, hv⟩ := exists_indep hnc
  obtain ⟨k, hk0, hk1⟩ := exists_cols (v := mat g *ᵥ v) (w := v) (LinearIndependent.pair_symm_iff.2 hv)
  have hg' : k⁻¹ * g * k ∈ N := by
    have := ‹N.Normal›.conj_mem g hg k⁻¹
    rwa [inv_inv] at this
  refine eq_top_of_moves hg' ?_
  rw [mat_mul, mat_mul, ← mulVec_mulVec, ← mulVec_mulVec, hk1, ← hk0, mulVec_mulVec,
    mat_inv_mul, one_mulVec]

/-- `SL₃(F)` has no proper subgroup of finite index when `F` has characteristic zero. -/
theorem eq_top_of_finiteIndex [CharZero F] (H : Subgroup (SL3 F)) [H.FiniteIndex] : H = ⊤ := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  obtain ⟨n, hn, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := H.normalCore)) (tv h01 (1 : F))
  rw [← tv_nsmul, mul_one] at hmem
  have := eq_top_of_one_tv (N := H.normalCore) (Nat.cast_ne_zero.2 hn.ne') hmem
  exact top_unique (this ▸ H.normalCore_le)

end Field

end LayerLib
