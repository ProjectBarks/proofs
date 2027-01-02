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

public import ThinPart.GapTheory.QTri
public import ThinPart.GapTheory.QAlg

@[expose] public section

set_option linter.all false

/-!
# The quaternion model of a three-dimensional semisimple Lie algebra
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace GapTheory

open Matrix Finset ThinPart OrbitGeom GapTheory.QF GapTheory.QF.Algebra

noncomputable section

variable {F : Type} [Field F] [CharZero F] {D : ℕ} {c : Bracket D F}

/-- A semisimple Lie algebra satisfying the triple bracket identity. -/
structure Tri (c : Bracket D F) : Prop where
  ss : IsSemisimple c
  tri : ∀ x y z, (2 : F) • br c x (br c y z) = killing c x y • z - killing c x z • y

theorem tri_of_le (h0 : 0 < D) (h3 : D ≤ 3) (hc : IsSemisimple c) : Tri c := by
  obtain rfl := dim_eq_three h0 h3 hc
  exact ⟨hc, br_tri hc⟩

theorem Tri.tri' (h : Tri c) (x y z : Vec D F) :
    br c x (br c y z) = (killing c x y / 2) • z - (killing c x z / 2) • y := by
  apply smul_right_injective _ (two_ne_zero (α := F))
  simp only [h.tri, smul_sub, smul_smul]
  congr 2 <;> ring

theorem Tri.kil_br_br (h : Tri c) (x y z w : Vec D F) :
    killing c (br c x y) (br c z w) =
      (killing c y z * killing c x w - killing c y w * killing c x z) / 2 := by
  rw [killing_br h.ss, h.tri', kil_sub_r, kil_smul_r, kil_smul_r]; ring

/-! ### The skew part of a matrix -/

variable (c) in
/-- The vector whose adjoint is the skew part of `M`. -/
def xi (M : Mat D F) : Vec D F := ∑ i, br c (M *ᵥ eb i) (db c i)

theorem xi_add (M N : Mat D F) : xi c (M + N) = xi c M + xi c N := by
  simp [xi, add_mulVec, br_add_left, sum_add_distrib]

theorem xi_smul (r : F) (M : Mat D F) : xi c (r • M) = r • xi c M := by
  simp [xi, smul_mulVec, br_smul_left, smul_sum]

theorem Tri.br_xi (h : Tri c) {M N : Mat D F}
    (hMN : ∀ x y, killing c (M *ᵥ x) y = killing c x (N *ᵥ y)) (z : Vec D F) :
    (2 : F) • br c (xi c M) z = M *ᵥ z - N *ᵥ z := by
  have e : ∑ i, killing c z (M *ᵥ eb i) • db c i = N *ᵥ z := by
    conv_rhs => rw [← sum_db h.ss (N *ᵥ z)]
    exact sum_congr rfl fun i _ => by rw [killing_comm, hMN]
  have e' : ∑ i, killing c z (db c i) • (M *ᵥ eb i) = M *ᵥ z := by
    conv_rhs => rw [← sum_eb h.ss z]
    simp only [mulVec_sum, mulVec_smul, killing_comm c z]
  rw [br_swap h.ss z, smul_neg, ← neg_sub, ← e, ← e', ← sum_sub_distrib, xi, ← brL_apply,
    map_sum, smul_sum]
  simp only [brL_apply, h.tri]

theorem Tri.xi_ad (h : Tri c) (x : Vec D F) : xi c (ad c x) = x := by
  refine ad_injective h.ss (ext_of_mulVec_single fun i => ?_)
  apply smul_right_injective _ (two_ne_zero (α := F))
  simp only [ad_mulVec, h.br_xi (killing_br_left h.ss x), neg_mulVec, sub_neg_eq_add, two_smul]

theorem Tri.ad_xi (h : Tri c) {M N : Mat D F}
    (hMN : ∀ x y, killing c (M *ᵥ x) y = killing c x (N *ᵥ y)) :
    ad c ((2 : F) • xi c M) = M - N :=
  ext_of_mulVec_single fun i => by rw [ad_mulVec, br_smul_left, h.br_xi hMN, sub_mulVec]

/-! ### The model -/

/-- An identification of `c` with the pure quaternions of `(a, b)`. -/
structure QMod (c : Bracket D F) where
  a : F
  b : F
  ha : a ≠ 0
  hb : b ≠ 0
  toQ : Vec D F →ₗ[F] Q F a b
  ofQ : Q F a b →ₗ[F] Vec D F
  re : ∀ x, (toQ x).re = 0
  ofQ_toQ : ∀ x, ofQ (toQ x) = x
  toQ_ofQ : ∀ u, toQ (ofQ u) = pu u
  toQ_br : ∀ x y, toQ (br c x y) = cm (toQ x) (toQ y)
  kil : ∀ x y, killing c x y = 8 * bl (toQ x) (toQ y)

theorem Tri.expand (h : Tri c) {x y : Vec D F} (hxy : killing c x y = 0)
    (hx : killing c x x ≠ 0) (hy : killing c y y ≠ 0) (z : Vec D F) :
    z = (killing c x z / killing c x x) • x + (killing c y z / killing c y y) • y +
      (killing c (br c x y) z / killing c (br c x y) (br c x y)) • br c x y := by
  have hyx : killing c y x = 0 := by rw [killing_comm, hxy]
  have h1 : killing c x (br c x y) = 0 := kil_self_br' h.ss x y
  have h2 : killing c y (br c x y) = 0 := by rw [killing_comm, kil_self_br h.ss]
  have h3 : killing c (br c x y) x = 0 := by rw [killing_comm, h1]
  have h4 : killing c (br c x y) y = 0 := kil_self_br h.ss x y
  have hw : killing c (br c x y) (br c x y) ≠ 0 := by
    rw [h.kil_br_br, hyx]; simp [hx, hy]
  rw [← sub_eq_zero]
  generalize hw' : br c x y = w at *
  set v := z - ((killing c x z / killing c x x) • x + (killing c y z / killing c y y) • y +
      (killing c w z / killing c w w) • w) with hv
  have k1 : killing c v x = 0 := by
    rw [killing_comm, hv]; simp only [kil_sub_r, kil_add_r, kil_smul_r, hxy, h1]
    field_simp; ring
  have k2 : killing c v y = 0 := by
    rw [killing_comm, hv]; simp only [kil_sub_r, kil_add_r, kil_smul_r, hyx, h2]
    field_simp; ring
  have k3 : killing c w v = 0 := by
    rw [hv]; simp only [kil_sub_r, kil_add_r, kil_smul_r, h3, h4]
    field_simp; ring
  have k4 : br c w v = 0 := by
    rw [← hw', br_swap h.ss v, h.tri', k1, k2]; simp
  have k5 := h.tri w w v
  rw [k4, br_zero_right, smul_zero, k3, zero_smul, sub_zero, eq_comm,
    smul_eq_zero] at k5
  exact k5.resolve_left hw

/-- The model attached to an orthogonal pair. -/
def Tri.mod (h : Tri c) (x y : Vec D F) (hxy : killing c x y = 0)
    (hx : killing c x x ≠ 0) (hy : killing c y y ≠ 0) : QMod c :=
  let a := killing c x x / 8
  let b := killing c y y / 8
  let w := (1 / 2 : F) • br c x y
  have ha : a ≠ 0 := div_ne_zero hx (by norm_num)
  have hb : b ≠ 0 := div_ne_zero hy (by norm_num)
  have hyx : killing c y x = 0 := by rw [killing_comm, hxy]
  have hxx : killing c x x = 8 * a := by simp only [a]; ring
  have hyy : killing c y y = 8 * b := by simp only [b]; ring
  have hww : killing c w w = 8 * -(a * b) := by
    simp only [w, kil_smul_l, kil_smul_r, h.kil_br_br, hyx, hxx, hyy]; ring
  have hxw : killing c x w = 0 := by simp only [w, kil_smul_r, kil_self_br' h.ss, mul_zero]
  have hyw : killing c y w = 0 := by
    simp only [w, kil_smul_r]; rw [killing_comm c y, kil_self_br h.ss, mul_zero]
  have hwx : killing c w x = 0 := by rw [killing_comm, hxw]
  have hwy : killing c w y = 0 := by rw [killing_comm, hyw]
  have bxy : br c x y = (2 : F) • w := by simp only [w, smul_smul]; norm_num
  have byw : br c y w = (-2 * b) • x := by
    simp only [w, br_smul_right, h.tri', hyx, hyy, smul_sub, smul_smul]
    rw [show (1 / 2 : F) * (0 / 2) = 0 by ring, zero_smul, zero_sub, ← neg_smul]; congr 1; ring
  have bwx : br c w x = (-2 * a) • y := by
    rw [br_swap h.ss x]
    simp only [w, br_smul_right, h.tri', hxy, hxx, smul_sub, smul_smul]
    rw [show (1 / 2 : F) * (0 / 2) = 0 by ring, zero_smul, sub_zero, ← neg_smul]; congr 1; ring
  let ofQ : Q F a b →ₗ[F] Vec D F :=
    { toFun := fun u => u.imI • x + u.imJ • y + u.imK • w
      map_add' := fun u v => by
        simp only [QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
          QuaternionAlgebra.imK_add]
        module
      map_smul' := fun r u => by
        simp only [QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
          QuaternionAlgebra.imK_smul, smul_eq_mul, RingHom.id_apply]
        module }
  let toQ : Vec D F →ₗ[F] Q F a b :=
    { toFun := fun z => ⟨0, killing c x z / (8 * a), killing c y z / (8 * b),
        killing c w z / (8 * -(a * b))⟩
      map_add' := fun u v => by ext <;> simp [kil_add_r, add_div]
      map_smul' := fun r u => by ext <;> simp [kil_smul_r, mul_div_assoc] }
  have hof : ∀ u, ofQ u = u.imI • x + u.imJ • y + u.imK • w := fun _ => rfl
  have t1 : ∀ u, toQ (ofQ u) = pu u := fun u => by
    ext <;> simp only [toQ, LinearMap.coe_mk, AddHom.coe_mk, hof, kil_add_r, kil_smul_r, hxx,
      hyy, hww, hxy, hyx, hxw, hyw, hwx, hwy, pu] <;> field_simp <;> ring
  have t2 : ∀ z, ofQ (toQ z) = z := fun z => by
    conv_rhs => rw [h.expand hxy hx hy z]
    have e : killing c (br c x y) (br c x y) = 4 * (8 * -(a * b)) := by
      rw [← hww]; simp only [w, kil_smul_l, kil_smul_r]; ring
    have e' : killing c (br c x y) z = 2 * killing c w z := by
      simp only [w, kil_smul_l]; ring
    simp only [hof, toQ, LinearMap.coe_mk, AddHom.coe_mk, e, e', hxx, hyy]
    simp only [w, smul_smul]
    congr 2; ring
  have t3 : ∀ u v, br c (ofQ u) (ofQ v) = ofQ (cm u v) := fun u v => by
    simp only [hof, br_add_left, br_add_right, br_smul_left, br_smul_right, h.ss.alt, bxy, byw,
      bwx, br_swap h.ss x y, br_swap h.ss y w, br_swap h.ss w x, cm,
      QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    module
  have t4 : ∀ u v, killing c (ofQ u) (ofQ v) = 8 * bl u v := fun u v => by
    simp only [hof, kil_add_l, kil_add_r, kil_smul_l, kil_smul_r, hxx, hyy, hww, hxy, hyx, hxw,
      hyw, hwx, hwy, bl]; ring
  { a := a, b := b, ha := ha, hb := hb, toQ := toQ, ofQ := ofQ, re := fun _ => rfl,
    ofQ_toQ := t2, toQ_ofQ := t1,
    toQ_br := fun u v => by
      rw [← t2 u, ← t2 v, t3, t1, t1, t1, pu_of (cm_re _ _)]
      ext <;> simp [cm, pu] <;> ring,
    kil := fun u v => by rw [← t2 u, ← t2 v, t4, t1, t1]; rfl }

namespace QMod

variable (B : QMod c)

/-- The algebra of the model. -/
abbrev A : Type := Q F B.a B.b

theorem toQ_inj : Function.Injective B.toQ := Function.LeftInverse.injective B.ofQ_toQ

theorem toQ_ofQ' {u : B.A} (hu : u.re = 0) : B.toQ (B.ofQ u) = u := by rw [B.toQ_ofQ, pu_of hu]

theorem ofQ_pu (u : B.A) : B.ofQ (pu u) = B.ofQ u := B.toQ_inj (by rw [B.toQ_ofQ, B.toQ_ofQ]; rfl)

theorem ofQ_br (u v : B.A) : B.ofQ (cm u v) = br c (B.ofQ u) (B.ofQ v) :=
  B.toQ_inj (by
    rw [B.toQ_br, B.toQ_ofQ' (cm_re u v), B.toQ_ofQ, B.toQ_ofQ]
    ext <;> simp [cm, pu] <;> ring)

/-- The frame vector `i`, for `i = 1, 2, 3`; the zeroth is zero. -/
def fr (i : Fin 4) : Vec D F := B.ofQ (bas i)

theorem toQ_fr (i : Fin 3) : B.toQ (B.fr i.succ) = bas i.succ :=
  B.toQ_ofQ' (by fin_cases i <;> simp [bas, ofCoord])

theorem fr_zero : B.fr 0 = 0 := B.toQ_inj (by
  rw [fr, B.toQ_ofQ, map_zero]; ext <;> simp [pu, bas, ofCoord])

theorem kil_fr (i : Fin 3) : killing c (B.fr i.succ) (B.fr i.succ) = 4 * GapTheory.QF.Algebra.gram B.a B.b i.succ := by
  rw [B.kil, B.toQ_fr]; fin_cases i <;> simp [bl, bas, ofCoord, GapTheory.QF.Algebra.gram] <;> ring

theorem expand (z : Vec D F) :
    ∑ i : Fin 3, (killing c (B.fr i.succ) z / killing c (B.fr i.succ) (B.fr i.succ)) •
      B.fr i.succ = z := by
  have ha := B.ha; have hb := B.hb
  apply B.toQ_inj
  simp only [Fin.sum_univ_three, map_add, map_smul, B.kil, B.toQ_fr]
  ext <;> simp [bas, ofCoord, bl, B.re] <;> field_simp

/-- The trace computed in the frame. -/
theorem trace_eq (M : Mat D F) :
    M.trace = ∑ i : Fin 3, killing c (B.fr i.succ) (M *ᵥ B.fr i.succ) /
      killing c (B.fr i.succ) (B.fr i.succ) := by
  have e : ∀ j, M j j = ∑ i : Fin 3, (killing c (B.fr i.succ) (M *ᵥ eb j) /
      killing c (B.fr i.succ) (B.fr i.succ)) * B.fr i.succ j := fun j => by
    have := congrFun (B.expand (M *ᵥ eb j)) j
    rw [mulVec_single_one] at this ⊢
    simpa [Finset.sum_apply] using this.symm
  rw [Matrix.trace]
  simp only [diag_apply, e]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have e2 : killing c (B.fr i.succ) (M *ᵥ B.fr i.succ) =
      ∑ j, B.fr i.succ j * killing c (B.fr i.succ) (M *ᵥ eb j) := by
    have : ∀ v : Vec D F, killing c (B.fr i.succ) (M *ᵥ v) =
        ∑ j, v j * killing c (B.fr i.succ) (M *ᵥ eb j) := fun v => by
      conv_lhs => rw [vec_eq_sum v]
      simp only [mulVec_sum, mulVec_smul, ← killL_apply, map_sum, map_smul, smul_eq_mul]
    exact this _
  rw [e2, sum_div]
  exact sum_congr rfl fun j _ => by ring

/-- The matrix of `x ↦ u x ū`. -/
def cj (u : B.A) : Mat D F :=
  LinearMap.toMatrix' (B.ofQ ∘ₗ (LinearMap.mulRight F (star u) ∘ₗ LinearMap.mulLeft F u) ∘ₗ B.toQ)

theorem cj_mulVec (u : B.A) (x : Vec D F) : B.cj u *ᵥ x = B.ofQ (sw u (B.toQ x)) := by
  rw [cj, LinearMap.toMatrix'_mulVec]; rfl

theorem toQ_cj (u : B.A) (x : Vec D F) : B.toQ (B.cj u *ᵥ x) = sw u (B.toQ x) := by
  rw [cj_mulVec, B.toQ_ofQ' (by rw [sw_re, B.re, mul_zero])]

theorem cj_mul (u v : B.A) : B.cj (u * v) = B.cj u * B.cj v :=
  ext_of_mulVec_single fun i => B.toQ_inj (by rw [← mulVec_mulVec, toQ_cj, toQ_cj, toQ_cj, sw_mul])

theorem cj_one : B.cj 1 = 1 :=
  ext_of_mulVec_single fun i => B.toQ_inj (by rw [toQ_cj, sw_one, one_mulVec])

theorem cj_smul (r : F) (u : B.A) : B.cj (r • u) = r ^ 2 • B.cj u :=
  ext_of_mulVec_single fun i => B.toQ_inj (by rw [smul_mulVec, map_smul, toQ_cj, toQ_cj, sw_smul])

theorem cj_star_mul (u : B.A) : B.cj (star u) * B.cj u = nrd u ^ 2 • (1 : Mat D F) :=
  ext_of_mulVec_single fun i => B.toQ_inj (by
    rw [← mulVec_mulVec, toQ_cj, toQ_cj, sw_star_sw, smul_mulVec, one_mulVec, map_smul])

theorem trace_cj (u : B.A) : (B.cj u).trace + nrd u = trd u ^ 2 := by
  have ha := B.ha; have hb := B.hb
  rw [← trace_sw ha hb u, B.trace_eq]
  simp only [Fin.sum_univ_three, B.kil, toQ_cj, toQ_fr]
  simp [bas, ofCoord, bl, sw, qI, qJ, qK]
  field_simp

/-- The adjoint action. -/
def adm (u : B.A) : Mat D F := (nrd u)⁻¹ • B.cj u

theorem toQ_adm (u : B.A) (x : Vec D F) :
    B.toQ (B.adm u *ᵥ x) = (nrd u)⁻¹ • sw u (B.toQ x) := by
  rw [adm, smul_mulVec, map_smul, toQ_cj]

theorem adm_mul (u v : B.A) : B.adm (u * v) = B.adm u * B.adm v := by
  rw [adm, adm, adm, cj_mul, nrd_mul, mul_inv, smul_mul_smul_comm]

theorem adm_one : B.adm 1 = 1 := by simp [adm, cj_one]

theorem adm_smul {r : F} (hr : r ≠ 0) (u : B.A) : B.adm (r • u) = B.adm u := by
  rw [adm, adm, cj_smul, nrd_smul, smul_smul]; congr 1; field_simp

theorem adm_star_mul {u : B.A} (hu : nrd u ≠ 0) : B.adm (star u) * B.adm u = 1 := by
  rw [adm, adm, smul_mul_smul_comm, cj_star_mul, smul_smul, nrd_star,
    show (nrd u)⁻¹ * (nrd u)⁻¹ * nrd u ^ 2 = 1 by field_simp, one_smul]

theorem adm_mul_star {u : B.A} (hu : nrd u ≠ 0) : B.adm u * B.adm (star u) = 1 :=
  mul_eq_one_comm.1 (B.adm_star_mul hu)

/-- The adjoint action as a unit. -/
def admU {u : B.A} (hu : nrd u ≠ 0) : (Mat D F)ˣ :=
  ⟨B.adm u, B.adm (star u), B.adm_mul_star hu, B.adm_star_mul hu⟩

theorem preserves_adm {u : B.A} (hu : nrd u ≠ 0) : PreservesBracket c (B.adm u) := fun x y =>
  B.toQ_inj (by
    rw [toQ_adm, toQ_br, toQ_br, toQ_adm, toQ_adm, cm_smul_l, cm_smul_r, sw_cm, smul_smul,
      smul_smul]
    congr 1; field_simp)

theorem trace_adm {u : B.A} (hu : nrd u ≠ 0) : nrd u * ((B.adm u).trace + 1) = trd u ^ 2 := by
  rw [← B.trace_cj, adm, trace_smul, smul_eq_mul]; field_simp

/-- The squares of the coordinates of a lift of `M`, divided by its norm. -/
def gau (M : Mat D F) : Fin 4 → F := fun i =>
  if i = 0 then M.trace + 1 else
    (M * (ad c (B.fr i) * ad c (B.fr i))).trace / 2 -
      killing c (B.fr i) (B.fr i) * (M.trace + 1) / 8

theorem trace_mul_ad_sq (h : Tri c) (M : Mat D F) (f : Vec D F) :
    (M * (ad c f * ad c f)).trace = (killing c f f * M.trace - killing c f (M *ᵥ f)) / 2 := by
  rw [trace_eq_cas h.ss (M * _), trace_eq_cas h.ss M]
  have e : ∀ i, killing c (db c i) ((M * (ad c f * ad c f)) *ᵥ eb i) =
      (killing c f f * killing c (db c i) (M *ᵥ eb i) -
        killing c f (eb i) * killing c (db c i) (M *ᵥ f)) / 2 := fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ad_mulVec, ad_mulVec, h.tri', mulVec_sub,
      mulVec_smul, mulVec_smul, kil_sub_r, kil_smul_r, kil_smul_r]; ring
  have e' : ∑ i, killing c f (eb i) * killing c (db c i) (M *ᵥ f) = killing c f (M *ᵥ f) := by
    conv_rhs => rw [← sum_eb h.ss (M *ᵥ f)]
    simp only [← killL_apply, map_sum, map_smul, smul_eq_mul, mul_comm]
  simp only [e, ← sum_div, sum_sub_distrib, ← mul_sum, e']

theorem gau_succ (h : Tri c) (M : Mat D F) (i : Fin 3) :
    B.gau M i.succ = killing c (B.fr i.succ) (B.fr i.succ) / 8 * (M.trace - 1) -
      killing c (B.fr i.succ) (M *ᵥ B.fr i.succ) / 4 := by
  rw [gau, ite_eq_right (Fin.succ_ne_zero i), trace_mul_ad_sq h]; ring

/-- The `i`-th coordinate of `u` read through the trace form. -/
def wd (u : B.A) (i : Fin 4) : F := trd (u * bas i)

theorem wd_sq (h : Tri c) {u : B.A} (hu : nrd u ≠ 0) (i : Fin 4) :
    B.wd u i ^ 2 = nrd u * B.gau (B.adm u) i := by
  have ht := B.trace_adm hu
  induction i using Fin.cases with
  | zero =>
    have : (bas 0 : B.A) = 1 := by ext <;> simp [bas, ofCoord]
    rw [wd, this, mul_one, gau, ite_eq_left rfl, ht]
  | succ i =>
    have hf : (bas i.succ : B.A).re = 0 := by rw [← B.toQ_fr]; exact B.re _
    rw [wd, B.gau_succ h, sq_coord u _ hf, B.kil, B.kil, toQ_adm, toQ_fr, bl_smul_r, ← ht,
      bl_comm _ (sw u _)]
    field_simp; ring

/-- The combination of the gauge values giving the norm. -/
def gco : Fin 4 → F := ![B.a * B.b, -B.b, -B.a, 1]

theorem sum_gau (h : Tri c) {u : B.A} (hu : nrd u ≠ 0) :
    ∑ i, B.gco i * B.gau (B.adm u) i = 4 * B.a * B.b := by
  apply mul_left_cancel₀ hu
  have e : ∀ i, nrd u * (B.gco i * B.gau (B.adm u) i) = B.gco i * B.wd u i ^ 2 := fun i => by
    rw [B.wd_sq h hu]; ring
  rw [mul_sum]; simp only [e, Fin.sum_univ_four]
  have e0 : (bas 0 : B.A) = 1 := by ext <;> simp [bas, ofCoord]
  have e1 : (bas 1 : B.A) = qI := by ext <;> simp [bas, ofCoord, qI]
  have e2 : (bas 2 : B.A) = qJ := by ext <;> simp [bas, ofCoord, qJ]
  have e3 : (bas 3 : B.A) = qK := by ext <;> simp [bas, ofCoord, qK]
  simp only [gco, wd, e0, e1, e2, e3, mul_one, Matrix.cons_val]
  linear_combination nrd_coords B.ha B.hb u

theorem exists_lift {g : (Mat D F)ˣ} (hg : PreservesBracket c (g : Mat D F)) :
    ∃ u : B.A, nrd u ≠ 0 ∧ B.adm u = g := by
  have e1 : (bas (0 : Fin 3).succ : B.A) = qI := by ext <;> simp [bas, ofCoord, qI]
  have e2 : (bas (1 : Fin 3).succ : B.A) = qJ := by ext <;> simp [bas, ofCoord, qJ]
  have e3 : (bas (2 : Fin 3).succ : B.A) = qK := by ext <;> simp [bas, ofCoord, qK]
  set x := B.fr (0 : Fin 3).succ
  set y := B.fr (1 : Fin 3).succ
  have hx : B.toQ x = qI := by rw [toQ_fr, e1]
  have hy : B.toQ y = qJ := by rw [toQ_fr, e2]
  have kb : ∀ u v, bl (B.toQ ((g : Mat D F) *ᵥ u)) (B.toQ ((g : Mat D F) *ᵥ v)) =
      bl (B.toQ u) (B.toQ v) := fun u v => by
    have := killing_mulVec hg u v
    rw [B.kil, B.kil] at this
    exact mul_left_cancel₀ (by norm_num) this
  obtain ⟨u, hu, h1, h2⟩ := GapTheory.exists_lift B.ha B.hb (B.re _) (B.re _)
    (by rw [kb, hx, bl_qI]) (by rw [kb, hy, bl_qJ]) (by rw [kb, hx, hy]; simp [bl, qI, qJ])
  have a1 : B.adm u *ᵥ x = (g : Mat D F) *ᵥ x := B.toQ_inj (by
    rw [toQ_adm, hx, h1, inv_smul_smul₀ hu])
  have a2 : B.adm u *ᵥ y = (g : Mat D F) *ᵥ y := B.toQ_inj (by
    rw [toQ_adm, hy, h2, inv_smul_smul₀ hu])
  have a3 : B.adm u *ᵥ B.fr (2 : Fin 3).succ = (g : Mat D F) *ᵥ B.fr (2 : Fin 3).succ := by
    have : (2 : F) • B.fr (2 : Fin 3).succ = br c x y := B.toQ_inj (by
      rw [map_smul, toQ_br, hx, hy, cm_IJ, toQ_fr, e3])
    apply smul_right_injective _ (two_ne_zero (α := F))
    simp only [← mulVec_smul, this, B.preserves_adm hu x y, hg x y, a1, a2]
  refine ⟨u, hu, ext_of_mulVec_single fun j => ?_⟩
  rw [← B.expand (Pi.single j 1), mulVec_sum, mulVec_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_smul, mulVec_smul]
  congr 1
  fin_cases i
  exacts [a1, a2, a3]

theorem exists_smul {u v : B.A} (hu : nrd u ≠ 0) (hv : nrd v ≠ 0) (h : B.adm u = B.adm v) :
    ∃ r : F, r ≠ 0 ∧ v = r • u := by
  have key : ∀ w : B.A, w.re = 0 → nrd v • sw u w = nrd u • sw v w := fun w hw => by
    have := congrArg (fun M => B.toQ (M *ᵥ B.ofQ w)) h
    simp only [toQ_adm, B.toQ_ofQ' hw] at this
    have := congrArg ((nrd u * nrd v) • ·) this
    simp only [smul_smul] at this
    rwa [show nrd u * nrd v * (nrd u)⁻¹ = nrd v by field_simp,
      show nrd u * nrd v * (nrd v)⁻¹ = nrd u by field_simp] at this
  exact exists_smul_of_sw B.ha B.hb hu hv (key _ rfl) (key _ rfl)

/-- The expansion of `cj (s + t u)`. -/
theorem cj_path (s t : F) (u : B.A) :
    B.cj (sc s + t • u) = s ^ 2 • (1 : Mat D F) +
      (s * t) • (trd u • (1 : Mat D F) + ad c (B.ofQ u)) + t ^ 2 • B.cj u :=
  ext_of_mulVec_single fun i => B.toQ_inj (by
    simp only [add_mulVec, smul_mulVec, one_mulVec, ad_mulVec, map_add, map_smul, toQ_cj,
      toQ_br, B.toQ_ofQ, cm_pu, sw_path])

end QMod

end

end GapTheory
