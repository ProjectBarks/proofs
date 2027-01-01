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

public import CubicKernel.Base
public import CubicKernel.Algebra.Orders

@[expose] public section

/-! # The diagonal form of good elements -/

open TensorProduct CubicKernel.Defs Module WithZero

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace CubicKernel.Arith

open CubicKernel.Core

noncomputable section

variable {Z : Setup} {v : Place}

open Polynomial

/-! ## Vieta and projectors over a field -/

section Gen

variable {F : Type} [Field F]

theorem vieta {a b c x y z : F} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ^ 3 + a * x ^ 2 + b * x + c = 0) (hy : y ^ 3 + a * y ^ 2 + b * y + c = 0)
    (hz : z ^ 3 + a * z ^ 2 + b * z + c = 0) :
    a = -(x + y + z) ∧ b = x * y + x * z + y * z ∧ c = -(x * y * z) := by
  have h1 : x ^ 2 + x * y + y ^ 2 + a * (x + y) + b = 0 :=
    (mul_eq_zero.1 (show (x - y) * _ = 0 by linear_combination hx - hy)).resolve_left
      (sub_ne_zero.2 hxy)
  have h2 : x ^ 2 + x * z + z ^ 2 + a * (x + z) + b = 0 :=
    (mul_eq_zero.1 (show (x - z) * _ = 0 by linear_combination hx - hz)).resolve_left
      (sub_ne_zero.2 hxz)
  have ha : a = -(x + y + z) := by
    have : (y - z) * (a + (x + y + z)) = 0 := by linear_combination h1 - h2
    linear_combination (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hyz)
  subst ha
  have hb : b = x * y + x * z + y * z := by linear_combination h1
  subst hb
  exact ⟨rfl, rfl, by linear_combination hx⟩

/-- The quadratic `c (U² - (y + z) U + y z)`. -/
def proj (U : M3 F) (x y z : F) : M3 F :=
  ((x - y) * (x - z))⁻¹ • (U * U - (y + z) • U + (y * z) • (1 : M3 F))

theorem proj_mul_self {U : M3 F} {x y z : F}
    (hU : U * U * U = (x + y + z) • (U * U) - (x * y + x * z + y * z) • U + (x * y * z) • 1) :
    U * proj U x y z = x • proj U x y z := by
  simp only [proj, mul_smul_comm, mul_add, mul_sub, mul_one, ← mul_assoc, hU]
  module

theorem proj_mul_other {U : M3 F} {x y z : F}
    (hU : U * U * U = (x + y + z) • (U * U) - (x * y + x * z + y * z) • U + (x * y * z) • 1) :
    proj U y z x * proj U x y z = 0 := by
  have h1 := proj_mul_self hU
  have h2 : U * U * proj U x y z = (x * x) • proj U x y z := by
    rw [mul_assoc, h1, mul_smul_comm, h1, smul_smul]
  rw [show proj U y z x = ((y - z) * (y - x))⁻¹ • (U * U - (z + x) • U + (z * x) • (1 : M3 F))
    from rfl, smul_mul_assoc, Matrix.add_mul, Matrix.sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, h1, h2]
  module

theorem proj_sum {U : M3 F} {x y z : F} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    proj U x y z + proj U y z x + proj U z x y = 1 := by
  have a1 := sub_ne_zero.2 hxy
  have a2 := sub_ne_zero.2 hxz
  have a3 := sub_ne_zero.2 hyz
  have b1 := sub_ne_zero.2 hxy.symm
  have b2 := sub_ne_zero.2 hxz.symm
  have b3 := sub_ne_zero.2 hyz.symm
  have e2 : ((x - y) * (x - z))⁻¹ + ((y - z) * (y - x))⁻¹ + ((z - x) * (z - y))⁻¹ = 0 := by
    field_simp; ring
  have e1 : ((x - y) * (x - z))⁻¹ * (y + z) + ((y - z) * (y - x))⁻¹ * (z + x) +
      ((z - x) * (z - y))⁻¹ * (x + y) = 0 := by field_simp; ring
  have e0 : ((x - y) * (x - z))⁻¹ * (y * z) + ((y - z) * (y - x))⁻¹ * (z * x) +
      ((z - x) * (z - y))⁻¹ * (x * y) = 1 := by field_simp; ring
  calc _ = (((x - y) * (x - z))⁻¹ + ((y - z) * (y - x))⁻¹ + ((z - x) * (z - y))⁻¹) • (U * U) -
        (((x - y) * (x - z))⁻¹ * (y + z) + ((y - z) * (y - x))⁻¹ * (z + x) +
          ((z - x) * (z - y))⁻¹ * (x + y)) • U +
        (((x - y) * (x - z))⁻¹ * (y * z) + ((y - z) * (y - x))⁻¹ * (z * x) +
          ((z - x) * (z - y))⁻¹ * (x * y)) • (1 : M3 F) := by simp only [proj]; module
    _ = 1 := by rw [e2, e1, e0]; simp

theorem trace_proj {U : M3 F} {x y z : F} (hxy : x ≠ y) (hxz : x ≠ z)
    (h1 : U.trace = x + y + z) (h2 : (U * U).trace = x ^ 2 + y ^ 2 + z ^ 2) :
    (proj U x y z).trace = 1 := by
  have a1 := sub_ne_zero.2 hxy
  have a2 := sub_ne_zero.2 hxz
  simp only [proj, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, h1, h2,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast; field_simp; ring

/-- A matrix commuting with a diagonal matrix with distinct entries is diagonal. -/
theorem eq_diagonal_of_commute {r : Fin 3 → F} (hr : Function.Injective r) {B : M3 F}
    (h : B * Matrix.diagonal r = Matrix.diagonal r * B) : B = Matrix.diagonal B.diag := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have := congrFun (congrFun h i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at this
    rw [Matrix.diagonal_apply_ne _ hij]
    have : B i j * (r j - r i) = 0 := by linear_combination this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 fun e ↦ hij (hr e).symm)

end Gen

/-! ## Integrality -/

theorem vdeep_int_one {z : ℤ} : VDeep v 1 (z : Kv v) ↔ (z : ZMod v.prime) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa using vdeep_intCast_iff (v := v) z 1

theorem unit_int {z : ℤ} (h : (z : ZMod v.prime) ≠ 0) : Valued.v (z : Kv v) = 1 :=
  valued_eq_one (vdeep_intCast z) (mt vdeep_int_one.1 h)

theorem unit_of_near {x y : Kv v} (hy : Valued.v y = 1) (h : VDeep v 1 (x - y)) :
    Valued.v x = 1 := by simpa using valued_eq_one_add hy h

theorem unit_mul {x y : Kv v} (hx : Valued.v x = 1) (hy : Valued.v y = 1) :
    Valued.v (x * y) = 1 := by rw [map_mul, hx, hy, one_mul]

theorem vdeep_of_unit {x : Kv v} (hx : Valued.v x = 1) : VDeep v 0 x := vdeep_zero_iff.2 hx.le

theorem ne_zero_of_unit {x : Kv v} (hx : Valued.v x = 1) : x ≠ 0 := by
  rintro rfl; simp at hx

theorem MDp.det {A : M3 (Kv v)} (h : MDp v 0 A) : VDeep v 0 A.det := by
  have m := fun i j k ↦ VDeep.mul' (VDeep.mul' (h 0 i) (h 1 j)) (h 2 k)
  rw [Matrix.det_fin_three]
  exact VDeep.sub (VDeep.add (VDeep.add (VDeep.sub (VDeep.sub (m 0 1 2) (m 0 2 1)) (m 1 0 2))
    (m 1 2 0)) (m 2 0 1)) (m 2 1 0)

theorem MDp.proj {U : M3 (Kv v)} {x y z : Kv v} (hU : MDp v 0 U) (hy : VDeep v 0 y)
    (hz : VDeep v 0 z) (h1 : Valued.v (x - y) = 1) (h2 : Valued.v (x - z) = 1) :
    MDp v 0 (proj U x y z) :=
  MDp.smul' (vdeep_inv (unit_mul h1 h2)) (((hU.mul' hU).sub (hU.smul' (VDeep.add hy hz))).add
    (mdp_one.smul' (VDeep.mul' hy hz)))

theorem exists_unit_entry {A : M3 (Kv v)} (hA : MDp v 0 A) (ht : A.trace = 1) :
    ∃ i, Valued.v (A i i) = 1 := by
  by_contra h
  have : VDeep v 1 A.trace :=
    vdeep_sum _ fun i _ ↦ by_contra fun h' ↦ h ⟨i, valued_eq_one (hA i i) h'⟩
  exact not_vdeep_one (map_one _) (ht ▸ this)

theorem unit_swap {a b : Kv v} (h : Valued.v (a - b) = 1) : Valued.v (b - a) = 1 := by
  rwa [Valuation.map_sub_swap]

theorem ne_of_unit {a b : Kv v} (h : Valued.v (a - b) = 1) : a ≠ b :=
  sub_ne_zero.1 (ne_zero_of_unit h)

/-- Cayley–Hamilton for given roots. -/
def CH {F : Type} [Field F] (U : M3 F) (x y z : F) : Prop :=
  U * U * U = (x + y + z) • (U * U) - (x * y + x * z + y * z) • U + (x * y * z) • 1

theorem CH.congr {F : Type} [Field F] {U : M3 F} {x y z x' y' z' : F} (h : CH U x y z)
    (h1 : x' + y' + z' = x + y + z) (h2 : x' * y' + x' * z' + y' * z' = x * y + x * z + y * z)
    (h3 : x' * y' * z' = x * y * z) : CH U x' y' z' := by
  rw [CH, h1, h2, h3]; exact h

theorem proj_swap {F : Type} [Field F] (U : M3 F) (a b c : F) : proj U a b c = proj U a c b := by
  rw [proj, proj, mul_comm (a - b), add_comm b, mul_comm b]

theorem proj_other' {F : Type} [Field F] {U : M3 F} {x y z : F} (h : CH U x y z) :
    proj U z x y * proj U x y z = 0 := by
  rw [proj_swap U z, proj_swap U x]
  exact proj_mul_other (h.congr (by ring) (by ring) (by ring))

theorem sl_inv_mul (k : SL3 (Kv v)) :
    ((k⁻¹ : SL3 (Kv v)) : M3 (Kv v)) * k = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul]; simp

theorem sl_mul_inv (k : SL3 (Kv v)) :
    (k : M3 (Kv v)) * ((k⁻¹ : SL3 (Kv v)) : M3 (Kv v)) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul]; simp

/-- From three orthogonal integral idempotents to a basis of determinant one. -/
theorem exists_basis_of_idem {U : M3 (Kv v)} (E : Fin 3 → M3 (Kv v)) (r : Fin 3 → Kv v)
    (hE : ∀ i, MDp v 0 (E i)) (hT : ∀ i, (E i).trace = 1)
    (hM : ∀ i j, E i * E j = if i = j then E i else 0) (hUE : ∀ i, U * E i = r i • E i) :
    ∃ k : SL3 (Kv v), SLCong 0 k ∧ ((k⁻¹ : SL3 (Kv v)) : M3 (Kv v)) * U * k =
      Matrix.diagonal r := by
  choose p hp using fun i ↦ exists_unit_entry (hE i) (hT i)
  let P : M3 (Kv v) := Matrix.of fun a i ↦ E i a (p i)
  let W : M3 (Kv v) := Matrix.of fun i b ↦ (E i (p i) (p i))⁻¹ * E i (p i) b
  have hP : MDp v 0 P := fun a i ↦ hE i a _
  have hW : MDp v 0 W := fun i b ↦ VDeep.mul' (vdeep_inv (hp i)) (hE i _ b)
  have hWP : W * P = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    have : (W * P) i j = (E i (p i) (p i))⁻¹ * (E i * E j) (p i) (p j) := by
      simp only [W, P, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum, mul_assoc]
    rw [this, hM]
    split_ifs with h
    · subst h; rw [Matrix.one_apply_eq, inv_mul_cancel₀ (ne_zero_of_unit (hp i))]
    · rw [Matrix.one_apply_ne h]; simp
  have hUP : U * P = P * Matrix.diagonal r := by
    refine Matrix.ext fun a i ↦ ?_
    rw [Matrix.mul_diagonal, mul_comm]
    exact congrFun (congrFun (hUE i) a) (p i)
  have hd : W.det * P.det = 1 := by rw [← Matrix.det_mul, hWP, Matrix.det_one]
  let D1 : M3 (Kv v) := Matrix.diagonal ![W.det, 1, 1]
  let D2 : M3 (Kv v) := Matrix.diagonal ![P.det, 1, 1]
  have hD1 : MDp v 0 D1 := fun i j ↦ by
    simp only [D1, Matrix.diagonal_apply]; split_ifs
    · fin_cases i; exacts [hW.det, vdeep_one, vdeep_one]
    · exact vdeep_zero _
  have hdet : (P * D1).det = 1 := by
    rw [Matrix.det_mul, mul_comm]; simpa [D1, Matrix.det_diagonal, Fin.prod_univ_three] using hd
  let k : SL3 (Kv v) := ⟨P * D1, hdet⟩
  have hk : (k : M3 (Kv v)) = P * D1 := rfl
  have hki : ((k⁻¹ : SL3 (Kv v)) : M3 (Kv v)) = D2 * W := by
    have h12 : D2 * D1 = 1 := by
      simp only [D1, D2, Matrix.diagonal_mul_diagonal]
      rw [← Matrix.diagonal_one]; congr 1; refine funext fun i ↦ ?_; fin_cases i
      · exact (mul_comm _ _).trans hd
      · simp
      · simp
    have h0 : D2 * W * k = 1 := by rw [hk, mul_assoc, ← mul_assoc W, hWP, one_mul, h12]
    calc _ = D2 * W * k * ((k⁻¹ : SL3 (Kv v)) : M3 (Kv v)) := by rw [h0, one_mul]
      _ = _ := by rw [mul_assoc, sl_mul_inv, mul_one]
  refine ⟨k, fun i j ↦ VDeep.sub ((hP.mul' hD1) i j) (mdp_one i j), ?_⟩
  rw [hki, hk]
  calc D2 * W * U * (P * D1) = D2 * W * (U * P) * D1 := by simp only [mul_assoc]
    _ = D2 * Matrix.diagonal r * D1 := by
      rw [hUP, ← mul_assoc, mul_assoc D2, hWP, mul_one]
    _ = _ := by
      simp only [D1, D2, Matrix.diagonal_mul_diagonal]
      congr 1; refine funext fun i ↦ ?_; fin_cases i
      · simp; linear_combination r 0 * hd
      · simp
      · simp

/-- Diagonalization over `ℤ_v` of a matrix with eigenvalues distinct modulo `p`. -/
theorem exists_diag_basis {U : M3 (Kv v)} (hU : MDp v 0 U) {x y z : Kv v}
    (hx : VDeep v 0 x) (hy : VDeep v 0 y) (hz : VDeep v 0 z)
    (hxy : Valued.v (x - y) = 1) (hxz : Valued.v (x - z) = 1) (hyz : Valued.v (y - z) = 1)
    (h1 : U.trace = x + y + z) (h2 : U.adjugate.trace = x * y + x * z + y * z)
    (h3 : U.det = x * y * z) :
    ∃ k : SL3 (Kv v), SLCong 0 k ∧ ((k⁻¹ : SL3 (Kv v)) : M3 (Kv v)) * U * k =
      Matrix.diagonal ![x, y, z] := by
  have c0 : CH U x y z := by
    rw [CH, ← pow_three', ← sq U, cube_eq, h1, h2, h3, Algebra.algebraMap_eq_smul_one]
  have c1 : CH U y z x := c0.congr (by ring) (by ring) (by ring)
  have c2 : CH U z x y := c0.congr (by ring) (by ring) (by ring)
  have t2 : (U * U).trace = x ^ 2 + y ^ 2 + z ^ 2 := by
    have := two_mul_trace_adjugate U
    rw [h1, h2, sq U] at this; linear_combination this
  have s := proj_sum (U := U) (ne_of_unit hxy) (ne_of_unit hxz) (ne_of_unit hyz)
  have o10 := proj_mul_other c0
  have o21 := proj_mul_other c1
  have o02 := proj_mul_other c2
  have o20 := proj_other' c0
  have o01 := proj_other' c1
  have o12 := proj_other' c2
  have m0 := proj_mul_self c0
  have m1 := proj_mul_self c1
  have m2 := proj_mul_self c2
  have e0 : MDp v 0 (proj U x y z) := hU.proj hy hz hxy hxz
  have e1 : MDp v 0 (proj U y z x) := hU.proj hz hx hyz (unit_swap hxy)
  have e2 : MDp v 0 (proj U z x y) := hU.proj hx hy (unit_swap hxz) (unit_swap hyz)
  have f0 := trace_proj (ne_of_unit hxy) (ne_of_unit hxz) h1 t2
  have f1 := trace_proj (U := U) (ne_of_unit hyz) (ne_of_unit (unit_swap hxy))
    (by rw [h1]; ring) (by rw [t2]; ring)
  have f2 := trace_proj (U := U) (ne_of_unit (unit_swap hxz)) (ne_of_unit (unit_swap hyz))
    (by rw [h1]; ring) (by rw [t2]; ring)
  generalize proj U x y z = E0 at *
  generalize proj U y z x = E1 at *
  generalize proj U z x y = E2 at *
  have i0 : E0 * E0 = E0 := by simpa [add_mul, o10, o20] using congrArg (· * E0) s
  have i1 : E1 * E1 = E1 := by simpa [add_mul, o01, o21] using congrArg (· * E1) s
  have i2 : E2 * E2 = E2 := by simpa [add_mul, o02, o12] using congrArg (· * E2) s
  refine exists_basis_of_idem ![E0, E1, E2] _ ?_ ?_ ?_ ?_
  · intro i; fin_cases i; exacts [e0, e1, e2]
  · intro i; fin_cases i; exacts [f0, f1, f2]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [i0, i1, i2, o01, o02, o10, o12, o20, o21]
  · intro i; fin_cases i; exacts [m0, m1, m2]

/-! ## Lifting the roots -/

theorem exists_roots {a b c : ℤ} (h : SplitMod v.prime a b c) :
    ∃ x y z : Kv v, VDeep v 0 x ∧ VDeep v 0 y ∧ VDeep v 0 z ∧
      Valued.v (x - y) = 1 ∧ Valued.v (x - z) = 1 ∧ Valued.v (y - z) = 1 ∧
      (a : Kv v) = -(x + y + z) ∧ (b : Kv v) = x * y + x * z + y * z ∧
      (c : Kv v) = -(x * y * z) := by
  have := Fact.mk (prime_prime v)
  obtain ⟨r, s, t, hrs, hrt, hst, hr, hs, ht⟩ := h
  obtain ⟨ha, hb, hc⟩ := vieta hrs hrt hst hr hs ht
  have lift : ∀ {r s t : ZMod v.prime}, r ≠ s → r ≠ t → (a : ZMod v.prime) = -(r + s + t) →
      (b : ZMod v.prime) = r * s + r * t + s * t → cub (a : ZMod v.prime) b c r = 0 →
      ∃ x : Kv v, VDeep v 0 x ∧ x ^ 3 + a * x ^ 2 + b * x + c = 0 ∧
        VDeep v 1 (x - ((r.val : ℕ) : Kv v)) := by
    intro r s t h1 h2 ha hb hr
    have f1 : VDeep v 1 ((cub a b c r.val : ℤ) : Kv v) := vdeep_int_one.2 (by simpa [cub] using hr)
    have f2 : Valued.v ((3 * (r.val : ℤ) ^ 2 + 2 * a * r.val + b : ℤ) : Kv v) = 1 := unit_int (by
      push_cast
      rw [ZMod.natCast_zmod_val, ha, hb]
      convert mul_ne_zero (sub_ne_zero.2 h1) (sub_ne_zero.2 h2) using 1; ring)
    simp only [cub] at f1
    push_cast at f1 f2
    obtain ⟨x, hx, hx'⟩ := hensel_cubic (a := 1) vdeep_one (vdeep_intCast a) (vdeep_intCast b)
      (vdeep_intCast c) (vdeep_natCast r.val) (by rw [one_mul]; exact f1)
      (by rw [mul_one]; exact f2)
    exact ⟨x, by simpa using VDeep.add (vdeep0_of_one hx') (vdeep_natCast r.val),
      by linear_combination hx, hx'⟩
  have diff : ∀ {r s : ZMod v.prime} {x y : Kv v}, r ≠ s → VDeep v 1 (x - ((r.val : ℕ) : Kv v)) →
      VDeep v 1 (y - ((s.val : ℕ) : Kv v)) → Valued.v (x - y) = 1 := by
    intro r s x y h hx hy
    have := unit_int (v := v) (z := (r.val : ℤ) - s.val) (by simpa [sub_eq_zero] using h)
    push_cast at this
    exact unit_of_near this (by convert VDeep.sub hx hy using 1; ring)
  obtain ⟨x, hx, hx1, hx2⟩ := lift hrs hrt ha hb hr
  obtain ⟨y, hy, hy1, hy2⟩ := lift hrs.symm hst (by rw [ha]; ring) (by rw [hb]; ring) hs
  obtain ⟨z, hz, hz1, hz2⟩ := lift hrt.symm hst.symm (by rw [ha]; ring) (by rw [hb]; ring) ht
  have d1 := diff hrs hx2 hy2
  have d2 := diff hrt hx2 hz2
  have d3 := diff hst hy2 hz2
  exact ⟨x, y, z, hx, hy, hz, d1, d2, d3,
    vieta (ne_of_unit d1) (ne_of_unit d2) (ne_of_unit d3) hx1 hy1 hz1⟩

theorem mdp_model (M : MatModel Z v) {n : ℕ} {x : Z.Dv v} : MDp v n (M.ψ x) ↔ Dp v n x :=
  (M.mem n x).symm.trans inOv_iff

theorem diag : CubicKernel.Core.Contract.Diag := by
  rintro Z - d v hv M t ⟨-, u, hu, htu, a, b, c, hch, hsp, s, hts, hs⟩
  obtain ⟨x, y, z, hx, hy, hz, d1, d2, d3, ha, hb, hc⟩ := exists_roots hsp
  set U := M.ψ (Z.loc v u) with hUdef
  have hU : MDp v 0 U := (mdp_model M (n := 0)).2 (dp_loc hu)
  have hcp := M.charpoly u a b c hch
  rw [← hUdef, charpoly_M3, cubPoly_eq] at hcp
  simp only [Rat.cast_intCast] at hcp
  obtain ⟨e1, e2, e3⟩ := cubic_inj hcp
  obtain ⟨k, hk, hkU⟩ := exists_diag_basis hU hx hy hz d1 d2 d3 (by rw [e1, ha, neg_neg])
    (e2.trans hb) (by rw [e3, hc, neg_neg])
  have hco : ∀ g : Z.Gamma, ((k⁻¹ * M.e (Z.toLoc v g) * k : SL3 (Kv v)) : M3 (Kv v)) =
      ((k⁻¹ : SL3 (Kv v)) : M3 (Kv v)) * M.ψ (Z.loc v (Z.elt g)) * k := fun g ↦ by
    simp only [Matrix.SpecialLinearGroup.coe_mul, M.e_eq]; rfl
  have hKK := sl_inv_mul k
  have hKK' := sl_mul_inv k
  have hK0 : MDp v 0 (k : M3 (Kv v)) := fun i j ↦ by
    simpa using VDeep.add (hk i j) (mdp_one i j)
  have hK0' : MDp v 0 ((k⁻¹ : SL3 (Kv v)) : M3 (Kv v)) := by
    have : Z.InK v 0 (M.e.symm k) := (M.mem_K 0 _).1 (by rwa [MulEquiv.apply_symm_apply])
    have := (mdp_model M (n := 0)).2 (dp_inv (dp_of_inK (n := 0) (inK_iff.1 this)))
    rwa [← M.e_eq, map_inv, MulEquiv.apply_symm_apply] at this
  simp only [IsDiag]
  generalize ((k⁻¹ : SL3 (Kv v)) : M3 (Kv v)) = K' at *
  generalize (k : M3 (Kv v)) = K at *
  set q : Kv v := (v.prime : Kv v) ^ d.k0 with hq
  have hqv : Valued.v q = exp (-(d.k0 : ℤ)) := by rw [hq, ← zpow_natCast, valued_pow_prime]
  have hq0 : VDeep v d.k0 q := vdeep_of_valued hqv
  have hT : M.ψ (Z.loc v (Z.elt t)) = 1 + q • U := by
    rw [← sub_add_cancel (Z.elt t) 1, htu, map_add, map_add, loc_zsmul, map_smul, map_one,
      map_one, add_comm, hq]; simp [U]
  have hτ : K' * M.ψ (Z.loc v (Z.elt t)) * K = Matrix.diagonal fun i ↦ 1 + q * ![x, y, z] i := by
    rw [hT, Matrix.mul_add, Matrix.add_mul, mul_one, hKK, mul_smul_comm, smul_mul_assoc, hkU]
    refine Matrix.ext fun i j ↦ ?_
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hdiff : ∀ i j, i ≠ j → Valued.v (![x, y, z] i - ![x, y, z] j) = 1 := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢
    exacts [d1, d2, unit_swap d1, d3, unit_swap d2, unit_swap d3]
  have hinj : Function.Injective ![x, y, z] := fun i j h ↦
    by_contra fun h' ↦ ne_of_unit (hdiff i j h') h
  set S := M.ψ (Z.loc v (Z.elt s)) with hSdef
  have hS : MDp v 0 S := (mdp_model M (n := 0)).2 (dp_loc (elt_mem s))
  have hcomm : S * U = U * S := by
    have h1 : Z.elt t * Z.elt s = Z.elt s * Z.elt t := congrArg Z.elt hts.eq
    have h2 := congrArg (fun w ↦ M.ψ (Z.loc v w)) h1
    simp only [map_mul] at h2
    rw [hT, ← hSdef, Matrix.add_mul, Matrix.mul_add, one_mul, mul_one, add_right_inj,
      smul_mul_assoc, mul_smul_comm] at h2
    exact (smul_right_injective _ (pow_ne_zero _ prime_ne_zero') h2).symm
  have hσ : K' * S * K = Matrix.diagonal (K' * S * K).diag := by
    refine eq_diagonal_of_commute hinj ?_
    rw [← hkU]
    calc K' * S * K * (K' * U * K) = K' * S * (K * K') * U * K := by simp only [mul_assoc]
      _ = K' * U * (K * K') * S * K := by
        rw [hKK', mul_one, mul_one, mul_assoc K', hcomm, ← mul_assoc]
      _ = _ := by simp only [mul_assoc]
  set σ := (K' * S * K).diag
  have hσ0 : VDeep v 0 (σ 0) := ((hK0'.mul' hS).mul' hK0) 0 0
  refine ⟨s, k, fun i ↦ 1 + q * ![x, y, z] i, σ, hts, hk, (hco t).trans hτ, (hco s).trans hσ,
    fun i ↦ ?_, fun i j h ↦ ?_, ?_⟩
  · dsimp only
    rw [add_sub_cancel_left]
    refine VDeep.mul0' hq0 ?_
    fin_cases i; exacts [hx, hy, hz]
  · rw [add_sub_add_left_eq_sub, ← mul_sub, map_mul, hqv, hdiff i j h, mul_one]
  · by_contra hcon
    push Not at hcon
    obtain ⟨m, hm⟩ := exists_int_near hσ0 1
    apply hs m
    have hdeep : MDp v 1 (K' * S * K - (m : Kv v) • 1) := by
      rw [hσ]
      intro i j
      by_cases h : i = j
      · subst h
        simpa using VDeep.add (hcon i 0) hm
      · simpa [h] using vdeep_zero (v := v) 1
    have hback : S - (m : Kv v) • 1 = K * (K' * S * K - (m : Kv v) • 1) * K' := by
      rw [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, ← mul_assoc,
        ← mul_assoc, hKK', one_mul, mul_assoc, hKK', mul_one]
    have h3 : MDp v (1 : ℕ) (M.ψ (Z.loc v (Z.elt s - m))) := by
      have : Z.loc v (m : Z.D) = (m : Kv v) • (1 : Z.Dv v) := by
        rw [Int.cast_smul_eq_zsmul, zsmul_one, map_intCast]
      rw [map_sub, map_sub, this, map_smul, map_one, ← hSdef, hback]
      simpa using (hK0.mul hdeep).mul hK0'
    refine (inNO_iff' (prime_prime v).ne_zero _).2 fun w ↦ ?_
    by_cases hw : w = v
    · subst hw; rw [(prime_prime w).factorization_self]; exact (mdp_model M).1 h3
    · rw [Nat.factorization_eq_zero_of_not_dvd fun h ↦ hw (prime_injective
        ((Nat.prime_dvd_prime_iff_eq (prime_prime w) (prime_prime v)).1 h))]
      exact dp_loc (Z.O.sub_mem (elt_mem s) ((toSubalg (ord Z)).intCast_mem m))

end

end CubicKernel.Arith
