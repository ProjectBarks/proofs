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

public import ThinPart.Quaternion.Algebra.Basic

@[expose] public section

set_option linter.all false

/-!
# Identities in a quaternion algebra and the lifting of automorphisms
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace GapTheory

open GapTheory.QF GapTheory.QF.Algebra

noncomputable section

variable {F : Type} [Field F] [CharZero F] {a b : F}

/-- The pure part. -/
def pu (x : Q F a b) : Q F a b := ⟨0, x.imI, x.imJ, x.imK⟩

/-- The symmetric product of the pure parts. -/
def bl (x y : Q F a b) : F := a * x.imI * y.imI + b * x.imJ * y.imJ - a * b * x.imK * y.imK

def qI : Q F a b := ⟨0, 1, 0, 0⟩
def qJ : Q F a b := ⟨0, 0, 1, 0⟩
def qK : Q F a b := ⟨0, 0, 0, 1⟩

/-- The commutator. -/
def cm (x y : Q F a b) : Q F a b := x * y - y * x

/-- The unnormalized conjugation `x ↦ u x ū`. -/
def sw (u x : Q F a b) : Q F a b := u * x * star u

theorem qI_mul_qJ : (qI : Q F a b) * qJ = qK := by ext <;> simp [qI, qJ, qK]

theorem cm_IJ : cm (qI : Q F a b) qJ = (2 : F) • qK := by ext <;> simp [cm, qI, qJ, qK] <;> ring
theorem cm_JK : cm (qJ : Q F a b) qK = (-2 * b) • qI := by ext <;> simp [cm, qI, qJ, qK] <;> ring
theorem cm_KI : cm (qK : Q F a b) qI = (-2 * a) • qJ := by ext <;> simp [cm, qI, qJ, qK] <;> ring

theorem cm_self (x : Q F a b) : cm x x = 0 := sub_self _
theorem cm_swap (x y : Q F a b) : cm y x = -cm x y := (neg_sub _ _).symm
theorem cm_add_l (x y z : Q F a b) : cm (x + y) z = cm x z + cm y z := by
  simp only [cm, add_mul, mul_add]; abel
theorem cm_add_r (x y z : Q F a b) : cm x (y + z) = cm x y + cm x z := by
  simp only [cm, add_mul, mul_add]; abel
theorem cm_smul_l (r : F) (x y : Q F a b) : cm (r • x) y = r • cm x y := by
  simp only [cm, smul_mul_assoc, mul_smul_comm, smul_sub]
theorem cm_smul_r (r : F) (x y : Q F a b) : cm x (r • y) = r • cm x y := by
  simp only [cm, smul_mul_assoc, mul_smul_comm, smul_sub]
theorem cm_re (x y : Q F a b) : (cm x y).re = 0 := by simp [cm]; ring

theorem decomp (x : Q F a b) : x = sc x.re + (x.imI • qI + x.imJ • qJ + x.imK • qK) := by
  ext <;> simp [qI, qJ, qK]

theorem pu_eq (x : Q F a b) : pu x = x.imI • qI + x.imJ • qJ + x.imK • qK := by
  ext <;> simp [pu, qI, qJ, qK]

theorem pu_of {x : Q F a b} (h : x.re = 0) : pu x = x := by ext <;> simp [pu, h]
theorem pu_add (x y : Q F a b) : pu (x + y) = pu x + pu y := by ext <;> simp [pu]
theorem pu_sub (x y : Q F a b) : pu (x - y) = pu x - pu y := by ext <;> simp [pu]
theorem pu_smul (r : F) (x : Q F a b) : pu (r • x) = r • pu x := by ext <;> simp [pu]
theorem pu_sc (r : F) : pu (sc r : Q F a b) = 0 := by ext <;> simp [pu]
theorem pu_star (x : Q F a b) : pu (star x) = -pu x := by ext <;> simp [pu]
theorem cm_pu (x y : Q F a b) : cm (pu x) y = cm x y := by ext <;> simp [cm, pu] <;> ring

theorem bl_comm (x y : Q F a b) : bl x y = bl y x := by simp only [bl]; ring
theorem bl_add_r (x y z : Q F a b) : bl x (y + z) = bl x y + bl x z := by simp [bl]; ring
theorem bl_smul_r (r : F) (x y : Q F a b) : bl x (r • y) = r * bl x y := by simp [bl]; ring
theorem bl_sub_r (x y z : Q F a b) : bl x (y - z) = bl x y - bl x z := by simp [bl]; ring
theorem bl_pu (x y : Q F a b) : bl x (pu y) = bl x y := rfl

theorem trd_mul_eq (x y : Q F a b) : trd (x * y) = 2 * x.re * y.re + 2 * bl x y := by
  simp [trd, bl]; ring

theorem nrd_eq (x : Q F a b) : nrd x = x.re ^ 2 - bl x x := by simp [nrd, bl]; ring

theorem sw_re (u x : Q F a b) : (sw u x).re = nrd u * x.re := by simp [sw, nrd]; ring

theorem sw_mul (u v x : Q F a b) : sw (u * v) x = sw u (sw v x) := by
  simp only [sw, star_mul, mul_assoc]

theorem sw_one (x : Q F a b) : sw 1 x = x := by simp [sw]

theorem sw_smul (r : F) (u x : Q F a b) : sw (r • u) x = r ^ 2 • sw u x := by
  simp only [sw, star_smul', smul_mul_assoc, mul_smul_comm, smul_smul, sq]

theorem sw_add_r (u x y : Q F a b) : sw u (x + y) = sw u x + sw u y := by
  simp only [sw, mul_add, add_mul]

theorem sw_smul_r (r : F) (u x : Q F a b) : sw u (r • x) = r • sw u x := by
  simp only [sw, smul_mul_assoc, mul_smul_comm]

theorem sw_star_sw (u x : Q F a b) : sw (star u) (sw u x) = nrd u ^ 2 • x := by
  rw [← sw_mul, star_mul_self', sw, star_eq_sub, trd_sc, ← sc_sub, sc_mul, mul_sc, smul_smul]
  congr 1; ring

theorem bl_sw (u x y : Q F a b) : bl (sw u x) (sw u y) = nrd u ^ 2 * bl x y := by
  have h : trd (sw u x * sw u y) = nrd u ^ 2 * trd (x * y) := by
    have : sw u x * sw u y = nrd u • sw u (x * y) := by
      simp only [sw, ← mul_assoc]
      rw [mul_assoc (u * x), star_mul_self', mul_sc, smul_mul_assoc, smul_mul_assoc]
    rw [this, trd_smul, sw, trd_mul_comm, ← mul_assoc, star_mul_self', sc_mul, trd_smul]; ring
  rw [trd_mul_eq, trd_mul_eq, sw_re, sw_re] at h
  linear_combination h / 2

theorem sw_cm (u x y : Q F a b) : cm (sw u x) (sw u y) = nrd u • sw u (cm x y) := by
  have : ∀ x y, sw u x * sw u y = nrd u • sw u (x * y) := fun x y => by
    simp only [sw, ← mul_assoc]
    rw [mul_assoc (u * x), star_mul_self', mul_sc, smul_mul_assoc, smul_mul_assoc]
  rw [cm, this, this, ← smul_sub, cm, sw, sw, sw, mul_sub, sub_mul]

/-- Expansion of the conjugation by `s + t u`. -/
theorem sw_path (s t : F) (u x : Q F a b) :
    sw (sc s + t • u) x = s ^ 2 • x + (s * t) • (trd u • x + cm u x) + t ^ 2 • sw u x := by
  ext <;> simp [sw, cm, trd] <;> ring

theorem sw_sub_star (u x : Q F a b) : sw u x - sw (star u) x = trd u • cm u x := by
  ext <;> simp [sw, cm, trd] <;> ring

theorem sw_add_star (u x : Q F a b) :
    sw u x + sw (star u) x = (2 * nrd u) • x + cm u (cm u x) := by
  ext <;> simp [sw, cm, nrd] <;> ring

/-- The trace of `sw u` on the pure part. -/
theorem trace_sw (ha : a ≠ 0) (hb : b ≠ 0) (u : Q F a b) :
    bl qI (sw u qI) / a + bl qJ (sw u qJ) / b + bl qK (sw u qK) / (-(a * b)) + nrd u =
      trd u ^ 2 := by
  field_simp
  simp [sw, bl, qI, qJ, qK, nrd, trd]; ring

/-- The square of a coordinate read off from the conjugation. -/
theorem sq_coord (u f : Q F a b) (hf : f.re = 0) :
    trd (u * f) ^ 2 = bl f f * (trd u ^ 2 - 2 * nrd u) - 2 * bl (sw u f) f := by
  simp [sw, bl, nrd, trd, hf]; ring

theorem nrd_coords (ha : a ≠ 0) (hb : b ≠ 0) (u : Q F a b) :
    a * b * trd u ^ 2 - b * trd (u * qI) ^ 2 - a * trd (u * qJ) ^ 2 + trd (u * qK) ^ 2 =
      4 * a * b * nrd u := by
  simp [qI, qJ, qK, nrd, trd]; ring

/-! ### Lifting -/

theorem star_pure {x : Q F a b} (h : x.re = 0) : star x = -x := by ext <;> simp [h]

theorem mul_self_pure {x : Q F a b} (h : x.re = 0) : x * x = sc (bl x x) := by
  ext <;> simp [bl, h] <;> ring

theorem anti_pure {x y : Q F a b} (hx : x.re = 0) (hy : y.re = 0) :
    x * y + y * x = sc (2 * bl x y) := by
  ext <;> simp [bl, hx, hy] <;> ring

theorem nrd_pure {x : Q F a b} (h : x.re = 0) : nrd x = -bl x x := by simp [nrd_eq, h]

theorem bl_add_self (x y : Q F a b) : bl (x + y) (x + y) = bl x x + bl y y + 2 * bl x y := by
  simp [bl]; ring
theorem bl_sub_self (x y : Q F a b) : bl (x - y) (x - y) = bl x x + bl y y - 2 * bl x y := by
  simp [bl]; ring

theorem bl_qI : bl (qI : Q F a b) qI = a := by simp [bl, qI]
theorem bl_qJ : bl (qJ : Q F a b) qJ = b := by simp [bl, qJ]
theorem bl_qK : bl (qK : Q F a b) qK = -(a * b) := by simp [bl, qK]

theorem qJ_qI : (qJ : Q F a b) * qI = -(qI * qJ) := by ext <;> simp [qI, qJ]

theorem sw_of_intertwine {u x p : Q F a b} (h : u * x = p * u) : sw u x = nrd u • p := by
  rw [sw, h, mul_assoc, mul_star_self, mul_sc]

theorem exists_move_I (ha : a ≠ 0) (hb : b ≠ 0) {p : Q F a b} (hp : p.re = 0)
    (hpp : bl p p = a) : ∃ u : Q F a b, nrd u ≠ 0 ∧ u * qI = p * u := by
  have hI : (qI : Q F a b).re = 0 := rfl
  have e1 : p * p = sc a := by rw [mul_self_pure hp, hpp]
  have e2 : (qI : Q F a b) * qI = sc a := by rw [mul_self_pure hI, bl_qI]
  by_cases h : a + bl p qI = 0
  · refine ⟨(p - qI) * qJ, ?_, ?_⟩
    · rw [nrd_mul, nrd_pure (by simp [hp, hI]), nrd_pure (x := qJ) rfl, bl_sub_self, hpp, bl_qI,
        bl_qJ]
      have : -(a + a - 2 * bl p qI) * -b = 4 * a * b := by linear_combination -2 * b * h
      rw [this]; simp [ha, hb]
    · rw [mul_assoc, qJ_qI, mul_neg, ← mul_assoc, ← mul_assoc, ← neg_mul, sub_mul, mul_sub, e1,
        e2, neg_sub]
  · refine ⟨p + qI, ?_, by rw [add_mul, mul_add, e1, e2, add_comm]⟩
    rw [nrd_pure (by simp [hp, hI]), bl_add_self, hpp, bl_qI]
    intro h'; exact h (by linear_combination -h' / 2)

theorem exists_move_J (ha : a ≠ 0) (hb : b ≠ 0) {q : Q F a b} (hq : q.re = 0)
    (hqq : bl q q = b) (hqI : bl q qI = 0) :
    ∃ v : Q F a b, nrd v ≠ 0 ∧ v * qI = qI * v ∧ v * qJ = q * v := by
  have hJ : (qJ : Q F a b).re = 0 := rfl
  have h0 : q.imI = 0 := by simpa [bl, qI, ha] using hqI
  have e1 : q * q = sc b := by rw [mul_self_pure hq, hqq]
  have e2 : (qJ : Q F a b) * qJ = sc b := by rw [mul_self_pure hJ, bl_qJ]
  by_cases h : b + bl q qJ = 0
  · have h1 : q.imJ = -1 := by
      have : b * (1 + q.imJ) = 0 := by simp [bl, qJ] at h; linear_combination h
      linear_combination (mul_eq_zero.1 this).resolve_left hb
    have h2 : q.imK = 0 := by
      simpa [bl, h0, h1, ha, hb] using hqq
    have : q = -qJ := by ext <;> simp [qJ, hq, h0, h1, h2]
    subst this
    refine ⟨qI, ?_, rfl, by rw [neg_mul, qJ_qI, neg_neg]⟩
    rw [nrd_pure rfl, bl_qI]; simpa using ha
  · refine ⟨(q + qJ) * qJ, ?_, ?_, ?_⟩
    · rw [nrd_mul, nrd_pure (by simp [hq, hJ]), nrd_pure hJ, bl_add_self, hqq, bl_qJ]
      intro h'; apply h
      have : 2 * b * (b + bl q qJ) = 0 := by linear_combination h'
      simpa [hb] using this
    · ext <;> simp [qI, qJ, hq, h0] <;> ring
    · rw [mul_assoc, e2, ← mul_assoc, mul_add, e1, mul_sc, add_mul, sc_mul, mul_assoc, e2,
        mul_sc, smul_add, add_comm]

/-- Every pair with the relations of `i, j` is conjugate to `i, j`. -/
theorem exists_lift (ha : a ≠ 0) (hb : b ≠ 0) {p q : Q F a b} (hp : p.re = 0) (hq : q.re = 0)
    (hpp : bl p p = a) (hqq : bl q q = b) (hpq : bl p q = 0) :
    ∃ u : Q F a b, nrd u ≠ 0 ∧ sw u qI = nrd u • p ∧ sw u qJ = nrd u • q := by
  obtain ⟨u, hu, hup⟩ := exists_move_I ha hb hp hpp
  have hI := sw_of_intertwine hup
  set q' := (nrd u)⁻¹ • sw (star u) q with hq'
  have hback : sw u q' = nrd u • q := by
    have := sw_star_sw (star u) q
    rw [star_star, nrd_star] at this
    rw [hq', sw_smul_r, this, smul_smul]; congr 1; field_simp
  obtain ⟨v, hv, hvI, hvJ⟩ := exists_move_J ha hb (q := q')
    (by simp [hq', sw_re, hq])
    (by rw [hq', bl_smul_r, bl_comm, bl_smul_r, bl_sw, hqq, nrd_star]; field_simp)
    (by
      have := bl_sw u q' qI
      rw [hback, hI, bl_smul_r, bl_comm, bl_smul_r, hpq, mul_zero, mul_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ hu))
  refine ⟨u * v, by simp [hu, hv], ?_, ?_⟩
  · rw [sw_mul, sw_of_intertwine hvI, sw_smul_r, hI, smul_smul, nrd_mul, mul_comm]
  · rw [sw_mul, sw_of_intertwine hvJ, sw_smul_r, hback, smul_smul, nrd_mul, mul_comm]

/-- Elements commuting with `i` and `j` are scalars. -/
theorem eq_sc_of_comm (ha : a ≠ 0) (hb : b ≠ 0) {w : Q F a b} (h1 : w * qI = qI * w)
    (h2 : w * qJ = qJ * w) : w = sc w.re := by
  have j1 := congrArg (·.imJ) h1
  have k1 := congrArg (·.imK) h1
  have k2 := congrArg (·.imK) h2
  simp [qI, qJ] at j1 k1 k2
  have a1 : w.imK = 0 := by
    have : 2 * a * w.imK = 0 := by linear_combination -j1
    simpa [ha] using this
  have a2 : w.imJ = 0 := by linear_combination -k1 / 2
  have a3 : w.imI = 0 := by linear_combination k2 / 2
  ext <;> simp [a1, a2, a3]

theorem comm_of_sw {w x : Q F a b} (hw : nrd w ≠ 0) (h : sw w x = nrd w • x) : w * x = x * w := by
  have := congrArg (· * w) h
  simp only [sw, mul_assoc, star_mul_self', mul_sc, smul_mul_assoc, mul_smul_comm] at this
  exact smul_right_injective _ hw this

/-- Two lifts of the same conjugation are proportional. -/
theorem exists_smul_of_sw (ha : a ≠ 0) (hb : b ≠ 0) {u v : Q F a b} (hu : nrd u ≠ 0)
    (hv : nrd v ≠ 0) (h1 : nrd v • sw u qI = nrd u • sw v qI)
    (h2 : nrd v • sw u qJ = nrd u • sw v qJ) : ∃ r : F, r ≠ 0 ∧ v = r • u := by
  have key : ∀ x, nrd v • sw u x = nrd u • sw v x → (star u * v) * x = x * (star u * v) :=
    fun x hx => comm_of_sw (by simp [hu, hv]) (smul_right_injective _ hu (by
      simp only
      rw [sw_mul, ← sw_smul_r, ← hx, sw_smul_r, sw_star_sw, nrd_mul, nrd_star, smul_smul,
        smul_smul]; congr 1; ring))
  have hw := eq_sc_of_comm ha hb (key _ h1) (key _ h2)
  set r := (star u * v).re
  have e : v = ((nrd u)⁻¹ * r) • u := by
    have := congrArg (u * ·) hw
    simp only [← mul_assoc, mul_star_self, sc_mul, mul_sc] at this
    rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ hu, one_smul]
  refine ⟨_, fun h => hv ?_, e⟩
  rw [e, h]; simp

end

end GapTheory
