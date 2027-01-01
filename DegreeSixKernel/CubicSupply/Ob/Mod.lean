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
public import DegreeSixKernel.CubicSupply.Ob.Prin
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The quaternion model in coordinates -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Ob

open NumberField Module Finset Polynomial DegreeSixKernel KernelCore CubicSupply.Ar
open CubicSupply.Sup KernelCore.Ord KernelCore.Ap KernelCore.Ob

noncomputable section
variable {Z : Setup} {v : Place}

/-! ## Quadratic extensions by `√r` -/

/-- `K(√r)`. -/
abbrev QE (r : ℤ) (K : Type) [CommRing K] : Type := QuadraticAlgebra K (r : K) 0

section QE
variable {r : ℤ} {K : Type} [Field K]

/-- The conjugate. -/
def cjq (z : QE r K) : QE r K := ⟨z.re, -z.im⟩

/-- The norm. -/
def nmq (z : QE r K) : K := z.re * z.re - r * z.im * z.im

/-- The inverse. -/
def ivq (z : QE r K) : QE r K := ⟨z.re / nmq z, -z.im / nmq z⟩

/-- The inclusion. -/
def ofq : K →+* QE r K where
  toFun x := ⟨x, 0⟩
  map_one' := rfl
  map_mul' x y := by ext <;> simp
  map_zero' := rfl
  map_add' x y := by ext <;> simp

theorem ofq_re (x : K) : (ofq x : QE r K).re = x := rfl
theorem ofq_im (x : K) : (ofq x : QE r K).im = 0 := rfl

/-- `√r`. -/
def omq : QE r K := ⟨0, 1⟩

theorem cjq_cjq (z : QE r K) : cjq (cjq z) = z := QuadraticAlgebra.ext rfl (neg_neg _)
theorem cjq_mul (z u : QE r K) : cjq (z * u) = cjq z * cjq u := by
  ext <;> simp [cjq] <;> ring
theorem cjq_add (z u : QE r K) : cjq (z + u) = cjq z + cjq u := by
  ext <;> simp [cjq] <;> ring
theorem cjq_sub (z u : QE r K) : cjq (z - u) = cjq z - cjq u := by
  ext <;> simp [cjq] <;> ring
theorem cjq_one : cjq (1 : QE r K) = 1 := by
  ext <;> simp [cjq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
theorem cjq_ofq (x : K) : cjq (ofq x : QE r K) = ofq x :=
  QuadraticAlgebra.ext rfl neg_zero
theorem cjq_neg (z : QE r K) : cjq (-z) = -cjq z := rfl
theorem cjq_pow (z : QE r K) (n : ℕ) : cjq (z ^ n) = cjq z ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, cjq_one]
  | succ n ih => rw [pow_succ, pow_succ, cjq_mul, ih]
theorem nmq_cjq (z : QE r K) : nmq (cjq z) = nmq z := by simp [nmq, cjq]
theorem nmq_mul (z u : QE r K) : nmq (z * u) = nmq z * nmq u := by simp [nmq]; ring
theorem nmq_one : nmq (1 : QE r K) = 1 := by
  simp [nmq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
theorem nmq_pow (z : QE r K) (n : ℕ) : nmq (z ^ n) = nmq z ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, nmq_one]
  | succ n ih => rw [pow_succ, pow_succ, nmq_mul, ih]
theorem mul_cjq (z : QE r K) : z * cjq z = ofq (nmq z) := by
  ext <;> simp [cjq, ofq_re, ofq_im, nmq] <;> ring
theorem mul_ivq {z : QE r K} (h : nmq z ≠ 0) : z * ivq z = 1 := by
  ext
  · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one, eq_comm, ← div_self h]
    simp only [ivq]; unfold nmq; ring
  · simp [ivq, QuadraticAlgebra.im_one]; ring
theorem ofq_mul (x y : K) : (ofq (x * y) : QE r K) = ofq x * ofq y := map_mul _ _ _
theorem ofq_add (x y : K) : (ofq (x + y) : QE r K) = ofq x + ofq y := map_add _ _ _
theorem ofq_one : (ofq 1 : QE r K) = 1 := rfl
theorem ofq_zero : (ofq 0 : QE r K) = 0 := rfl
theorem ofq_inj : Function.Injective (ofq : K → QE r K) := fun _ _ h => congrArg (·.re) h

end QE

/-! ## The model -/

variable {I : Invol Z} {L : Type} [Field L] [NumberField L] {w : 𝓞 L}

/-- `L(√r)`. -/
abbrev EE (I : Invol Z) (L : Type) [Field L] : Type := QE I.r L

/-- The embedding of `L(√r)`. -/
def emb (M : QMod I w) : EE I L →+* Z.D where
  toFun z := M.ψ z.re + M.ψ z.im * I.s
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by simp
  map_add' z u := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add, add_mul]; abel
  map_mul' z u := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, map_intCast,
      zero_mul, add_zero, mul_add, add_mul]
    have e1 : M.ψ z.im * I.s * M.ψ u.re = M.ψ z.im * M.ψ u.re * I.s := by
      rw [mul_assoc, ← (M.cs _).eq, mul_assoc]
    have e2 : M.ψ z.im * I.s * (M.ψ u.im * I.s) = (I.r : Z.D) * M.ψ z.im * M.ψ u.im := by
      rw [mul_assoc, ← mul_assoc I.s, ← (M.cs _).eq, mul_assoc _ I.s, I.sq,
        (Int.commute_cast (M.ψ u.im) I.r).eq, ← mul_assoc, (Int.commute_cast _ I.r).eq]
    rw [e1, e2]; simp only [mul_assoc]
    abel

section
variable (M : QMod I w)

theorem emb_apply (z : EE I L) : emb M z = M.ψ z.re + M.ψ z.im * I.s := rfl
theorem emb_ofq (x : L) : emb M (ofq x) = M.ψ x := by simp [emb_apply, ofq_re, ofq_im]
theorem emb_omq : emb M omq = I.s := by simp [emb_apply, omq]

theorem emb_cs (z : EE I L) : Commute (emb M z) I.s :=
  (M.cs _).add_left ((M.cs _).mul_left (Commute.refl _))
theorem emb_comm (z u : EE I L) : Commute (emb M z) (emb M u) := (Commute.all z u).map _

theorem j_emb (z : EE I L) : M.j * emb M z = emb M (cjq z) * M.j := by
  simp only [emb_apply, cjq, map_neg, mul_add, add_mul, neg_mul]
  rw [← (M.cj _).eq, ← mul_assoc, ← (M.cj _).eq, mul_assoc, M.j_s, mul_neg, mul_assoc]

theorem exists_emb {x : Z.D} (h1 : Commute x I.s) (h2 : Commute x (M.ψ w)) :
    ∃ z, emb M z = x :=
  let ⟨y, z, h⟩ := M.cen x h1 h2
  ⟨⟨y, z⟩, h.symm⟩

theorem emb_ivq {z : EE I L} (h : nmq z ≠ 0) : emb M (ivq z) = (emb M z)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (by rw [← map_mul, mul_ivq h, map_one])).symm

theorem unc_emb {z : EE I L} (h : nmq z ≠ 0) : UnC I (emb M z) :=
  ⟨emb_cs M z, left_ne_zero_of_mul_eq_one (b := emb M (ivq z)) (by
    rw [← map_mul, mul_ivq h, map_one])⟩

end

/-- A model with `w`, `1 + w` nonzero. -/
structure QM (I : Invol Z) (w : 𝓞 L) where
  M : QMod I w
  A : EE I L
  hA : emb M A = M.a
  nA : nmq A = 1 + (w : L)
  w0 : (w : L) ≠ 0
  h0 : 1 + (w : L) ≠ 0

theorem j_ne_of {M : QMod I w} (hw : (w : L) ≠ 0) : M.j ≠ 0 := fun h =>
  emb_ne M.ψ hw (by rw [← M.jsq, h, zero_mul])

theorem exists_qm (M : QMod I w) (hw : (w : L) ≠ 0) (hh : 1 + (w : L) ≠ 0) :
    ∃ Q : QM I w, Q.M = M := by
  obtain ⟨A, hA⟩ := exists_emb M M.a_s (M.ca _).symm
  have ha' : emb M (cjq A) = M.a' :=
    mul_right_cancel₀ (j_ne_of hw) (by rw [← j_emb, hA, M.j_a])
  refine ⟨⟨M, A, hA, ?_, hw, hh⟩, rfl⟩
  have := M.norm
  rw [← hA, ← ha', ← map_mul, mul_cjq, emb_ofq] at this
  exact M.ψ.toRingHom.injective this

namespace QM
variable (Q : QM I w)

/-- The embedding. -/
abbrev e : EE I L →+* Z.D := emb Q.M

/-- `h = 1 + w`. -/
abbrev hh (_ : QM I w) : L := 1 + (w : L)

/-- `n = h w`. -/
abbrev nn : L := Q.hh * w

/-- `jj = a j`. -/
def jj : Z.D := Q.e Q.A * Q.M.j

/-- `z₀ + z₁ jj`. -/
def qm (z₀ z₁ : EE I L) : Z.D := Q.e z₀ + Q.e z₁ * Q.jj

theorem nA0 : nmq Q.A ≠ 0 := Q.nA ▸ Q.h0
theorem nn0 : Q.nn ≠ 0 := mul_ne_zero Q.h0 Q.w0
theorem A_mul : Q.A * cjq Q.A = ofq Q.hh := by rw [mul_cjq, Q.nA]
theorem A_mul' : cjq Q.A * Q.A = ofq Q.hh := by rw [mul_comm, Q.A_mul]

theorem a'_eq : Q.M.a' = Q.e (cjq Q.A) :=
  mul_right_cancel₀ (j_ne_of Q.w0) (by rw [← j_emb, Q.hA, Q.M.j_a])

theorem jj_mul_e (z : EE I L) : Q.jj * Q.e z = Q.e (cjq z) * Q.jj := by
  rw [jj, mul_assoc, j_emb, ← mul_assoc, (emb_comm _ _ _).eq, mul_assoc]

theorem jj_sq : Q.jj * Q.jj = Q.e (ofq Q.nn) := by
  rw [jj, show Q.e Q.A * Q.M.j * (Q.e Q.A * Q.M.j) = Q.e Q.A * (Q.M.j * Q.e Q.A) * Q.M.j by
    simp only [mul_assoc], j_emb, ← mul_assoc, mul_assoc _ Q.M.j, Q.M.jsq, ← map_mul,
    Q.A_mul, ← emb_ofq, ← map_mul, ← ofq_mul]

theorem qm_zero (z : EE I L) : Q.qm z 0 = Q.e z := by simp [qm]
theorem qm_add (a b c d : EE I L) : Q.qm (a + c) (b + d) = Q.qm a b + Q.qm c d := by
  simp only [qm, map_add, add_mul]; abel
theorem qm_neg (a b : EE I L) : Q.qm (-a) (-b) = -Q.qm a b := by
  simp only [qm, map_neg, neg_mul]; abel
theorem qm_sub (a b c d : EE I L) : Q.qm (a - c) (b - d) = Q.qm a b - Q.qm c d := by
  simp only [qm, map_sub, sub_mul]; abel

theorem e_mul_qm (c a b : EE I L) : Q.e c * Q.qm a b = Q.qm (c * a) (c * b) := by
  simp only [qm, mul_add, map_mul, mul_assoc]

theorem qm_mul_e (a b c : EE I L) : Q.qm a b * Q.e c = Q.qm (a * c) (b * cjq c) := by
  simp only [qm, add_mul, map_mul, mul_assoc, Q.jj_mul_e]

theorem jj_mul_qm (a b : EE I L) :
    Q.jj * Q.qm a b = Q.qm (ofq Q.nn * cjq b) (cjq a) := by
  simp only [qm, mul_add, Q.jj_mul_e]
  rw [← mul_assoc, Q.jj_mul_e, mul_assoc, Q.jj_sq, ← map_mul, mul_comm (cjq b), add_comm]

theorem qm_mul (a b c d : EE I L) :
    Q.qm a b * Q.qm c d = Q.qm (a * c + ofq Q.nn * (b * cjq d)) (a * d + b * cjq c) := by
  rw [show Q.qm a b * Q.qm c d = Q.e a * Q.qm c d + Q.e b * (Q.jj * Q.qm c d) by
    rw [← mul_assoc, ← add_mul]; rfl, Q.jj_mul_qm, Q.e_mul_qm, Q.e_mul_qm, ← Q.qm_add,
    mul_left_comm b]

theorem comm_jj (y : L) : Commute (Q.M.ψ y) Q.jj := by
  rw [← emb_ofq]; exact ((Q.jj_mul_e _).trans (by rw [cjq_ofq])).symm

theorem comm_qm (y : L) (a b : EE I L) : Commute (Q.M.ψ y) (Q.qm a b) := by
  have : ∀ z, Commute (Q.M.ψ y) (Q.e z) := fun z => by rw [← emb_ofq]; exact emb_comm _ _ _
  exact (this a).add_right ((this b).mul_right (Q.comm_jj y))

theorem g_eq : val Q.M.g = Q.qm Q.A (ivq Q.A) := by
  rw [Q.M.g_eq, qm, jj, ← mul_assoc, ← map_mul, mul_comm (ivq _), mul_ivq Q.nA0, map_one,
    one_mul, Q.hA]

theorem ginv_eq : val Q.M.g⁻¹ = Q.qm (cjq Q.A) (-ivq Q.A) := by
  rw [Q.M.g_inv, qm, jj, ← mul_assoc, ← map_mul, neg_mul, mul_comm (ivq _), mul_ivq Q.nA0,
    map_neg, map_one, neg_mul, one_mul, Q.a'_eq, sub_eq_add_neg]

theorem g_mul_ginv : val Q.M.g * val Q.M.g⁻¹ = 1 := by
  rw [Ord.val_inv, mul_inv_cancel₀ (val_ne _)]

/-- Conjugation by `g` on `L(√r)`. -/
def c0 (b : EE I L) : EE I L := b * ofq Q.hh - cjq b * ofq (w : L)

theorem conj_e (b : EE I L) :
    val Q.M.g * Q.e b * val Q.M.g⁻¹ = Q.qm (Q.c0 b) (cjq b - b) := by
  have h1 : Q.A * -ivq Q.A = -1 := by rw [mul_neg, mul_ivq Q.nA0]
  have h2 : ivq Q.A * cjq (cjq Q.A) = 1 := by rw [cjq_cjq, mul_comm, mul_ivq Q.nA0]
  have h3 : ofq Q.nn * (ivq Q.A * cjq (-ivq Q.A)) = -ofq (w : L) := by
    have h4 : (Q.A * cjq Q.A) * (ivq Q.A * cjq (ivq Q.A)) = 1 := by
      rw [mul_mul_mul_comm, ← cjq_mul, mul_ivq Q.nA0, cjq_one, mul_one]
    rw [cjq_neg, nn, ofq_mul, ← Q.A_mul, mul_neg, mul_neg]
    congr 1
    linear_combination ofq (w : L) * h4
  rw [Q.g_eq, Q.qm_mul_e, Q.ginv_eq, Q.qm_mul, c0, ← Q.A_mul]
  congr 1
  · linear_combination cjq b * h3
  · linear_combination b * h1 + cjq b * h2

/-- `t(g)`. -/
theorem t_eq : I.tOf Q.M.g = Q.qm (ofq (1 + 2 * (w : L))) (ofq 2) := by
  have h1 : cjq (omq : EE I L) = -omq := by ext <;> simp [cjq, omq]
  have h2 : (omq : EE I L) * omq = ofq (I.r : L) := by ext <;> simp [omq, ofq]
  have hr : (I.r : L) ≠ 0 := Int.cast_ne_zero.2 I.neg.ne
  have h3 : I.s⁻¹ = Q.e (ofq (I.r : L)⁻¹ * omq) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← emb_omq Q.M, ← map_mul, mul_left_comm, h2, ← ofq_mul, inv_mul_cancel₀ hr, ofq_one,
      map_one]
  have h5 : (ofq (I.r : L)⁻¹ : EE I L) * ofq (I.r : L) = 1 := by
    rw [← ofq_mul, inv_mul_cancel₀ hr, ofq_one]
  have h6 : (ofq Q.hh : EE I L) = 1 + ofq (w : L) := by rw [hh, ofq_add, ofq_one]
  rw [Invol.tOf, h3, ← emb_omq Q.M, Q.conj_e, Q.qm_mul_e, c0, h1, cjq_mul, cjq_ofq, h1,
    map_add (ofq (r := I.r)) (1 : L) (2 * w), map_mul (ofq (r := I.r)) (2 : L), map_one,
    map_ofNat]
  congr 1
  · linear_combination (ofq Q.hh + ofq (w : L)) * ofq (I.r : L)⁻¹ * h2 +
      (ofq Q.hh + ofq (w : L)) * h5 + h6
  · linear_combination 2 * ofq (I.r : L)⁻¹ * h2 + 2 * h5

theorem tinv_eq : (I.tOf Q.M.g)⁻¹ = Q.qm (ofq (1 + 2 * (w : L))) (-ofq 2) := by
  refine inv_eq_of_mul_eq_one_right ?_
  have h1 : cjq (-ofq 2 : EE I L) = -ofq 2 := by rw [cjq_neg, cjq_ofq]
  have h2 : (ofq (1 + 2 * (w : L)) : EE I L) * ofq (1 + 2 * (w : L)) +
      ofq Q.nn * (ofq 2 * -ofq 2) = 1 := by
    have : (1 + 2 * (w : L)) * (1 + 2 * (w : L)) + Q.nn * (2 * -2) = 1 := by
      rw [nn, hh]; ring
    simpa only [map_add, map_mul, map_neg, map_one] using congrArg (ofq (r := I.r)) this
  rw [Q.t_eq, Q.qm_mul, h1, h2, cjq_ofq, show ofq (1 + 2 * (w : L)) * -ofq 2 +
    ofq 2 * ofq (1 + 2 * (w : L)) = (0 : EE I L) by ring, Q.qm_zero, map_one]

theorem nrd_t : nrdQ (I.tOf Q.M.g) = 1 := by
  rw [Invol.tOf, map_mul, map_mul, map_mul, nrdQ_val, nrdQ_val, one_mul, mul_one, ← map_mul,
    mul_inv_cancel₀ (s_ne I), map_one]

theorem gs_eq : val Q.M.g * I.s * (val Q.M.g)⁻¹ = I.tOf Q.M.g * I.s := by
  rw [Invol.tOf, inv_mul_cancel_right₀ (s_ne I), Ord.val_inv]

theorem comm_g (y : L) : Commute (Q.M.ψ y) (val Q.M.g) := by
  rw [Q.M.g_eq]; exact (Q.M.ca y).add_right (Q.M.cj y)

theorem comm_t (y : L) : Commute (Q.M.ψ y) (I.tOf Q.M.g) := by
  rw [Q.t_eq]; exact Q.comm_qm y _ _

/-- An element of `Cn` commuting with `w` and `t` lies in `L`. -/
theorem cen_t {x : Z.D} (h1 : Commute x I.s) (h2 : Commute x (Q.M.ψ w))
    (h3 : Commute x (I.tOf Q.M.g)) : ∃ y : L, x = Q.M.ψ y := by
  refine Q.M.cenF x h1 h2 ?_
  obtain ⟨z, rfl⟩ := exists_emb Q.M h1 h2
  have h4 : Commute (Q.e z) (Q.M.ψ 2 * Q.jj) := by
    have : Q.M.ψ 2 * Q.jj = I.tOf Q.M.g - Q.M.ψ (1 + 2 * (w : L)) := by
      rw [Q.t_eq, qm, emb_ofq, emb_ofq, add_sub_cancel_left]
    rw [this]
    exact h3.sub_right (by rw [← emb_ofq]; exact emb_comm _ _ _)
  have h5 : Commute (Q.e z) Q.jj := by
    have := ((show Commute (Q.e z) (Q.M.ψ (2⁻¹ : L)) by
      rw [← emb_ofq]; exact emb_comm _ _ _)).mul_right h4
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one, one_mul] at this
  have := (emb_comm Q.M z (ivq Q.A)).mul_right h5
  rwa [jj, ← mul_assoc, ← map_mul, mul_comm (ivq _), mul_ivq Q.nA0, map_one, one_mul] at this

end QM

end

end CubicSupply.Ob
end
