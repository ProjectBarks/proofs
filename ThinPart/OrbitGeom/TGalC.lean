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

public import ThinPart.OrbitGeom.TChi
public import TauCeti.LinearAlgebra.End.FiniteOrder
public import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option linter.style.openClassical false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open Matrix

variable {G X : Type} [Group G] [Fintype G] [MulAction G X] [Fintype X]

/-- The matrix of an endomorphism of `ℤ^X`. -/
def mat (f : (X → ℤ) →+ (X → ℤ)) : Matrix X X ℤ := Matrix.of fun i j => f (dl j) i

theorem mat_mul (f g : (X → ℤ) →+ (X → ℤ)) : mat (f.comp g) = mat f * mat g := by
  ext i j
  rw [Matrix.mul_apply]
  change f (g (dl j)) i = ∑ k, f (dl k) i * g (dl j) k
  conv_lhs => rw [← expand_dl (g (dl j)), map_sum]
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [map_zsmul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem trace_mat (f : (X → ℤ) →+ (X → ℤ)) : (mat f).trace = trc f := rfl

/-- Rationality of characters. -/
theorem trace_pow_eq {A P : Matrix X X ℤ} {n N j : ℕ} (hn : n ≠ 0) (hN : N ≠ 0)
    (hA : A ^ N = 1) (hP : P * P = (n : ℤ) • P) (hc : A * P = P * A) (hj : N.Coprime j) :
    (A ^ j * P).trace = (A * P).trace := by
  have : NeZero N := ⟨hN⟩
  let K := AlgebraicClosure ℚ
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K N
  obtain ⟨σ, hσ⟩ := hζ.exists_algEquiv_apply_eq_pow_of_coprime hj
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))
  let φ : Matrix X X ℤ →+* Matrix X X K := (Int.castRingHom K).mapMatrix
  have htr : ∀ B : Matrix X X ℤ, (φ B).trace = B.trace := fun B => by simp [φ, Matrix.trace]
  have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  set Q : Matrix X X K := (n : K)⁻¹ • φ P
  set B := φ A
  have hQ : Q * Q = Q := by
    have : φ P * φ P = (n : K) • φ P := by
      rw [← map_mul, hP, map_zsmul, natCast_zsmul, Nat.cast_smul_eq_nsmul]
    rw [smul_mul_smul_comm, this, smul_smul, mul_assoc, inv_mul_cancel₀ hn', mul_one]
  have hBQ : Commute B Q := Commute.smul_right (show φ A * φ P = φ P * φ A by
    rw [← map_mul, ← map_mul, hc]) _
  set T := B * Q + (1 - Q)
  have h1 : Q * (1 - Q) = 0 := by rw [mul_sub, mul_one, hQ, sub_self]
  have h2 : (1 - Q) * Q = 0 := by rw [sub_mul, one_mul, hQ, sub_self]
  have h3 : (1 - Q) * (1 - Q) = 1 - Q := by rw [mul_sub, mul_one, h2, sub_zero]
  have hpow : ∀ k, T ^ k = B ^ k * Q + (1 - Q) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have e1 : B ^ k * Q * (B * Q) = B ^ (k + 1) * Q := by
        rw [mul_assoc, ← mul_assoc Q, ← hBQ.eq, mul_assoc B, hQ, ← mul_assoc, ← pow_succ]
      have e2 : B ^ k * Q * (1 - Q) = 0 := by rw [mul_assoc, h1, mul_zero]
      have e3 : (1 - Q) * (B * Q) = 0 := by rw [hBQ.eq, ← mul_assoc, h2, zero_mul]
      rw [pow_succ, ih, show T = B * Q + (1 - Q) from rfl, add_mul, mul_add, mul_add, e1, e2, e3,
        h3, add_zero, zero_add]
  have hT : ∀ k, (T ^ k).trace =
      (((n : ℚ)⁻¹ * (A ^ k * P).trace + (Fintype.card X - (n : ℚ)⁻¹ * P.trace) : ℚ) : K) := fun k => by
    have : B ^ k * Q = (n : K)⁻¹ • φ (A ^ k * P) := by rw [map_mul, map_pow, mul_smul_comm]
    rw [hpow, trace_add, trace_sub, trace_one, this, trace_smul, htr, trace_smul, htr]
    simp
  have hT1 : toLinAlgEquiv' T ^ N = 1 := by
    rw [← map_pow, hpow, ← map_pow, hA, map_one, one_mul, add_sub_cancel, map_one]
  have key := Module.End.map_trace_eq_trace_pow (j := j) hT1 σ.toAlgHom.toRingHom fun μ hμ => by
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ
    simp [hσ, ← pow_mul, mul_comm]
  rw [← map_pow, show toLinAlgEquiv' T = toLin' T from rfl, trace_toLin'_eq,
    show toLinAlgEquiv' (T ^ j) = toLin' (T ^ j) from rfl, trace_toLin'_eq, hT j,
    ← pow_one T, hT 1, map_ratCast, pow_one] at key
  have key := Rat.cast_injective key
  have : (n : ℚ)⁻¹ ≠ 0 := by simpa using hn
  exact_mod_cast (mul_left_cancel₀ this (add_right_cancel key)).symm

theorem trc_chi (e : G → ℤ) (g : G) : trc (((pact G G ℤ).op g).comp (orb e)) = chi e g⁻¹ := by
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun x => ?_
  simp [Act.op_app, orb_dl, pact_app, mul_assoc]

theorem mat_pow (g : G) (k : ℕ) : mat ((pact G G ℤ).op (g ^ k)) = mat ((pact G G ℤ).op g) ^ k := by
  induction k with
  | zero =>
    ext i j; simp [mat, Act.op_app, Act.one_app, dl, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih, ← mat_mul]; congr 1; exact AddMonoidHom.ext fun x => ga_mul (g ^ k) g x

theorem QI.chi_pow {e : G → ℤ} {n : ℕ} (he : QI e n) (g : G) {j : ℕ}
    (hj : (orderOf g).Coprime j) : chi e (g ^ j) = chi e g := by
  have := trace_pow_eq (A := mat ((pact G G ℤ).op g⁻¹)) (P := mat (orb e)) he.1
    (orderOf_pos g).ne' (by rw [← mat_pow, inv_pow, pow_orderOf_eq_one, inv_one, ← pow_zero g,
      mat_pow, pow_zero]) (by
      rw [← mat_mul]; ext i k
      exact congrFun (he.fix ⟨dl k, trivial, rfl⟩) i |>.trans (by simp [mat]))
    (by rw [← mat_mul, ← mat_mul]; congr 1
        exact AddMonoidHom.ext fun x => (lhom_orb e ⊤ g⁻¹ x trivial).symm) hj
  rw [← mat_pow, ← mat_mul, ← mat_mul, trace_mat, trace_mat, trc_chi, trc_chi, inv_pow, inv_inv,
    inv_inv] at this
  exact this

theorem QI.chi_eq {e : G → ℤ} {n : ℕ} (he : QI e n) {g x : G}
    (h : Subgroup.zpowers x = Subgroup.zpowers g) : chi e x = chi e g := by
  have hx : x ∈ Submonoid.powers g := mem_powers_iff_mem_zpowers.mpr (h ▸ Subgroup.mem_zpowers x)
  obtain ⟨j, rfl⟩ := hx
  have hord : orderOf (g ^ j) = orderOf g := by
    rw [← Nat.card_zpowers]; exact congrArg (fun H : Subgroup G => Nat.card H) h |>.trans
      (Nat.card_zpowers g)
  rw [orderOf_pow] at hord
  exact he.chi_pow g ((Nat.div_eq_self.mp hord).resolve_left (orderOf_pos g).ne')

end

end OrbitGeom.Tor
