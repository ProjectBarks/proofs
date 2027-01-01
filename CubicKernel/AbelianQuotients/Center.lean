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
public import CubicKernel.AbelianQuotients.Quad

@[expose] public section

/-! # An explicit point on the quadric and an explicit intertwiner -/

open TensorProduct CubicKernel.Defs Module WithZero Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.AM

open CubicKernel.Arith

noncomputable section

variable {Z : Setup} {h x y z c : Z.D}

/-! ### Wang's point -/

/-- `a h - h a`. -/
def lc (a h : Z.D) : Z.D := a * h - h * a

theorem trd_lc_mul (a : Z.D) (hz : Commute h z) : trd (z * lc a h) = 0 := by
  rw [lc, mul_sub, map_sub, ← mul_assoc, trd_comm, ← mul_assoc, hz.eq, mul_assoc, sub_self]

theorem not_commute_lc {a : Z.D} (hc : lc a h ≠ 0) : ¬ Commute h (lc a h) := fun H ↦ by
  have := trd_lc_mul a H.inv_right₀
  rw [inv_mul_cancel₀ hc, trd_one] at this
  norm_num at this

theorem exists_mid_lc (hh : NonRat h) : ∃ a, mid (lc a h) ≠ 0 := by
  by_contra! H
  have key (a b : Z.D) : trd (lc a h * lc b h) = 0 := by
    have t (a) : trd (lc a h) = 0 := by simpa using trd_lc_mul a (Commute.one_right h)
    have s (a) : trd (lc a h * lc a h) = 0 := by
      have := H a; rw [mid, t, sq (lc a h)] at this; linarith
    have := s (a + b)
    rw [show lc (a + b) h = lc a h + lc b h by simp only [lc, add_mul, mul_add]; abel] at this
    simp only [add_mul, mul_add, map_add, s, trd_comm (lc b h)] at this
    linarith
  obtain ⟨a, ha⟩ := exists_not_commute hh
  refine not_commute_lc (sub_ne_zero.2 ha) (sub_eq_zero.1 (eq_zero_of_trd fun b ↦ ?_))
  have := key a b
  rw [show lc b h = b * h - h * b from rfl, mul_sub, map_sub, ← mul_assoc, trd_comm _ h,
    ← mul_assoc, ← mul_assoc, ← map_sub, ← sub_mul] at this
  exact this

/-- A common zero in `ℚ[h]` of the forms `trd (A ·)` and `trd (B ·)`. -/
def cr (h A B : Z.D) : Z.D :=
  l3 h (trd (A * h) * trd B - trd A * trd (B * h))
    (trd A * trd (B * h ^ 2) - trd (A * h ^ 2) * trd B)
    (trd (A * h ^ 2) * trd (B * h) - trd (A * h) * trd (B * h ^ 2))

theorem trd_l3 (A h : Z.D) (α β γ : ℚ) :
    trd (A * l3 h α β γ) = α * trd (A * h ^ 2) + β * trd (A * h) + γ * trd A := by
  simp [l3, mul_add]

theorem trd_cr_left (h A B : Z.D) : trd (A * cr h A B) = 0 := by rw [cr, trd_l3]; ring
theorem trd_cr_right (h A B : Z.D) : trd (B * cr h A B) = 0 := by rw [cr, trd_l3]; ring

theorem commute_adj (hz : Commute h z) : Commute h (adj z) :=
  (((hz.pow_right 2).sub_right (hz.smul_right _)).add_right ((Commute.one_right h).smul_right _))

theorem commute_cr (h A B : Z.D) : Commute h (cr h A B) := commute_l3 ..

theorem adj_mul' (x : Z.D) : adj x * x = algebraMap ℚ Z.D (nrdQ x) := by
  rw [(commute_adj (Commute.refl x)).eq.symm, mul_adj]

theorem cr_ne (hn : nrdQ h = 1) (hh : NonRat h) {A : Z.D} (hA : trd A ≠ 0) :
    cr h A (adj h * A) ≠ 0 := by
  intro e
  obtain ⟨e2, e1, -⟩ := l3_eq_zero hh e
  set γ := trd A • adj h - trd (adj h * A) • (1 : Z.D) with hγ
  have cγ : Commute h γ := ((commute_adj (Commute.refl h)).smul_right _).sub_right
    ((Commute.one_right h).smul_right _)
  have γ0 : γ ≠ 0 := fun e ↦ by
    have r : adj h = algebraMap ℚ Z.D (trd (adj h * A) / trd A) := by
      rw [Algebra.algebraMap_eq_smul_one, div_eq_inv_mul, mul_smul, ← sub_eq_zero.1 e,
        inv_smul_smul₀ hA]
    have := mul_adj h
    rw [r, hn, map_one] at this
    exact hh ⟨_, (map_inv₀ _ _).trans (eq_inv_of_mul_eq_one_left this).symm⟩
  obtain ⟨α, β, δ, hw⟩ := exists_l3 hh (commute_adj cγ)
  have k (w : Z.D) : trd (γ * A * w) = trd A * trd (adj h * A * w) - trd (adj h * A) * trd (A * w) := by
    simp [hγ, sub_mul]
  have := k (adj γ)
  rw [mul_assoc γ, trd_comm γ, mul_assoc, adj_mul', ← Algebra.commutes, ← Algebra.smul_def,
    map_smul, smul_eq_mul, hw, trd_l3, trd_l3] at this
  refine mul_ne_zero (nrdQ_eq_zero.not.2 γ0) hA ?_
  rw [this]
  linear_combination α * e1 - β * e2

/-- Wang's point on the quadric of `h`. -/
def wp (a h : Z.D) : Z.D := adj (cr h (adj (lc a h)) (adj h * adj (lc a h))) * lc a h

theorem onQ_wp (a : Z.D) (hn : nrdQ h = 1) : OnQ h (wp a h) := by
  have cw := commute_adj (commute_cr h (adj (lc a h)) (adj h * adj (lc a h)))
  have t1 : trd (wp a h) = 0 := trd_lc_mul a cw
  have t2 : trd (h * wp a h) = 0 := by rw [wp, ← mul_assoc]; exact trd_lc_mul a ((Commute.refl h).mul_right cw)
  rw [onQ_iff hn, t1, t2, ← trd_adj, ← trd_adj, adj_mul h, wp, adj_mul, adj_adj]
  simp only [mul_smul_comm, smul_mul_assoc, map_smul, trd_cr_left]
  rw [trd_comm, ← mul_assoc, trd_cr_right]
  simp

theorem wp_aux {a : Z.D} (hn : nrdQ h = 1) (hh : NonRat h) (ha : mid (lc a h) ≠ 0) :
    wp a h ≠ 0 ∧ ¬ Commute h (wp a h) := by
  have hc : lc a h ≠ 0 := fun e ↦ ha (by simp [e, mid])
  rw [← trd_adj] at ha
  have cw := cr_ne hn hh ha
  have hw : adj (cr h (adj (lc a h)) (adj h * adj (lc a h))) ≠ 0 := fun e ↦ by
    have := mul_adj (cr h (adj (lc a h)) (adj h * adj (lc a h)))
    rw [e, mul_zero, eq_comm, map_eq_zero] at this
    exact cw (nrdQ_eq_zero.1 this)
  exact ⟨mul_ne_zero hw hc, fun H ↦ not_commute_lc hc (by
    have := (commute_adj (commute_cr h (adj (lc a h)) (adj h * adj (lc a h)))).inv_right₀.mul_right H
    rwa [wp, inv_mul_cancel_left₀ hw] at this)⟩

theorem add_one_ne (hn : nrdQ h = 1) : 1 + h ≠ 0 := fun e ↦ by
  rw [show h = algebraMap ℚ Z.D (-1) by rw [map_neg, map_one]; exact eq_neg_of_add_eq_zero_right e,
    nrdQ_algebraMap] at hn
  norm_num at hn

theorem commute_of_rad (hn : nrdQ h = 1) {μ ν : ℚ} (hμ : μ ≠ 0)
    (e : μ • (z * (1 + h)) + ν • (1 : Z.D) = 0) : Commute h z := by
  have : z = ((-ν / μ) • (1 : Z.D)) * (1 + h)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (add_one_ne hn), ← smul_right_inj (M := Z.D) hμ, smul_smul,
      mul_div_cancel₀ _ hμ, neg_smul]
    exact eq_neg_of_add_eq_zero_left e
  rw [this]
  exact ((Commute.one_right h).smul_right _).mul_right
    (((Commute.one_right h).add_right (Commute.refl h)).inv_right₀)

/-! ### The intertwiner -/

/-- Intertwines `y` and `y'`. -/
def itw (y y' s : Z.D) : Z.D := adj y' * s + (y' - trd y • 1) * (s * y) + s * y ^ 2

theorem itw_mul {y' : Z.D} (e : chi y' = chi y) (s : Z.D) : itw y y' s * y = y' * itw y y' s := by
  obtain ⟨t, m, n⟩ := cubic_inj e
  have cx := cube_eq_D y
  have cy := cube_eq_D y'
  rw [t, m, n] at cy
  rw [Algebra.algebraMap_eq_smul_one] at cx cy
  have a := congrArg (s * ·) cx
  have b := congrArg (· * s) cy
  simp only [itw, adj, t, m, pow_three, sq, sub_mul, mul_sub, add_mul,
    mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc] at a b ⊢
  linear_combination (norm := module) a - b

/-- `χ'(y)`. -/
def dchi (y : Z.D) : Z.D := l3 y 3 (-(2 * trd y)) (mid y)

theorem exists_seed (hy : NonRat y) (hc : chi (h * y) = chi y) (e : x * y = h * y * x) :
    ∃ s, itw y (h * y) s = x := by
  have d0 : dchi y ≠ 0 := fun e ↦ three_ne_zero (l3_eq_zero hy e).1
  obtain ⟨t, m, -⟩ := cubic_inj hc
  have pw : x * y ^ 2 = (h * y) ^ 2 * x := SemiconjBy.pow_right e 2
  have ad : x * adj y = adj (h * y) * x := by
    simp only [adj, t, m, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul, pw, e]
  have cd : (dchi y)⁻¹ * y = y * (dchi y)⁻¹ := (show Commute y (dchi y) from commute_l3 ..).inv_right₀.eq.symm
  have cd2 : (dchi y)⁻¹ * y ^ 2 = y ^ 2 * (dchi y)⁻¹ := (SemiconjBy.pow_right cd 2)
  have : itw y y 1 = dchi y := by
    simp only [itw, adj, dchi, l3, one_mul, mul_one, sub_mul, ← sq, smul_mul_assoc]
    rw [show (3 : ℚ) = 1 + 1 + 1 by norm_num]; module
  refine ⟨x * (dchi y)⁻¹, ?_⟩
  have k1 : adj (h * y) * (x * (dchi y)⁻¹) = x * adj y * (dchi y)⁻¹ := by rw [ad, mul_assoc]
  have k2 : (h * y - trd y • 1) * (x * (dchi y)⁻¹ * y) = x * ((y - trd y • 1) * y) * (dchi y)⁻¹ := by
    rw [mul_assoc x, cd, ← mul_assoc, ← mul_assoc, ← mul_assoc x]
    congr 1
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, ← sq, pw, mul_assoc, e]
  have k3 : x * (dchi y)⁻¹ * y ^ 2 = x * y ^ 2 * (dchi y)⁻¹ := by rw [mul_assoc, cd2, mul_assoc]
  rw [itw, k1, k2, k3, ← add_mul, ← add_mul, ← mul_add, ← mul_add]
  simp only [itw, one_mul, mul_one] at this
  rw [this, mul_assoc, mul_inv_cancel₀ d0, mul_one]

end

end CubicKernel.Core.AM
