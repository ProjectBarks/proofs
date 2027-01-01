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
public import CubicKernel.AbelianQuotients.Split

@[expose] public section

/-! # The normalization x³/nrd(x) and its continuity -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.Mv

noncomputable section

open CubicKernel.Defs WithZero CubicKernel.Arith CubicKernel.Core.AM

variable {Z : Setup} {v : Place}

/-- `x³ / nrd x` in `D`. -/
def nmQ (x : Z.D) : Z.D := (nrdQ x)⁻¹ • x ^ 3

/-- `x³ / nrd x` in `D_v`. -/
def nmB (x : Z.Dv v) : Z.Dv v := (nrdB x)⁻¹ • x ^ 3

theorem loc_nmQ (x : Z.D) : Z.loc v (nmQ x) = nmB (Z.loc v x) := by
  rw [nmQ, nmB, loc_smul, nrdB_loc, map_pow, Rat.cast_inv]

theorem nrdQ_nmQ {x : Z.D} (h : nrdQ x ≠ 0) : nrdQ (nmQ x) = 1 := by
  rw [nmQ, nrdQ_smul, map_pow, ← mul_pow, inv_mul_cancel₀ h, one_pow]

theorem nrdB_nmB {x : Z.Dv v} (h : nrdB x ≠ 0) : nrdB (nmB x) = 1 := by
  rw [nmB, nrdB_smul, map_pow, ← mul_pow, inv_mul_cancel₀ h, one_pow]

theorem nmB_smul {c : Kv v} (hc : c ≠ 0) (x : Z.Dv v) : nmB (c • x) = nmB x := by
  rw [nmB, nmB, nrdB_smul, _root_.smul_pow, smul_smul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ (pow_ne_zero 3 hc), one_mul]

theorem nmB_of_one {x : Z.Dv v} (h : nrdB x = 1) : nmB x = x ^ 3 := by
  rw [nmB, h, inv_one, one_smul]

theorem nmB_one : nmB (1 : Z.Dv v) = 1 := by rw [nmB_of_one (map_one _), one_pow]

theorem commute_nmQ {t x : Z.D} (h : Commute t x) : Commute t (nmQ x) :=
  (h.pow_right 3).smul_right _

theorem ev_ne {x₀ : Kv v} (h : x₀ ≠ 0) : Ev ((depL v).nb x₀) fun x ↦ x ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_valued_eq h
  exact (ev_valued hk).mono fun x hx h0 ↦ by
    rw [h0, map_zero] at hx; exact exp_ne_zero hx.symm

theorem cn_inv {x₀ : Kv v} (h : x₀ ≠ 0) : Cn (depL v) (depL v) x₀ fun x ↦ x⁻¹ := by
  obtain ⟨k, hk⟩ := exists_valued_eq h
  obtain ⟨m, hm⟩ := ev_valued hk
  refine fun n ↦ ⟨max m (n + 2 * k).toNat, fun x hx ↦ ?_⟩
  have hx' : Valued.v x = exp (-k) := hm x (VDeep.mono hx (Int.ofNat_le.2 (le_max_left _ _)))
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hx'; exact exp_ne_zero hx'.symm
  have hd : VDeep v (k + (k + n)) (x - x₀) :=
    VDeep.mono hx (le_trans (by omega) (Int.ofNat_le.2 (le_max_right m (n + 2 * k).toNat)))
  have e : x - x₀ = x * (x₀ * -(x⁻¹ - x₀⁻¹)) := by field_simp; ring
  rw [e, vdeep_mul_of_eq hx', vdeep_mul_of_eq hk] at hd
  simpa [Dep.nb, depL] using VDeep.neg hd

section
variable {A : Type} [AddCommGroup A] {δ : Dep A} {x₀ : A} {f : A → Z.Dv v}

theorem cn_nmB (hf : Cn δ (depB Z v) x₀ f) (h : nrdB (f x₀) ≠ 0) :
    Cn δ (depB Z v) x₀ fun x ↦ nmB (f x) :=
  Cn.smulB (Cn.comp (f := fun x ↦ nrdB (f x)) (cn_inv h) hf.nrdB) (hf.powB 3)

/-- Near a point where `f` is invertible, `f` stays invertible and its normalization stays
close. -/
theorem ev_nmB (hf : Cn δ (depB Z v) x₀ f) (h : nrdB (f x₀) ≠ 0) (n : ℕ) :
    Ev (δ.nb x₀) fun x ↦ nrdB (f x) ≠ 0 ∧ Dp v n (nmB (f x) - nmB (f x₀)) :=
  (Ev.pre (f := fun x ↦ nrdB (f x)) hf.nrdB (ev_ne h)).and (δ.anti _) (cn_nmB hf h n)

end

/-- `c + r (t - 1)`. -/
def lin {R B : Type} [CommRing R] [Ring B] [Algebra R B] (c r : R) (t : B) : B :=
  c • (1 : B) + r • (t - 1)

theorem loc_lin (c r : ℚ) (t : Z.D) : Z.loc v (lin c r t) = lin (c : Kv v) (r : Kv v) (Z.loc v t) := by
  simp only [lin, map_add, map_sub, map_one, loc_smul]

theorem commute_lin (c r : ℚ) (t : Z.D) : Commute t (lin c r t) :=
  ((Commute.one_right t).smul_right c).add_right
    (((Commute.refl t).sub_right (Commute.one_right t)).smul_right r)

theorem cn_lin_left (c r : Kv v) (t₀ : Z.Dv v) :
    Cn (depB Z v) (depB Z v) t₀ fun t ↦ lin c r t :=
  (Cn.const _).add ((Cn.const r).smulB (Cn.id'.sub (Cn.const 1)))

theorem cn_lin_right (c r₀ : Kv v) (t : Z.Dv v) :
    Cn (depL v) (depB Z v) r₀ fun r ↦ lin c r t :=
  (Cn.const _).add (Cn.id'.smulB (Cn.const _))

theorem nmB_lin_zero {c : Kv v} (hc : c ≠ 0) (t : Z.Dv v) : nmB (lin c 0 t) = 1 := by
  rw [lin, zero_smul, add_zero, nmB_smul hc, nmB_one]

theorem nrdB_lin_zero_ne {c : Kv v} (hc : c ≠ 0) (t : Z.Dv v) : nrdB (lin c 0 t) ≠ 0 := by
  rw [lin, zero_smul, add_zero, nrdB_smul, map_one, mul_one]; exact pow_ne_zero 3 hc

end

end CubicKernel.Core.Mv
