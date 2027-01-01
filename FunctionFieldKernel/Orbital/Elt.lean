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

public import FunctionFieldKernel.Orbits.Quat
public import FunctionFieldKernel.Iface.Local

/-!
# Elements `x + y r` of a quaternion algebra
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace Orbital

open KernelCore
open KernelCore.Algebra (sc sc_eq mul_star_self trd_mul_comm)

variable {K : Type} [Field K] [FFld K] {a b : K}

/-- `x + y r`. -/
def qe (r : Quat a b) (x y : K) : Quat a b :=
  ⟨x + y * r.re, y * r.imI, y * r.imJ, y * r.imK⟩

theorem qe_eq (r : Quat a b) (x y : K) : qe r x y = algebraMap K (Quat a b) x + y • r := by
  rw [← sc_eq]; ext <;> simp [qe]

theorem qe_add (r : Quat a b) (x y x' y' : K) : qe r x y + qe r x' y' = qe r (x + x') (y + y') := by
  ext <;> simp [qe] <;> ring

theorem qe_sub (r : Quat a b) (x y x' y' : K) : qe r x y - qe r x' y' = qe r (x - x') (y - y') := by
  ext <;> simp [qe] <;> ring

theorem qe_smul (r : Quat a b) (s x y : K) : s • qe r x y = qe r (s * x) (s * y) := by
  ext <;> simp [qe] <;> ring

theorem qe_one (r : Quat a b) : qe r 1 0 = 1 := by ext <;> simp [qe]

theorem qe_zero_right (r : Quat a b) (x : K) : qe r x 0 = sc x := by ext <;> simp [qe]

theorem qe_congr (r : Quat a b) {x y x' y' : K} (hx : x = x') (hy : y = y') :
    qe r x y = qe r x' y' := by rw [hx, hy]

theorem mul_star (g : SL1 a b) : g.val * star g.val = 1 := by
  rw [mul_star_self, g.norm_eq]; rfl

theorem star_mul' (g : SL1 a b) : star g.val * g.val = 1 := by
  rw [star_mul_self, g.norm_eq, map_one]

theorem conj_qe (g : SL1 a b) (r : Quat a b) (x y : K) :
    g.val * qe r x y * star g.val = qe (g.val * r * star g.val) x y := by
  rw [qe_eq, qe_eq, mul_add, add_mul, ← _root_.Algebra.commutes x, mul_assoc, mul_star, mul_one,
    mul_smul_comm, smul_mul_assoc]

theorem tr_conj (h g : SL1 a b) : (h * g * h⁻¹).tr = g.tr := by
  simp only [SL1.tr, SL1.val_mul, SL1.val_inv]
  rw [trd_mul_comm, ← mul_assoc, star_mul', one_mul]

/-- `r` is a pure quaternion with square `F`. -/
structure Rt (F : K) (r : Quat a b) : Prop where
  re : r.re = 0
  nm : nrd r = -F

theorem rt_of {F : K} {r : Quat a b} (hF : ¬ IsSquare F) (h : r * r = algebraMap K _ F) :
    Rt F r := by
  rw [← sc_eq] at h
  have hre : r.re = 0 := by
    by_contra h0
    have h2 : trd r ≠ 0 := mul_ne_zero (KernelCore.two_ne_zero' K) h0
    have e := KernelCore.Algebra.sq_eq r
    rw [h, eq_sub_iff_add_eq, ← KernelCore.Algebra.sc_add] at e
    have e' : r = sc ((trd r)⁻¹ * (F + nrd r)) := by
      rw [← KernelCore.Algebra.sc_smul, e, inv_smul_smul₀ h2]
    refine hF ⟨(trd r)⁻¹ * (F + nrd r), KernelCore.Algebra.sc_injective (a := a) (b := b) ?_⟩
    rw [← h, ← KernelCore.Algebra.sc_smul, ← KernelCore.Algebra.sc_mul, ← e']
  refine ⟨hre, ?_⟩
  have e := KernelCore.Algebra.sq_eq r
  rw [h, show trd r = 0 by rw [trd, hre, mul_zero], zero_smul, zero_sub] at e
  have : F = -nrd r := congrArg (·.re) e
  rw [this, neg_neg]

namespace Rt

variable {F : K} {r : Quat a b} (hr : Rt F r)
include hr

theorem mul (x y x' y' : K) : qe r x y * qe r x' y' = qe r (x * x' + F * y * y') (x * y' + y * x') := by
  have e := hr.nm
  simp only [nrd, hr.re] at e
  ext <;> simp [qe, hr.re] <;> first | ring1 | linear_combination (-(y * y')) * e

theorem comm (x y x' y' : K) : qe r x y * qe r x' y' = qe r x' y' * qe r x y := by
  rw [hr.mul, hr.mul]; congr 1 <;> ring

theorem trd_qe (x y : K) : trd (qe r x y) = 2 * x := by simp [trd, qe, hr.re]

theorem nrd_qe (x y : K) : nrd (qe r x y) = x ^ 2 - F * y ^ 2 := by
  have e := hr.nm
  simp only [nrd, hr.re] at e
  simp only [nrd, qe, hr.re]
  linear_combination y ^ 2 * e

theorem star_qe (x y : K) : star (qe r x y) = qe r x (-y) := by ext <;> simp [qe, hr.re]

theorem not_central (hF : F ≠ 0) : r ∉ Set.range (algebraMap K (Quat a b)) := by
  rintro ⟨s, rfl⟩
  rw [← sc_eq] at hr
  obtain rfl : s = 0 := hr.re
  exact hF (by simpa [nrd] using hr.nm)

theorem inj (hF : F ≠ 0) {x y x' y' : K} (h : qe r x y = qe r x' y') : y = y' := by
  by_contra hne
  have e : (y - y') • r = sc (x' - x) := by
    rw [qe_eq, qe_eq, ← sc_eq, ← sc_eq] at h
    rw [sub_smul, KernelCore.Algebra.sc_sub]
    linear_combination (norm := abel) h
  refine hr.not_central hF ⟨(y - y')⁻¹ * (x' - x), ?_⟩
  rw [← sc_eq, ← KernelCore.Algebra.sc_smul, ← e, inv_smul_smul₀ (sub_ne_zero.2 hne)]

theorem centralizer (hD : Aniso a b) (hF : F ≠ 0) {g : Quat a b} (h : g * r = r * g) :
    ∃ x y : K, g = qe r x y := by
  obtain ⟨s, t, rfl⟩ := OrbitCount.centralizer hD (hr.not_central hF) h
  exact ⟨s, t, by rw [qe_eq, _root_.Algebra.algebraMap_eq_smul_one]⟩

/-- The norm-one element `x + y r`. -/
def el {x y : K} (h : x ^ 2 - F * y ^ 2 = 1) : SL1 a b := ⟨qe r x y, (hr.nrd_qe x y).trans h⟩

theorem tr_el {x y : K} (h : x ^ 2 - F * y ^ 2 = 1) : (hr.el h).tr = 2 * x := hr.trd_qe x y

end Rt

theorem eq_of_qe {r r' : Quat a b} {x y : K} (hy : y ≠ 0) (h : qe r x y = qe r' x y) : r = r' := by
  rw [qe_eq, qe_eq] at h
  exact smul_right_injective _ hy (add_left_cancel h)

theorem comm_of_qe {r g : Quat a b} {x y : K} (hy : y ≠ 0) (h : g * qe r x y = qe r x y * g) :
    g * r = r * g := by
  rw [qe_eq, mul_add, add_mul, ← _root_.Algebra.commutes x, mul_smul_comm, smul_mul_assoc] at h
  exact smul_right_injective _ hy (add_left_cancel h)

end Orbital
