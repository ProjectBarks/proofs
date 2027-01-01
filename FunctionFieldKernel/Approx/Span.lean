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

public import FunctionFieldKernel.Algebra.Basic

/-!
# Pure quaternions and conjugation
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace KernelCore.Approx

open KernelCore.Algebra (Q mul_qinv mul_sc qinv qinv_mul sc sc_mul sc_zero trd_mul_comm)

section Ring

variable {F : Type} [CommRing F] {a b : F}

/-- The pure part. -/
def pure (x : Q F a b) : Q F a b := ⟨0, x.imI, x.imJ, x.imK⟩

@[simp] theorem pure_re (x : Q F a b) : (pure x).re = 0 := rfl
@[simp] theorem pure_imI (x : Q F a b) : (pure x).imI = x.imI := rfl
@[simp] theorem pure_imJ (x : Q F a b) : (pure x).imJ = x.imJ := rfl
@[simp] theorem pure_imK (x : Q F a b) : (pure x).imK = x.imK := rfl

theorem pure_of_re {x : Q F a b} (h : x.re = 0) : pure x = x := by ext <;> simp [h]

theorem sc_add_pure (x : Q F a b) : sc x.re + pure x = x := by ext <;> simp

theorem pure_star (x : Q F a b) : pure (star x) = -pure x := by ext <;> simp
theorem pure_add (x y : Q F a b) : pure (x + y) = pure x + pure y := by ext <;> simp
theorem pure_sub (x y : Q F a b) : pure (x - y) = pure x - pure y := by ext <;> simp
theorem pure_smul (r : F) (x : Q F a b) : pure (r • x) = r • pure x := by ext <;> simp
theorem pure_one : pure (1 : Q F a b) = 0 := by ext <;> simp

theorem star_of_re {x : Q F a b} (h : x.re = 0) : star x = -x := by ext <;> simp [h]

/-- The symmetric bilinear form on pure quaternions, `bil x x = x²`. -/
def bil (x y : Q F a b) : F := a * x.imI * y.imI + b * x.imJ * y.imJ - a * b * x.imK * y.imK

theorem bil_comm (x y : Q F a b) : bil x y = bil y x := by unfold bil; ring
theorem bil_add_left (x y z : Q F a b) : bil (x + y) z = bil x z + bil y z := by
  simp [bil]; ring
theorem bil_add_right (x y z : Q F a b) : bil x (y + z) = bil x y + bil x z := by
  simp [bil]; ring
theorem bil_sub_left (x y z : Q F a b) : bil (x - y) z = bil x z - bil y z := by
  simp [bil]; ring
theorem bil_smul_left (r : F) (x y : Q F a b) : bil (r • x) y = r * bil x y := by
  simp [bil]; ring
theorem bil_smul_right (r : F) (x y : Q F a b) : bil x (r • y) = r * bil x y := by
  simp [bil]; ring

theorem nrd_of_re {x : Q F a b} (h : x.re = 0) : nrd x = -bil x x := by
  simp [nrd, bil, h]; ring

theorem mul_self_of_re {x : Q F a b} (h : x.re = 0) : x * x = sc (bil x x) := by
  ext <;> simp [bil, h] <;> ring

theorem mul_add_mul_of_re {x y : Q F a b} (hx : x.re = 0) (hy : y.re = 0) :
    x * y + y * x = sc (2 * bil x y) := by
  ext <;> simp [bil, hx, hy] <;> ring

theorem sandwich {c x : Q F a b} (hc : c.re = 0) (hx : x.re = 0) :
    c * x * c = (2 * bil c x) • c - bil c c • x := by
  ext <;> simp [bil, hc, hx] <;> ring

theorem re_bracket (x y : Q F a b) : (x * y - y * x).re = 0 := by simp; ring

theorem bil_bracket (x y : Q F a b) : bil (x * y - y * x) x = 0 := by simp [bil]; ring

end Ring

variable {F : Type} [Field F] [NeZero (2 : F)] {a b : F}

/-- Conjugation by `c`. -/
def cj (c x : Q F a b) : Q F a b := c * x * qinv c

theorem cj_re (c x : Q F a b) (h : nrd c ≠ 0) : (cj c x).re = x.re := by
  have : trd (cj c x) = trd x := by
    rw [cj, trd_mul_comm, ← mul_assoc, qinv_mul h, one_mul]
  simpa [trd, two_ne'] using this

theorem cj_smul (c : Q F a b) (r : F) (x : Q F a b) : cj c (r • x) = r • cj c x := by
  simp [cj]

theorem cj_add (c x y : Q F a b) : cj c (x + y) = cj c x + cj c y := by
  simp [cj, mul_add, add_mul]

theorem pure_cj (c x : Q F a b) (h : nrd c ≠ 0) : pure (cj c x) = cj c (pure x) := by
  conv_lhs => rw [← sc_add_pure x]
  have : cj c (sc x.re) = sc x.re := by rw [cj, mul_sc, smul_mul_assoc, mul_qinv h, ← sc_mul,
    mul_one]
  rw [cj_add, this]
  have h2 : (cj c (pure x)).re = 0 := cj_re c _ h
  generalize cj c (pure x) = y at h2
  ext <;> simp [h2]

variable (hd : ∀ x : Q F a b, x ≠ 0 → nrd x ≠ 0)
include hd

theorem bil_self_ne {x : Q F a b} (hx : x.re = 0) (h0 : x ≠ 0) : bil x x ≠ 0 := fun h =>
  hd x h0 (by rw [nrd_of_re hx, h, neg_zero])

/-- A nonzero pure quaternion orthogonal to `x`. -/
theorem exists_orth (ha : a ≠ 0) (x : Q F a b) :
    ∃ z : Q F a b, z.re = 0 ∧ z ≠ 0 ∧ bil z x = 0 := by
  by_cases h1 : x * ⟨0, 1, 0, 0⟩ - ⟨0, 1, 0, 0⟩ * x = 0
  · by_cases h2 : x * ⟨0, 0, 1, 0⟩ - ⟨0, 0, 1, 0⟩ * x = 0
    · have k1 := congrArg (·.imK) h1
      have j1 := congrArg (·.imJ) h1
      have k2 := congrArg (·.imK) h2
      simp at k1 j1 k2
      have e1 : x.imJ = 0 := by
        have : (2 : F) * x.imJ = 0 := by linear_combination -k1
        simpa [two_ne'] using this
      have e2 : x.imK = 0 := by
        have : (2 : F) * a * x.imK = 0 := by linear_combination -j1
        simpa [ha, two_ne'] using this
      exact ⟨⟨0, 1, 0, 0⟩, rfl, fun e => one_ne_zero (congrArg (·.imI) e), by
        simp [bil, e1, e2, eq_zero_of_add_self k2]⟩
    · exact ⟨_, re_bracket _ _, h2, bil_bracket _ _⟩
  · exact ⟨_, re_bracket _ _, h1, bil_bracket _ _⟩

/-- Every quaternion is intertwined with its conjugate. -/
theorem exists_mul_eq_star_mul (ha : a ≠ 0) (x : Q F a b) :
    ∃ c : Q F a b, c ≠ 0 ∧ c * x = star x * c := by
  obtain ⟨z, hz, h0, ho⟩ := exists_orth hd ha x
  refine ⟨z, h0, ?_⟩
  have h := mul_add_mul_of_re hz (pure_re x)
  rw [show bil z (pure x) = 0 from ho, mul_zero, sc_zero, add_eq_zero_iff_eq_neg] at h
  conv_lhs => rw [← sc_add_pure x]
  conv_rhs => rw [← sc_add_pure x]
  rw [mul_add, star_add, add_mul, mul_sc, h, star_of_re (pure_re x), neg_mul,
    show star (sc x.re : Q F a b) = sc x.re by ext <;> simp, sc_mul]

end KernelCore.Approx
