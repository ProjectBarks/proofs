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

public import FunctionFieldKernel.StrongApprox.Poly

/-!
# Commuting quaternions and a quadratic subfield split at a given place
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace StrongApproximation

open KernelCore KernelCore.Approx
open KernelCore.Algebra (Q sc sc_mul mul_sc sc_smul Bd exists_bd nadd_le_of emb Splits
  exists_sqrt_of_near_one int_ne_zero nrd_add)

section Field

variable {F : Type} [Field F] [NeZero (2 : F)] {a b : F}

/-- A pure element of square one in a split algebra. -/
theorem exists_sq_one (ha : a ≠ 0) (hb : b ≠ 0) (h : Splits a b) :
    ∃ z : Q F a b, z.re = 0 ∧ bil z z = 1 := by
  obtain ⟨s, t, h⟩ := h
  by_cases hs : s = 0
  · subst hs
    have ht : t ≠ 0 := by rintro rfl; exact hb (by rw [← h]; ring)
    refine ⟨⟨0, 0, 0, 1 / (a * t)⟩, rfl, ?_⟩
    subst h; simp only [bil]; field_simp; ring
  · refine ⟨⟨0, t / s, 1 / s, 0⟩, rfl, ?_⟩
    subst h; simp only [bil]; field_simp; ring

/-- `x + y e`. -/
def tor (e : Q F a b) (x y : F) : Q F a b := sc x + y • e

variable {e : Q F a b}

theorem nrd_tor (he : e.re = 0) (x y : F) : nrd (tor e x y) = x ^ 2 - bil e e * y ^ 2 := by
  simp [tor, nrd, bil, he]; ring

theorem trd_tor (he : e.re = 0) (x y : F) : trd (tor e x y) = 2 * x := by
  simp [tor, trd, he]

theorem tor_mul (he : e.re = 0) (x y x' y' : F) :
    tor e x y * tor e x' y' = tor e (x * x' + bil e e * y * y') (x * y' + y * x') := by
  ext <;> simp [tor, bil, he] <;> ring

theorem star_tor (he : e.re = 0) (x y : F) : star (tor e x y) = tor e x (-y) := by
  ext <;> simp [tor, he]

theorem smul_tor (r x y : F) : r • tor e x y = tor e (r * x) (r * y) := by
  ext <;> simp [tor] <;> ring

theorem tor_sub (x y x' y' : F) : tor e x y - tor e x' y' = tor e (x - x') (y - y') := by
  ext <;> simp [tor] <;> ring

theorem pure_tor (he : e.re = 0) (x y : F) : pure (tor e x y) = y • e := by
  ext <;> simp [tor, he]

theorem eq_tor (x : Q F a b) : x = tor (pure x) x.re 1 := by
  rw [tor, one_smul, sc_add_pure]

theorem comm_pure_left {x y : Q F a b} : Commute x y ↔ Commute (pure x) y := by
  conv_lhs => rw [← sc_add_pure x]
  have : Commute (sc x.re) y := by rw [Commute, SemiconjBy, sc_mul, mul_sc]
  exact ⟨fun h => by simpa using h.sub_left this, fun h => this.add_left h⟩

theorem comm_pure {x y : Q F a b} : Commute x y ↔ Commute (pure x) (pure y) := by
  rw [comm_pure_left, commute_iff_eq, eq_comm, ← commute_iff_eq, comm_pure_left,
    commute_iff_eq, eq_comm, ← commute_iff_eq]

/-- The centralizer of a pure element of nonzero square. -/
theorem pure_eq_smul_of_comm (he : e.re = 0) (hδ : bil e e ≠ 0) {y : Q F a b}
    (h : Commute e y) : pure y = (bil e y / bil e e) • e := by
  have h' : Commute e (pure y) := comm_pure_left.1 h.symm |>.symm
  have h1 := sandwich he (pure_re y)
  rw [h'.eq, mul_assoc, mul_self_of_re he, mul_sc, show bil e (pure y) = bil e y from rfl] at h1
  have h2 : (2 * bil e e) • pure y = (2 * bil e y) • e := by
    rw [mul_smul, two_smul]
    nth_rw 1 [h1]
    abel
  have h3 : (2 * bil e e) ≠ 0 := mul_ne_zero two_ne' hδ
  rw [← inv_smul_smul₀ h3 (pure y), h2, smul_smul]
  congr 1
  field_simp

theorem comm_of_pure_eq {x y : Q F a b} {r : F} (h : pure y = r • pure x) : Commute x y :=
  comm_pure.2 (h ▸ (Commute.refl _).smul_right r)

theorem comm_tor (x y : F) : Commute e (tor e x y) :=
  Commute.add_right (by rw [Commute, SemiconjBy, sc_mul, mul_sc]) ((Commute.refl e).smul_right y)

end Field

section Local

variable {F : Type} [NormedField F] [IsUltrametricDist F] {a b : F}

/-- Near a pure element of square one, squares stay near one. -/
theorem exists_near_sq (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) {z : Q F a b} (hz : z.re = 0)
    (h1 : bil z z = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ s > 0, ∀ y : Q F a b, y.re = 0 → Bd s (y - z) → ‖bil y y - 1‖ ≤ ε := by
  obtain ⟨C, hC, hzC⟩ := exists_bd z
  refine ⟨min 1 (ε / (C + 1)), lt_min one_pos (by positivity), fun y hy hd => ?_⟩
  set s := min 1 (ε / (C + 1))
  have hs0 : 0 ≤ s := le_min zero_le_one (by positivity)
  have e : bil y y - 1 = trd (z * (y - z)) - nrd (y - z) := by
    rw [← h1]
    have := nrd_add z (y - z)
    rw [add_sub_cancel, nrd_of_re hy, nrd_of_re hz, star_of_re (by simp [hy, hz]), mul_neg,
      KernelCore.Algebra.trd_neg] at this
    linear_combination -this
  rw [e]
  have hle : s * (C + 1) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine KernelCore.Algebra.nsub_le_of ((bd_mul ha hb hzC hd).trd.trans ?_)
    ((bd_nrd ha hb hd).trans ?_)
  · nlinarith
  · have : s ≤ 1 := min_le_left _ _
    nlinarith

end Local

end StrongApproximation

end
