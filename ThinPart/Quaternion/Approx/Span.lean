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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import ThinPart.Quaternion.Algebra.Basic

@[expose] public section

set_option linter.all false

/-!
# Conjugates of a pure quaternion span over `ℚ`

In a quaternion division algebra over a number field, a `ℚ`-subspace stable under conjugation
and containing one nonzero pure quaternion contains every pure quaternion.
-/

set_option linter.unusedSectionVars false

namespace GapTheory.QF.Approx

open GapTheory.QF.Algebra (Q mul_qinv mul_sc qinv qinv_mul sc sc_mul sc_zero trd_mul_comm)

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

variable {F : Type} [Field F] [CharZero F] {a b : F}

/-- Conjugation by `c`. -/
def cj (c x : Q F a b) : Q F a b := c * x * qinv c

theorem cj_re (c x : Q F a b) (h : nrd c ≠ 0) : (cj c x).re = x.re := by
  have : trd (cj c x) = trd x := by
    rw [cj, trd_mul_comm, ← mul_assoc, qinv_mul h, one_mul]
  simpa [trd] using this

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
        simpa using this
      have e2 : x.imK = 0 := by
        have : (2 : F) * a * x.imK = 0 := by linear_combination -j1
        simpa [ha] using this
      exact ⟨⟨0, 1, 0, 0⟩, rfl, fun e => one_ne_zero (congrArg (·.imI) e), by
        simp [bil, e1, e2, k2]⟩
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

variable (W : Submodule ℚ (Q F a b)) (hW : ∀ c x : Q F a b, c ≠ 0 → x ∈ W → cj c x ∈ W)
include hW

/-- The projection of `x` to the line of `c` stays in `W`. -/
theorem proj_mem {c x : Q F a b} (hc : c.re = 0) (h0 : c ≠ 0) (hx : x.re = 0) (hxW : x ∈ W) :
    (bil c x / bil c c) • c ∈ W := by
  have hn := bil_self_ne hd hc h0
  have h := add_mem (hW c x h0 hxW) hxW
  have e : cj c x + x = (2 : ℚ) • ((bil c x / bil c c) • c) := by
    rw [cj, qinv, star_of_re hc, mul_smul_comm, mul_neg, sandwich hc hx, nrd_of_re hc,
      two_smul, ← two_smul F, smul_smul]
    have e1 : (-bil c c)⁻¹ * bil c c = -1 := by field_simp
    have e2 : (-bil c c)⁻¹ * (2 * bil c x) = -(2 * (bil c x / bil c c)) := by field_simp
    rw [neg_sub, smul_sub, smul_smul, smul_smul, e1, e2, neg_smul, neg_smul, one_smul]
    abel
  rw [e] at h
  exact (W.smul_mem_iff two_ne_zero).1 h

theorem pair_mem {x z : Q F a b} (hx : x.re = 0) (h0 : x ≠ 0) (hz : z.re = 0)
    (ho : bil z x = 0) (hxW : x ∈ W) (t : F) :
    (bil x x / (bil x x + t ^ 2 * bil z z)) • x ∈ W ∧
      (t * (bil x x / (bil x x + t ^ 2 * bil z z))) • z ∈ W := by
  have hδ := bil_self_ne hd hx h0
  have ho' : bil x z = 0 := (bil_comm x z).trans ho
  have key : ∀ t : F, (bil x x / (bil x x + t ^ 2 * bil z z)) • (x + t • z) ∈ W := fun t => by
    have h1 : bil (x + t • z) x = bil x x := by rw [bil_add_left, bil_smul_left, ho]; ring
    have h2 : bil (x + t • z) (x + t • z) = bil x x + t ^ 2 * bil z z := by
      simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, ho, ho']; ring
    have h3 : x + t • z ≠ 0 := fun e => hδ (by rw [← h1, e]; simp [bil])
    have := proj_mem hd W hW (by simp [hx, hz]) h3 hx hxW
    rwa [h1, h2] at this
  have p := key t
  have m := key (-t)
  rw [neg_sq] at m
  generalize bil x x / (bil x x + t ^ 2 * bil z z) = u at p m
  constructor
  · refine (W.smul_mem_iff (two_ne_zero (α := ℚ))).1 ?_
    convert add_mem p m using 1
    rw [two_smul]; module
  · refine (W.smul_mem_iff (two_ne_zero (α := ℚ))).1 ?_
    convert sub_mem p m using 1
    rw [two_smul]; module

variable [FiniteDimensional ℚ F]

/-- All scalars of `x` lie in `W`. -/
theorem smul_mem_of_orth {x z : Q F a b} (hx : x.re = 0) (h0 : x ≠ 0) (hz : z.re = 0)
    (hz0 : z ≠ 0) (ho : bil z x = 0) (hxW : x ∈ W) (s : F) : s • x ∈ W := by
  have hδ := bil_self_ne hd hx h0
  have hε := bil_self_ne hd hz hz0
  let R : Subalgebra ℚ F :=
    { carrier := {r | ∀ s : F, s • x ∈ W → (r * s) • x ∈ W}
      mul_mem' := fun hr hr' s hs => by rw [mul_assoc]; exact hr _ (hr' s hs)
      add_mem' := fun hr hr' s hs => by rw [add_mul, add_smul]; exact add_mem (hr s hs) (hr' s hs)
      algebraMap_mem' := fun q s hs => by
        rw [← _root_.Algebra.smul_def, smul_assoc]; exact W.smul_mem q hs }
  have inv : ∀ r ∈ R, r⁻¹ ∈ R := fun r hr =>
    R.inv_mem_of_algebraic (x := ⟨r, hr⟩) (_root_.Algebra.IsAlgebraic.isAlgebraic r)
  have hu : ∀ t : F, bil x x / (bil x x + t ^ 2 * bil z z) ∈ R := fun t s hs => by
    by_cases hs0 : s = 0
    · simp [hs0]
    have := (pair_mem hd W hW (x := s • x) (z := s • z) (by simp [hx]) (smul_ne_zero hs0 h0)
      (by simp [hz]) (by rw [bil_smul_left, bil_smul_right, ho]; ring) hs t).1
    rw [smul_smul] at this
    convert this using 3
    simp only [bil_smul_left, bil_smul_right]
    rw [show s * (s * bil x x) + t ^ 2 * (s * (s * bil z z)) =
      s * s * (bil x x + t ^ 2 * bil z z) by ring, ← mul_assoc, mul_div_mul_left _ _
      (mul_ne_zero hs0 hs0)]
  have hsq : ∀ t : F, bil z z / bil x x * t ^ 2 ∈ R := fun t => by
    have hn : bil x x + t ^ 2 * bil z z ≠ 0 := by
      have h3 : x + t • z ≠ 0 := fun e => hδ (by
        have := congrArg (bil · x) e
        simp only [bil_add_left, bil_smul_left, ho] at this
        simpa [bil] using this)
      convert bil_self_ne hd (by simp [hx, hz]) h3 using 1
      simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, ho,
        (bil_comm x z).trans ho]; ring
    convert sub_mem (inv _ (hu t)) (one_mem R) using 1
    field_simp; ring
  have hρ : bil z z / bil x x ≠ 0 := div_ne_zero hε hδ
  have hsq' : ∀ t : F, t ^ 2 ∈ R := fun t => by
    have := mul_mem (inv _ (hsq 1)) (hsq t)
    rwa [one_pow, mul_one, inv_mul_cancel_left₀ hρ] at this
  have hs : s ∈ R := by
    have := mul_mem (inv _ (add_mem (one_mem R) (one_mem R)))
      (sub_mem (sub_mem (hsq' (s + 1)) (hsq' s)) (one_mem R))
    convert this using 1
    field_simp; ring
  simpa using hs 1 (by simpa using hxW)

/-- **Spanning.** A conjugation-stable `ℚ`-subspace containing a nonzero pure quaternion
contains all pure quaternions. -/
theorem mem_of_stable (ha : a ≠ 0) {x : Q F a b} (hx : x.re = 0) (h0 : x ≠ 0)
    (hxW : x ∈ W) {y : Q F a b} (hy : y.re = 0) : y ∈ W := by
  have hδ := bil_self_ne hd hx h0
  obtain ⟨z₀, hz₀, hz₀0, ho₀⟩ := exists_orth hd ha x
  have hall := smul_mem_of_orth hd W hW hx h0 hz₀ hz₀0 ho₀ hxW
  set r := bil y x / bil x x
  set z := y - r • x with hzdef
  have hz : z.re = 0 := by simp [z, hx, hy]
  have ho : bil z x = 0 := by rw [hzdef, bil_sub_left, bil_smul_left, div_mul_cancel₀ _ hδ,
    sub_self]
  have hzW : z ∈ W := by
    by_cases hz0 : z = 0
    · rw [hz0]; exact zero_mem _
    have hn : bil x x + 1 ^ 2 * bil z z ≠ 0 := by
      have h3 : x + z ≠ 0 := fun e => hδ (by
        have := congrArg (bil · x) e
        simp only [bil_add_left, ho] at this
        simpa [bil] using this)
      convert bil_self_ne hd (by simp [hx, hz]) h3 using 1
      simp only [bil_add_left, bil_add_right, ho, (bil_comm x z).trans ho]; ring
    set u := bil x x / (bil x x + 1 ^ 2 * bil z z) with hu
    have hu0 : u ≠ 0 := div_ne_zero hδ hn
    have := (pair_mem hd W hW (x := u⁻¹ • x) (z := u⁻¹ • z) (by simp [hx])
      (smul_ne_zero (inv_ne_zero hu0) h0) (by simp [hz])
      (by rw [bil_smul_left, bil_smul_right, ho]; ring) (hall _) 1).2
    have e : bil (u⁻¹ • x) (u⁻¹ • x) / (bil (u⁻¹ • x) (u⁻¹ • x) +
        1 ^ 2 * bil (u⁻¹ • z) (u⁻¹ • z)) = u := by
      simp only [bil_smul_left, bil_smul_right]
      rw [hu]
      generalize bil x x = δ at hn ⊢
      generalize bil z z = ε at hn ⊢
      field_simp
    rwa [e, one_mul, smul_smul, mul_inv_cancel₀ hu0, one_smul] at this
  simpa [z] using add_mem hzW (hall r)

end GapTheory.QF.Approx
