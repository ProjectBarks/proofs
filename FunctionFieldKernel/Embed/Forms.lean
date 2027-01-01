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

public import FunctionFieldKernel.Defs.Base

/-!
# Binary and ternary norm forms of a quaternion algebra

Coordinate algebra over an arbitrary field of odd characteristic.
`IsNorm a b` says that `b` is a norm from `K(√a)`, i.e. that the quaternion algebra `(a, b)`
splits. `Rep a b f` says that `f` is the square of a pure element of `(a, b)`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedVariables false

namespace KernelCore.Embed

/-- `b` is a norm from `K(√a)`: the quaternion algebra `(a, b)` splits. -/
def IsNorm {K : Type*} [CommRing K] (a b : K) : Prop := ∃ x y : K, b = x ^ 2 - a * y ^ 2

/-- `f` is the square of the pure quaternion `x i + y j + z ij` of `(a, b)`. -/
def Rep {K : Type*} [CommRing K] (a b f : K) : Prop :=
  ∃ x y z : K, a * x ^ 2 + b * y ^ 2 - a * b * z ^ 2 = f

theorem IsNorm.map {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) {a b : K}
    (h : IsNorm a b) : IsNorm (φ a) (φ b) := by
  obtain ⟨x, y, h⟩ := h
  exact ⟨φ x, φ y, by rw [h]; simp⟩

theorem Rep.map {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) {a b f : K}
    (h : Rep a b f) : Rep (φ a) (φ b) (φ f) := by
  obtain ⟨x, y, z, h⟩ := h
  exact ⟨φ x, φ y, φ z, by rw [← h]; simp⟩

theorem IsNorm.mul {K : Type*} [CommRing K] {a b c : K} (h : IsNorm a b) (h' : IsNorm a c) :
    IsNorm a (b * c) := by
  obtain ⟨x, y, rfl⟩ := h
  obtain ⟨u, v, rfl⟩ := h'
  exact ⟨x * u + a * y * v, x * v + y * u, by ring⟩

theorem isNorm_sq {K : Type*} [CommRing K] (a x : K) : IsNorm a (x ^ 2) := ⟨x, 0, by ring⟩

theorem Rep.comm {K : Type*} [CommRing K] {a b f : K} (h : Rep a b f) : Rep b a f := by
  obtain ⟨x, y, z, rfl⟩ := h
  exact ⟨y, x, z, by ring⟩

variable {K : Type*} [Field K]

theorem ne_zero_of_not_isSquare {a : K} (h : ¬ IsSquare a) : a ≠ 0 := by
  rintro rfl
  exact h ⟨0, by ring⟩

theorem IsNorm.inv {a b : K} (hb : b ≠ 0) (h : IsNorm a b) : IsNorm a b⁻¹ := by
  obtain ⟨x, y, rfl⟩ := h
  have ht := mul_inv_cancel₀ hb
  exact ⟨x * (x ^ 2 - a * y ^ 2)⁻¹, y * (x ^ 2 - a * y ^ 2)⁻¹, by
    linear_combination (-(x ^ 2 - a * y ^ 2)⁻¹) * ht⟩

theorem not_isNorm_mul {a b c : K} (hb : b ≠ 0) (h : IsNorm a b) (h' : ¬ IsNorm a c) :
    ¬ IsNorm a (b * c) := fun hbc => h' (by
  have := (h.inv hb).mul hbc
  rwa [← mul_assoc, inv_mul_cancel₀ hb, one_mul] at this)

theorem sq_sub_mul_sq_eq_zero {a x y : K} (ha : ¬ IsSquare a) (h : x ^ 2 - a * y ^ 2 = 0) :
    x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy
    exact ⟨by simpa using h, rfl⟩
  · obtain ⟨t, ht⟩ : ∃ t : K, y * t = 1 := ⟨y⁻¹, mul_inv_cancel₀ hy⟩
    exact absurd ⟨x * t, by linear_combination (-(a * (1 + y * t))) * ht - t ^ 2 * h⟩ ha

/-- Scaling: if `b c` is a norm then so is `c / b`. -/
theorem IsNorm.div_of_mul {a b c : K} (hb : b ≠ 0) (h : IsNorm a (b * c)) :
    ∃ p q : K, c = b * (p ^ 2 - a * q ^ 2) := by
  obtain ⟨p, q, hpq⟩ := h.mul (isNorm_sq a b⁻¹)
  have hbb : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
  exact ⟨p, q, by linear_combination (-c * (1 + b * b⁻¹)) * hbb + b * hpq⟩

/-- Rescaling the second slot by a norm from `K(√a)` keeps the represented values. -/
theorem Rep.rescale {a b e f : K} (hb : b ≠ 0) (h : Rep a e f) (hbe : IsNorm a (b * e)) :
    Rep a b f := by
  obtain ⟨x, y, z, rfl⟩ := h
  obtain ⟨p, q, hpq⟩ := hbe.div_of_mul hb
  exact ⟨x, p * y + a * q * z, p * z + q * y, by linear_combination (-(y ^ 2 - a * z ^ 2)) * hpq⟩

/-- If `b f` is a norm from `K(√a)`, then `f` is represented. -/
theorem rep_of_isNorm_mul {a b f : K} (hb : b ≠ 0) (h : IsNorm a (b * f)) : Rep a b f := by
  obtain ⟨p, q, hpq⟩ := h.div_of_mul hb
  exact ⟨0, p, q, by linear_combination -hpq⟩

variable [NeZero (2 : K)]

theorem isNorm_of_eq_mul_self {a s : K} (ha : a ≠ 0) (hs : a = s * s) (b : K) : IsNorm a b := by
  subst hs
  have hs0 : s ≠ 0 := left_ne_zero_of_mul ha
  obtain ⟨t, ht⟩ : ∃ t : K, s * t = 1 := ⟨s⁻¹, mul_inv_cancel₀ hs0⟩
  obtain ⟨h, hh⟩ : ∃ h : K, 2 * h = 1 := ⟨2⁻¹, mul_inv_cancel₀ (NeZero.ne 2)⟩
  exact ⟨(b + 1) * h, (b - 1) * h * t, by
    linear_combination ((b - 1) ^ 2 * h ^ 2 * (s * t + 1)) * ht - b * (2 * h + 1) * hh⟩

theorem isNorm_of_isSquare {a : K} (ha : a ≠ 0) (h : IsSquare a) (b : K) : IsNorm a b := by
  obtain ⟨s, hs⟩ := h
  exact isNorm_of_eq_mul_self ha hs b

theorem IsNorm.comm {a b : K} (hb : b ≠ 0) (h : IsNorm a b) : IsNorm b a := by
  obtain ⟨x, y, h⟩ := h
  by_cases hy : y = 0
  · exact isNorm_of_eq_mul_self hb (s := x) (by rw [h, hy]; ring) a
  · obtain ⟨t, ht⟩ : ∃ t : K, y * t = 1 := ⟨y⁻¹, mul_inv_cancel₀ hy⟩
    exact ⟨x * t, t, by linear_combination (-(a * (1 + y * t))) * ht + t ^ 2 * h⟩

/-- A split algebra represents every value. -/
theorem rep_of_isNorm {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (h : IsNorm a b) (f : K) :
    Rep a b f := by
  obtain ⟨p, q, h⟩ := h
  obtain ⟨t, ht⟩ : ∃ t : K, 2 * a * b * t = f - a := ⟨(f - a) / (2 * a * b), by field_simp⟩
  exact ⟨1 + t * b, t * (a * q), t * p, by
    linear_combination ht + (t ^ 2 * a * b) * h⟩

/-- Descent: a solution of `b = u² - a w²` in `K(√f)`, written in coordinates, gives a
representation of `f`. -/
theorem rep_of_coords {a b f u₀ u₁ w₀ w₁ : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h₀ : b = u₀ ^ 2 + f * u₁ ^ 2 - a * (w₀ ^ 2 + f * w₁ ^ 2))
    (h₁ : u₀ * u₁ - a * w₀ * w₁ = 0) : Rep a b f := by
  by_cases hsq : IsSquare a
  · exact rep_of_isNorm ha hb (isNorm_of_isSquare ha hsq b) f
  by_cases hn : u₁ ^ 2 - a * w₁ ^ 2 = 0
  · obtain ⟨rfl, rfl⟩ := sq_sub_mul_sq_eq_zero hsq hn
    exact rep_of_isNorm ha hb ⟨u₀, w₀, by linear_combination h₀⟩ f
  obtain ⟨t, ht⟩ : ∃ t : K, (u₁ ^ 2 - a * w₁ ^ 2) * t = 1 := ⟨_, mul_inv_cancel₀ hn⟩
  refine ⟨(w₀ * u₁ - u₀ * w₁) * t, u₁ * t, w₁ * t, ?_⟩
  linear_combination (f * (1 + (u₁ ^ 2 - a * w₁ ^ 2) * t)) * ht +
    (t ^ 2 * (u₁ ^ 2 - a * w₁ ^ 2)) * h₀ + (t ^ 2 * (u₀ * u₁ - a * w₀ * w₁)) * h₁

omit [NeZero (2 : K)] in
/-- Ascent: if `f` is represented, then `b` is a norm from `K(√a)` in every extension of `K`
containing a square root of `f`. -/
theorem Rep.isNorm {L : Type*} [Field L] [NeZero (2 : L)] (φ : K →+* L) {a b f : K} {s : L}
    (ha : a ≠ 0) (hf : f ≠ 0) (h : Rep a b f) (hs : s ^ 2 = φ f) : IsNorm (φ a) (φ b) := by
  have ha' : φ a ≠ 0 := (map_ne_zero φ).2 ha
  have hf' : φ f ≠ 0 := (map_ne_zero φ).2 hf
  obtain ⟨x, y, z, h⟩ := h.map φ
  generalize φ a = A at *
  generalize φ b = B at *
  rw [← hs] at h hf'
  by_cases hm : y ^ 2 - A * z ^ 2 = 0
  · have hx : x ≠ 0 := by
      rintro rfl
      exact hf' (by linear_combination -h + B * hm)
    obtain ⟨t, ht⟩ : ∃ t : L, x * t = 1 := ⟨x⁻¹, mul_inv_cancel₀ hx⟩
    exact isNorm_of_eq_mul_self ha' (s := s * t)
      (by linear_combination (-(A * (1 + x * t))) * ht + t ^ 2 * h - B * t ^ 2 * hm) B
  · obtain ⟨t, ht⟩ : ∃ t : L, (y ^ 2 - A * z ^ 2) * t = 1 := ⟨_, mul_inv_cancel₀ hm⟩
    exact ⟨(A * x * z + s * y) * t, (x * y + s * z) * t, by
      linear_combination (-(B * (1 + (y ^ 2 - A * z ^ 2) * t))) * ht +
        (t ^ 2 * (y ^ 2 - A * z ^ 2)) * h⟩

/-- The norm group of every quadratic extension of `K` has index two. -/
structure IndexTwo (K : Type*) [Field K] : Prop where
  exists_not : ∀ c : K, ¬ IsSquare c → ∃ d : K, d ≠ 0 ∧ ¬ IsNorm c d
  mul_of_not : ∀ c d e : K, c ≠ 0 → d ≠ 0 → e ≠ 0 → ¬ IsNorm c d → ¬ IsNorm c e →
    IsNorm c (d * e)

/-- In a field where norm groups have index two, a ramified algebra `(a, b)` and a nonsquare
`f` admit `c` such that `(c, a f)` and `(a, b c)` split. -/
theorem IndexTwo.exists_mid (H : IndexTwo K) {a b f : K} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : ¬ IsNorm a b) (hf : ¬ IsSquare f) :
    ∃ c : K, c ≠ 0 ∧ IsNorm c (a * f) ∧ IsNorm a (b * c) := by
  have hf0 := ne_zero_of_not_isSquare hf
  obtain ⟨c, hc, hfc⟩ := H.exists_not f hf
  obtain ⟨d, hd, had, hfd⟩ : ∃ d : K, d ≠ 0 ∧ ¬ IsNorm a d ∧ ¬ IsNorm f d := by
    by_cases hac : IsNorm a c
    · by_cases hfb : IsNorm f b
      · exact ⟨c * b, mul_ne_zero hc hb, not_isNorm_mul hc hac hab,
          by rw [mul_comm]; exact not_isNorm_mul hb hfb hfc⟩
      · exact ⟨b, hb, hab, hfb⟩
    · exact ⟨c, hc, hac, hfc⟩
  exact ⟨d, hd, H.mul_of_not d a f hd ha hf0 (fun h => had (h.comm ha))
    (fun h => hfd (h.comm hf0)), H.mul_of_not a b d ha hb hd hab had⟩

end KernelCore.Embed
