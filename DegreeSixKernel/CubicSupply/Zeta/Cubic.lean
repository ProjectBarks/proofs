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
public import DegreeSixKernel.CubicSupply.Zeta.Mertens
public import DegreeSixKernel.CubicSupply.Zeta.Rows
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Explicit algebra of the cubic X^3 + b X + c -/

set_option linter.all false

namespace CubicSupply.Zeta

open NumberField Module Finset Ideal Real

noncomputable section
section Ring

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The cubic `x³ + b x + c`. -/
def cub (b c x : R) : R := x ^ 3 + b * x + c

/-- Its discriminant. -/
def dsc3 (b c : R) : R := -4 * b ^ 3 - 27 * c ^ 2

/-- The element `i + j x + k x²`. -/
def el (x i j k : R) : R := i + j * x + k * x ^ 2

theorem map_cub (φ : R →+* S) (b c x : R) : φ (cub b c x) = cub (φ b) (φ c) (φ x) := by
  simp [cub]

theorem map_el (φ : R →+* S) (x i j k : R) : φ (el x i j k) = el (φ x) (φ i) (φ j) (φ k) := by
  simp [el]

theorem map_dsc3 (φ : R →+* S) (b c : R) : φ (dsc3 b c) = dsc3 (φ b) (φ c) := by
  simp [dsc3, map_ofNat]

variable {b c t s : R}

theorem cub_split (ht : cub b c t = 0) (hs : s ^ 2 + t * s + t ^ 2 + b = 0) (z : R) :
    cub b c z = (z - t) * (z - s) * (z - (-t - s)) := by
  unfold cub at *; linear_combination ht + (z - t) * hs

theorem dsc3_split (ht : cub b c t = 0) (hs : s ^ 2 + t * s + t ^ 2 + b = 0) :
    dsc3 b c = ((t - s) * (2 * t + s) * (t + 2 * s)) ^ 2 := by
  obtain rfl : b = -(s ^ 2 + t * s + t ^ 2) := by linear_combination hs
  obtain rfl : c = t * s * (t + s) := by unfold cub at ht; linear_combination ht
  unfold dsc3; ring

/-- The dual element for the coefficient of `x ^ l`, `l = 1, 2`. -/
def dual (l : Bool) (b c x : R) : R :=
  if l then el x (-4 * b ^ 2) (9 * c) (-6 * b) else el x (6 * b * c) (2 * b ^ 2) (9 * c)

theorem map_dual (φ : R →+* S) (l : Bool) (b c x : R) :
    φ (dual l b c x) = dual l (φ b) (φ c) (φ x) := by
  cases l <;> simp [dual, el, map_ofNat]

theorem trace_dual (ht : cub b c t = 0) (hs : s ^ 2 + t * s + t ^ 2 + b = 0) (l : Bool)
    (i j k : R) :
    el t i j k * dual l b c t + el s i j k * dual l b c s +
      el (-t - s) i j k * dual l b c (-t - s) = dsc3 b c * (if l then k else j) := by
  obtain rfl : b = -(s ^ 2 + t * s + t ^ 2) := by linear_combination hs
  obtain rfl : c = t * s * (t + s) := by unfold cub at ht; linear_combination ht
  cases l <;> simp only [dsc3, dual, el, Bool.false_eq_true, ↓reduceIte] <;> ring

end Ring

section Field

variable {F E : Type*} [Field F] [Field E] (φ : F →+* E) {b c : F} {t : E}

/-- Over a field in which the cubic has no root, `1, t, t²` are independent. -/
theorem el_eq_zero (hno : ∀ x, cub b c x ≠ 0) (ht : cub (φ b) (φ c) t = 0) {i j k : F}
    (h : el t (φ i) (φ j) (φ k) = 0) : i = 0 ∧ j = 0 ∧ k = 0 := by
  have lin : ∀ i j : F, φ i + φ j * t = 0 → i = 0 ∧ j = 0 := fun i j h => by
    by_cases hj : j = 0
    · subst hj; simpa using h
    · refine absurd ?_ (hno (-i / j))
      have hj' : φ j ≠ 0 := (map_ne_zero φ).2 hj
      have e : φ (-i / j) = t := by rw [map_div₀, map_neg, div_eq_iff hj']; linear_combination -h
      apply φ.injective
      rw [map_cub, e, ht, map_zero]
  by_cases hk : k = 0
  · subst hk
    obtain ⟨h1, h2⟩ := lin i j (by simpa [el] using h)
    exact ⟨h1, h2, rfl⟩
  exfalso
  have hk' : φ k ≠ 0 := (map_ne_zero φ).2 hk
  obtain ⟨i, j, h⟩ : ∃ i j : F, φ i + φ j * t + t ^ 2 = 0 := ⟨i / k, j / k, by
    unfold el at h; rw [map_div₀, map_div₀]; field_simp; linear_combination h⟩
  obtain ⟨h1, h2⟩ := lin (c + i * j) (b - i + j ^ 2) (by
    simp only [map_add, map_sub, map_mul, map_pow]; unfold cub at ht
    linear_combination ht - (t - φ j) * h)
  exact hno j (by unfold cub; linear_combination h1 + j * h2)

theorem cub_cases {b c t s z : E} (ht : cub b c t = 0) (hs : s ^ 2 + t * s + t ^ 2 + b = 0)
    (hz : cub b c z = 0) : z = t ∨ z = s ∨ z = -t - s := by
  rw [cub_split ht hs] at hz
  simpa [sub_eq_zero, or_assoc] using hz

/-- A cubic without roots has nonzero discriminant. -/
theorem dsc3_ne_zero [CharZero F] (hno : ∀ x, cub b c x ≠ 0) : dsc3 b c ≠ 0 := by
  intro hd
  unfold dsc3 at hd
  by_cases hb : b = 0
  · subst hb
    exact hno 0 (by simpa [cub] using hd)
  · apply hno (-3 * c / (2 * b))
    have e : cub b c (-3 * c / (2 * b)) * (2 * b) ^ 3 = c * (-4 * b ^ 3 - 27 * c ^ 2) := by
      unfold cub; field_simp; ring
    rw [hd, mul_zero] at e
    exact (mul_eq_zero.1 e).resolve_right (pow_ne_zero _ (mul_ne_zero two_ne_zero hb))

/-- Distinctness of the roots. -/
theorem roots_ne {b c t s : E} (ht : cub b c t = 0) (hs : s ^ 2 + t * s + t ^ 2 + b = 0)
    (hd : dsc3 b c ≠ 0) : t ≠ s ∧ t ≠ -t - s ∧ s ≠ -t - s := by
  rw [dsc3_split ht hs] at hd
  refine ⟨?_, ?_, ?_⟩ <;> rintro h <;> apply hd
  · rw [h]; ring
  · rw [show 2 * t + s = 0 by linear_combination h]; ring
  · rw [show t + 2 * s = 0 by linear_combination h]; ring

end Field

/-- The polynomial `X³ + b X + c`. -/
def cubP {R : Type*} [CommRing R] (b c : R) : Polynomial R :=
  Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X + Polynomial.C c

theorem cubP_monic {R : Type*} [CommRing R] (b c : R) : (cubP b c).Monic := by
  unfold cubP; monicity!

theorem cubP_natDegree {R : Type*} [CommRing R] [Nontrivial R] (b c : R) :
    (cubP b c).natDegree = 3 := by
  unfold cubP; compute_degree!

theorem aeval_cubP {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (b c : R) (x : S) :
    Polynomial.aeval x (cubP b c) = cub (algebraMap R S b) (algebraMap R S c) x := by
  simp [cubP, cub]

theorem aeval_cubP_int {S : Type*} [CommRing S] [Algebra ℚ S] (b c : ℤ) (x : S) :
    Polynomial.aeval x (cubP (b : ℚ) c) = cub (b : S) c x := by
  simp [cubP, cub]

end

end CubicSupply.Zeta
end
