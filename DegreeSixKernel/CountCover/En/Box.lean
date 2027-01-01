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
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Roots of the cubics in the box (Lemma 7)

For `f = z³ - A z² + B z - C` with coefficients in the box of Section 5 and `H ≥ 1000`,
`f = (z - w) ((z - α)² + β²)` with `1 + w ∈ [0.47, 0.53]` and `|α + β i - (1 + i) H| < H / 10`. -/

set_option autoImplicit false

namespace CountCover.En.Box

/-- The cubic `z³ - A z² + B z - C`. -/
def cub {R : Type*} [CommRing R] (A B C z : R) : R := z ^ 3 - A * z ^ 2 + B * z - C

/-- The discriminant of `z³ - A z² + B z - C`. -/
def disc {R : Type*} [CommRing R] (A B C : R) : R :=
  18 * A * B * C - 4 * A ^ 3 * C + A ^ 2 * B ^ 2 - 4 * B ^ 3 - 27 * C ^ 2

/-- The box `Bx_X` with `H = X²`. -/
def InBox (H A B C : ℝ) : Prop :=
  |A / (2 * H) - 1| ≤ 1 / 50 ∧ |B / (2 * H ^ 2) - 1| ≤ 1 / 50 ∧ |C / H ^ 2 + 1| ≤ 1 / 50

/-- The same box in multiplied-out form. -/
structure Bds (H A B C : ℝ) : Prop where
  hH : 1000 ≤ H
  a1 : 196 / 100 * H ≤ A
  a2 : A ≤ 204 / 100 * H
  b1 : 196 / 100 * H ^ 2 ≤ B
  b2 : B ≤ 204 / 100 * H ^ 2
  c1 : -(102 / 100) * H ^ 2 ≤ C
  c2 : C ≤ -(98 / 100) * H ^ 2

theorem InBox.bds {H A B C : ℝ} (hH : 1000 ≤ H) (h : InBox H A B C) : Bds H A B C := by
  obtain ⟨hA, hB, hC⟩ := h
  rw [abs_le] at hA hB hC
  have h0 : 0 < H := by linarith
  have hA' : 0 < 2 * H := by positivity
  have hB' : 0 < 2 * H ^ 2 := by positivity
  have hC' : 0 < H ^ 2 := by positivity
  have a1 : 98 / 100 * (2 * H) ≤ A := (le_div_iff₀ hA').1 (by linarith)
  have a2 : A ≤ 102 / 100 * (2 * H) := (div_le_iff₀ hA').1 (by linarith)
  have b1 : 98 / 100 * (2 * H ^ 2) ≤ B := (le_div_iff₀ hB').1 (by linarith)
  have b2 : B ≤ 102 / 100 * (2 * H ^ 2) := (div_le_iff₀ hB').1 (by linarith)
  have c1 : -(102 / 100) * H ^ 2 ≤ C := (le_div_iff₀ hC').1 (by linarith)
  have c2 : C ≤ -(98 / 100) * H ^ 2 := (div_le_iff₀ hC').1 (by linarith)
  exact ⟨hH, by linarith, by linarith, by linarith, by linarith, c1, c2⟩

variable {H A B C w α β : ℝ}

/-- `N(1 + w) = 1 + A + B + C` lies in `[0.9 H², 1.1 H²]`. -/
theorem Bds.nh (h : Bds H A B C) :
    9 / 10 * H ^ 2 ≤ 1 + A + B + C ∧ 1 + A + B + C ≤ 11 / 10 * H ^ 2 := by
  obtain ⟨hH, a1, a2, b1, b2, c1, c2⟩ := h
  constructor <;> nlinarith

theorem Bds.exists_real_root (h : Bds H A B C) :
    ∃ w : ℝ, -(53 / 100) ≤ w ∧ w ≤ -(47 / 100) ∧ cub A B C w = 0 := by
  obtain ⟨hH, a1, a2, b1, b2, c1, c2⟩ := h
  have h1 : cub A B C (-(53 / 100)) ≤ 0 := by unfold cub; nlinarith
  have h2 : 0 ≤ cub A B C (-(47 / 100)) := by unfold cub; nlinarith
  have hc : ContinuousOn (cub A B C) (Set.Icc (-(53 / 100)) (-(47 / 100))) := by
    unfold cub; fun_prop
  obtain ⟨w, hw, e⟩ := intermediate_value_Icc (by norm_num) hc ⟨h1, h2⟩
  exact ⟨w, hw.1, hw.2, e⟩

/-- Factorization of the cubic over any commutative ring containing the roots' data. -/
theorem cub_eq_factor {R : Type*} [CommRing R] {A B C w α β : R} (hA : A = w + 2 * α)
    (hB : B = α ^ 2 + β ^ 2 + 2 * α * w) (hC : C = w * (α ^ 2 + β ^ 2)) (z : R) :
    cub A B C z = (z - w) * ((z - α) ^ 2 + β ^ 2) := by
  subst hA hB hC; unfold cub; ring

theorem disc_eq_factor {R : Type*} [CommRing R] {A B C w α β : R} (hA : A = w + 2 * α)
    (hB : B = α ^ 2 + β ^ 2 + 2 * α * w) (hC : C = w * (α ^ 2 + β ^ 2)) :
    disc A B C = -(4 * β ^ 2 * ((w - α) ^ 2 + β ^ 2) ^ 2) := by
  subst hA hB hC; unfold disc; ring

/-- Real coordinates of the roots of a cubic in the box. -/
structure Roots (H A B C w α β : ℝ) : Prop where
  hA : A = w + 2 * α
  hB : B = α ^ 2 + β ^ 2 + 2 * α * w
  hC : C = w * (α ^ 2 + β ^ 2)
  w1 : -(53 / 100) ≤ w
  w2 : w ≤ -(47 / 100)
  a1 : 98 / 100 * H ≤ α
  a2 : α ≤ 1021 / 1000 * H
  b1 : 95 / 100 * H ≤ β
  b2 : β ≤ 105 / 100 * H

theorem Bds.exists_roots (h : Bds H A B C) : ∃ w α β : ℝ, Roots H A B C w α β := by
  obtain ⟨w, w1, w2, hw⟩ := h.exists_real_root
  obtain ⟨hH, a1, a2, b1, b2, c1, c2⟩ := h
  obtain ⟨α, hα⟩ : ∃ α : ℝ, A = w + 2 * α := ⟨(A - w) / 2, by ring⟩
  have α1 : 98 / 100 * H ≤ α := by linarith
  have α2 : α ≤ 1021 / 1000 * H := by linarith
  have α0 : 0 ≤ α := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, B = α ^ 2 + q + 2 * α * w := ⟨B - α ^ 2 - 2 * α * w, by ring⟩
  have s1 : (98 / 100 * H) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (by linarith) α1 2
  have s2 : α ^ 2 ≤ (1021 / 1000 * H) ^ 2 := pow_le_pow_left₀ α0 α2 2
  have t1 : 0 ≤ -(2 * α * w) := by nlinarith
  have t2 : -(2 * α * w) ≤ 11 / 10000 * H ^ 2 := by nlinarith
  have q1 : (95 / 100 * H) ^ 2 ≤ q := by nlinarith
  have q2 : q ≤ (105 / 100 * H) ^ 2 := by nlinarith
  have q0 : 0 ≤ q := le_trans (sq_nonneg _) q1
  have hβ : √q ^ 2 = q := Real.sq_sqrt q0
  refine ⟨w, α, √q, hα, by rw [hβ, hq], ?_, w1, w2, α1, α2, ?_, ?_⟩
  · rw [hβ]; unfold cub at hw; subst hα hq; linear_combination -hw
  · exact (Real.le_sqrt (by linarith) q0).2 q1
  · exact (Real.sqrt_le_left (by linarith)).2 q2

theorem Roots.beta_pos (hH : 1000 ≤ H) (h : Roots H A B C w α β) : 0 < β := by
  linarith [h.b1]

/-- The complex root lies within `H / 10` of `(1 + i) H`. -/
theorem Roots.dist_sq (hH : 1000 ≤ H) (h : Roots H A B C w α β) :
    (α - H) ^ 2 + (β - H) ^ 2 < (H / 10) ^ 2 := by
  have h1 : (α - H) ^ 2 ≤ (3 / 100 * H) ^ 2 :=
    sq_le_sq' (by linarith [h.a1]) (by linarith [h.a2])
  have h2 : (β - H) ^ 2 ≤ (5 / 100 * H) ^ 2 :=
    sq_le_sq' (by linarith [h.b1]) (by linarith [h.b2])
  nlinarith

/-- The discriminant is negative and comparable to `H⁶`. -/
theorem Roots.disc_bds (hH : 1000 ≤ H) (h : Roots H A B C w α β) :
    -(32 * H ^ 6) ≤ disc A B C ∧ disc A B C ≤ -(8 * H ^ 6) := by
  rw [disc_eq_factor h.hA h.hB h.hC]
  have h0 : 0 ≤ H := by linarith
  have b1 : (95 / 100 * H) ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ (by linarith) h.b1 2
  have b2 : β ^ 2 ≤ (105 / 100 * H) ^ 2 := pow_le_pow_left₀ (by linarith [h.b1]) h.b2 2
  have d1 : (98 / 100 * H) ^ 2 ≤ (w - α) ^ 2 := by
    rw [← neg_sq (w - α), neg_sub]
    exact pow_le_pow_left₀ (by linarith) (by linarith [h.a1, h.w2]) 2
  have d2 : (w - α) ^ 2 ≤ (1022 / 1000 * H) ^ 2 := by
    rw [← neg_sq (w - α), neg_sub]
    exact pow_le_pow_left₀ (by linarith [h.a1, h.w2]) (by linarith [h.a2, h.w1]) 2
  have e1 : (18 / 10 * H ^ 2) ^ 2 ≤ ((w - α) ^ 2 + β ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have e2 : ((w - α) ^ 2 + β ^ 2) ^ 2 ≤ (22 / 10 * H ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have f1 := mul_le_mul b1 e1 (by positivity) (by positivity)
  have f2 := mul_le_mul b2 e2 (by positivity) (by positivity)
  have h6 : 0 ≤ H ^ 6 := by positivity
  constructor <;> nlinarith

theorem Roots.eq_of_real (hH : 1000 ≤ H) (h : Roots H A B C w α β) {z : ℝ}
    (hz : cub A B C z = 0) : z = w := by
  rw [cub_eq_factor h.hA h.hB h.hC] at hz
  have := h.beta_pos hH
  rcases mul_eq_zero.1 hz with e | e
  · linarith
  · exfalso; nlinarith [sq_nonneg (z - α)]

theorem cub_ofReal (A B C z : ℝ) : cub (A : ℂ) B C z = ((cub A B C z : ℝ) : ℂ) := by
  unfold cub; push_cast; ring

/-- The complex roots. -/
theorem Roots.cub_complex (h : Roots H A B C w α β) (z : ℂ) :
    cub (A : ℂ) B C z = (z - w) * (z - ⟨α, β⟩) * (z - ⟨α, -β⟩) := by
  have e1 : (A : ℂ) = w + 2 * α := by rw [h.hA]; push_cast; ring
  have e2 : (B : ℂ) = α ^ 2 + β ^ 2 + 2 * α * w := by rw [h.hB]; push_cast; ring
  have e3 : (C : ℂ) = w * (α ^ 2 + β ^ 2) := by rw [h.hC]; push_cast; ring
  rw [cub_eq_factor e1 e2 e3, mul_assoc]
  congr 1
  apply Complex.ext <;> simp [sq] <;> ring

theorem Roots.norm_sub_lt (hH : 1000 ≤ H) (h : Roots H A B C w α β) :
    ‖(⟨α, β⟩ : ℂ) - (1 + Complex.I) * H‖ < H / 10 := by
  have := h.dist_sq hH
  rw [← sq_lt_sq₀ (norm_nonneg _) (by linarith), Complex.sq_norm, Complex.normSq_apply]
  simpa [sq] using this

/-- **Lemma 7.** -/
theorem lemma7 (hH : 1000 ≤ H) (h : InBox H A B C) :
    ∃ (w : ℝ) (z : ℂ), 47 / 100 ≤ 1 + w ∧ 1 + w ≤ 53 / 100 ∧ 0 < z.im ∧
      ‖z - (1 + Complex.I) * H‖ < H / 10 ∧
      (∀ x : ℂ, cub (A : ℂ) B C x = (x - w) * (x - z) * (x - starRingEnd ℂ z)) ∧
      9 / 10 * H ^ 2 ≤ 1 + A + B + C ∧ 1 + A + B + C ≤ 11 / 10 * H ^ 2 ∧
      -(32 * H ^ 6) ≤ disc A B C ∧ disc A B C ≤ -(8 * H ^ 6) := by
  have hb := h.bds hH
  obtain ⟨w, α, β, r⟩ := hb.exists_roots
  refine ⟨w, ⟨α, β⟩, by linarith [r.w1], by linarith [r.w2], r.beta_pos hH, r.norm_sub_lt hH,
    fun x => ?_, hb.nh.1, hb.nh.2, r.disc_bds hH⟩
  rw [r.cub_complex]; rfl

end CountCover.En.Box
end
