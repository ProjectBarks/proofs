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
public import DegreeSixKernel.CountCover.Cl.Base
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Isotropic unimodular ternary forms -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CountCover.Cl

noncomputable section

open Matrix CountCover.Cl.BB

/-- Euclid's algorithm: a unimodular `2 × 2` matrix killing the second coordinate. -/
theorem eucl (n : ℕ) : ∀ x y : ℤ, x.natAbs + y.natAbs ≤ n →
    ∃ p q r s : ℤ, p * s - q * r = 1 ∧ r * x + s * y = 0 := by
  induction n with
  | zero =>
    intro x y h
    obtain rfl : x = 0 := by omega
    obtain rfl : y = 0 := by omega
    exact ⟨1, 0, 0, 1, by norm_num, by norm_num⟩
  | succ n ih =>
    intro x y h
    by_cases hy : y = 0
    · exact ⟨1, 0, 0, 1, by norm_num, by simp [hy]⟩
    by_cases hx : x = 0
    · exact ⟨0, 1, -1, 0, by norm_num, by simp [hx]⟩
    obtain ⟨t, ht⟩ : ∃ t : ℤ, (y.natAbs ≤ x.natAbs → (x - t * y).natAbs + y.natAbs ≤ n) ∧
        (x.natAbs < y.natAbs → x.natAbs + (y - t * x).natAbs ≤ n) := by
      by_cases h1 : (0 < x ↔ 0 < y)
      · refine ⟨1, ?_, ?_⟩ <;> intro <;> simp only [one_mul] <;> omega
      · refine ⟨-1, ?_, ?_⟩ <;> intro <;> simp only [neg_mul, one_mul] <;> omega
    by_cases hle : y.natAbs ≤ x.natAbs
    · obtain ⟨p, q, r, s, h1, h2⟩ := ih (x - t * y) y (ht.1 hle)
      exact ⟨p, q - t * p, r, s - t * r, by linear_combination h1, by linear_combination h2⟩
    · obtain ⟨p, q, r, s, h1, h2⟩ := ih x (y - t * x) (ht.2 (by omega))
      exact ⟨p - t * q, q, r - t * s, s, by linear_combination h1, by linear_combination h2⟩

theorem eucl' (x y : ℤ) : ∃ p q r s : ℤ, p * s - q * r = 1 ∧ r * x + s * y = 0 :=
  eucl _ x y le_rfl

/-- Every vector is moved to a multiple of the first basis vector. -/
theorem ex_axis (u v w : ℤ) : ∃ (g : G3) (c : ℤ), mm g *ᵥ ![u, v, w] = ![c, 0, 0] := by
  obtain ⟨p, q, r, s, h1, h2⟩ := eucl' u v
  obtain ⟨p', q', r', s', h1', h2'⟩ := eucl' (p * u + q * v) w
  refine ⟨mk !![p', 0, q'; 0, 1, 0; r', 0, s'] (by simp [det_fin_three]; linear_combination h1') *
    mk !![p, q, 0; r, s, 0; 0, 0, 1] (by simp [det_fin_three]; linear_combination h1),
    p' * (p * u + q * v) + q' * w, ?_⟩
  rw [mm_mul, ← mulVec_mulVec, mm_mk, mm_mk]
  have e : (!![p, q, 0; r, s, 0; 0, 0, 1] : M3 ℤ) *ᵥ ![u, v, w] = ![p * u + q * v, 0, w] := by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, h2]
  rw [e]
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, h2']

theorem mv_inv (g : G3) (v : Fin 3 → ℤ) : mm g⁻¹ *ᵥ (mm g *ᵥ v) = v := by
  rw [mulVec_mulVec, ← mm_mul, inv_mul_cancel]; exact one_mulVec v

theorem ex_iso0 {A : M3 ℤ} (hA : Unimod A) {v : Fin 3 → ℤ} (h0 : qf A v = 0) (hv : v ≠ 0) :
    ∃ (g : G3) (b c x y z : ℤ), pb (mm g) A = sm 0 b c x y z := by
  rw [vec3 v] at h0 hv
  obtain ⟨g, k, hk⟩ := ex_axis (v 0) (v 1) (v 2)
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply hv
    rw [← mv_inv g ![v 0, v 1, v 2], hk]
    have : (![0, 0, 0] : Fin 3 → ℤ) = 0 := by ext i; fin_cases i <;> rfl
    rw [this, mulVec_zero]
  obtain ⟨a, b, c, x, y, z, e⟩ := ex_sm (uni_pb g⁻¹ hA).1
  have : qf (pb (mm g⁻¹) A) ![k, 0, 0] = 0 := by rw [qf_pb, ← hk, mv_inv, h0]
  rw [e, qf_sm] at this
  obtain rfl : a = 0 := by
    have : a * k ^ 2 = 0 := by linear_combination this
    exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ hk0)
  exact ⟨_, b, c, x, y, z, e⟩

theorem ex_iso1 (b c x y z : ℤ) :
    ∃ (g : G3) (b' c' y' z' : ℤ), pb (mm g) (sm 0 b c x y z) = sm 0 b' c' 0 y' z' := by
  obtain ⟨p, q, r, s, h1, h2⟩ := eucl' y x
  -- column 2 = (0, q, p), column 1 = (0, s, r)
  refine ⟨mk !![1, 0, 0; 0, s, q; 0, r, p] (by simp [det_fin_three]; linear_combination h1),
    b * s ^ 2 + c * r ^ 2 + 2 * z * s * r, b * q ^ 2 + c * p ^ 2 + 2 * z * q * p,
    p * y + q * x, b * s * q + c * r * p + z * (s * p + r * q), ?_⟩
  ext i j; rw [pb_app]
  fin_cases i <;> fin_cases j <;> simp [sm, Fin.sum_univ_three] <;>
    first | ring1 | linear_combination h2

theorem shape1 {b c y z : ℤ} (h : (sm 0 b c 0 y z).det = 1) : (y = 1 ∨ y = -1) ∧ b = -1 := by
  rw [det_sm] at h
  have h' : (y * y) * (-b) = 1 := by linear_combination h
  have k2 : y * y = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h' with k | k
    · exact k
    · nlinarith [mul_self_nonneg y]
  rw [k2] at h'
  exact ⟨Int.eq_one_or_neg_one_of_mul_eq_one k2, by linarith⟩

theorem ex_flip {y : ℤ} (hy : y = 1 ∨ y = -1) (c z : ℤ) :
    ∃ g : G3, pb (mm g) (sm 0 (-1) c 0 y z) = sm 0 (-1) c 0 1 z := by
  refine ⟨mk !![1, 0, 0; 0, y, 0; 0, 0, y] (by
    rcases hy with rfl | rfl <;> simp [det_fin_three]), ?_⟩
  ext i j; rw [pb_app]
  rcases hy with rfl | rfl <;> fin_cases i <;> fin_cases j <;> simp [sm, Fin.sum_univ_three]

theorem ex_par (f g : ℤ) : ∃ t c : ℤ, 2 * c = t ^ 2 - 2 * f * t - g := by
  rcases Int.even_or_odd g with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨0, -m, by rw [hm]; ring⟩
  · exact ⟨1, -f - m, by rw [hm]; ring⟩

theorem ex_norm (c z : ℤ) : ∃ g : G3, pb (mm g) (sm 0 (-1) c 0 1 z) = std true := by
  obtain ⟨t, m, h⟩ := ex_par z c
  refine ⟨up (t - z) t m, ?_⟩
  rw [pb_up]
  change _ = sm 0 (-1) 0 0 1 0
  congr 1 <;> first | ring1 | linear_combination h

/-- An isotropic unimodular form is equivalent to `2xz - y²`. -/
theorem indef {A : M3 ℤ} (hA : Unimod A) {v : Fin 3 → ℤ} (h0 : qf A v = 0) (hv : v ≠ 0) :
    ∃ g : G3, pb (mm g) A = std true := by
  obtain ⟨g, b, c, x, y, z, e⟩ := ex_iso0 hA h0 hv
  obtain ⟨g₁, b₁, c₁, y₁, z₁, e₁⟩ := ex_iso1 b c x y z
  have hd := (uni_pb g₁ (uni_pb g hA)).2
  rw [e, e₁] at hd
  obtain ⟨hy, rfl⟩ := shape1 hd
  obtain ⟨g₂, e₂⟩ := ex_flip hy c₁ z₁
  obtain ⟨g₃, e₃⟩ := ex_norm c₁ z₁
  exact ⟨g * g₁ * g₂ * g₃, by rw [pb_mul, pb_mul, pb_mul, e, e₁, e₂, e₃]⟩

end

end CountCover.Cl
end
