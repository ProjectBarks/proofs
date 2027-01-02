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

public import ThinPart.Quaternion.Embed.Forms

@[expose] public section

set_option linter.all false

/-!
# From coordinates to Mathlib's quaternion and quadratic algebras
-/

set_option autoImplicit false

namespace GapTheory.QF.Embed

open scoped Quaternion

variable {K : Type*} [Field K]

/-- A represented value is the square of an element of `ℍ[K, a, b]`. -/
theorem Rep.exists_quaternion {a b f : K} (h : Rep a b f) :
    ∃ q : ℍ[K, a, b], q.re = 0 ∧ q * q = algebraMap K _ f := by
  obtain ⟨x, y, z, rfl⟩ := h
  refine ⟨⟨0, x, y, z⟩, rfl, ?_⟩
  rw [QuaternionAlgebra.algebraMap_eq]
  ext <;> simp <;> ring

/-- If `(a, b)` splits over `K(√f)`, then `f` is represented over `K`. -/
theorem rep_of_isNorm_quadraticAlgebra [CharZero K] {a b f : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : IsNorm (algebraMap K (QuadraticAlgebra K f 0) a)
      (algebraMap K (QuadraticAlgebra K f 0) b)) : Rep a b f := by
  obtain ⟨⟨u₀, u₁⟩, ⟨w₀, w₁⟩, h⟩ := h
  simp only [sq, QuadraticAlgebra.ext_iff, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.algebraMap_im] at h
  obtain ⟨h0, h1⟩ := h
  exact rep_of_coords (u₀ := u₀) (u₁ := u₁) (w₀ := w₀) (w₁ := w₁) ha hb
    (by linear_combination h0) (by linear_combination (-1 / 2 : K) * h1)

end GapTheory.QF.Embed
