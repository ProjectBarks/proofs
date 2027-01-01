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

public import TernaryKernel.Quaternion.Embed.Global
public import TernaryKernel.Quaternion.Base

/-!
# The embedding theorem in the shared vocabulary
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Full.Embed

open NumberField InfinitePlace

theorem ne_zero_left_of_aniso {K : Type} [Field K] {a b : K} (h : Aniso a b) : a ≠ 0 := by
  rintro rfl
  have := congrArg QuaternionAlgebra.imI (h ⟨0, 1, 0, 0⟩ (by simp [nrd]))
  simp at this

theorem ne_zero_right_of_aniso {K : Type} [Field K] {a b : K} (h : Aniso a b) : b ≠ 0 := by
  rintro rfl
  have := congrArg QuaternionAlgebra.imJ (h ⟨0, 0, 1, 0⟩ (by simp [nrd]))
  simp at this

/-- An isotropic reduced norm gives a solution of `b = x² - a y²`. -/
theorem isNorm_of_not_aniso {K : Type} [Field K] [CharZero K] {a b : K} (ha : a ≠ 0)
    (h : ¬ Aniso a b) : IsNorm a b := by
  by_cases hsq : IsSquare a
  · exact isNorm_of_isSquare ha hsq b
  obtain ⟨⟨r, x, y, z⟩, h0, hne⟩ : ∃ q : Quat a b, nrd q = 0 ∧ q ≠ 0 := by
    simpa [Aniso] using h
  simp only [nrd] at h0
  by_cases hn : y ^ 2 - a * z ^ 2 = 0
  · obtain ⟨rfl, rfl⟩ := sq_sub_mul_sq_eq_zero hsq hn
    obtain ⟨rfl, rfl⟩ := sq_sub_mul_sq_eq_zero (x := r) (y := x) hsq (by linear_combination h0)
    exact absurd rfl hne
  · obtain ⟨t, ht⟩ : ∃ t : K, (y ^ 2 - a * z ^ 2) * t = 1 := ⟨_, mul_inv_cancel₀ hn⟩
    exact ⟨(r * y - a * x * z) * t, (x * y - r * z) * t, by
      linear_combination (-(b * (1 + (y ^ 2 - a * z ^ 2) * t))) * ht -
        (t ^ 2 * (y ^ 2 - a * z ^ 2)) * h0⟩

/-- If `f` is a nonsquare at every place of `Ram` and negative at every place of `Om`, then
`f` is the square of a pure element of `D`. -/
theorem rep_alg (Q : Alg) {f : Q.k} (hf : ¬ IsSquare f)
    (hfin : ∀ v : Place Q.k, Q.Ram v → ¬ IsSquare (algebraMap Q.k (Kv v) f))
    (hinf : ∀ w : InfinitePlace Q.k, Q.Om w → (w.embedding f).re < 0) : Rep Q.a Q.b f := by
  have ha := ne_zero_left_of_aniso Q.aniso
  have hb := ne_zero_right_of_aniso Q.aniso
  refine rep_of_forall_place ha hb hf (fun v hv => hfin v ?_) (fun w hw h1 h2 => ?_)
  · by_contra hram
    have : CharZero (Kv v) :=
      charZero_of_injective_algebraMap (algebraMap Q.k (Kv v)).injective
    exact hv (isNorm_of_not_aniso ((map_ne_zero _).2 ha) hram)
  · exact hinf w ⟨hw, h1, h2⟩

end Full.Embed
