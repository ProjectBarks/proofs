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

public import FunctionFieldKernel.Crit.Words.Pairs

/-!
# The test function of the equal-order tests

For an injective homomorphism `f : B →* H` with normal image and an event `E ⊆ B` of
proportion `θ`, the function `1_E - θ 1_B` on `H` takes values in `[-1, 1]`, majorizes
`1_E - θ`, and the span of its translates has no nonzero `B`-invariant vectors.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Words

open Finset

variable {B H : Type*} [Group B] [Fintype B] [Group H]

/-- The indicator of `E`, extended by zero along `f`. -/
noncomputable def extend (f : B →* H) (u : B → ℝ) (x : H) : ℝ :=
  open Classical in ∑ b, if f b = x then u b else 0

theorem extend_apply {f : B →* H} (hf : Function.Injective f) (u : B → ℝ) (b : B) :
    extend f u (f b) = u b := by
  classical
  simp [extend, hf.eq_iff]

theorem extend_of_notMem {f : B →* H} (u : B → ℝ) {x : H} (hx : x ∉ f.range) :
    extend f u x = 0 := by
  classical
  exact sum_eq_zero fun b _ => ite_eq_right fun h => hx ⟨b, h⟩

/-- `1_E - θ 1_B` on `H`. -/
noncomputable def testFn (f : B →* H) (E : B → Prop) [DecidablePred E] (θ : ℝ) : H → ℝ :=
  extend f fun b => (if E b then 1 else 0) - θ

variable {f : B →* H} {E : B → Prop} [DecidablePred E] {θ : ℝ}

theorem testFn_mem_Icc (hf : Function.Injective f) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (x : H) :
    -1 ≤ testFn f E θ x ∧ testFn f E θ x ≤ 1 := by
  by_cases hx : x ∈ f.range
  · obtain ⟨b, rfl⟩ := hx
    rw [testFn, extend_apply hf]
    split_ifs <;> constructor <;> linarith
  · rw [testFn, extend_of_notMem _ hx]; norm_num

theorem le_add_testFn (hf : Function.Injective f) (h0 : 0 ≤ θ) (x : H) :
    (open Classical in if x ∈ f '' {b | E b} then (1 : ℝ) else 0) ≤ θ + testFn f E θ x := by
  classical
  by_cases hx : x ∈ f.range
  · obtain ⟨b, rfl⟩ := hx
    rw [testFn, extend_apply hf]
    simp [hf.mem_set_image]
  · have : x ∉ f '' {b | E b} := fun ⟨b, _, h⟩ => hx ⟨b, h⟩
    rw [testFn, extend_of_notMem _ hx]
    simpa [this] using h0

theorem cosetZero_testFn (hf : Function.Injective f)
    (hθ : ∑ b, (if E b then (1 : ℝ) else 0) = θ * Fintype.card B) :
    CosetZero f (testFn f E θ) := by
  intro x
  by_cases hx : x ∈ f.range
  · obtain ⟨c, rfl⟩ := hx
    simp only [← map_mul, testFn, extend_apply hf]
    erw [Equiv.sum_comp (Equiv.mulLeft c) fun b => (if E b then (1 : ℝ) else 0) - θ]
    rw [sum_sub_distrib, hθ, sum_const, card_univ, nsmul_eq_mul]
    ring
  · refine sum_eq_zero fun b _ => extend_of_notMem _ fun h => hx ?_
    simpa using mul_mem h (inv_mem (f.mem_range.2 ⟨b, rfl⟩))

/-- The subspace of complex functions with zero sums on the cosets of `f(B)`. -/
def cosetZeroSub (f : B →* H) : Submodule ℂ (H → ℂ) where
  carrier := {φ | CosetZero f φ}
  add_mem' := CosetZero.add
  zero_mem' := fun _ => by simp
  smul_mem' c φ h x := by
    simp only [Pi.smul_apply, ← smul_sum, h x, smul_zero]

theorem CosetZero.ofReal {φ : H → ℝ} (h : CosetZero f φ) : CosetZero f fun x => (φ x : ℂ) :=
  fun x => by rw [← Complex.ofReal_sum, h x, Complex.ofReal_zero]

section Inner

variable {Φ J : Type*} [Group Φ] (K : Subgroup (J → MulAut Φ)) (hK : ∀ b : J → Φ, inner b ∈ K)

/-- Conjugation by an element of `K` on `Φ^J`. -/
def conjPerm (g : K) : (J → Φ) ≃ (J → Φ) := Equiv.piCongrRight fun i => (g.1 i).toEquiv

theorem innerIn_mul (g : K) (b : J → Φ) :
    innerIn K hK b * g = g * innerIn K hK ((conjPerm K g).symm b) := by
  apply Subtype.ext
  change inner b * g.1 = g.1 * inner _
  rw [mul_inner_eq]
  congr 2
  funext i
  simp [conjPerm]

theorem exists_innerIn_mul (g : K) (b : J → Φ) :
    ∃ c, g * innerIn K hK b = innerIn K hK c * g :=
  ⟨_, Subtype.ext (mul_inner_eq g.1 b)⟩

theorem innerIn_injective [IsSimpleGroup Φ] (hΦ : ∃ a b : Φ, a * b ≠ b * a) :
    Function.Injective (innerIn K hK) :=
  fun _ _ h => inner_injective hΦ (congrArg Subtype.val h)

end Inner

end Crit.Words
