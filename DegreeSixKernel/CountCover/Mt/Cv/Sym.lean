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
/-! # Bimultiplicative Steinberg symbols with values in `ZMod n` -/

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSectionVars false

noncomputable section

namespace CountCover.Mt

variable {F : Type} [Field F] {n : ℕ}

/-- A bimultiplicative Steinberg symbol. -/
structure Sym (c : Fˣ → Fˣ → ZMod n) : Prop where
  mul_left : ∀ s s' t, c (s * s') t = c s t + c s' t
  mul_right : ∀ s t t', c s (t * t') = c s t + c s t'
  neg : ∀ s, c s (-s) = 0
  st : ∀ s t : Fˣ, (t : F) = 1 - s → c s t = 0

namespace Sym

variable {c : Fˣ → Fˣ → ZMod n} (S : Sym c)
include S

/-- `c s` as a homomorphism. -/
def homR (s : Fˣ) : Fˣ →* Multiplicative (ZMod n) :=
  MonoidHom.mk' (fun t => Multiplicative.ofAdd (c s t)) (S.mul_right s)

/-- `c · t` as a homomorphism. -/
def homL (t : Fˣ) : Fˣ →* Multiplicative (ZMod n) :=
  MonoidHom.mk' (fun s => Multiplicative.ofAdd (c s t)) fun s s' => S.mul_left s s' t

theorem one_right (s : Fˣ) : c s 1 = 0 := congrArg Multiplicative.toAdd (map_one (S.homR s))
theorem one_left (t : Fˣ) : c 1 t = 0 := congrArg Multiplicative.toAdd (map_one (S.homL t))
theorem inv_right (s t : Fˣ) : c s t⁻¹ = -c s t :=
  congrArg Multiplicative.toAdd (map_inv (S.homR s) t)
theorem inv_left (s t : Fˣ) : c s⁻¹ t = -c s t :=
  congrArg Multiplicative.toAdd (map_inv (S.homL t) s)
theorem div_right (s t t' : Fˣ) : c s (t / t') = c s t - c s t' := by
  rw [div_eq_mul_inv, S.mul_right, S.inv_right, sub_eq_add_neg]
theorem div_left (s s' t : Fˣ) : c (s / s') t = c s t - c s' t := by
  rw [div_eq_mul_inv, S.mul_left, S.inv_left, sub_eq_add_neg]

theorem zpow_right (s t : Fˣ) (k : ℤ) : c s (t ^ k) = k * c s t := by
  have := congrArg Multiplicative.toAdd (map_zpow (S.homR s) t k)
  rwa [toAdd_zpow, zsmul_eq_mul] at this

theorem zpow_left (s t : Fˣ) (k : ℤ) : c (s ^ k) t = k * c s t := by
  have := congrArg Multiplicative.toAdd (map_zpow (S.homL t) s k)
  rwa [toAdd_zpow, zsmul_eq_mul] at this

theorem pow_right (s t : Fˣ) (k : ℕ) : c s (t ^ k) = k * c s t := by
  rw [← zpow_natCast, S.zpow_right, Int.cast_natCast]

theorem pow_left (s t : Fˣ) (k : ℕ) : c (s ^ k) t = k * c s t := by
  rw [← zpow_natCast, S.zpow_left, Int.cast_natCast]

theorem prod_right {ι : Type*} (I : Finset ι) (s : Fˣ) (t : ι → Fˣ) :
    c s (∏ i ∈ I, t i) = ∑ i ∈ I, c s (t i) := by
  have := congrArg Multiplicative.toAdd (map_prod (S.homR s) t I)
  rwa [toAdd_prod] at this

theorem skew (s t : Fˣ) : c t s = -c s t := by
  have := S.neg (s * t)
  rw [← neg_mul, S.mul_left, S.mul_right, S.mul_right, S.neg, ← neg_one_mul, S.mul_right t] at this
  have h2 := S.neg t
  rw [← neg_one_mul, S.mul_right] at h2
  linear_combination this - h2

theorem self_eq (s : Fˣ) : c s s = c s (-1) := by
  have := S.neg s
  rw [← neg_one_mul, S.mul_right] at this
  have h2 : c s (-1) + c s (-1) = 0 := by rw [← S.mul_right]; simp [S.one_right]
  linear_combination this - h2

end Sym

end CountCover.Mt

end
end
