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
# Finite separable extensions of global function fields

`FFld.ofExt k L` makes a finite separable extension `L` of `k` a global function field whose
ring of integers is the integral closure of `F[T]`. `Compat k L` says that `OInt L` is the
integral closure of `OInt k` in `L`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace KernelCore

noncomputable section

variable (k L : Type) [Field k] [FFld k] [Field L] [Algebra k L]

/-- `OInt L` is the integral closure of `OInt k` in `L`. -/
def Compat [FFld L] : Prop :=
  ∀ x : L, IsIntegral (OInt k) x ↔ ∃ y : OInt L, (y : L) = x

/-- The class number of `L`. -/
def classNumber (L : Type) [Field L] [FFld L] : ℕ := Nat.card (ClassGroup (OInt L))

/-- A finite separable extension of a global function field. -/
@[instance_reducible]
def FFld.ofExt [FiniteDimensional k L] [Algebra.IsSeparable k L] : FFld L :=
  letI : Algebra (Fq k) L := Algebra.compHom L (algebraMap (Fq k) k)
  letI : Algebra (Polynomial (Fq k)) L := Algebra.compHom L (algebraMap (Polynomial (Fq k)) k)
  letI : Algebra (RatFunc (Fq k)) L := Algebra.compHom L (algebraMap (RatFunc (Fq k)) k)
  haveI : IsScalarTower (Fq k) k L := IsScalarTower.of_compHom _ _ _
  haveI : IsScalarTower (Polynomial (Fq k)) k L := IsScalarTower.of_compHom _ _ _
  haveI : IsScalarTower (RatFunc (Fq k)) k L := IsScalarTower.of_compHom _ _ _
  haveI : IsScalarTower (Fq k) (Polynomial (Fq k)) L := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply (Fq k) k L,
      IsScalarTower.algebraMap_apply (Polynomial (Fq k)) k L,
      ← IsScalarTower.algebraMap_apply (Fq k) (Polynomial (Fq k)) k]
  haveI : IsScalarTower (Polynomial (Fq k)) (RatFunc (Fq k)) L :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply (Polynomial (Fq k)) k L,
        IsScalarTower.algebraMap_apply (RatFunc (Fq k)) k L,
        ← IsScalarTower.algebraMap_apply (Polynomial (Fq k)) (RatFunc (Fq k)) k]
  haveI : FiniteDimensional (RatFunc (Fq k)) L := Module.Finite.trans k L
  haveI : Algebra.IsSeparable (RatFunc (Fq k)) L := Algebra.IsSeparable.trans _ k L
  haveI : Module.Finite (Polynomial (Fq k)) (FunctionField.ringOfIntegers (Fq k) L) :=
    inferInstance
  { Fq := Fq k
    odd := FFld.odd (k := k)
    mod4 := FFld.mod4 (k := k)
    O := FunctionField.ringOfIntegers (Fq k) L
    fq := Ring.HasFiniteQuotients.of_module_finite (Polynomial (Fq k)) _
    inf := Infinite.of_injective _ (FunctionField.ringOfIntegers.algebraMap_injective (Fq k) L) }

theorem FFld.compat_ofExt [FiniteDimensional k L] [Algebra.IsSeparable k L] :
    @Compat k L _ _ _ _ (FFld.ofExt k L) := by
  letI : Algebra (Polynomial (Fq k)) L := Algebra.compHom L (algebraMap (Polynomial (Fq k)) k)
  haveI : IsScalarTower (Polynomial (Fq k)) k L := IsScalarTower.of_compHom _ _ _
  haveI : IsScalarTower (Polynomial (Fq k)) (OInt k) L := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply (Polynomial (Fq k)) k L,
      IsScalarTower.algebraMap_apply (OInt k) k L,
      ← IsScalarTower.algebraMap_apply (Polynomial (Fq k)) (OInt k) k]
  intro x
  exact ⟨fun h => ⟨⟨x, isIntegral_trans (R := Polynomial (Fq k)) x h⟩, rfl⟩,
    fun ⟨y, hy⟩ => hy ▸ (y.2 : IsIntegral (Polynomial (Fq k)) y.1).tower_top⟩

/-- A quadratic extension in odd characteristic is separable. -/
theorem isSeparable_of_finrank_two (h : Module.finrank k L = 2) : Algebra.IsSeparable k L := by
  haveI : Module.Finite k L := Module.finite_of_finrank_eq_succ h
  rw [← Field.finSepDegree_eq_finrank_iff, h]
  have hd : Field.finSepDegree k L ∣ 2 := h ▸ Field.finSepDegree_dvd_finrank k L
  rcases (Nat.dvd_prime Nat.prime_two).1 hd with h1 | h2
  · exfalso
    have : IsPurelyInseparable k L := isPurelyInseparable_of_finSepDegree_eq_one h1
    obtain ⟨q, hq⟩ := ExpChar.exists k
    obtain ⟨n, hn⟩ := IsPurelyInseparable.finrank_eq_pow k L q
    rw [h] at hn
    have hq2 : q ∣ 2 := by
      rcases n with _ | n
      · simp at hn
      · exact hn ▸ dvd_pow_self q n.succ_ne_zero
    cases hq with
    | zero => simp at hn
    | prime hp =>
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hq2
      exact two_ne_zero' k (by exact_mod_cast CharP.cast_eq_zero k 2)
  · exact h2

end

end KernelCore
