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

public import CubicKernel.Base
public import CubicKernel.Interface
public import CubicKernel.Zeta.Bound

@[expose] public section

/-! # Lower bound for class number times regulator of non-Galois cubic fields

The determinant method bounds the mass of inert primes; the remaining primes give primes of
degree one, whose mass forces a large residue of the Dedekind zeta function. -/

namespace CubicKernel.Arith

open NumberField

theorem classes : CubicKernel.Core.Contract.Classes := by
  obtain ⟨c, hc, h⟩ := Zeta.bound
  refine ⟨c, 1, hc, fun L _ _ h3 _ hG => ?_⟩
  have hs := sign_discr L
  rw [IsTotallyReal.nrComplexPlaces_eq_zero L, pow_zero, Int.sign_eq_one_iff_pos] at hs
  have := h L h3 hG
  rwa [Zeta.dsc, abs_of_pos (by exact_mod_cast hs), ← pow_one (Real.log _)] at this

end CubicKernel.Arith
