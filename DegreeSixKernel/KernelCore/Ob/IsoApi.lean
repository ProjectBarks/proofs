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
public import DegreeSixKernel.KernelCore.Ob.ArApi
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Local structure of the quaternion algebra over a cubic subfield -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.Ob

open NumberField IsDedekindDomain DegreeSixKernel KernelCore KernelCore.MN KernelCore.AM KernelCore.Ap

noncomputable section
/-- `j` anticommutes with `s`. -/
def AntiS {Z : Setup} (I : Invol Z) (j : Z.D) : Prop := j * I.s = -(I.s * j)

/-- The quaternion algebra `(r, β)` over the cubic subfield `ψ(L)` inside `D`. -/
structure QDat {Z : Setup} (I : Invol Z) {L : Type} [Field L] [NumberField L] (f : Cub)
    (w : 𝓞 L) (ψ : L →ₐ[ℚ] Z.D) (j : Z.D) (β : Lˣ) : Prop where
  irr : Irreducible (f.poly ℚ)
  fld : IsField L f w
  cs : ∀ y, Commute (ψ y) I.s
  cj : ∀ y, Commute (ψ y) j
  anti : AntiS I j
  sq : j * j = ψ β

/-- **Contract.** The quaternion algebra `(r, β)` splits wherever `D` splits and is definite
at every real place. -/
structure IsoC : Prop where
  fin : ∀ (Z : Setup) (I : Invol Z) (hr : I.r ≠ 0) (L : Type) [Field L] [NumberField L]
    (f : Cub) (w : 𝓞 L) (ψ : L →ₐ[ℚ] Z.D) (j : Z.D) (β : Lˣ), QDat I f w ψ j β →
    ∀ v : Pl L, ¬ Z.Ram (v.under (𝓞 ℚ)) → 5 ≤ Place.prime (v.under (𝓞 ℚ)) →
      ¬ ((Place.prime (v.under (𝓞 ℚ)) : ℕ) : ℤ) ∣ I.r → hs v (rU L I.r hr) β = 1
  real : ∀ (Z : Setup) (I : Invol Z) (L : Type) [Field L] [NumberField L]
    (f : Cub) (w : 𝓞 L) (ψ : L →ₐ[ℚ] Z.D) (j : Z.D) (β : Lˣ), QDat I f w ψ j β →
    ∀ σ : L →+* ℝ, σ β < 0

end

end KernelCore.Ob
end
