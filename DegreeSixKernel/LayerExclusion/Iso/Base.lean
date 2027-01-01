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
public import DegreeSixKernel.KernelCore.Ob.IsoApi
public import DegreeSixKernel.CubicSupply.Ob.Base
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Shared facts for the local structure of `(r, β)`

Uses the cubic algebra of `CubicSupply.Ar` and `CubicSupply.Sup` and `CubicSupply.Ob.nrd_emb'`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.Iso

noncomputable section
open NumberField IsDedekindDomain WithZero DegreeSixKernel KernelCore KernelCore.MN KernelCore.AM KernelCore.Ob KernelCore.Ord CubicSupply.Ar CubicSupply.Sup Polynomial Module

variable {Z : Setup} {I : Invol Z} {L : Type} [Field L] [NumberField L] {f : Cub} {w : 𝓞 L}
  {ψ : L →ₐ[ℚ] Z.D} {j : Z.D} {β : Lˣ}

theorem cf_dat (Q : QDat I f w ψ j β) : Cf f L w := CubicSupply.Sup.cf_of Q.irr Q.fld

/-- The derivative of the cubic at its root. -/
def der (f : Cub) (w : 𝓞 L) : L := el (w : L) ((f.b : ℚ) : L) ((2 * -f.a : ℚ) : L) ((3 : ℚ) : L)

theorem der_ne (F : Cf f L w) : der f w ≠ 0 := fun h => by
  have := (el_indep F.nr F.rtL h).2.2
  norm_num at this

theorem map_der {K : Type} [Field K] [CharZero K] (σ : L →+* K) :
    σ (der f w) = 3 * σ w ^ 2 + 2 * ((-f.a : ℤ) : K) * σ w + f.b := by
  simp only [der, el, map_add, map_mul, map_pow, map_ratCast, map_intCast]; push_cast; ring

theorem der_map_ne {K : Type} [Field K] [CharZero K] (F : Cf f L w) (σ : L →+* K) :
    3 * σ w ^ 2 + 2 * ((-f.a : ℤ) : K) * σ w + f.b ≠ 0 := by
  rw [← map_der]; exact (map_ne_zero σ).2 (der_ne F)

theorem map_elQ {K : Type} [Field K] [CharZero K] (σ : L →+* K) (x : L) (i k l : ℚ) :
    σ (el x (i : L) k l) = el (σ x) (i : K) k l := by
  simp only [map_el, map_ratCast]

end

end LayerExclusion.Iso
end
