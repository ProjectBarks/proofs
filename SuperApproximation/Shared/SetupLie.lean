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

public import SuperApproximation.Algebraic.LieQ

/-!
# The adjoint model with an explicit identification of Lie algebras
-/

@[expose] public section

set_option linter.all false

namespace Shared

open SuperApproximation

/-- `SetupC` with an explicit identification of `M.𝔤` with the Lie algebra of the group and of
`M.ρ` with its adjoint action. -/
def SetupLieC : Prop :=
  ∀ (q₀ d : ℕ) (Ω : Finset (GL (Fin d) ℚ)), Valid q₀ Ω → Infinite (gen Ω) →
    IsSemisimple (G0 Ω) →
    ∃ Ω' : Finset (GL (Fin d) ℚ), Valid q₀ Ω' ∧ FinIdx Ω' Ω ∧
      ∃ (M : Model q₀ d Ω') (c B : ℕ) (J : ℕ → Subgroup (gen Ω')), Linked M c B J ∧
        ∃ ι : QMat d →ₗ[ℚ] QVec M.𝔤.D, (∀ y, ∃ x ∈ ModelSetup.lieQ (gen Ω'), ι x = y) ∧
          ∀ x ∈ ModelSetup.lieQ (gen Ω'), (ι x = 0 → x = 0) ∧
            (∀ y ∈ ModelSetup.lieQ (gen Ω'), ι (x * y - y * x) = (M.𝔤.ad (ι x)).mulVec (ι y)) ∧
            ∀ g : gen Ω', ι (ModelSetup.AdQ g x) = (glMat (M.ρ g)).mulVec (ι x)

end Shared
