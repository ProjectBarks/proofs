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

public import TernaryKernel.Core.Pre
public import TernaryKernel.Core.Defs

/-! # The abelian semilocal statement, given the simplicity of local groups -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace CoreLib

open TernaryKernel

/-- `SemiAb`, given `LocSimple`. -/
def SemiAbL : Prop := ∀ Z : Setup, OrderApi Z → StrongApprox Z → LocSimple Z → SemiAb Z

/-- The first column `g e₀`. -/
def col0 {R : Type} (g : M3 R) : Fin 3 → R := fun i => g i 0

/-- The hermitian form `⟨1, b₁, b₂⟩`. -/
def hf (Z : Setup) (x y : Fin 3 → Z.K) : Z.K :=
  x 0 * cjQ (y 0) + (Z.b₁ : Z.K) * (x 1 * cjQ (y 1)) + (Z.b₂ : Z.K) * (x 2 * cjQ (y 2))

end CoreLib
