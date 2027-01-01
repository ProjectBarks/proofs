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

public import FunctionFieldKernel.Iface.Arith

/-!
# Strong approximation and embedding
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace KernelCore

noncomputable section

/-- **Strong approximation**: `G(k)` is dense in `G(A_S)`. -/
def StrongApprox (Z : Setup) : Prop :=
  ∀ (T : Finset Z.Out) (g : ∀ v : Z.Out, Z.Gv v.1) (l : Z.Lev),
    ∃ x : Z.G, (∀ v ∈ T, Z.InKl v.1 l ((g v)⁻¹ * Z.toLoc v.1 x)) ∧
      ∀ v : Z.Out, v ∉ T → Z.InK v.1 0 (Z.toLoc v.1 x)

/-- **Embedding** of quadratic extensions into `D`. -/
def EmbedThm (Q : Alg) : Prop := ∀ F : Q.k, Embeddable Q F → ∃ r : Q.D, IsRoot Q F r

end

end KernelCore
