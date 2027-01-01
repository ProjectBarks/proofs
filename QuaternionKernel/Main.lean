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

public import QuaternionKernel.Final.Main
public import QuaternionKernel.Final.Infinite
public import QuaternionKernel.Inputs.Assemble
public import QuaternionKernel.Kummer.Main
public import QuaternionKernel.Tori.Ray
public import QuaternionKernel.Tori.Main
public import QuaternionKernel.Semilocal.Main
public import QuaternionKernel.TameCover.Main
public import QuaternionKernel.Metaplectic.Main
public import QuaternionKernel.Metaplectic.Margulis
public import QuaternionKernel.Metaplectic.Semi
public import QuaternionKernel.Centrality.Main

/-!
# The congruence subgroup property for `SL₁(D)`, with Lemmas 3 and 6 proved
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

/-- **Theorem 1.** -/
theorem Inputs.conclusion : QuaternionKernel.Conclusion :=
  Inputs.Asm.conclusion fun Z hB =>
    ⟨Metaplectic.main Z hB (Semilocal.main Z hB) (TameCover.main Z hB)
        (TameCover.recip Inputs.kummerPair Z.k),
      Centrality.main Z hB
        (Metaplectic.full (Centrality.core Metaplectic.margulis) Z hB (Semilocal.main Z hB))
        (Inputs.torusApprox Inputs.rayBound Z hB)⟩
