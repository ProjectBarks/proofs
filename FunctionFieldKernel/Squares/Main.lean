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

public import FunctionFieldKernel.Squares.Api
public import FunctionFieldKernel.Contracts

/-!
# Section 3: fixed places, the Selmer group, `Det` and Lemma 5
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace SquareClasses

open KernelCore

theorem squares : KernelCore.Contract.Squares := fun _ hZ hR _ hC δ => by
  obtain ⟨B, hB⟩ := exists_fixed hZ hR δ
  exact ⟨B, hB, api B hZ hC⟩

end SquareClasses
