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

public import FunctionFieldKernel.Algebra.Api
public import FunctionFieldKernel.Algebra.Present
public import FunctionFieldKernel.Contracts

/-!
# The contract of `algebra`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace KernelCore.Algebra

theorem presentation : Presentation := fun k _ _ B _ _ _ h4 =>
  have : FiniteDimensional k B := Module.finite_of_finrank_pos (by omega)
  exists_presentation h4

theorem algebra : KernelCore.Contract.Algebra :=
  ⟨presentation, fun A => ⟨existsMaxOrder A, finiteRam A⟩, orderApi⟩

end KernelCore.Algebra
