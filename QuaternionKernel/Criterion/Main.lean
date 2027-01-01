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

public import QuaternionKernel.Criterion.Assemble
public import QuaternionKernel.Criterion.Tests
public import QuaternionKernel.Iface.WalkContracts

@[expose] public section

namespace QuaternionKernel.Criterion

/-- The assembled walk, **Lemmas 13 and 14** and **Proposition 20**. -/
theorem criterion : QuaternionKernel.Contract.Criterion := fun _ _ =>
  ⟨nonempty_walkSys, fun _ _ h hs => h.noCover hs⟩

end QuaternionKernel.Criterion
