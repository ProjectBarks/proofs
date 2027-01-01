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

public import QuaternionKernel.Local.Assemble
public import QuaternionKernel.Contracts

/-!
# The local contract
-/

@[expose] public section

namespace QuaternionKernel.Local

/-- **The local contract.** -/
theorem localTheory : QuaternionKernel.Contract.Local := fun _ => localTheory_of

/-- The same under the part's name, which is a Lean keyword. -/
theorem «local» : QuaternionKernel.Contract.Local := localTheory

end QuaternionKernel.Local
