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

public import TernaryKernel.Quaternion.Local.Assemble
public import TernaryKernel.Quaternion.Contracts

/-!
# The local structure theory
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Full.Local

/-- **The local structure theory.** -/
theorem localTheory : Full.Contract.Local := fun _ => localTheory_of

/-- The same under the part's name, which is a Lean keyword. -/
theorem «local» : Full.Contract.Local := localTheory

end Full.Local
