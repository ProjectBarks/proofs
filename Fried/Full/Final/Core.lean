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

public import Fried.Full.Final.Assembly
public import Fried.Full.Roots.Build

/-! The algebraic core, given Proposition 9.3. -/

@[expose] public section


namespace Fried.Full.Final

/-- The algebraic core, given Proposition 9.3. -/
theorem core_of_integral (hI : Contract.Integral) : Contract.Core :=
  core_of Fried.Full.Roots.buildRoots hI

end Fried.Full.Final
