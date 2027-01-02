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

public import HomologyGrowth.CheapRebuilding.Final
public import HomologyGrowth.ReductionTheory.ICob2
public import HomologyGrowth.FormTheory.IsoDet
public import HomologyGrowth.Shared.Assemble
public import HomologyGrowth.FormTheory.Inst

@[expose] public section

/-!
# Assembly with the concrete cheap rebuilding theory
-/

set_option autoImplicit false

namespace Shared

theorem assemble' (h : PushC) : HomologyGrowth.ThmA ∧ HomologyGrowth.ThmB :=
  assemble CheapRebuilding.cheapC' fun T => FormTheory.instC T h ReductionTheory.cobC

end Shared
