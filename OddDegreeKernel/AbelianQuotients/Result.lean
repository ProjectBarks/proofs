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

public import OddDegreeKernel.AbelianQuotients.Main
public import OddDegreeKernel.Multinorm.Facts
import all OddDegreeKernel.AbelianQuotients.Main
import all OddDegreeKernel.Multinorm.Facts

/-! Continuity of abelian quotients of congruence subgroups. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs

open NumberField Inputs.MN Inputs.AM

theorem abelianMP : Contract.AbelianMP := fun Z hO _ _ ↦ by
  have : NeZero Z.n := ⟨by have := Z.five_le; omega⟩
  obtain ⟨K, _, _, _, _, hodd, ⟨e⟩⟩ := exists_split Z.odd Z.D Z.rank
  obtain ⟨Δ, hΔ, hunr⟩ := exists_unrQ K
  refine abelianMP_of hO hodd e hΔ fun S ↦ ?_
  obtain ⟨T, hT, hdisj⟩ := exists_disjQ K S.hm
  exact ⟨T, fun v hv ↦ mt S.abv.2 (hT v hv), hunr, hdisj⟩

end Inputs
