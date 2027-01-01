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

public import TernaryKernel.Quaternion.Contracts
public import TernaryKernel.Quaternion.Embed.Alg

/-!
# The embedding theorem 
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Full.Embed

/--  If no place at which `D` ramifies splits in `k(√F)`, then `F` has a square root
in `D`. -/
theorem embed : Full.Contract.Embed := by
  rintro Q F ⟨hF, hfin, hinf⟩
  obtain ⟨r, -, hr⟩ := (rep_alg Q hF hfin hinf).exists_quaternion
  exact ⟨r, hr⟩

end Full.Embed
