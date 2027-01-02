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

public import HomologyGrowth.Shared.AssembleIso
public import HomologyGrowth.AcyclicityTheory.Push

public section

/-!
# Solution

The theorem stated in `Challenge.lean`, with its proof.
-/

namespace HomologyGrowth

/-- **Vanishing of homology growth.** Theorems A and B hold for every number field. In
particular, for an anisotropic hermitian form in `m ≥ 4` variables over a quadratic
extension in which some archimedean place splits, the normalized torsion and Betti numbers
of an arithmetic subgroup of `SU(V, h)` vanish in degree two along every admissible
sequence of finite index subgroups. -/
theorem vanishes_homology_growth : ThmA ∧ ThmB :=
  Shared.assemble' AcyclicityTheory.pushC

end HomologyGrowth
