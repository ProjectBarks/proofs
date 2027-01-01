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

public import TernaryKernel.Core.Pre
public import TernaryKernel.Local.Place

/-!
# Normal subgroups of the local groups

At split places `G_v ≃ SL₃(ℚ_v)`. At inert places a commutator of a conjugate of a
noncentral element with a unitary transvection is a noncentral element of a copy of
`SL₂(ℚ_v)`, whose conjugates generate `G_v`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib

theorem locNormal : CoreLib.Contract.LocNormal := fun Z _ v H _ _ hg hc =>
  LSm.gv_normal Z v H hg hc

end LayerLib
