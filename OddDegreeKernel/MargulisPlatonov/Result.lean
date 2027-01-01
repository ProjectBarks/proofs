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

public import OddDegreeKernel.MargulisPlatonov.Core
public import OddDegreeKernel.Shell.Real
import all OddDegreeKernel.MargulisPlatonov.Core
import all OddDegreeKernel.Shell.Real

/-! # Margulis–Platonov for finite quotients -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart

theorem mp : Inputs.Contract.MP := fun _ hO _ _ hI hA ↦ MP.mp_of hO hI hA

end LayerPart
