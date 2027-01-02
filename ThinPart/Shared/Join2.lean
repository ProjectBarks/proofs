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

public import ThinPart.Shared.Join
public import ThinPart.Shared.Exp.Final
public import ThinPart.GapTheory.Quat
public import ThinPart.LevelTheory.ShellSave

@[expose] public section

set_option linter.all false

/-! # The main theorem from the torus count and an abstract cover -/

set_option autoImplicit false

namespace Shared

/-- The main theorem from the torus count and an abstract cover. -/
theorem conclude_of_shell (hT : ResidueC → TorusC) (hc : ∀ A, LevelTheory.Sh.ShellC A) :
    _root_.ThinPart.PowerSaving :=
  conclude_of_contractsR (fun A => LieArith.rational A (GapTheory.density A)) reductionR
    (fun A => GapTheory.degreeC A (OrbitGeom.places A))
    fun A => goodR_of_save (LevelTheory.save_of_shell A (approxC A) (hc A))
      (baseR_all (hT residueC) (GapTheory.quat A).toR)

end Shared
