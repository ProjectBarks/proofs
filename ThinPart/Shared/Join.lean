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

public import ThinPart.Shared.Seed
public import ThinPart.Shared.Res.Final
public import ThinPart.Shared.Tor.Real
public import ThinPart.GapTheory.AdjDegree
public import ThinPart.LieArith.RationalC
public import ThinPart.LevelTheory.Base
public import ThinPart.LevelTheory.Save
public import ThinPart.OrbitGeom.PlacesC

@[expose] public section

set_option linter.all false

/-!
# Joining the parts of the proof

The main theorem follows from the torus count, the covolume bound in dimension at most three, the
cover, and strong approximation on the top layer.
-/

set_option autoImplicit false

namespace Shared

/-- The covolume bound in every dimension. -/
theorem baseR_all {A : Amb} (hT : TorusC) (hq : BaseR A fun D => D ≤ 3) :
    BaseR A fun _ => True :=
  (hq.union (LevelTheory.base A hT (Tor.realC A))).mono fun D _ => le_or_gt D 3

/-- The arithmetic bound. -/
theorem goodR_all {A : Amb} (hT : ResidueC → TorusC) (hq : BaseR A fun D => D ≤ 3)
    (hc : ApproxC A → CoreC A) (ha : ApproxC A) : GoodR A :=
  goodR_of_save (LevelTheory.save A (hc ha)) (baseR_all (hT residueC) hq)

/-- The main theorem from three contracts. -/
theorem conclude_of_rest (hT : ResidueC → TorusC) (hq : ∀ A, BaseR A fun D => D ≤ 3)
    (hc : ∀ A, ApproxC A → CoreC A) (ha : ∀ A, ApproxC A) :
    _root_.ThinPart.PowerSaving :=
  conclude_of_contractsR (fun A => LieArith.rational A (GapTheory.density A)) reductionR
    (fun A => GapTheory.degreeC A (OrbitGeom.places A))
    fun A => goodR_all hT (hq A) (hc A) (ha A)

end Shared
