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
public import TernaryKernel.Measure.Cong
public import TernaryKernel.Shell.SU3Split
public import TernaryKernel.Central.Main
public import TernaryKernel.Layers.GroupApi
public import TernaryKernel.Layers.Abelian
public import TernaryKernel.Layers.Nonabelian
public import TernaryKernel.Bridge.Main
public import TernaryKernel.Witness.Orders
public import TernaryKernel.Witness.Orbits
public import TernaryKernel.Shell.Shell
public import TernaryKernel.Shell.Supply
public import TernaryKernel.Count.Count
public import TernaryKernel.Planes.Approx
public import TernaryKernel.Planes.MP
public import TernaryKernel.Planes.SemiAb
public import TernaryKernel.Tori.Moving

/-! # Assembly of the parts -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace CoreLib

/-- The main statement follows from the remaining statements. -/
theorem target_of (hL : Contract.LocSimple) (hN : Contract.LocNormal) (hK : KneserCore) :
    _root_.TernaryKernel.Statement :=
  LayerLib.bridge fun Z => by
    have hO := OrbitLib.orders Z
    have hA := PlaneLib.approx Z hO
    have hG := LayerLib.groupApi Z hO hA
    have hB : Contract.Base Z := ⟨hO, hA, hG⟩
    have hL' := hL Z hO
    have hM := PlaneLib.mp_of hK Z hO hA hL'
    have hC := NC.noCentral_of ShellLib.su3Split Z hB hL' hM (PlaneLib.semiAb_of hK Z hO hA hL')
    have hLB : Contract.LayerBase Z := ⟨hB, hC, TorusLib.moving Z hB hL' (hN Z hO) hM hC,
      ShellLib.supply Z hO (OrbitLib.orbits PlaneLib.count Z hO hA) (ShellLib.shell Z hO)⟩
    obtain ⟨X⟩ := hG.1
    exact ⟨hB, hL', (hG.2 X).1.1 (LayerLib.nonabelian Z hLB X (LayerLib.abelian Z hLB X))⟩

end CoreLib
