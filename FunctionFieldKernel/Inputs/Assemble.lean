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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.Quadratic.Mov
public import FunctionFieldKernel.Defs.Bridge
public import FunctionFieldKernel.Algebra.Main
public import FunctionFieldKernel.Group.Main

/-! Assembly of the contracts. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false

namespace Inputs.Assembly

open KernelCore

/-- The contracts proved in the other parts. -/
structure Parts : Prop where
  approx : Contract.Approx
  witnesses : Contract.Witnesses
  orbits : Contract.Orbits
  squares : Contract.Squares
  clean : Contract.Clean
  classes : Contract.Classes
  walk : Contract.Walk
  mass : Contract.Mass
  endgame : Contract.Endgame
  semi : Contract.Semilocal
  loc : Contract.Local
  tori : Contract.Tori
  central : Contract.Central

variable (P : Parts)
include P

/-- The facts available for a reduced set. -/
theorem bg (Z : Setup) (hZ : Z.Reduced Z.S) : Bg Z :=
  have hO := KernelCore.Algebra.algebra.2.2 Z
  have hA := P.approx Z hZ hO
  ⟨hZ, hO, (KernelCore.Group.group Z hO).1 hZ hA, (Quadratic.density Z.k).2.2, hA, Quadratic.embed.2 _,
    Quadratic.embed.1 _⟩

/-- The congruence subgroup property for a reduced set. -/
theorem csp_reduced (Z : Setup) (hZ : Z.Reduced Z.S) : Z.CSP := by
  have hB := bg P Z hZ
  have hR := (KernelCore.Algebra.algebra.2.1 Z.toAlg).2
  obtain ⟨δ, hδ⟩ := P.orbits Z hZ hB.ord hB.emb
  obtain ⟨B, rfl, hBa⟩ := P.squares Z hZ hR (Quadratic.density Z.k).1 hB.loc δ
  obtain ⟨m, hm, hcl⟩ := P.clean Z hZ hB.loc B hBa
  obtain ⟨W, hM⟩ := P.walk Z hZ hB.ord hB.loc B hδ.2
  have hsup := P.mass Z hZ hB.ord hB.loc (P.classes Z.k) B hδ.1 hBa m hm hcl W hM
  have hC := P.central Z hB (P.semi Z hB) (P.loc Z hB) (P.tori Z hB).1 (P.tori Z hB).2
  obtain ⟨X⟩ := hB.grp.1
  exact (hB.grp.2.2.1 X).1 (P.endgame Z hZ hB.ord hB.grp hB.loc ⟨hC.1, Quadratic.movingSet hC.2⟩
    B m hm W.V W.M hsup X)

/-- The main theorem in the internal setting. -/
theorem conclusion : Conclusion := fun Z hZ =>
  have hc : Z.CSP := (KernelCore.Group.group Z (KernelCore.Algebra.algebra.2.2 Z)).2 hZ
    (fun _ _ h0 => P.approx _ h0 (KernelCore.Algebra.algebra.2.2 _)) fun _ _ h0 => csp_reduced P _ h0
  ⟨fun X => (KernelCore.Group.C_eq_bot_iff X).2 hc, hc⟩

/-- The statement of the main theorem. -/
theorem target : FunctionFieldKernel.Conclusion ∧ FunctionFieldKernel.FieldsExist :=
  ⟨KernelCore.Bridge.conclusion (conclusion P) (P.witnesses P.approx), KernelCore.Bridge.fieldsExist⟩

end Inputs.Assembly
