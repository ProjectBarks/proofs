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

public import FunctionFieldKernel.Inputs.Assemble
public import FunctionFieldKernel.Quadratic.Desc
public import FunctionFieldKernel.ClassNumber.Bound
public import FunctionFieldKernel.Orbits.Main
public import FunctionFieldKernel.Reciprocity.Main
public import FunctionFieldKernel.Concrete.Endgame
public import FunctionFieldKernel.Concrete.Local
public import FunctionFieldKernel.Centrality.Main
public import FunctionFieldKernel.Tori.Main
public import FunctionFieldKernel.TreeSystem.Main
public import FunctionFieldKernel.Squares.Main
public import FunctionFieldKernel.Mass.Mass
public import FunctionFieldKernel.Orbital.Main
public import FunctionFieldKernel.StrongApprox.Core
public import FunctionFieldKernel.Witnesses.Witness
public import FunctionFieldKernel.Semilocal.Main
public import FunctionFieldKernel.Lattice.Main

/-! The assembled theorem. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false

/-- The parts of the proof. -/
theorem Inputs.Assembly.parts : Inputs.Assembly.Parts where
  approx := StrongApproximation.approx
  witnesses := WitnessProofs.witness
  orbits := OrbitCount.orbits
  squares := SquareClasses.squares
  clean := MassSupply.clean
  classes k _ _ _ := ClassNumber.classBound k
  walk := Inputs.walk_of (TreeSystem.treesOf LatticeAction.cob) Orbital.orbital
  mass := MassSupply.mass
  endgame := Concrete.endgame
  semi := Semilocal.Dn.semi
  loc := Concrete.localCovers
  tori Z h := ⟨Reciprocity.recip_of (k := Z.k) Inputs.Quadratic.pairAll, Tori.torusApprox Z h⟩
  central := Centrality.central

/-- The main theorem. -/
theorem Inputs.Assembly.main : FunctionFieldKernel.Conclusion ∧ FunctionFieldKernel.FieldsExist :=
  Inputs.Assembly.target Inputs.Assembly.parts
