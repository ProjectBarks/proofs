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

public import QuaternionKernel.Defs.Completion
public import QuaternionKernel.Contracts
public import QuaternionKernel.Iface.WalkContracts
public import QuaternionKernel.Group.Reduction

/-!
# The contracts of the parts
-/

@[expose] public section

namespace QuaternionKernel.Final

/-- The contracts of the parts, except `Approx`, `Embed` and `Zeta`. -/
structure Parts : Prop where
  algebra : Contract.Algebra
  group : Contract.Group
  loc : Contract.Local
  squares : Contract.Squares
  detect : Contract.Detect
  boxes : Contract.Boxes
  sieve : Contract.Sieve
  ideals : Contract.Ideals
  clean : Contract.Clean
  orbits : Contract.Orbits
  hyperbolic : Contract.Hyperbolic
  trees : Contract.Trees
  lattice : Contract.Lattice
  kernel : Contract.Kernel
  criterion : Contract.Criterion
  orbital : Contract.Orbital
  mass : Contract.Mass
  abelian : Contract.Abelian
  abelian2 : Contract.Abelian2
  layer : Contract.Layer
  layer2 : Contract.Layer2

end QuaternionKernel.Final
