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

public import QuaternionKernel.Final.Assemble
public import QuaternionKernel.Final.Witness
public import QuaternionKernel.Zeta.Main
public import QuaternionKernel.Approx.Main
public import QuaternionKernel.Embed.Main
public import QuaternionKernel.Algebra.Main
public import QuaternionKernel.Group.Main
public import QuaternionKernel.Local.Main
public import QuaternionKernel.Squares.Main
public import QuaternionKernel.Detect.Main
public import QuaternionKernel.Boxes.Main
public import QuaternionKernel.Sieve.Main
public import QuaternionKernel.Ideals.Main
public import QuaternionKernel.Clean.Main
public import QuaternionKernel.Orbits.Main
public import QuaternionKernel.Hyperbolic.Main
public import QuaternionKernel.Trees.Main
public import QuaternionKernel.Lattice.Main
public import QuaternionKernel.Kernel.Main
public import QuaternionKernel.Criterion.Main
public import QuaternionKernel.Orbital.Main
public import QuaternionKernel.Mass.Main
public import QuaternionKernel.Abelian.Main
public import QuaternionKernel.Abelian2.Main
public import QuaternionKernel.Layer.Main
public import QuaternionKernel.Layer2.Main

/-!
# The proved contracts
-/

@[expose] public section

namespace QuaternionKernel.Final

theorem parts : Parts where
  algebra := QuaternionKernel.Algebra.algebra
  group := QuaternionKernel.Group.group
  loc := QuaternionKernel.Local.localTheory
  squares := QuaternionKernel.Squares.squares
  detect := QuaternionKernel.Detect.detect
  boxes := QuaternionKernel.Boxes.boxes
  sieve := QuaternionKernel.Sieve.sieve
  ideals := QuaternionKernel.Ideals.ideals
  clean := QuaternionKernel.Clean.clean
  orbits := QuaternionKernel.Orbits.orbits
  hyperbolic := QuaternionKernel.Hyperbolic.hyperbolic
  trees := QuaternionKernel.Trees.trees
  lattice := QuaternionKernel.Lattice.lattice
  kernel := QuaternionKernel.Kernel.kernel
  criterion := QuaternionKernel.Criterion.criterion
  orbital := QuaternionKernel.Orbital.orbital
  mass := QuaternionKernel.Mass.mass
  abelian := QuaternionKernel.Abelian.abelian
  abelian2 := QuaternionKernel.Abelian2.abelian2
  layer := QuaternionKernel.Layer.layer
  layer2 := QuaternionKernel.Layer2.layer2

end QuaternionKernel.Final
