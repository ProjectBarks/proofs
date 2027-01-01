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

public import QuaternionKernel.Lattice.Space
public import QuaternionKernel.Iface.WalkContracts

/-!
# The contract of `lattice`
-/

@[expose] public section

namespace QuaternionKernel.Lattice

theorem lattice : QuaternionKernel.Contract.Lattice := fun Z _ _ hH Tr =>
  let ⟨_, hκ0, hκ⟩ := exists_dual_den_of_aniso Z.isOrder Z.aniso
  latApi Tr hκ0 hκ hH

end QuaternionKernel.Lattice
