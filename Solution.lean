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

public import CubicKernel.Main
public import CubicKernel.Isotropy.Export
public import CubicKernel.Classify.Main

/-!
# Solution

The theorem stated in `Challenge.lean`, with its proof.
-/

public section

namespace CubicKernel

open CubicKernel.Defs

/-- **The congruence subgroup property for `SL₁(D)`**, where `D` is a central division algebra
of degree 3 over `ℚ`. For every finite set `S` of finite places at which `D` splits, the
natural map `Ghat → G(A_S)` is surjective and its kernel `C^S(G)` is trivial. In particular
`Γ = O¹` has the congruence subgroup property for every maximal order `O`. Such an algebra
`D` exists, and each has a splitting and a maximal order.

This confirms Serre's conjecture (Ann. of Math. 92 (1970)) for these groups, a case that
Prasad and Rapinchuk (arXiv:0809.1622, §5.1) and Avni and Meiri (Proc. ICM 2026, §4.1)
record as open. -/
theorem congruence_subgroup_property :
    (∃ (D : Type) (_ : DivisionRing D) (_ : Algebra ℚ D),
      Algebra.IsCentral ℚ D ∧ Module.finrank ℚ D = 9) ∧
    ∀ (D : Type) [DivisionRing D] [Algebra ℚ D] [Algebra.IsCentral ℚ D]
      [FiniteDimensional ℚ D], Module.finrank ℚ D = 9 →
      Nonempty (Splitting D) ∧ (∃ O : Submodule ℤ D, IsMaxOrder O) ∧
      ∀ (φ : Splitting D) (O : Submodule ℤ D) (hO : IsMaxOrder O),
        (∀ S : Finset Place, (∀ v ∈ S, ¬ Ramifies D v) →
          InducesArithmeticTopology φ hO.1 S ∧
            Function.Surjective (theta φ hO.1 S) ∧ kernel φ hO.1 S = ⊥) ∧
        CongruenceSubgroupProperty φ hO.1 :=
  CubicKernel.Core.asm (CubicKernel.Core.Cl.classifyOf CubicKernel.Arith.isoVec)

end CubicKernel
