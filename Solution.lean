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

public import OddDegreeKernel.Main

/-!
# Solution

The theorem stated in `Challenge.lean`, with its proof.
-/

public section

namespace OddDegreeKernel

/-- **The congruence subgroup property for `SL₁(D)` in odd degree.** For every odd integer
`n ≥ 5`, every central division algebra `D` of degree `n` over `ℚ` and every finite set `S` of
places containing the archimedean place and no finite place at which `G` is anisotropic, the
natural map `Ghat → G(A_S)` is surjective and its kernel `C^S(G)` is trivial; in particular
`Γ = O¹` has the congruence subgroup property for every maximal order `O`. This is the case of
Serre's conjecture (Ann. of Math. 92 (1970)) for these groups. The statement also asserts that
some such algebra `D` exists, that every such `D` has a splitting and a maximal order, and that
`Ghat` induces the `S`-arithmetic topology on `G(ℚ)`. -/
theorem congruence_subgroup_property :
    (∃ (n : ℕ) (D : Type) (_ : DivisionRing D) (_ : Algebra ℚ D),
      Odd n ∧ 5 ≤ n ∧ Algebra.IsCentral ℚ D ∧ Module.finrank ℚ D = n ^ 2) ∧
    ∀ n : ℕ, Odd n → 5 ≤ n →
    ∀ (D : Type) [DivisionRing D] [Algebra ℚ D] [Algebra.IsCentral ℚ D]
      [FiniteDimensional ℚ D], Module.finrank ℚ D = n ^ 2 →
      Nonempty (Splitting D n) ∧ (∃ O : Submodule ℤ D, IsMaxOrder O) ∧
      ∀ (φ : Splitting D n) (O : Submodule ℤ D) (hO : IsMaxOrder O),
        (∀ S : Finset Place, (∀ v ∈ S, ¬ Anisotropic D v) →
          InducesArithmeticTopology φ hO.1 S ∧
            Function.Surjective (theta φ hO.1 S) ∧ kernel φ hO.1 S = ⊥) ∧
        CongruenceSubgroupProperty φ hO.1 :=
  _root_.Inputs.main

end OddDegreeKernel
