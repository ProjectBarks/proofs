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

public import DegreeSixKernel.KernelCore.Orbits

/-!
# Solution

The theorem stated in `Challenge.lean`, with its proof.
-/

public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

namespace DegreeSixKernel

/-- **Finiteness and centrality of the congruence kernel of `SL₁(D)`.** For every central
division algebra `D` of degree 6 over `ℚ` with `ℝ ⊗ D ≅ M₃(ℍ)` and every finite set `S` of
places of `ℚ` containing the real place and no prime at which `ℚ_p ⊗ D` is a division
algebra, the congruence kernel `C^S(G)` of `G = SL₁(D)` is finite, lies in the center of
`Ghat` and is isomorphic to the Pontryagin dual of the metaplectic kernel `M(S,G)`; it has
order at most 2, and order 1 if `S` contains a prime. Some such algebra `D` exists.

This confirms Serre's conjecture (Ann. of Math. 92 (1970), 489–527) for these groups, a case
of the open problem for anisotropic inner forms of type `Aₙ` described by Prasad and
Rapinchuk (arXiv:0809.1622, Section 5.1). -/
theorem finite_congruence_kernel :
    (∃ (D : Type) (_ : DivisionRing D) (_ : Algebra ℚ D),
      Algebra.IsCentral ℚ D ∧ Module.finrank ℚ D = 6 ^ 2 ∧ Quaternionic D) ∧
    ∀ (D : Type) [DivisionRing D] [Algebra ℚ D] [Algebra.IsCentral ℚ D]
      [FiniteDimensional ℚ D], Module.finrank ℚ D = 6 ^ 2 → Quaternionic D →
      Nonempty (Splitting D 6) ∧ (∃ O : Submodule ℤ D, IsMaxOrder O) ∧
      ∀ (φ : Splitting D 6) (O : Submodule ℤ D) (hO : IsMaxOrder O)
        (S : Finset Place), (∀ v ∈ S, ¬ Anisotropic D v) → Conclusion φ hO.1 S :=
  KernelCore.solved_of KernelCore.orbits

end DegreeSixKernel
