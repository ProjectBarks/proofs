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

public import TernaryKernel.Main

/-!
# Solution

The theorem stated in `Challenge.lean`, with its proof.
-/

public section

open NumberField

namespace TernaryKernel

/-- For every imaginary quadratic field `K`, every definite hermitian form of dimension 3 over
`K` and every finite set `S` of places containing the archimedean place and at least one prime
that splits in `K`, the natural map `Ghat → G(A_S)` is surjective and its kernel `C^S(G)` is
trivial, whatever `𝓞 K`-lattice `L` is used to define the `S`-arithmetic group. In particular
the stabilizer of `L[1/p]` has the congruence subgroup property for every prime `p` splitting
in `K`. Such data exist.

This settles Serre's conjecture (Ann. of Math. 92 (1970)) for these groups and these sets `S`. -/
theorem congruence_subgroup_property :
    (∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K ≃ₐ[ℚ] K) (J : Mat K)
      (L : Submodule (𝓞 K) (Fin 3 → K)) (p : Place),
      IsImagQuad K ∧ IsConj σ ∧ IsDefinite σ J ∧ IsLattice L ∧ Splits K p) ∧
    ∀ (K : Type) [Field K] [NumberField K], IsImagQuad K →
      (∃ σ : K ≃ₐ[ℚ] K, IsConj σ) ∧ (∃ L : Submodule (𝓞 K) (Fin 3 → K), IsLattice L) ∧
      ∀ σ : K ≃ₐ[ℚ] K, IsConj σ → ∀ J : Mat K, IsDefinite σ J →
      ∀ L : Submodule (𝓞 K) (Fin 3 → K), IsLattice L →
        (∀ S : Finset Place, (∃ p ∈ S, Splits K p) →
          InducesArithmeticTopology σ J L S ∧
            Function.Surjective (theta σ J L S) ∧ kernel σ J L S = ⊥) ∧
        ∀ p : Place, Splits K p → CongruenceSubgroupProperty σ J L p :=
  _root_.CoreLib.main

end TernaryKernel
