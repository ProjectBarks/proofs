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

public import Mathlib

@[expose] public section

set_option linter.all false

/-!
# Balanced products of Dedekind zeta residues

Let `L/k` be a Galois extension of number fields of bounded degree and let `c` assign an
integer to every subgroup `H` of `Gal(L/k)`, with `∑ c H = 0`. The product
`∏_H κ(L^H)^(c H)` of the residues at `1` of the Dedekind zeta functions of the fixed fields
is then at least `exp (-C [k:ℚ]) |disc L|^(-ε)`. Since `-c` is allowed as well, the bound is
two-sided. This replaces Lemma 4.1 of the written proof.
-/

set_option autoImplicit false

namespace Shared

open NumberField Module

open Classical in
/-- **Residues.** Balanced products of zeta residues of intermediate fields of a Galois
extension of bounded degree lose less than any power of the discriminant. -/
def ResidueC : Prop :=
  ∀ (n B : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
      [IsGalois k L], finrank k L ≤ n →
      ∀ c : Subgroup (L ≃ₐ[k] L) → ℤ, ∑ H, c H = 0 → ∑ H, |c H| ≤ B →
        Real.exp (-C * finrank ℚ k) * |(discr L : ℝ)| ^ (-ε) ≤
          ∏ H, dedekindZeta_residue (IntermediateField.fixedField H) ^ c H

end Shared
