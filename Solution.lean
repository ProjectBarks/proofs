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

public import QuaternionKernel.Main

/-!
# Solution

The theorem stated in `Challenge.lean`, with its proof.
-/

public section

namespace QuaternionKernel

/-- **The congruence subgroup property for `SL₁(D)`**, where `D` is a quaternion division algebra
over a number field. For every admissible set of places the congruence kernel is trivial and every
finite-index subgroup of `Γ` contains a principal congruence subgroup.

This answers Serre's question (Ann. of Math. 92 (1970), p. 489, footnote 1) for these groups,
except when `S` has only archimedean places and `D` splits only at complex ones. It covers the
finite-index case of Ihara's problem when `D` splits at the inverted prime. The second conjunct,
`Witness`, checks that the definitions are not degenerate. -/
theorem congruence_subgroup_property : Conclusion ∧ Witness :=
  ⟨_root_.Inputs.conclusion, Final.witness'⟩

end QuaternionKernel
