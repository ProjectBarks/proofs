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

public import FunctionFieldKernel.Main

/-!
# Solution

The theorem stated in `Challenge.lean`, with its proof.
-/

public section

namespace FunctionFieldKernel

/-- **The congruence subgroup property for `SL₁(D)` over `F_q(T)`.** For every odd prime `p`
there is `Q₀` such that for every finite field `F` of characteristic `p` with `q > Q₀` elements
and `q ≡ 1 mod 4`, every quaternion division algebra `D` over `F(T)` split at `∞` and every
nonempty finite set `S` of finite places at which `D` splits, the congruence kernel of `SL₁(D)`
for `{∞} ∪ S` is trivial and every finite-index subgroup of `Γ` contains a principal congruence
subgroup.

This answers Serre's question (Ann. of Math. 92 (1970), p. 489, footnote 1) for these groups.
`WitnessAt` and `FieldsExist` check that the definitions are not degenerate. -/
theorem congruence_subgroup_property : Conclusion ∧ FieldsExist :=
  Inputs.Assembly.main

end FunctionFieldKernel
