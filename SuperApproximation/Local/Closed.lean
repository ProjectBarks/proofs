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

public import SuperApproximation.Shared.DeepGrowth
public import SuperApproximation.SumProduct.Main
public import SuperApproximation.Assembly.Chain
public import SuperApproximation.Gluing.DeepCover
public import SuperApproximation.Local.Main
public import SuperApproximation.Local.Central

/-!
# The local construction and exact covers at large exponents
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

/-- The local construction from non-concentration, central polynomials and sum-product. -/
theorem local_of (h : Shared.AffNonConcC) (hc : Shared.CentralC)
    (hs : SumProduct.SumProdCardC) : Gl.LocalC' := fun _ _ _ M _ hθ =>
  Lc.locGen hc hs (Calculus.Ad.nonempty_NC h M).some hθ

/-- The local construction. -/
theorem localC : Gl.LocalC' :=
  local_of (Shared.affNonConc ProductTheory.Chain.nonConc) Shared.central SumProduct.sumProdCard

/-- Exact covers at large exponents. -/
theorem deepCover' : Shared.DeepCoverC :=
  deepCover (Shared.affNonConc ProductTheory.Chain.nonConc) localC

/-- Growth at large exponents. -/
theorem deep' : Shared.DeepC := Shared.deep_of_cover deepCover'

end StrongApprox
