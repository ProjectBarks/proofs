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

public import SuperApproximation.Nori.Quasi
public import SuperApproximation.PerfectMult.Concrete
public import SuperApproximation.Perfect.Closed

/-!
# The multiplicity bound for perfect groups with its hypotheses discharged
-/

@[expose] public section

set_option linter.all false

namespace SumProduct

theorem affMult' : Shared.AffMultC :=
  affMult ModelSetup.perfOpen' (Calculus.openness StrongApprox.strong StrongApprox.layers) StrongApprox.strong
    StrongApprox.quasi StrongApprox.layers

end SumProduct
