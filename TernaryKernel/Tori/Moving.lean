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

public import TernaryKernel.Moving.Pair

/-! # Infinitely many places move a noncentral quotient

A noncentral quotient of the congruence kernel is moved by infinitely many admissible places
(Prasad–Rapinchuk, Propositions 2.2, 2.5 and Theorem 3.1 in arXiv:1503.03713). The commuting pairs come from almost
strong approximation in the tori attached to sextic fields `K[t]`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace TorusLib

theorem moving : CoreLib.Contract.Moving := fun _ hB hL hN hMP _ ↦
  Mv.moving_of_pairs (fun _ hX _ _ hW _ hv _ ↦ Mv.pairs hB.2.1 hX hW hv) hB hL hN hMP

end TorusLib
