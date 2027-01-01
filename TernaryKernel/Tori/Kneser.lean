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

public import TernaryKernel.Core.Pre
public import TernaryKernel.Kneser.Core

/-! # The core of Kneser's induction

Kneser's induction step for `SU₃` (Platonov–Rapinchuk, Theorem 9.13): a subgroup of `G(ℚ)`
normalized by `G_V(m)` and containing `H ∩ G_V(n₀)` contains some `G_V(n)`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace TorusLib

theorem kneserCore : CoreLib.KneserCore := Kn.kneser

end TorusLib
