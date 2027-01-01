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
public import TernaryKernel.Core.Defs
public import TernaryKernel.Central.Cov

/-!
# The statement on local splittings at inert places
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace CoreLib.NC

open TernaryKernel

/-- At almost every good place `v` inert in `K`, a central extension by `ZMod q` that splits
over `K_v` (by `σ`) and over `H_v` (by `τ`) splits over all of `G_v`, compatibly with `σ`. -/
def SU3Split : Prop :=
  ∀ (Z : Setup) (q : ℕ), q.Prime → ∃ B : Finset Place, ∀ v ∉ B, Z.GoodPl v → ¬ Z.Spl v →
    ∀ (A E : Type) [Group A] [Group E] (C : Cov A E q) (j : Z.Gv v →* A),
      Function.Injective j → ∀ σ τ : Subgroup E, C.Inj σ → C.Inj τ →
      (∀ g, Z.InK v 0 g → ∃ e ∈ σ, C.θ e = j g) →
      (∀ g, InH (Z.lval g) → ∃ e ∈ τ, C.θ e = j g) →
      ∃ s : Z.Gv v →* E, (∀ g, C.θ (s g) = j g) ∧ ∀ g, Z.InK v 0 g → s g ∈ σ

end CoreLib.NC
