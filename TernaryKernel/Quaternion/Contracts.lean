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

public import TernaryKernel.Quaternion.Iface.Approx
public import TernaryKernel.Quaternion.Iface.Local

/-!
# Statements proved by the parts of the quaternion library
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open NumberField

namespace Full.Contract

noncomputable section

/-- Proved in `Full.Algebra`. -/
def Algebra : Prop :=
  Presentation ∧ (∀ Q : Alg, ExistsMaxOrder Q ∧ FiniteRam Q) ∧ ∀ Z : Setup, OrderApi Z

/-- Proved in `Full.Group`. -/
def Group : Prop :=
  ∀ Z : Setup, OrderApi Z →
    (Z.Reduced Z.S → StrongApprox Z → GroupApi Z) ∧
    (Z.InScope Z.S → (∀ S₀ ⊆ Z.S, Z.Reduced S₀ → StrongApprox (Z.withS S₀)) → Reduction Z)

/-- Proved in `Full.Local`. -/
def Local : Prop := ∀ Z : Setup, OrderApi Z → LocalTheory Z

/-- Proved in `Full.Embed`. -/
def Embed : Prop := ∀ Q : Alg, EmbedThm Q

end

end Full.Contract
