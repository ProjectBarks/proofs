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

public import FunctionFieldKernel.Inputs.CobDef

/-!
# Short elements of `O_S` near every point of the product of the trees

`Short` is the geometric half of `Cob`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false

namespace Inputs

open KernelCore KernelCore.Trees

noncomputable section

/-- There is `c` such that every point `x` lies within distance `c`, in each tree, of `α o`
for some `α ∈ O_S` whose norm has valuation in `[-c, c]` in each tree. -/
def ShortOn (Z : Setup) {F : Z.Tv → Type} [∀ i, Field (F i)] [∀ i, DVal (F i)]
    [∀ i, _root_.Algebra Z.k (F i)] (Y : Sys Z.k Z.D F) : Prop :=
  ∃ c : ℕ, ∀ x : Tr F, ∃ α : Z.Dˣ, Z.InS (α : Z.D) ∧
    (∀ i, |treeOrd Z i (KernelCore.nrd (α : Z.D))| ≤ c) ∧
    ∀ i, dst (x i) (Y.mv α (o F) i) ≤ c

/-- The contract for short elements. -/
def Contract.Short : Prop :=
  ∀ Z : Setup, Z.Reduced Z.S → OrderApi Z →
    ∀ (F : Z.Tv → Type) [∀ i, Field (F i)] [∀ i, DVal (F i)] [∀ i, _root_.Algebra Z.k (F i)]
      (Y : Sys Z.k Z.D F), IsSys Z Y → ShortOn Z Y

end

end Inputs
