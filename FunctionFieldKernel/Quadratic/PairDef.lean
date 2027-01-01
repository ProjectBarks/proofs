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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.Quadratic.Sym

/-! The Kummer pair over a field without roots of unity. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false

namespace Inputs.Quadratic

open ClassField
open KernelCore.Embed (IsNorm Rep nrms mem_nrms isNorm_sq isNorm_of_isSquare isNorm_neg_self)

noncomputable section

/-- **The Kummer pair without roots of unity.** Let `q` be prime, `a ∉ odv q p`, `a ∉ odv q r`,
and let the residue field at `p` contain the `q`-th roots of unity. There is `b`, close to `1`
on `V`, a unit and no local `q`-th power at `p`, that pairs to zero with `a` at every other
place outside `V` whose residue field contains the `q`-th roots of unity. -/
def PairAt (F K : Type) [Field F] [Field K] [_root_.Algebra F K] : Prop :=
  ∀ q : ℕ, q.Prime → ∀ (a : Kˣ) (p r : Pl F K) (V : Finset (Pl F K)) (e : ℕ),
    p ≠ r → a ∉ odv q p → a ∉ odv q r → p ∉ V → r ∉ V →
    q ∣ Nat.card p.ResidueField - 1 →
    ∃ b : Kˣ, b ∈ cong V e ∧ p.ord b = 0 ∧ b ∉ lpow q p ∧
      ∀ w : Pl F K, w ≠ p → w ≠ r → w ∉ V → q ∣ Nat.card w.ResidueField - 1 → Orth q w a b

/-- `PairAt` for every global function field. -/
def PairAll : Prop :=
  ∀ (F K : Type) [Field F] [Field K] [_root_.Algebra F K] [FF F K] [Finite F], PairAt F K

end

end Inputs.Quadratic
