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

public import FunctionFieldKernel.Crit.Words.EqualOrder
public import FunctionFieldKernel.Crit.Contracts

/-! # The theorems on short words -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Words

/-- Lemma 25 and a witness for its hypotheses. -/
theorem words : Crit.Contract.Words := ⟨wordStatement, wordWitness⟩

/-- The equal-order tests of Section 10. -/
theorem equalOrder : Crit.Contract.EqualOrder := equalOrderTests

end Crit.Words
