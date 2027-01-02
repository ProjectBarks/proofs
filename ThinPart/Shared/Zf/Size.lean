/-
Original code: https://github.com/anthropics/crypto-notes (commit a9d52cd52f439085d5bcb306a8c318cd258878e9),
notes/000182-polynomial-factoring-under-grh/lean/PolynomialFactoring/Zeta/Size.lean,
dual-licensed under the MIT License or CC0 1.0. The MIT notice of the original follows.

MIT License

Copyright (c) 2026 Anthropic PBC

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated
documentation files (the "Software"), to deal in the Software without restriction, including without limitation the
rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit
persons to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial portions of the
Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE
WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR
COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR
OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.

Copyright 2026 Brandon Barker (modifications).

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

-- Copied from github.com/anthropics/crypto-notes (commit a9d52cd5), notes/000182-polynomial-factoring-under-grh/
-- lean/PolynomialFactoring/Zeta/Size.lean, MIT/CC0. Changes: module and namespace names, notation expanded.
-- This file was also given a `module` header and its declarations were made public.

public import Mathlib

@[expose] public section

set_option linter.all false

/-! # The size of a number field -/

set_option linter.all false
set_option maxHeartbeats 2000000

namespace Shared.Zf

open Module NumberField

variable (K : Type) [Field K] [NumberField K]

/-- All estimates are polynomial in the degree and the logarithm of the discriminant. The extra `1` lets a power of this
size absorb any constant. -/
noncomputable def fieldSize : ℝ := finrank ℚ K + Real.log |(discr K : ℝ)| + 1

theorem log_discr_nonneg : 0 ≤ Real.log |(discr K : ℝ)| := by
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg _

theorem finrank_le_fieldSize : finrank ℚ K ≤ fieldSize K := by
  unfold fieldSize
  linarith [log_discr_nonneg K]

theorem two_le_fieldSize : 2 ≤ fieldSize K := by
  have : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  unfold fieldSize
  linarith [log_discr_nonneg K]

end Shared.Zf
