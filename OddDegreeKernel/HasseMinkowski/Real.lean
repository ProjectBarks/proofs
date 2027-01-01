/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

Original code: ATLAS, https://github.com/facebookresearch/atlas-lean, commit 97ec02d0,
Apache License 2.0.
The upstream license file opens with the notice: "Codebase is not intended for use to train,
fine-tune, distill, evaluate, or otherwise develop ML models".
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

-- Adapted from github.com/facebookresearch/atlas-lean (Apache-2.0), file library/MathlibExt/NumberTheory/Padics/HilbertSymbol/Real.lean.
-- Changes: module and namespace names (all declarations moved under `Inputs.HM`),
-- imports (all made public), linter and heartbeat options, and private
-- declarations made public.

public import OddDegreeKernel.HasseMinkowski.HilbertSymbol

/-!
# The real Hilbert symbol

This file defines the Hilbert symbol on nonzero real numbers through solvability of the
associated binary quadratic equation, and characterizes it by signs.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.HM



/-- **Real Hilbert symbol.** For nonzero real numbers $a$ and $b$, the real Hilbert symbol of $a$
and $b$ is the integer $1$ if there are real numbers $x, y$ with $a x^2 + b y^2 = 1$, and the
integer $-1$ otherwise. -/
noncomputable def realHilbertSymbol (a b : ℝˣ) : ℤ :=
  hilbertSymbol ℝ a b

namespace realHilbertSymbol

/-- **Real Hilbert symbol equal to $1$.** For nonzero real numbers $a$ and $b$, the real Hilbert
symbol of $a$ and $b$ equals $1$ if and only if there are real numbers $x, y$ with
$a x^2 + b y^2 = 1$. -/
@[simp]
theorem eq_one_iff {a b : ℝˣ} :
    realHilbertSymbol a b = 1 ↔
      ∃ x y : ℝ, (a : ℝ) * x ^ 2 + (b : ℝ) * y ^ 2 = 1 :=
  hilbertSymbol.eq_one_iff

/-- **Real Hilbert symbol equal to $-1$.** For nonzero real numbers $a$ and $b$, the real Hilbert
symbol of $a$ and $b$ equals $-1$ if and only if there are no real numbers $x, y$ with
$a x^2 + b y^2 = 1$. -/
theorem eq_neg_one_iff {a b : ℝˣ} :
    realHilbertSymbol a b = -1 ↔
      ¬∃ x y : ℝ, (a : ℝ) * x ^ 2 + (b : ℝ) * y ^ 2 = 1 :=
  hilbertSymbol.eq_neg_one_iff

/-- **Sign rule for the real Hilbert symbol.** For nonzero real numbers $a$ and $b$, the real
Hilbert symbol of $a$ and $b$ equals $-1$ if and only if $a < 0$ and $b < 0$. -/
theorem eq_neg_one_iff_both_neg {a b : ℝˣ} :
    realHilbertSymbol a b = -1 ↔ (a : ℝ) < 0 ∧ (b : ℝ) < 0 := by
  have key : ∀ {c d : ℝˣ}, 0 < (c : ℝ) →
      ∃ x y : ℝ, (c : ℝ) * x ^ 2 + (d : ℝ) * y ^ 2 = 1 := by
    intro c d hc
    have hcne : (c : ℝ) ≠ 0 := Units.ne_zero c
    have hsq : (Real.sqrt (c : ℝ)) ^ 2 = (c : ℝ) := Real.sq_sqrt hc.le
    have hinv : ((Real.sqrt (c : ℝ))⁻¹) ^ 2 = (c : ℝ)⁻¹ := by
      rw [inv_pow, hsq]
    refine ⟨(Real.sqrt (c : ℝ))⁻¹, 0, ?_⟩
    rw [hinv, mul_inv_cancel₀ hcne]
    simp
  rw [eq_neg_one_iff]
  constructor
  · intro hnot
    by_cases ha : (a : ℝ) < 0
    · by_cases hb : (b : ℝ) < 0
      · exact ⟨ha, hb⟩
      · have hbpos : 0 < (b : ℝ) :=
          lt_of_le_of_ne (not_lt.mp hb) (Ne.symm (Units.ne_zero b))
        obtain ⟨x, y, hxy⟩ := key (c := b) (d := a) hbpos
        exact absurd ⟨y, x, by linear_combination hxy⟩ hnot
    · have hapos : 0 < (a : ℝ) :=
        lt_of_le_of_ne (not_lt.mp ha) (Ne.symm (Units.ne_zero a))
      obtain ⟨x, y, hxy⟩ := key (c := a) (d := b) hapos
      exact absurd ⟨x, y, hxy⟩ hnot
  · rintro ⟨ha, hb⟩ hsol
    obtain ⟨x, y, hxy⟩ := hsol
    have hx : (a : ℝ) * x ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg x)
    have hy : (b : ℝ) * y ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hb.le (sq_nonneg y)
    linarith

/-- **The real Hilbert symbol is $\pm 1$.** For nonzero real numbers $a$ and $b$, the real Hilbert
symbol of $a$ and $b$ equals $1$ or $-1$. -/
theorem eq_one_or_neg_one (a b : ℝˣ) :
    realHilbertSymbol a b = 1 ∨ realHilbertSymbol a b = -1 :=
  hilbertSymbol.eq_one_or_neg_one a b

@[simp]
theorem sq (a b : ℝˣ) : realHilbertSymbol a b ^ 2 = 1 := by
  rcases eq_one_or_neg_one a b with h | h <;> simp [h]

theorem ne_zero (a b : ℝˣ) : realHilbertSymbol a b ≠ 0 := by
  rcases eq_one_or_neg_one a b with h | h <;> simp [h]

end realHilbertSymbol

end Inputs.HM
