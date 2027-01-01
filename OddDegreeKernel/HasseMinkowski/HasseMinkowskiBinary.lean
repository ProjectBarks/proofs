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

-- Adapted from github.com/facebookresearch/atlas-lean (Apache-2.0), file library/MathlibExt/NumberTheory/Rat/HasseMinkowskiBinary.lean.
-- Changes: module and namespace names (all declarations moved under `Inputs.HM`),
-- imports (all made public), linter and heartbeat options, and private
-- declarations made public.

public import OddDegreeKernel.HasseMinkowski.QIsotropic
public import OddDegreeKernel.HasseMinkowski.LocalGlobal

/-!
# The Hasse–Minkowski theorem for diagonal binary forms over `ℚ`

If $a x^2 + b y^2$ with $a, b \in \mathbb{Q}$ has a zero other than $(0, 0)$ over $\mathbb{R}$ and
over $\mathbb{Q}_p$ for every prime $p$, then it has one over $\mathbb{Q}$
(`Rat.exists_binary_eq_zero_of_forall_local`). Over each field the form has such a zero exactly
when $-ab$ is a square (`exists_ne_zero_mul_sq_add_mul_sq_eq_zero_iff`), and a rational number that
is a square in $\mathbb{R}$ and in every $\mathbb{Q}_p$ is a square in $\mathbb{Q}$
(`Rat.isSquare_of_isSquare_real_of_forall_isSquare_padic`).
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.HM



/-- **Hasse–Minkowski theorem for diagonal binary forms over $\mathbb{Q}$.** Let $a, b$ be rational
numbers. If $a x^2 + b y^2 = 0$ has a solution $(x, y) \neq (0, 0)$ in $\mathbb{R}^2$ and in
$\mathbb{Q}_p^2$ for every prime $p$, then it has a solution $(x, y) \neq (0, 0)$ in
$\mathbb{Q}^2$.

The source states it for $a, b \neq 0$; the Lean statement needs no such hypothesis, as the square
criterion `exists_ne_zero_mul_sq_add_mul_sq_eq_zero_iff` holds for all $a, b$.

Source: [A. V. Sutherland, *18.782 Introduction to Arithmetic Geometry* (Lecture 11, proof of
Theorem 11.12, case $n = 2$, p. 4)][sutherland2013ag-lec11]. -/
theorem Rat.exists_binary_eq_zero_of_forall_local {a b : ℚ}
    (hreal : ∃ x y : ℝ, (x, y) ≠ (0, 0) ∧ (a : ℝ) * x ^ 2 + b * y ^ 2 = 0)
    (hpadic : ∀ (p : ℕ) [Fact p.Prime], ∃ x y : ℚ_[p], (x, y) ≠ (0, 0) ∧
      (a : ℚ_[p]) * x ^ 2 + b * y ^ 2 = 0) :
    ∃ x y : ℚ, (x, y) ≠ (0, 0) ∧ a * x ^ 2 + b * y ^ 2 = 0 := by
  rw [exists_ne_zero_mul_sq_add_mul_sq_eq_zero_iff] at hreal ⊢
  refine Rat.isSquare_of_isSquare_real_of_forall_isSquare_padic ?_ fun p _ => ?_
  · push_cast
    exact hreal
  · have h := hpadic p
    rw [exists_ne_zero_mul_sq_add_mul_sq_eq_zero_iff] at h
    push_cast
    exact h

end Inputs.HM
