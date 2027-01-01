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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Elementary estimates for Lemma 14

Iteration of a contraction and the passage from `(1 - a)^T` to `exp (-a T)`.
-/

@[expose] public section

namespace Crit.Tests

/-- Iterating a one-step contraction bound on an invariant class of objects. -/
theorem iterate_le_pow_mul {α : Type*} (step : α → α) (N : α → ℝ) (good : α → Prop) {r : ℝ}
    (hr : 0 ≤ r) (hgood : ∀ x, good x → good (step x))
    (hstep : ∀ x, good x → N (step x) ≤ r * N x) {x : α} (hx : good x) (T : ℕ) :
    N (step^[T] x) ≤ r ^ T * N x := by
  induction T generalizing x with
  | zero => simp
  | succ T ih =>
    rw [Function.iterate_succ_apply, pow_succ, mul_assoc]
    exact (ih (hgood x hx)).trans (mul_le_mul_of_nonneg_left (hstep x hx) (pow_nonneg hr T))

/-- `(1 - a)^T ≤ exp (-a T)` when `a ≤ 1`. -/
theorem one_sub_pow_le_exp {a : ℝ} (ha : a ≤ 1) (T : ℕ) :
    (1 - a) ^ T ≤ Real.exp (-(a * T)) := by
  have h : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  calc (1 - a) ^ T ≤ Real.exp (-a) ^ T := pow_le_pow_left₀ (by linarith) h T
    _ = Real.exp (-(a * T)) := by rw [← Real.exp_nat_mul]; ring_nf

end Crit.Tests
