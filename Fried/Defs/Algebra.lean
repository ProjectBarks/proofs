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

public import Mathlib

/-! Algebraic definitions used by the main statements. -/

@[expose] public section


namespace Fried

open Polynomial

/-- `z` is a Galois conjugate of `lam` over `ℚ` (including `lam` itself). -/
def IsConj (lam : ℝ) (z : ℂ) : Prop := aeval z (minpoly ℚ lam) = 0

/-- A bi-Perron number, as in Liechti and Pankau, arXiv:2009.03647, §1: an algebraic unit `lam > 1`
every other Galois conjugate of which is `±1/lam` or lies strictly inside the annulus
`1/lam < |z| < lam`. -/
def IsBiPerron (lam : ℝ) : Prop :=
  1 < lam ∧ IsIntegral ℤ lam ∧ IsIntegral ℤ lam⁻¹ ∧
    ∀ z : ℂ, IsConj lam z → z ≠ (lam : ℂ) →
      z = ((lam⁻¹ : ℝ) : ℂ) ∨ z = ((-lam⁻¹ : ℝ) : ℂ) ∨ (lam⁻¹ < ‖z‖ ∧ ‖z‖ < lam)

/-- The hypothesis of Fried's Problem 2 (Ergodic Theory Dynam. Systems 5 (1985), pp. 543–544),
in Fried's wording: `β > 1` is an algebraic unit (`β` and `1/β` are algebraic integers), every
algebraic conjugate `z` of `β` lies in the closed annulus `1/β ≤ |z| ≤ β`, at most one conjugate
lies on the outer boundary `|z| = β`, and at most one lies on the inner boundary `|z| = 1/β`. -/
def FriedCondition (β : ℝ) : Prop :=
  1 < β ∧ IsIntegral ℤ β ∧ IsIntegral ℤ β⁻¹ ∧
    (∀ z : ℂ, IsConj β z → β⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ β) ∧
    (∀ z w : ℂ, IsConj β z → IsConj β w → ‖z‖ = β → ‖w‖ = β → z = w) ∧
    (∀ z w : ℂ, IsConj β z → IsConj β w → ‖z‖ = β⁻¹ → ‖w‖ = β⁻¹ → z = w)

open Classical in
/-- The power of `lam` realized in Theorem 1: `lam ^ 2` when `-1/lam` is a conjugate of `lam`,
and `lam` otherwise. -/
noncomputable def mu (lam : ℝ) : ℝ := if IsConj lam ((-lam⁻¹ : ℝ) : ℂ) then lam ^ 2 else lam

/-- The trace field `ℚ(lam + 1/lam)`, in the sense of Lanneau and Liechti, arXiv:2202.05547, §1. -/
noncomputable def traceField (lam : ℝ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {lam + lam⁻¹}

end Fried
