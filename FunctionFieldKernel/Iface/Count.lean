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

public import FunctionFieldKernel.Iface.Family

/-!
# Cells, clean pairs and the class number bound
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open IsDedekindDomain

namespace KernelCore

noncomputable section

section Count

variable {k : Type} [Field k] [FFld k] [RatF k]

/-- The cell `z₀ + M · {u : deg u < n}`. -/
def cell (M z₀ : OInt k) (n : ℕ) : Set (OInt k) :=
  {z | ∃ u : OInt k, (toPoly u).degree < n ∧ z = z₀ + M * u}

variable (k) in
/-- The size `X = q^n` of a cell. -/
def cellSize (n : ℕ) : ℝ := (qcard k : ℝ) ^ n

variable (k) in
/-- **Class number bound.** Every real quadratic extension `L = k(√F)`, `F` squarefree,
satisfies `|Cl(L)| Reg_L ≥ c √Nm(F) / (deg F + 1)^e`. -/
def ClassBound : Prop :=
  ∃ (c : ℝ) (e : ℕ), 0 < c ∧
    ∀ (L : Type) [Field L] [FFld L] [Algebra k L] (F : OInt k), IsQuad (F : k) L →
      Compat k L → Squarefree F → InfSq (F : k) →
      c * √(absNm (Ideal.span {F})) / ((pdeg F : ℝ) + 1) ^ e ≤ hR F L

end Count

namespace Fixed

variable {Z : Setup} (B : Fixed Z)

/-- Admissible moduli for the count of clean pairs. -/
def GoodModulus (Qv : Finset (Place Z.k)) (M : OInt Z.k) : Prop :=
  M ≠ 0 ∧ (∀ v : Place Z.k, M ∈ v.asIdeal ↔ v ∈ B.T₀ ∨ v ∈ Qv) ∧
    prodV B.q₀ ^ 2 ∣ Ideal.span {M}

/-- **Count of clean pairs** for admissible sets of size `m`. -/
def CleanCount (m : ℕ) : Prop :=
  ∃ (c₉ η : ℝ) (e : ℕ), 0 < c₉ ∧ 0 < η ∧
    ∀ Qv, B.AdmSet m Qv → ∀ M, B.GoodModulus Qv M → ∃ X₀ : ℝ,
      ∀ (A c z₀ : OInt Z.k) (n : ℕ), X₀ ≤ cellSize Z.k n → FamParams Z A c →
        (∀ z ∈ cell M z₀ n, B.Shaped A c z ∧ FamSplits Qv A c z ∧
          1 < absNm (B.cls z) ∧ absNm (B.cls z) ≤ cellSize Z.k n ^ (1 + η) ∧
          1 < absNm (B.cls (famH A c z)) ∧
          absNm (B.cls (famH A c z)) ≤ cellSize Z.k n ^ (1 + η)) →
        ∃ U : Finset (OInt Z.k), (↑U ⊆ cell M z₀ n) ∧
          c₉ * cellSize Z.k n / Real.log (cellSize Z.k n) ^ e ≤ U.card ∧
          ∀ z ∈ U, Squarefree (B.cls (radF A c z)) ∧ B.Clean Qv z (famH A c z)

end Fixed

end

end KernelCore
