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

public import Fried.Defs

/-! Algebraic vocabulary used inside the proof. -/

@[expose] public section

namespace Fried

open Polynomial

/-- A column of a cyclic Penner datum: the entry `(i, 0)`, and also `(j, l)` when `0 < l`. -/
abbrev Col := Bool × Bool × ℕ

/-- Whether curve `b_{c,k}` crosses curve `a_{i,k'}`. -/
def crosses {m : ℕ} (c : Col) (k : ZMod m) (a : Bool × ZMod m) : Prop :=
  a = (c.1, k) ∨ (0 < c.2.2 ∧ a = (c.2.1, k + c.2.2))

/-- The generator `G_c = c(1/x) (c(x) · p)` at `x`. -/
noncomputable def gen (x : ℝ) (p : Bool → ℝ) (c : Col) (r : Bool) : ℝ :=
  let s := p c.1 + (if 0 < c.2.2 then x ^ c.2.2 * p c.2.1 else 0)
  (if r = c.1 then s else 0) + (if 0 < c.2.2 ∧ r = c.2.1 then (x ^ c.2.2)⁻¹ * s else 0)

/-- A two-row cyclic Penner datum solving `H(x) p = (x^m + x^(-m) - 2) p`.
The map `g_k` twists `b_{c,k}` negatively `n c` times, then each `a_{i,k}` positively once. -/
structure CyclicDatum (x : ℝ) where
  m : ℕ
  three_le : 3 ≤ m
  cols : Finset Col
  n : Col → ℕ
  p : Bool → ℝ
  p_pos : ∀ i, 0 < p i
  n_pos : ∀ c ∈ cols, 0 < n c
  delay_lt : ∀ c ∈ cols, 2 * c.2.2 < m
  has_single : (false, false, 0) ∈ cols
  has_next : ∀ i, (i, i, 1) ∈ cols
  has_link : (false, true, 1) ∈ cols
  solves : ∀ r, ∑ c ∈ cols, (n c : ℝ) * gen x p c r = (x ^ m + (x ^ m)⁻¹ - 2) * p r

/-- The Penner matrix `M = ∏ (I + D_v Ω)` of a word, first letter acting first.
`Ω` is a general geometric intersection matrix. -/
def penner {V : Type} [Fintype V] [DecidableEq V] (Ω : Matrix V V ℕ) (w : List V) : Matrix V V ℕ :=
  (w.reverse.map fun v => (1 : Matrix V V ℕ) + Matrix.of fun u t => if u = v then Ω v t else 0).prod

/-- The block matrix `[[0, Ω], [Ωᵀ, 0]]`. -/
def bipartiteAdj {A B : Type} (Ω : Matrix A B ℕ) : Matrix (A ⊕ B) (A ⊕ B) ℕ :=
  Matrix.fromBlocks 0 Ω Ω.transpose 0

/-- A product of the matrices `[[1, r], [0, 1]]` (`true`) and `[[1, 0], [-r, 1]]` (`false`)
of Thurston's construction. -/
noncomputable def thurstonWord (r : ℝ) (w : List Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  (w.map fun b => if b then !![1, r; 0, 1] else !![1, 0; -r, 1]).prod

/-- The algebraic side of Liechti–Pankau, Lemma 9: a connected simple bipartite graph whose
adjacency matrix has spectral radius `r`, and a Thurston word whose eigenvalue of largest
modulus is `ρ` or `-ρ`. -/
def ThurstonRealizes (ρ : ℝ) : Prop :=
  ∃ (a b : ℕ) (Ω : Matrix (Fin a) (Fin b) ℕ) (r : ℝ) (v : Fin a ⊕ Fin b → ℝ) (w : List Bool),
    0 < a ∧ 0 < b ∧ (∀ i j, Ω i j ≤ 1) ∧ 2 < r ∧ 1 < ρ ∧ (∀ i, 0 < v i) ∧
    ((bipartiteAdj Ω).map (fun k : ℕ => (k : ℝ))).mulVec v = r • v ∧
    (∃ k : ℕ, ∀ i j, 0 < ((1 + bipartiteAdj Ω) ^ k) i j) ∧
    (∃ (s : ℝ) (u : Fin 2 → ℝ), (s = ρ ∨ s = -ρ) ∧ u ≠ 0 ∧ (thurstonWord r w).mulVec u = s • u) ∧
    ∀ (z : ℂ) (y : Fin 2 → ℂ), y ≠ 0 →
      ((thurstonWord r w).map (fun x : ℝ => (x : ℂ))).mulVec y = z • y → ‖z‖ ≤ ρ

end Fried
