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

public import Fried.Thurston.Conj

/-! Scaling of the rectangles in Thurston's construction. Row `i` has height `h i` and column
`j` has width `l j`, both read off the positive eigenvector. Then every horizontal cylinder
has circumference `r` times its height and every vertical cylinder has circumference `r`
times its width, so one full twist of each cylinder is the shear by `r`. -/

@[expose] public section

namespace Fried.Thurston

open Matrix

/-- The data inside `ThurstonRealizes ρ`. -/
structure Datum (ρ : ℝ) where
  a : ℕ
  b : ℕ
  Ω : Matrix (Fin a) (Fin b) ℕ
  r : ℝ
  v : Fin a ⊕ Fin b → ℝ
  w : List Bool
  s : ℝ
  u : Fin 2 → ℝ
  a_pos : 0 < a
  b_pos : 0 < b
  simple : ∀ i j, Ω i j ≤ 1
  two_lt : 2 < r
  one_lt : 1 < ρ
  v_pos : ∀ i, 0 < v i
  eig : ((bipartiteAdj Ω).map (fun k : ℕ => (k : ℝ))) *ᵥ v = r • v
  conn : ∃ k : ℕ, ∀ i j, 0 < ((1 + bipartiteAdj Ω) ^ k) i j
  sign : s = ρ ∨ s = -ρ
  u_ne : u ≠ 0
  u_eig : (thurstonWord r w) *ᵥ u = s • u

theorem nonempty_datum {ρ : ℝ} (h : ThurstonRealizes ρ) : Nonempty (Datum ρ) := by
  obtain ⟨a, b, Ω, r, v, w, ha, hb, hΩ, hr, hρ, hv, he, hc, ⟨s, u, hs, hu, hsu⟩, -⟩ := h
  exact ⟨⟨a, b, Ω, r, v, w, s, u, ha, hb, hΩ, hr, hρ, hv, he, hc, hs, hu, hsu⟩⟩

theorem row_sum {A B : Type} [Fintype A] [Fintype B] {Ω : Matrix A B ℕ} {r : ℝ}
    {v : A ⊕ B → ℝ} (he : ((bipartiteAdj Ω).map (fun k : ℕ => (k : ℝ))) *ᵥ v = r • v)
    (i : A) : ∑ j, (Ω i j : ℝ) * v (.inr j) = r * v (.inl i) := by
  simpa [mulVec, dotProduct, Fintype.sum_sum_type, bipartiteAdj] using congrFun he (.inl i)

theorem col_sum {A B : Type} [Fintype A] [Fintype B] {Ω : Matrix A B ℕ} {r : ℝ}
    {v : A ⊕ B → ℝ} (he : ((bipartiteAdj Ω).map (fun k : ℕ => (k : ℝ))) *ᵥ v = r • v)
    (j : B) : ∑ i, (Ω i j : ℝ) * v (.inl i) = r * v (.inr j) := by
  simpa [mulVec, dotProduct, Fintype.sum_sum_type, bipartiteAdj] using congrFun he (.inr j)

namespace Datum

variable {ρ : ℝ} (D : Datum ρ)

/-- Height of row `i`. -/
def h (i : Fin D.a) : ℝ := D.v (.inl i)

/-- Width of column `j`. -/
def l (j : Fin D.b) : ℝ := D.v (.inr j)

/-- A crossing, carrying one rectangle. -/
abbrev Cross : Type := {p : Fin D.a × Fin D.b // D.Ω p.1 p.2 = 1}

theorem r_pos : 0 < D.r := by linarith [D.two_lt]
theorem h_pos (i : Fin D.a) : 0 < D.h i := D.v_pos _
theorem l_pos (j : Fin D.b) : 0 < D.l j := D.v_pos _

theorem sum_filter_eq {n : ℕ} (f : Fin n → ℕ) (hf : ∀ k, f k ≤ 1) (g : Fin n → ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k => f k = 1), g k = ∑ k, (f k : ℝ) * g k := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := hf k
  interval_cases f k <;> simp

/-- Circumference of the horizontal cylinder of row `i`. -/
theorem row_circ (i : Fin D.a) :
    ∑ j ∈ Finset.univ.filter (fun j => D.Ω i j = 1), D.l j = D.r * D.h i := by
  rw [sum_filter_eq _ (D.simple i)]; exact row_sum D.eig i

/-- Circumference of the vertical cylinder of column `j`. -/
theorem col_circ (j : Fin D.b) :
    ∑ i ∈ Finset.univ.filter (fun i => D.Ω i j = 1), D.h i = D.r * D.l j := by
  rw [sum_filter_eq _ (fun i => D.simple i j)]; exact col_sum D.eig j

theorem row_nonempty (i : Fin D.a) : ∃ j, D.Ω i j = 1 := by
  by_contra hn
  push Not at hn
  have := D.row_circ i
  rw [Finset.sum_eq_zero (fun j hj => absurd (Finset.mem_filter.1 hj).2 (hn j))] at this
  have := mul_pos D.r_pos (D.h_pos i)
  linarith

theorem col_nonempty (j : Fin D.b) : ∃ i, D.Ω i j = 1 := by
  by_contra hn
  push Not at hn
  have := D.col_circ j
  rw [Finset.sum_eq_zero (fun i hi => absurd (Finset.mem_filter.1 hi).2 (hn i))] at this
  have := mul_pos D.r_pos (D.l_pos j)
  linarith

/-- One full twist of a horizontal cylinder is the shear `letter r true`. -/
theorem row_twist (i : Fin D.a) (x y : ℝ) :
    let C := ∑ j ∈ Finset.univ.filter (fun j => D.Ω i j = 1), D.l j
    ![x + C / D.h i * y, y] = letter D.r true *ᵥ ![x, y] := by
  simp only [D.row_circ, mul_div_cancel_right₀ _ (D.h_pos i).ne']
  ext k; fin_cases k <;> simp [letter, mulVec, dotProduct, Fin.sum_univ_two]

/-- One full twist of a vertical cylinder is the shear `letter r false`. -/
theorem col_twist (j : Fin D.b) (x y : ℝ) :
    let C := ∑ i ∈ Finset.univ.filter (fun i => D.Ω i j = 1), D.h i
    ![x, y - C / D.l j * x] = letter D.r false *ᵥ ![x, y] := by
  simp only [D.col_circ, mul_div_cancel_right₀ _ (D.l_pos j).ne']
  ext k; fin_cases k <;> simp [letter, mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem conj : ∃ (G H : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧ G.det = 1 ∧
    G * H = 1 ∧ H * G = 1 ∧ G * thurstonWord D.r D.w * H = ε • !![ρ, 0; 0, ρ⁻¹] :=
  exists_conj_thurstonWord D.one_lt D.sign D.u_ne D.u_eig

end Datum

/-- Composing maps whose derivatives are those of the letters gives the derivative of the
word. The first letter of the word acts last, as in `thurstonWord`. -/
theorem compose_word {M : Type} (f : Bool → M) (comp : M → M → M) (one : M)
    (Der : M → Matrix (Fin 2) (Fin 2) ℝ → Prop) (r : ℝ)
    (hone : Der one 1) (hcomp : ∀ g g' A B, Der g A → Der g' B → Der (comp g g') (A * B))
    (hf : ∀ b, Der (f b) (letter r b)) (w : List Bool) :
    Der (w.foldr (fun b g => comp (f b) g) one) (thurstonWord r w) := by
  induction w with
  | nil => exact hone
  | cons b w ih => exact hcomp _ _ _ _ (hf b) ih

end Fried.Thurston
