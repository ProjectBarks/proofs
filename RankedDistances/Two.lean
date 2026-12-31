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

public import RankedDistances.Basic

/-!
# Two points in each group

Every `2 × 2` order is realizable on the line (`realizable_two`).
-/

@[expose] public section

namespace RankedDistances.Proof

open Finset

theorem two_of_tr {ι κ : Type*} {d : ℕ} {M : ι → κ → ℝ} (hN : Realizable d (tr M)) : Realizable d M := by
  obtain ⟨p, q, hpq⟩ := hN
  refine ⟨q, p, fun i j k l => ?_⟩
  rw [dist_comm (q i), dist_comm (q k)]
  exact hpq j i l k

theorem two_of_perm {ι κ : Type*} {d : ℕ} {M : ι → κ → ℝ} (s : Equiv.Perm ι) (t : Equiv.Perm κ)
    (hN : Realizable d fun i j => M (s i) (t j)) : Realizable d M := by
  obtain ⟨p, q, hpq⟩ := hN
  refine ⟨p ∘ s.symm, q ∘ t.symm, fun i j k l => ?_⟩
  simpa using hpq (s.symm i) (t.symm j) (s.symm k) (t.symm l)

/-- Points on a line, given by real numbers. -/
theorem two_line {M : Fin 2 → Fin 2 → ℝ} (p q : Fin 2 → ℝ)
    (h : ∀ i j k l, |p i - q j| < |p k - q l| ↔ M i j < M k l) : Realizable 1 M := by
  refine ⟨fun i => WithLp.toLp 2 fun _ => p i, fun j => WithLp.toLp 2 fun _ => q j, fun i j k l => ?_⟩
  simpa [EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs] using h i j k l

/-- The smallest cell is (0,0) and the cell (0,1) is below (1,0): three places for the cell (1,1). -/
theorem two_aux (M : Fin 2 → Fin 2 → ℝ) (hM : Inj M) (h1 : M 0 0 < M 0 1) (h2 : M 0 1 < M 1 0) (h3 : M 0 0 < M 1 1) :
    Realizable 1 M := by
  have n1 : M 1 1 ≠ M 0 1 := fun h => by simpa using hM (a₁ := (1, 1)) (a₂ := (0, 1)) h
  have n2 : M 1 1 ≠ M 1 0 := fun h => by simpa using hM (a₁ := (1, 1)) (a₂ := (1, 0)) h
  rcases lt_or_gt_of_ne n1 with a | a
  · refine two_line ![0, 3] ![0, 2] fun i j k l => ?_
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [abs_of_pos, abs_of_neg] <;> linarith
  rcases lt_or_gt_of_ne n2 with b | b
  · refine two_line ![0, 3] ![0, 1] fun i j k l => ?_
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [abs_of_pos, abs_of_neg] <;> linarith
  · refine two_line ![1, 3] ![1, 0] fun i j k l => ?_
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [abs_of_pos, abs_of_neg] <;> linarith

theorem two_perm : ∀ i : Fin 2, ∃ s : Equiv.Perm (Fin 2), s 0 = i := by decide

/-- Two points and two points on a line. -/
theorem realizable_two (M : Fin 2 → Fin 2 → ℝ) (hM : Inj M) : Realizable 1 M := by
  obtain ⟨⟨i, j⟩, hmin⟩ := Finite.exists_min fun x : Fin 2 × Fin 2 => M x.1 x.2
  obtain ⟨s, rfl⟩ := two_perm i
  obtain ⟨t, rfl⟩ := two_perm j
  have lt : ∀ a b, (a, b) ≠ ((0 : Fin 2), (0 : Fin 2)) → M (s 0) (t 0) < M (s a) (t b) := by
    intro a b hab
    refine lt_of_le_of_ne (hmin (s a, t b)) fun h => hab ?_
    have := hM (a₁ := (s 0, t 0)) (a₂ := (s a, t b)) h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
    rw [← this.1, ← this.2]
  have hi : Inj fun i j => M (s i) (t j) := by
    intro x y hxy
    have := hM (a₁ := (s x.1, t x.2)) (a₂ := (s y.1, t y.2)) hxy
    simpa [Prod.ext_iff] using this
  apply two_of_perm s t
  have ne : M (s 0) (t 1) ≠ M (s 1) (t 0) := fun h => by simpa using hi (a₁ := (0, 1)) (a₂ := (1, 0)) h
  rcases lt_or_gt_of_ne ne with h | h
  · exact two_aux _ hi (lt 0 1 (by simp)) h (lt 1 1 (by simp))
  · apply two_of_tr
    refine two_aux _ ?_ (lt 1 0 (by simp)) h (lt 1 1 (by simp))
    intro x y hxy
    have := hi (a₁ := (x.2, x.1)) (a₂ := (y.2, y.1)) hxy
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.2 this.1

end RankedDistances.Proof
