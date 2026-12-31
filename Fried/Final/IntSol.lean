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

/-! A homogeneous linear system with integer coefficients and a positive real solution has a
positive integer solution. -/

@[expose] public section

namespace Fried.Final

open Finset

/-- If the integer combinations `∑ c, M r c * v c` vanish for a positive real vector `v`, they
vanish for some positive integer vector. -/
theorem exists_pos_nat_sol {R C : Type} [Fintype R] [Fintype C] (M : R → C → ℤ) (v : C → ℝ)
    (hv : ∀ c, 0 < v c) (hM : ∀ r, ∑ c, (M r c : ℝ) * v c = 0) :
    ∃ w : C → ℕ, (∀ c, 0 < w c) ∧ ∀ r, ∑ c, M r c * (w c : ℤ) = 0 := by
  -- rescale so that every coordinate is at least `2`
  set s : ℝ := 2 * (1 + ∑ c, (v c)⁻¹) with hs
  have hs0 : 0 ≤ ∑ c, (v c)⁻¹ := sum_nonneg fun c _ => (inv_pos.2 (hv c)).le
  have hsv : ∀ c, 2 ≤ s * v c := fun c => by
    have h1 : (v c)⁻¹ ≤ ∑ c, (v c)⁻¹ :=
      single_le_sum (f := fun c => (v c)⁻¹) (fun c _ => (inv_pos.2 (hv c)).le) (mem_univ c)
    have h2 : (v c)⁻¹ * v c = 1 := inv_mul_cancel₀ (hv c).ne'
    have := hv c
    rw [hs]; nlinarith
  set N : ℕ := 1 + ∑ r, ∑ c, (M r c).natAbs with hN
  have hN0 : 0 < N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  let e := Fintype.equivFin C
  obtain ⟨j, k, hk, -, hj⟩ := Real.exists_pi_nat_abs_mul_sub_lt (fun i => s * v (e.symm i)) hN0
  let J : C → ℤ := fun c => j (e c)
  have hJ : ∀ c, |(k : ℝ) * (s * v c) - J c| < 1 / N := fun c => by simpa [J] using hj (e c)
  have hinv : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hN1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : ∀ c, 0 < J c := fun c => by
    have h1 := (abs_lt.1 (hJ c)).2
    have h2 : (0 : ℝ) < J c := by nlinarith [hsv c]
    exact_mod_cast h2
  refine ⟨fun c => (J c).toNat, fun c => by have := hpos c; dsimp only; omega, fun r => ?_⟩
  have hcast : ∀ c, ((J c).toNat : ℤ) = J c := fun c => Int.toNat_of_nonneg (hpos c).le
  simp only [hcast]
  have hrow : ((∑ c, (M r c).natAbs : ℕ) : ℝ) < N := by
    have : ∑ c, (M r c).natAbs ≤ ∑ r, ∑ c, (M r c).natAbs :=
      single_le_sum (f := fun r => ∑ c, (M r c).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ r)
    exact_mod_cast (show ∑ c, (M r c).natAbs < N by omega)
  have hzero : ∑ c, (M r c : ℝ) * ((k : ℝ) * (s * v c)) = 0 := by
    have : ∑ c, (M r c : ℝ) * ((k : ℝ) * (s * v c)) = k * s * ∑ c, (M r c : ℝ) * v c := by
      rw [mul_sum]; exact sum_congr rfl fun c _ => by ring
    rw [this, hM, mul_zero]
  have hbound : |((∑ c, M r c * J c : ℤ) : ℝ)| < 1 := by
    have e1 : ((∑ c, M r c * J c : ℤ) : ℝ) = ∑ c, (M r c : ℝ) * (J c - k * (s * v c)) := by
      simp only [mul_sub, sum_sub_distrib, hzero, sub_zero]; push_cast; rfl
    rw [e1]
    calc |∑ c, (M r c : ℝ) * (J c - k * (s * v c))|
        ≤ ∑ c, |(M r c : ℝ) * (J c - k * (s * v c))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ c, ((M r c).natAbs : ℝ) * (1 / N) := sum_le_sum fun c _ => by
          rw [abs_mul, abs_sub_comm, Nat.cast_natAbs, Int.cast_abs]
          exact mul_le_mul_of_nonneg_left (hJ c).le (abs_nonneg _)
      _ = ((∑ c, (M r c).natAbs : ℕ) : ℝ) / N := by push_cast; rw [← sum_mul]; ring
      _ < 1 := by rw [div_lt_one (by linarith)]; exact hrow
  have : |∑ c, M r c * J c| < 1 := by exact_mod_cast hbound
  exact Int.abs_lt_one_iff.1 this

end Fried.Final
