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

/-!
# Counting in progressions
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace PlaneLib.Sv

open Finset

/-- The difference of two ceilings is within one of the difference. -/
theorem abs_ceil_sub_ceil_sub_le (x y : ℝ) :
    |((⌈y⌉ - ⌈x⌉ : ℤ) : ℝ) - (y - x)| ≤ 1 := by
  push_cast
  rw [abs_le]
  constructor <;> linarith [Int.le_ceil x, Int.le_ceil y, Int.ceil_lt_add_one x,
    Int.ceil_lt_add_one y]

/-- The number of points of the coset `r + M ℤ` in the closed interval
`[a, b]` is `(b - a) / M` up to an error of at most one. -/
theorem abs_card_coset_Icc_sub_le {a b M : ℝ} (hab : a ≤ b) (hM : 0 < M) (r : ℝ) :
    |((Icc ⌈(a - r) / M⌉ ⌊(b - r) / M⌋).card : ℝ) - (b - a) / M| ≤ 1 := by
  set x := (a - r) / M with hx
  set y := (b - r) / M with hy
  have hxy : x ≤ y := div_le_div_of_nonneg_right (by linarith) hM.le
  have e : (b - a) / M = y - x := by rw [hx, hy]; ring
  rw [e, Int.card_Icc]
  have h1 := Int.le_ceil x
  have h2 := Int.ceil_lt_add_one x
  have h3 := Int.floor_le y
  have h4 := Int.lt_floor_add_one y
  rcases le_or_gt 0 (⌊y⌋ + 1 - ⌈x⌉) with h | h
  · have : (((⌊y⌋ + 1 - ⌈x⌉).toNat : ℕ) : ℝ) = ((⌊y⌋ + 1 - ⌈x⌉ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
    rw [this]; push_cast
    rw [abs_le]; constructor <;> linarith
  · rw [Int.toNat_of_nonpos h.le]
    have : (⌊y⌋ : ℝ) + 2 ≤ ⌈x⌉ := by exact_mod_cast (by omega : ⌊y⌋ + 2 ≤ ⌈x⌉)
    rw [abs_le]; push_cast; constructor <;> linarith

/-- Membership in the index set used in `abs_card_coset_Icc_sub_le`. -/
theorem mem_coset_Icc {a b M : ℝ} (hM : 0 < M) (r : ℝ) (k : ℤ) :
    k ∈ Icc ⌈(a - r) / M⌉ ⌊(b - r) / M⌋ ↔ a ≤ r + M * k ∧ r + M * k ≤ b := by
  rw [mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hM, le_div_iff₀ hM]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The number of integers in `[a, b)` congruent to `r` modulo `M` is `(b - a) / M` up to one. -/
theorem abs_card_Ico_modEq_sub_le {a b M : ℤ} (hab : a ≤ b) (hM : 0 < M) (r : ℤ) :
    |(((Ico a b).filter fun x => x ≡ r [ZMOD M]).card : ℝ) - ((b : ℝ) - a) / M| ≤ 1 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hc := Int.Ico_filter_modEq_card a b hM r
  have hceil : ∀ t : ℤ, ⌈(t : ℚ) / (M : ℚ)⌉ = ⌈(t : ℝ) / (M : ℝ)⌉ := fun t => by
    rw [← Rat.ceil_cast (α := ℝ)]; push_cast; rfl
  rw [← Int.cast_sub, ← Int.cast_sub, hceil, hceil] at hc
  have hle : ⌈((a - r : ℤ) : ℝ) / (M : ℝ)⌉ ≤ ⌈((b - r : ℤ) : ℝ) / (M : ℝ)⌉ :=
    Int.ceil_mono (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : a - r ≤ b - r)) hM'.le)
  rw [max_eq_left (sub_nonneg.mpr hle)] at hc
  have hc' : ((((Ico a b).filter fun x => x ≡ r [ZMOD M]).card : ℕ) : ℝ) =
      ((⌈((b - r : ℤ) : ℝ) / (M : ℝ)⌉ - ⌈((a - r : ℤ) : ℝ) / (M : ℝ)⌉ : ℤ) : ℝ) := by
    rw [← hc]; simp
  rw [hc']
  convert abs_ceil_sub_ceil_sub_le (((a - r : ℤ) : ℝ) / M) (((b - r : ℤ) : ℝ) / M) using 2
  push_cast; ring

/-- The same for natural numbers. -/
theorem abs_card_Ico_modEq_nat_sub_le {a b M : ℕ} (hab : a ≤ b) (hM : 0 < M) (r : ℕ) :
    |(((Ico a b).filter fun x => x ≡ r [MOD M]).card : ℝ) - ((b : ℝ) - a) / M| ≤ 1 := by
  rw [← card_map (f := (Nat.castEmbedding : ℕ ↪ ℤ)), Nat.Ico_filter_modEq_cast]
  simpa using abs_card_Ico_modEq_sub_le (a := a) (b := b) (M := M) (by exact_mod_cast hab)
    (by exact_mod_cast hM) r

end PlaneLib.Sv
