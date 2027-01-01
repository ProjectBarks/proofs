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

public import FunctionFieldKernel.Abelian.Window

/-!
# Choosing the scale of the windows

For a finite family of windows growing superlinearly, and every large `X`, one common
radius `n ≤ ε X` makes every shallow element displace at least `X` dimensions.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace AbelianLayer

open Module Filter

/-- A single window: for large `X` some radius `n ≤ ε X` gives displacement at least `X`. -/
theorem Seed.exists_scale {F V G H : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [Group G] [Group H] {L : Loc H} {ρ : Representation F G V} {ι : H →* G} {Kc R : Subgroup G}
    (S : Seed L ρ ι R) (P : Amb L ι Kc R) (hs : L.Smooth ρ ι) (c M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, ⌊ε * X⌋₊ ≤ n → ∀ s, Seed.Generates L ι Kc c M s →
      X ≤ dispRank ρ (S.win Kc n) s := by
  obtain ⟨n₀, hn₀⟩ := S.le_dispRank P hs c M
  obtain ⟨n₁, hn₁⟩ := S.growth P hs ⌈(4 * M + 1 : ℝ) / ε⌉₊
  filter_upwards [eventually_ge_atTop ((max n₀ n₁ : ℕ) / ε), eventually_ge_atTop (0 : ℝ)]
    with X hX hX0 n hn s hgen
  have h1 : max n₀ n₁ ≤ n := le_trans (Nat.le_floor (by rwa [div_le_iff₀ hε, mul_comm] at hX)) hn
  have h2 := hn₀ n (le_trans (le_max_left _ _) h1) s hgen
  have h3 := hn₁ n (le_trans (le_max_right _ _) h1)
  have h4 : (4 * M + 1 : ℝ) / ε ≤ ⌈(4 * M + 1 : ℝ) / ε⌉₊ := Nat.le_ceil _
  have h5 : ε * X ≤ (n : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast Nat.succ_le_succ hn)
  have h6 : (4 * M + 1 : ℝ) * X ≤ finrank F (S.win Kc n) := by
    calc (4 * M + 1 : ℝ) * X = (4 * M + 1 : ℝ) / ε * (ε * X) := by field_simp
      _ ≤ (⌈(4 * M + 1 : ℝ) / ε⌉₊ : ℝ) * ((n : ℝ) + 1) := by gcongr
      _ ≤ _ := by exact_mod_cast h3
  have h7 : (finrank F (S.win Kc n) : ℝ) ≤ (4 * M + 1 : ℝ) * dispRank ρ (S.win Kc n) s := by
    exact_mod_cast h2
  exact le_of_mul_le_mul_left (h6.trans h7) (by positivity)

/-- A common radius for finitely many windows, each possibly on its own local group. -/
theorem exists_common_scale {κ : Type*} [Finite κ] (Q : κ → ℕ → ℝ → Prop) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i, ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, ⌊ε * X⌋₊ ≤ n → Q i n X) :
    ∀ᶠ X : ℝ in atTop, ∃ n : ℕ, (n : ℝ) ≤ ε * X ∧ ∀ i, Q i n X := by
  filter_upwards [eventually_all.2 h, eventually_ge_atTop (0 : ℝ)] with X hX hX0
  exact ⟨⌊ε * X⌋₊, Nat.floor_le (by positivity), fun i => hX i _ le_rfl⟩

end AbelianLayer
