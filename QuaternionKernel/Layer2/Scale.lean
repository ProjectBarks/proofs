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

public import QuaternionKernel.Iface.Local
public import QuaternionKernel.Crit.Words.Family

/-!
# Choice of the depth and of the constants

The last sentence of Section 10, over the conclusion of Proposition 20 for a fixed supply
of good elements. The growth rate of the window and that of its level are independent.
-/

@[expose] public section

namespace QuaternionKernel.Layer2

open Crit Crit.Words

variable {Γ L : Type} [Group Γ]

/-- The conclusion of Proposition 20 for fixed levels and good elements. -/
def NoCover (size : L → ℝ) (good : L → Set Γ) : Prop :=
  ∀ C₁ C₈ C₉ c₁₀ : ℝ, 1 ≤ C₁ → 1 ≤ C₈ → 1 ≤ C₉ → 0 < c₁₀ →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∀ (l : L) (H : Subgroup Γ) (m : ℕ) (t : Fin m → Test H),
        Admissible size C₁ C₈ C₉ c₁₀ X l H m t → ¬ Covers (good l) t

/-- There is a window on at least `n` copies of `Φ` that catches `good`, with permutation
image of order at most `P`. -/
def HasWindow (Φ : Type) [Group Φ] (n P : ℝ) (good : Set Γ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (W : Window Γ Φ Y),
    n ≤ Fintype.card Y ∧ (Nat.card W.perm.range : ℝ) ≤ P ∧ good ⊆ W.caught

/-- A geometric family: the `j`-th window has at least `r^j` points, and its level and
permutation image are at most `A s^j`. -/
def HasFamily (Φ : Type) [Group Φ] (size : L → ℝ) (good : L → Set Γ) : Prop :=
  ∃ (lev : ℕ → L) (r s A : ℝ), 1 < r ∧ 0 ≤ s ∧
    ∀ j, size (lev j) ≤ A * s ^ j ∧ HasWindow Φ (r ^ j) (A * s ^ j) (good (lev j))

theorem six_width_le {X : ℝ} (hX : 64 ≤ X) : 6 * (width X : ℝ) ≤ X := by
  have h0 : 0 ≤ X := by linarith
  have hs : 8 ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by linarith)
  have hsq : Real.sqrt X ^ 2 = X := Real.sq_sqrt h0
  have hc : (width X : ℝ) < Real.sqrt X + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg X)
  have : 8 * Real.sqrt X ≤ Real.sqrt X * Real.sqrt X :=
    mul_le_mul_of_nonneg_right hs (by linarith)
  rw [← sq, hsq] at this
  linarith

/-- The least power of `r > 1` reaching `X ≥ 1` overshoots by at most a factor `r`. -/
theorem exists_pow_near {r X : ℝ} (hr : 1 < r) (hX : 1 ≤ X) :
    ∃ j : ℕ, X ≤ r ^ j ∧ r ^ j ≤ r * X := by
  classical
  have hex : ∃ j : ℕ, X ≤ r ^ j := (pow_unbounded_of_one_lt X hr).imp fun _ h => h.le
  have h := Nat.find_spec hex
  refine ⟨Nat.find hex, h, ?_⟩
  generalize hj : Nat.find hex = j at h
  rcases j with _ | j
  · rw [pow_zero]; exact one_le_mul_of_one_le_of_one_le hr.le hX
  · have hlt : r ^ j < X := not_le.1 (Nat.find_min hex (by rw [hj]; omega))
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hlt.le (by linarith)

/-- Any geometric growth is dominated by a power of `r^j`. -/
theorem exists_domination {r s : ℝ} (hr : 1 < r) (hs : 0 ≤ s) (A : ℝ) :
    ∃ (d : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ j, A * s ^ j ≤ B * (r ^ j) ^ d := by
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt s hr
  refine ⟨d, max A 1, le_max_right _ _, fun j => ?_⟩
  have hB : (1 : ℝ) ≤ max A 1 := le_max_right _ _
  refine mul_le_mul (le_max_left _ _) ?_ (pow_nonneg hs j) (by linarith)
  rw [← pow_mul, mul_comm, pow_mul]
  exact pow_le_pow_left₀ hs hd.le j

/-- **Conclusion of Section 10.** A geometric family of windows on copies of a fixed
nonabelian finite simple group contradicts Proposition 20. -/
theorem not_hasFamily {size : L → ℝ} {good : L → Set Γ} (hcrit : NoCover size good)
    {Φ : Type} [Group Φ] [Fintype Φ] [IsSimpleGroup Φ] (hΦ : ∃ a b : Φ, a * b ≠ b * a) :
    ¬ HasFamily Φ size good := by
  rintro ⟨lev, r, s, A, hr, hs, hw⟩
  obtain ⟨d, B, hB, hdom⟩ := exists_domination hr hs A
  have hC : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 d
  obtain ⟨X₀, hX₀⟩ := hcrit _ _ (sizeConst Φ) (decayConst Φ) hC hC (one_le_sizeConst Φ)
    (decayConst_pos Φ)
  set X : ℝ := max (max X₀ 64) (B * r ^ d)
  have hX0 : X₀ ≤ X := le_max_of_le_left (le_max_left _ _)
  have hX64 : 64 ≤ X := le_max_of_le_left (le_max_right _ _)
  have hXB : B * r ^ d ≤ X := le_max_right _ _
  obtain ⟨j, h1, h2⟩ := exists_pow_near hr (by linarith : 1 ≤ X)
  obtain ⟨hlev, Y, _, _, W, hY, hP, hcov⟩ := hw j
  have hbound : A * s ^ j ≤ X ^ ((d + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, pow_succ']
    calc A * s ^ j ≤ B * (r ^ j) ^ d := hdom j
      _ ≤ B * (r * X) ^ d := by gcongr
      _ = B * r ^ d * X ^ d := by rw [mul_pow, mul_assoc]
      _ ≤ X * X ^ d := by gcongr
  have hk : 1 ≤ width X := Nat.one_le_ceil_iff.2 (Real.sqrt_pos.2 (by linarith))
  have hY6 : 6 * width X ≤ Fintype.card Y := by
    exact_mod_cast (six_width_le hX64).trans (h1.trans hY)
  obtain ⟨m, t, hm, ht, hc⟩ := W.exists_family hΦ hk hY6
  refine hX₀ X hX0 (lev j) W.perm.ker m t
    ⟨hlev.trans hbound, inferInstance, ⟨?_⟩, ?_, ?_, ht⟩ (hcov.trans hc)
  · rw [W.index_ker]; exact Nat.card_pos.ne'
  · rw [W.index_ker]; exact hP.trans hbound
  · exact (Nat.cast_le.2 hm).trans (hP.trans hbound)

end QuaternionKernel.Layer2
