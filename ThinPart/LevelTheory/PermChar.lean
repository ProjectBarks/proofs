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

public import ThinPart.LevelTheory.Chars
public import ThinPart.LevelTheory.ZetaSum

@[expose] public section

set_option linter.all false

/-!
# The permutation character of a subgroup

The representation-theoretic core of Proposition 6.4, for a finite group `G` and a subgroup
given by an injective homomorphism `φ : H →* G`.
-/

namespace LevelTheory

open Finset Real

noncomputable section

variable {G : Type*} [Group G] [Fintype G]

/-- The representation zeta function of a finite group. -/
def zeta (G : Type*) [Group G] [Fintype G] (σ : ℝ) : ℝ := ∑ i : Irr G, (deg i : ℝ) ^ (-σ)

theorem zeta_nonneg (σ : ℝ) : 0 ≤ zeta G σ := sum_nonneg fun _ _ => by positivity

variable {H : Type*} [Group H] [Fintype H] {φ : H →* G}

/-- Dimension of the invariants of `H` in `chi i`. -/
def invDim (φ : H →* G) (i : Irr G) : ℕ := mult φ i (triv H)

theorem invDim_le (i : Irr G) : invDim φ i ≤ deg i := by
  rw [deg_eq_sum_mult φ i]
  simpa [invDim] using single_le_sum (f := fun j => mult φ i j * deg j) (fun _ _ => Nat.zero_le _)
    (mem_univ (triv H))

/-- The permutation character: `[G : H]` times the average of the indicator of `H` over
conjugates. -/
def permChar (φ : H →* G) (g : G) : ℝ :=
  (Nat.card H : ℝ)⁻¹ * ∑ u : G, (ind (u * g * u⁻¹ ∈ Set.range φ)).re

omit [Fintype G] in
theorem ext0_one (hφ : Function.Injective φ) (g : G) :
    ext0 φ (fun _ => 1) g = ind (g ∈ Set.range φ) := by
  by_cases h : g ∈ Set.range φ
  · obtain ⟨h', rfl⟩ := h
    rw [ext0_apply hφ, ind_pos ⟨h', rfl⟩]
  · rw [ext0_of_notMem h, ind_neg h]

theorem re_ind (P : Prop) [Decidable P] : (ind P).re = if P then 1 else 0 := by
  by_cases h : P <;> simp [ind, h]

theorem permChar_eq (hφ : Function.Injective φ) (g : G) :
    (permChar φ g : ℂ) = ∑ i : Irr G, (invDim φ i : ℂ) * chi i g := by
  simp only [invDim]
  rw [← induce_chi, induce, conjSum, show chi (triv H) = fun _ => 1 from funext chi_triv]
  simp only [ext0_one hφ, permChar]
  push_cast
  congr 1
  refine sum_congr rfl fun u _ => ?_
  unfold ind; split_ifs <;> simp

theorem sum_invDim_mul_deg (hφ : Function.Injective φ) :
    ∑ i : Irr G, (invDim φ i : ℝ) * deg i = Nat.card G / Nat.card H := by
  have h := sum_mult_mul_deg hφ (triv H)
  have hH : (Nat.card H : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [eq_div_iff hH]
  simp only [deg_triv, mul_one] at h
  exact_mod_cast h

theorem permChar_le_sum (hφ : Function.Injective φ) (g : G) :
    permChar φ g ≤ ∑ i : Irr G, (invDim φ i : ℝ) * ‖chi i g‖ := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, permChar_eq hφ]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => by simp)

/-- Core of Proposition 6.4. If every irreducible character is bounded by `B * deg ^ (1 - τ)`
at each point of a finite family `x`, then the sum of the permutation character over the family
saves a power of the index. -/
theorem sum_permChar_le (hφ : Function.Injective φ) {κ : Type*} (s : Finset κ) (x : κ → G)
    {B τ M : ℝ} (hB : 0 ≤ B) (hM : 1 ≤ M)
    (hx : ∀ i : Irr G, ∀ k ∈ s, ‖chi i (x k)‖ ≤ B * (deg i : ℝ) ^ (1 - τ)) :
    ∑ k ∈ s, permChar φ (x k) ≤ s.card * B *
      (((Nat.card G : ℝ) / Nat.card H) ^ (1 - M⁻¹) * zeta G (τ * M - 2) ^ M⁻¹) := by
  have h := holder_zeta univ (fun i => (invDim φ i : ℝ)) (fun i => (deg i : ℝ)) (τ := τ) hM
    (fun _ => by positivity) (fun i => by exact_mod_cast deg_pos i)
    (fun i _ => by exact_mod_cast invDim_le i)
  rw [sum_invDim_mul_deg hφ] at h
  calc ∑ k ∈ s, permChar φ (x k)
      ≤ ∑ k ∈ s, B * ∑ i : Irr G, (invDim φ i : ℝ) * (deg i : ℝ) ^ (1 - τ) := by
        refine sum_le_sum fun k hk => (permChar_le_sum hφ _).trans ?_
        rw [mul_sum]
        refine sum_le_sum fun i _ => ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hx i k hk) (by positivity)
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_assoc]
        gcongr
        exact h

/-- Lemma 6.3, last step: the zeta function of a subgroup of index `n` is at most `n ^ (σ + 1)`
times that of the group. -/
theorem zeta_le_of_injective (hφ : Function.Injective φ) {σ : ℝ} (hσ : 0 ≤ σ) :
    zeta H σ ≤ ((Nat.card G : ℝ) / Nat.card H) ^ (σ + 1) * zeta G σ := by
  set n : ℝ := (Nat.card G : ℝ) / Nat.card H with hn
  have hH : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  have hG : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hn0 : 0 < n := by positivity
  have hcol : ∀ j : Irr H, ∑ i : Irr G, (mult φ i j : ℝ) * deg i = n * deg j := fun j => by
    rw [hn, div_mul_eq_mul_div, eq_div_iff hH.ne']; exact_mod_cast sum_mult_mul_deg hφ j
  have hrow : ∀ i : Irr G, ∑ j : Irr H, (mult φ i j : ℝ) ≤ n := fun i => by
    rw [hn, le_div_iff₀ hH]
    have : (∑ j, mult φ i j) * Nat.card H ≤ Nat.card G :=
      (Nat.mul_le_mul_right _ (sum_le_sum fun j _ => Nat.le_mul_self _)).trans (sum_mult_sq_le hφ i)
    exact_mod_cast this
  have h1 : ∀ j : Irr H, (deg j : ℝ) ^ (-σ) ≤
      ∑ i : Irr G, (mult φ i j : ℝ) * (n ^ σ * (deg i : ℝ) ^ (-σ)) := by
    intro j
    have hj : (0 : ℝ) < deg j := by exact_mod_cast deg_pos j
    obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, mult φ i j ≠ 0 := by
      by_contra hc
      push Not at hc
      have := hcol j
      rw [sum_eq_zero fun i hi => by simp [hc i hi]] at this
      exact (mul_pos hn0 hj).ne this
    have hi0 : (0 : ℝ) < deg i := by exact_mod_cast deg_pos i
    have hi1 : (1 : ℝ) ≤ mult φ i j := by exact_mod_cast Nat.pos_of_ne_zero hi
    have hle : (deg i : ℝ) ≤ n * deg j := by
      rw [← hcol j]
      refine le_trans ?_ (single_le_sum (f := fun i => (mult φ i j : ℝ) * deg i)
        (fun _ _ => by positivity) (mem_univ i))
      nlinarith
    refine le_trans ?_ (single_le_sum (f := fun i => (mult φ i j : ℝ) * (n ^ σ * (deg i : ℝ) ^ (-σ)))
      (fun _ _ => by positivity) (mem_univ i))
    have h2 : (deg j : ℝ) ^ (-σ) ≤ n ^ σ * (deg i : ℝ) ^ (-σ) := by
      have := rpow_le_rpow_of_nonpos hi0 hle (neg_nonpos.2 hσ)
      rw [mul_rpow hn0.le hj.le, rpow_neg hn0.le] at this
      have hp := rpow_pos_of_pos hn0 σ
      calc (deg j : ℝ) ^ (-σ) = n ^ σ * ((n ^ σ)⁻¹ * (deg j : ℝ) ^ (-σ)) := by field_simp
        _ ≤ _ := by gcongr
    exact h2.trans (le_mul_of_one_le_left (by positivity) hi1)
  calc zeta H σ ≤ ∑ j : Irr H, ∑ i : Irr G, (mult φ i j : ℝ) * (n ^ σ * (deg i : ℝ) ^ (-σ)) :=
        sum_le_sum fun j _ => h1 j
    _ = ∑ i : Irr G, (∑ j : Irr H, (mult φ i j : ℝ)) * (n ^ σ * (deg i : ℝ) ^ (-σ)) := by
        rw [sum_comm]; simp only [sum_mul]
    _ ≤ ∑ i : Irr G, n * (n ^ σ * (deg i : ℝ) ^ (-σ)) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow i) (by positivity)
    _ = _ := by rw [zeta, mul_sum, rpow_add_one hn0.ne']; exact sum_congr rfl fun _ _ => by ring

end

end LevelTheory
