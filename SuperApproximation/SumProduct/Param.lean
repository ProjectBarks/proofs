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

public import SuperApproximation.SumProduct.Core

@[expose] public section

set_option linter.all false

namespace SumProduct

open Finset
set_option linter.style.openClassical false
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section


open Real (exp log)

/-! # Choice of parameters for the core argument -/

theorem geom_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2) (N : ℕ) :
    ∑ s ∈ range (N + 1), ρ ^ s ≤ 1 + 2 * ρ - 2 * ρ ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, pow_succ ρ (N + 1)]
    have : 0 ≤ ρ ^ (N + 1) := by positivity
    nlinarith

theorem tele_le (T : Finset ℕ) (hT : ∀ p ∈ T, 2 ≤ p) :
    ∑ p ∈ T, (1 / ((p : ℝ) - 1) - 1 / p) ≤ 1 := by
  have key : ∀ n : ℕ, ∑ p ∈ Ico 2 (n + 2), (1 / ((p : ℝ) - 1) - 1 / p) = 1 - 1 / (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Ico_succ_top (by omega), ih]
      push_cast
      rw [show (n : ℝ) + 2 - 1 = n + 1 by ring, show (n : ℝ) + 1 + 1 = n + 2 by ring]; ring
  have hsub : T ⊆ Ico 2 (T.sup id + 2) := fun p hp =>
    mem_Ico.2 ⟨hT p hp, by have := le_sup (f := id) hp; simp at this; omega⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_).trans ?_
  · have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Ico.1 hp).1
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · rw [key]
    have : (0 : ℝ) ≤ 1 / ((T.sup id : ℕ) + 1) := by positivity
    linarith

/-- The excess energy at one place. -/
def exc (p : ℕ) : ℝ := 1 / 2 * (1 / ((p : ℝ) - 1) - 1 / p)

theorem Pl.energy_le (P : Pl) (N : ℕ) {c : ℝ} (hc : P.d + 5 * P.e ≤ c) :
    ∑ s ∈ range (N + 1), (P.q : ℝ) ^ s * exp (-c * (s * P.lp)) ≤ 1 + exc P.p := by
  have hp : (2 : ℝ) ≤ P.p := by exact_mod_cast P.hp.out.two_le
  set ρ : ℝ := 1 / (P.p : ℝ) ^ 4 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have h8 : (8 : ℝ) ≤ (P.p : ℝ) ^ 4 := by
    calc (8 : ℝ) ≤ 2 ^ 4 := by norm_num
      _ ≤ _ := by gcongr
  have hρ1 : ρ ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h8
  have h1 : ∀ s ∈ range (N + 1), (P.q : ℝ) ^ s * exp (-c * (s * P.lp)) ≤ ρ ^ s := fun s _ => by
    have e : ρ = exp (-(4 * P.e) * P.lp) := by
      rw [hρ, neg_mul, mul_assoc, P.e_mul_lp, Real.exp_neg, one_div]
      congr 1
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [P.q_pow_eq, ← Real.exp_add, e, ← Real.exp_nat_mul, Real.exp_le_exp]
    have : 0 ≤ (s : ℝ) * P.lp := mul_nonneg (Nat.cast_nonneg _) P.lp_pos.le
    nlinarith
  refine (sum_le_sum h1).trans ((geom_le hρ0 (by linarith) N).trans ?_)
  have h2 : 0 ≤ ρ ^ (N + 1) := by positivity
  have h3 : 2 * ρ ≤ exc P.p := by
    have hp1 : (P.p : ℝ) - 1 ≠ 0 := by linarith
    have hp0 : (P.p : ℝ) ≠ 0 := by linarith
    have e : exc P.p = 1 / (2 * ((P.p : ℝ) - 1) * P.p) := by unfold exc; field_simp; ring
    rw [e, hρ, mul_one_div, div_le_div_iff₀ (by positivity) (by
      have : (0 : ℝ) < P.p - 1 := by linarith
      positivity)]
    have h4 : (4 : ℝ) ≤ (P.p : ℝ) ^ 2 := by nlinarith
    have h5 : (0 : ℝ) ≤ (P.p : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h4 h5]
  linarith

namespace Sys
variable {ι Ω E : Type} [CommRing E] [Fintype ι] [Fintype Ω] {S : Sys ι Ω E}

theorem energy_lt {N : ι → ℕ} {k : ℕ} {β : ℝ} (hp : Function.Injective fun i => (S.P i).p)
    (hc : ∀ i, (S.P i).d + 5 * (S.P i).e ≤ k * β) : S.energy N k β < 2 := by
  have h1 : S.energy N k β ≤ exp (∑ i, exc (S.P i).p) := by
    rw [Real.exp_sum]
    refine prod_le_prod₀ (fun i _ => sum_nonneg fun s _ => by positivity) fun i _ => ?_
    refine ((S.P i).energy_le (N i) (hc i)).trans ?_
    rw [add_comm]; exact Real.add_one_le_exp _
  have h2 : ∑ i, exc (S.P i).p ≤ 1 / 2 := by
    unfold exc
    rw [← mul_sum, ← sum_image (f := fun p : ℕ => 1 / ((p : ℝ) - 1) - 1 / p) hp.injOn]
    have := tele_le (univ.image fun i => (S.P i).p) fun p h => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 h; exact (S.P i).hp.out.two_le
    linarith
  refine (h1.trans (Real.exp_le_exp.2 h2)).trans_lt ?_
  rw [← Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [Real.log_two_gt_d9]

end Sys

/-- Parameters depending only on `D` and `β`. -/
theorem exists_params (D : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ k s : ℕ, 0 < k ∧ (6 * D : ℝ) ≤ k * β ∧ exp (-β * (s * log 2)) ≤ coreEps k := by
  refine ⟨⌈6 * D / β⌉₊ + 1, ⌈-log (coreEps (⌈6 * D / β⌉₊ + 1)) / (β * log 2)⌉₊, by omega, ?_, ?_⟩
  · rw [← div_le_iff₀ hβ]
    push_cast; linarith [Nat.le_ceil (6 * D / β)]
  · have hpos : 0 < coreEps (⌈6 * D / β⌉₊ + 1) := by unfold coreEps; positivity
    rw [← Real.le_log_iff_exp_le hpos]
    have hl : 0 < β * log 2 := mul_pos hβ (Real.log_pos (by norm_num))
    have := (div_le_iff₀ hl).1 (Nat.le_ceil (-log (coreEps (⌈6 * D / β⌉₊ + 1)) / (β * log 2)))
    linarith

theorem Sys.coreH {ι Ω E : Type} [CommRing E] [Fintype ι] [Fintype Ω] {S : Sys ι Ω E}
    {β : ℝ} {k s Lw d D : ℕ} (hβ : 0 < β) (hd : ∀ i, (S.P i).d = d) (hD : d ≤ D)
    (hp : Function.Injective fun i => (S.P i).p) (hu : ∀ i, 1 ≤ S.u i) (hk : 0 < k)
    (hkβ : (6 * D : ℝ) ≤ k * β) (hs : exp (-β * (s * log 2)) ≤ coreEps k)
    (nc : S.NC β (S.un (coreM k s Lw))) : S.CoreH β k s Lw d where
  hd := hd
  hp := hp
  hu := hu
  hk := hk
  nc := nc
  energy := Sys.energy_lt hp fun i => by
    have h1 : ((S.P i).d : ℝ) ≤ D := by rw [hd]; exact_mod_cast hD
    have h2 : ((S.P i).e : ℝ) ≤ (S.P i).d := by exact_mod_cast (S.P i).e_le
    linarith
  hε i := by
    refine le_trans (Real.exp_le_exp.2 ?_) hs
    have h1 : log 2 ≤ S.w i := (log_two_le (S.P i).hp.out).trans
      (le_mul_of_one_le_left (Real.log_natCast_nonneg _) (by exact_mod_cast hu i))
    have : (s : ℝ) * log 2 ≤ s * S.w i := by gcongr
    nlinarith

end

end SumProduct
