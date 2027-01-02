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

public import SuperApproximation.Multiscale.LargeDeg

/-!
# Varjú's multi-scale growth theorem
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset
open Real (exp log)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-- The arithmetic combining the two growth bounds. -/
theorem varju_arith {ε δ γ κ β W x a b s l c j nn : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hδ : 0 < δ) (hδε : δ ≤ ε / 8) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hβ : 0 < β) (hW : 0 < W) (hx0 : 0 ≤ x) (hx : x ≤ (1 - ε) * W)
    (ha : x ≤ a + 2 * (δ * W)) (has : a ≤ s + l) (hlc : l + c = W) (hc0 : 0 ≤ c)
    (hj : β * j ≤ δ * W) (hnn0 : 0 ≤ nn) (hnn : nn ≤ δ * W) (h1 : a + γ * (s - j) ≤ b)
    (h2 : l + κ * ((ε * c - δ * W - nn) / 26) - δ * W ≤ b)
    (hsmall : δ * (10 + 1 / β) ≤ γ * κ * ε ^ 2 / 416) : (1 + δ) * x ≤ b := by
  by_contra hb
  rw [not_le] at hb
  have hdW : 0 < δ * W := by positivity
  set q := γ * κ with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := by nlinarith
  set V := δ * W / β with hV
  have hV0 : 0 ≤ V := by positivity
  have hloss : 10 * (δ * W) + V ≤ q * (ε * (ε * W)) / 416 := by
    have := mul_le_mul_of_nonneg_right hsmall hW.le
    calc _ = δ * (10 + 1 / β) * W := by rw [hV]; ring
      _ ≤ _ := this
      _ = _ := by ring
  have hjV : j ≤ V := by rw [hV, le_div_iff₀ hβ]; linarith
  have hγj : γ * j ≤ V := (mul_le_mul_of_nonneg_left hjV hγ.le).trans
    (mul_le_of_le_one_left hV0 hγ1)
  have hδW : δ * W ≤ ε * W / 8 := by
    have := mul_le_mul_of_nonneg_right hδε hW.le; linarith
  have hεW : 0 < ε * W := by positivity
  have hδx : δ * x ≤ δ * W := mul_le_mul_of_nonneg_left (by linarith) hδ.le
  have hδx0 : 0 ≤ δ * x := by positivity
  have hεc : 0 ≤ ε * c := by positivity
  -- the complement is large
  have hc : ε * W / 2 ≤ c := by
    have e1 : κ * (δ * W + nn) ≤ δ * W + nn := mul_le_of_le_one_left (by positivity) hκ1
    have e2 : 0 ≤ κ * (ε * c) := by positivity
    linarith
  have hgain : q * (ε * (ε * W)) / 2 ≤ q * (ε * c) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hε.le) hq0.le
    linarith
  have hsub : q * (δ * W + nn) ≤ δ * W + nn := mul_le_of_le_one_left (by positivity) hq1
  have h2' : γ * l + (q * (ε * c) - q * (δ * W + nn)) / 26 - γ * (δ * W) ≤ γ * b := by
    have := mul_le_mul_of_nonneg_left h2 hγ.le
    rw [hq]; linarith
  have h3' := mul_le_mul_of_nonneg_left has hγ.le
  have h4' := mul_le_mul_of_nonneg_left ha hγ.le
  have h5' := mul_le_mul_of_nonneg_left hb.le hγ.le
  have h6' : γ * (δ * W) ≤ δ * W := mul_le_of_le_one_left hdW.le hγ1
  have h7' : γ * (δ * x) ≤ δ * W := (mul_le_mul_of_nonneg_left hδx hγ.le).trans h6'
  have h8' : 0 ≤ q * (ε * (ε * W)) := by positivity
  linarith

theorem OneScaleAt.mono {L m : ℕ} {δ₀ β γ γ' d₀ l₀ : ℝ} (h : OneScaleAt L m δ₀ β γ d₀ l₀)
    (hγ : γ' ≤ γ) : OneScaleAt L m δ₀ β γ' d₀ l₀ := fun G _ _ _ hG hl D S hS hd hdl _ _ _ hB φ hsp =>
  le_trans (mul_le_mul_of_nonneg_right (by linarith) (Real.log_natCast_nonneg _))
    (h G hG hl D S hS hd hdl hB φ hsp)

theorem exp_le_index {Q : Type} [Group Q] [Fintype Q] {L m : ℕ} {δ₀ : ℝ}
    (hG : Shared.VarjuHyp Q L m δ₀) (H : Subgroup Q) (hH : H ≠ ⊤) :
    exp (log (Fintype.card Q) / L) ≤ H.index := by
  have := hG.index H hH
  rw [rpow_eq_exp Fintype.card_pos] at this
  rwa [div_eq_inv_mul, ← one_div]

theorem ncls_le {n : ℕ} (G : Fin n → Type) [∀ i, Group (G i)] [∀ i, Fintype (G i)]
    [∀ i, DecidableEq (G i)] (i : Fin n) : 2 * (ncls G i : ℝ) ≤ 6 * (1 + lg G i) := by
  have h1 : ((2 ^ Nat.log 2 (Fintype.card (G i)) : ℕ) : ℝ) ≤ Fintype.card (G i) :=
    Nat.cast_le.2 (Nat.pow_log_le_self 2 Fintype.card_ne_zero)
  have h2 := Real.log_le_log (by positivity) h1
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h2
  have h3 := Real.log_two_gt_d9
  have h4 := lg_nonneg G i
  have h5 : (0 : ℝ) ≤ Nat.log 2 (Fintype.card (G i)) := Nat.cast_nonneg _
  rw [ncls, Nat.cast_add, Nat.cast_one]
  rw [← lg] at h2
  nlinarith

/-- The growth theorem in logarithmic form. -/
theorem varju_core {L m : ℕ} {δ₀ ε δ γ d₀ l₀ : ℝ} (hL : 2 ≤ L) (hε : 0 < ε) (hε1 : ε < 1)
    (hδ : 0 < δ) (hδε : δ ≤ ε / 8) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hsmall : δ * (10 + 1 / (ε / L / 2)) ≤ γ * (ε / L) * ε ^ 2 / 416)
    (hO : OneScaleAt L m δ₀ (ε / L / 2) γ d₀ l₀)
    {n : ℕ} {G : Fin n → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]
    (hG : ∀ i, Shared.VarjuHyp (G i) L m δ₀) (hl : ∀ i, l₀ ≤ lg G i)
    (hd : ∀ i, d₀ ≤ δ * lg G i) (hn1 : ∀ i, 1 ≤ δ * lg G i)
    (hcls : ∀ i, 6 * (1 + lg G i) ≤ exp (δ * lg G i))
    {X : Finset (∀ i, G i)} (hX : X.Nonempty) (hsize : log #X < (1 - ε) * wt G univ)
    (hnc : NoConc X ε δ) :
    (1 + δ) * log #X ≤ log #(bfin X (max 14 (8 * 2 ^ (m + 1)))) := by
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : 0 < L := by omega
  have hκ : 0 < ε / L := by positivity
  have hκ1 : ε / L ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hidx : ∀ i (H : Subgroup (G i)), H ≠ ⊤ → exp (lg G i / L) ≤ H.index :=
    fun i => exp_le_index (hG i)
  have hx0 := Real.log_natCast_nonneg #X
  have hW : 0 < wt G univ := by
    by_contra h
    have : wt G univ = 0 := le_antisymm (not_lt.1 h) (wt_nonneg G _)
    rw [this, mul_zero] at hsize; linarith
  obtain ⟨A, hAX, hA, D, hR, hD, hloss⟩ := regularize hX (fun i => exp (δ * lg G i))
    fun i => Real.one_le_exp (by linarith [hn1 i])
  have hA0 : (0 : ℝ) < #A := Nat.cast_pos.2 hA.card_pos
  have hloss' : log #X ≤ log #A + 2 * (δ * wt G univ) := by
    have : (#X : ℝ) ≤ exp (2 * (δ * wt G univ)) * #A := by
      refine hloss.trans (mul_le_mul_of_nonneg_right ?_ hA0.le)
      rw [wt, mul_sum, mul_sum, Real.exp_sum]
      refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
      rw [show 2 * (δ * lg G i) = δ * lg G i + δ * lg G i by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right ((ncls_le G i).trans (hcls i)) (Real.exp_pos _).le
    have := Real.log_le_log (Nat.cast_pos.2 hX.card_pos) this
    rw [Real.log_mul (Real.exp_pos _).ne' hA0.ne', Real.log_exp] at this
    linarith
  set I := ({i | (1 - 1 / (3 * L)) * lg G i < log (D i)} : Finset (Fin n)) with hI
  obtain ⟨B, hBX, hB, J, hJ, hgood⟩ := exists_good (β := ε / L / 2) hε.le hδ.le
    (by linarith) hidx hX hnc
  have h1 := smallDeg hO hγ.le hG hl hAX hA hBX hB hR (I := I)
    (fun i => (hD i).imp_right fun h => (hd i).trans
      ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h)).2 h))
    (fun i hi => not_lt.1 fun h => hi (mem_filter.2 ⟨mem_univ _, h⟩)) hgood
  have h2 := largeDeg hL0 hε hδ.le hG hidx hAX hA hnc hR (I := I) fun i hi => by
    have h := (mem_filter.1 hi).2
    have hDi : (0 : ℝ) < D i := Nat.cast_pos.2 (hR.pos hA i)
    rw [rpow_eq_exp Fintype.card_pos, ← Real.exp_log hDi, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [← lg]
    have : (3 - 1 / (L : ℝ)) * lg G i = 3 * ((1 - 1 / (3 * L)) * lg G i) := by ring
    linarith
  have has : log #A ≤ (∑ i ∈ Iᶜ, log (D i)) + wt G I := by
    rw [hR.log_card hA, ← sum_compl_add_sum I]
    exact add_le_add le_rfl (sum_le_sum fun i _ => hR.log_le hA i)
  have hnn : (n : ℝ) ≤ δ * wt G univ := by
    have := sum_le_sum (s := univ) fun i _ => hn1 i
    rwa [sum_const, card_univ, Fintype.card_fin, nsmul_one, ← mul_sum] at this
  exact varju_arith hε hε1 hδ hδε hγ hγ1 hκ hκ1 (by positivity) hW hx0 hsize.le hloss' has
    (wt_add_compl G I) (wt_nonneg G _) hJ (Nat.cast_nonneg _) hnn
    (h1.trans (log_card_bfin_mono (le_max_right _ _)))
    (h2.trans (log_card_bfin_mono (le_max_left _ _))) hsmall

/-- **Varjú's multi-scale growth theorem.** -/
theorem varju : Shared.VarjuC := by
  intro L m δ₀ ε hL hδ₀ hε hε1
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hκ : 0 < ε / L := by positivity
  obtain ⟨γ₀, d₀, l₀, hγ₀, hd₀, hl₀, hO⟩ := oneScale (m := m) hL hδ₀ (half_pos hκ)
  set γ := min γ₀ 1 with hγdef
  have hγ : 0 < γ := lt_min hγ₀ one_pos
  set β := ε / L / 2 with hβ
  set δ := min (ε / 8) (γ * (ε / L) * ε ^ 2 / 416 / (10 + 1 / β)) with hδdef
  have hδ : 0 < δ := by positivity
  have hsmall : δ * (10 + 1 / β) ≤ γ * (ε / L) * ε ^ 2 / 416 :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨x₀, hx₀, hcls⟩ := ev_lin_le_exp 6 hδ
  set l₁ := max (max l₀ x₀) (max d₀ 1 / δ) with hl₁
  refine ⟨δ, hδ, max 14 (8 * 2 ^ (m + 1)), ⌈exp l₁⌉₊, fun n G _ _ hG X hX1 _ hsize hnc => ?_⟩
  classical
  have hl : ∀ i, l₁ ≤ lg G i := fun i =>
    (Real.le_log_iff_exp_le (Nat.cast_pos.2 Fintype.card_pos)).2
      ((Nat.le_ceil _).trans (Nat.cast_le.2 (hG i).1))
  have hl' : ∀ i, max d₀ 1 ≤ δ * lg G i := fun i => by
    rw [mul_comm]; exact (div_le_iff₀ hδ).1 ((le_max_right _ _).trans (hl i))
  set Y := X.toFinset with hY
  have hYc : (#Y : ℝ) = X.ncard := by rw [hY, Set.ncard_eq_toFinset_card']
  have hYne : Y.Nonempty := ⟨1, Set.mem_toFinset.2 hX1⟩
  have hY0 : (0 : ℝ) < #Y := Nat.cast_pos.2 hYne.card_pos
  have hG0 : 0 < Fintype.card (∀ i, G i) := Fintype.card_pos
  rw [← hYc, rpow_eq_exp hG0, log_card_pi] at hsize
  have hnc' : NoConc Y ε δ := fun g H hH => by
    have h := hnc g H hH
    have hi0 : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    rw [← hYc, rpow_eq_exp hi0, rpow_eq_exp hG0, ← Real.exp_add] at h
    rw [cm, mass_unif, div_le_iff₀ hY0]
    refine le_trans (le_of_eq ?_) h
    have : ({x ∈ X | g⁻¹ * x ∈ H}).ncard = #{x ∈ Y | g⁻¹ * x ∈ H} := by
      rw [← Set.ncard_coe_finset]; congr 1; ext; simp [hY]
    rw [this, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : g⁻¹ * x ∈ H <;> simp [hx, bit]
  have := varju_core hL hε hε1 hδ (min_le_left _ _) hγ (min_le_right _ _) hsmall
    (OneScaleAt.mono hO (min_le_left _ _)) (fun i => (hG i).2)
    (fun i => ((le_max_left _ _).trans (le_max_left _ _)).trans (hl i))
    (fun i => (le_max_left _ _).trans (hl' i)) (fun i => (le_max_right _ _).trans (hl' i))
    (fun i => hcls _ (((le_max_right _ _).trans (le_max_left _ _)).trans (hl i))) hYne
    ((Real.log_lt_iff_lt_exp hY0).2 hsize) hnc'
  rw [← hYc, rpow_eq_exp hYne.card_pos]
  have hb : (Shared.ball X (max 14 (8 * 2 ^ (m + 1)))).ncard =
      #(bfin Y (max 14 (8 * 2 ^ (m + 1)))) := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext g
    rw [mem_coe, mem_bfin, hY, Set.coe_toFinset]; rfl
  rw [hb]
  exact (Real.le_log_iff_exp_le (Nat.cast_pos.2 bfin_nonempty.card_pos)).1 this

end

end Expansion
