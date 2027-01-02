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

public import SuperApproximation.Multiscale.Varju

/-!
# Flattening on products of finite simple groups

`vflat`: a symmetric walk on a product of large groups satisfying `VarjuHyp`, which gives
every coset of every proper subgroup `H` mass at most `[G : H] ^ (-c)`, has squared `L²`
norm at most `|G| ^ (-1 + τ)` after boundedly many quadruplings of its length.
`vfill`: the threefold product of a subset of size at least `|G| ^ (1 - τ)` projects onto
the product over most coordinates.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset
open Real (exp log)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

section Trim
variable {G : Type} [Fintype G] [Group G] [DecidableEq G]

theorem cpow_four (μ : G → ℝ) : cpow μ 4 = avg (avg μ μ) (avg μ μ) := by
  rw [show 4 = 2 + 2 from rfl, cpow_add, show cpow μ 2 = avg μ μ by rw [cpow_succ, cpow_one]]

theorem cpow_four_le {μ : G → ℝ} (hμ : IsProb μ) (hs : IsSymm μ) (x : G) :
    cpow μ 4 x ≤ nsq μ := by
  rw [cpow_four]
  exact (avg_le_nsq hs.sq x).trans (hμ.nsq_avg_le _)

theorem sum_le_mass {ν : G → ℝ} (hν : ∀ x, 0 ≤ ν x) (Y : Finset G) (P : G → Prop) :
    ∑ x ∈ Y, ν x * bit (P x) ≤ mass ν P :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => mul_nonneg (hν x) (bit_nonneg _)

theorem le_cm_bot {ν : G → ℝ} (hν : ∀ x, 0 ≤ ν x) (x : G) : ν x ≤ cm ν ⊥ x := by
  have := sum_le_mass hν {x} fun y => x⁻¹ * y ∈ (⊥ : Subgroup G)
  rwa [sum_singleton, bit_pos (by simp), mul_one] at this

theorem sq_sum_le_nsq (ν : G → ℝ) (B : Finset G) : (∑ x ∈ B, ν x) ^ 2 ≤ #B * nsq ν :=
  (sq_sum_le_card_mul_sum_sq).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _) (Nat.cast_nonneg _))

/-- Trimming a heavy set to its heavy points. -/
theorem trim_level {ν : G → ℝ} (hν : IsProb ν) (hs : IsSymm ν) {E u : ℝ} (hE : 0 < E)
    (hu : 1 ≤ u) (hle : ∀ x, ν x ≤ E) {S : Finset G} (hS1 : (1 : G) ∈ S)
    (hSs : ∀ x ∈ S, x⁻¹ ∈ S) (hmass : 1 ≤ u * ∑ x ∈ S, ν x) (hsize : E * #S ≤ u) :
    ∃ Y ⊆ S, (1 : G) ∈ Y ∧ (∀ x ∈ Y, x⁻¹ ∈ Y) ∧ 1 ≤ 2 * u * (E * #Y) ∧
      ∀ P : G → Prop, ∑ x ∈ Y, bit (P x) ≤ 1 + 4 * u ^ 3 * mass ν P * #Y := by
  classical
  have hu0 : 0 < u := by linarith
  set t := E / (2 * u ^ 2) with ht
  have ht0 : 0 < t := by positivity
  have htE : t * (2 * u ^ 2) = E := by rw [ht]; field_simp
  set Y₀ := {x ∈ S | t ≤ ν x} with hY₀
  have hlost : ∑ x ∈ {x ∈ S | ¬ t ≤ ν x}, ν x ≤ #S * t := by
    calc _ ≤ ∑ x ∈ {x ∈ S | ¬ t ≤ ν x}, t := sum_le_sum fun x hx => (not_le.1 (mem_filter.1 hx).2).le
      _ ≤ #S * t := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_filter_le _ _)) ht0.le
  have hlost' : u * (#S * t) ≤ 1 / 2 := by
    have : u * (#S * t) * (2 * u) = E * #S := by rw [← htE]; ring
    refine le_of_mul_le_mul_right ?_ (show 0 < 2 * u by positivity)
    rw [this]; linarith
  have hkept : 1 / 2 ≤ u * ∑ x ∈ Y₀, ν x := by
    rw [← sum_filter_add_sum_filter_not S (fun x => t ≤ ν x)] at hmass
    rw [hY₀]
    nlinarith
  set Y := insert 1 Y₀ with hY
  have hYS : Y ⊆ S := insert_subset hS1 (filter_subset _ _)
  have hcard : (#Y₀ : ℝ) ≤ #Y := Nat.cast_le.2 (card_le_card (subset_insert _ _))
  have hlow : 1 ≤ 2 * u * (E * #Y) := by
    have h1 : ∑ x ∈ Y₀, ν x ≤ #Y * E := by
      calc _ ≤ #Y₀ * E := by simpa using sum_le_card_nsmul Y₀ ν _ fun x _ => hle x
        _ ≤ _ := by gcongr
    nlinarith
  have hlow' : 1 ≤ 4 * u ^ 3 * t * #Y := by
    rw [← htE] at hlow
    calc (1 : ℝ) ≤ _ := hlow
      _ = _ := by ring
  refine ⟨Y, hYS, mem_insert_self _ _, fun x hx => ?_, hlow, fun P => ?_⟩
  · rcases mem_insert.1 hx with rfl | hx
    · rw [inv_one]; exact mem_insert_self _ _
    · obtain ⟨h1, h2⟩ := mem_filter.1 hx
      exact mem_insert_of_mem (mem_filter.2 ⟨hSs _ h1, by rwa [hs]⟩)
  · have h1 : ∑ x ∈ Y, bit (P x) ≤ 1 + ∑ x ∈ Y₀, bit (P x) := by
      by_cases h : (1 : G) ∈ Y₀
      · rw [hY, insert_eq_of_mem h]; linarith
      · rw [hY, sum_insert h]; linarith [bit_le_one (P 1)]
    have h2 : t * ∑ x ∈ Y₀, bit (P x) ≤ mass ν P := by
      rw [mul_sum]
      exact (sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (mem_filter.1 hx).2
        (bit_nonneg _)).trans (sum_le_mass hν.nonneg _ _)
    have h3 : 0 ≤ ∑ x ∈ Y₀, bit (P x) := sum_nonneg fun _ _ => bit_nonneg _
    have h4 : ∑ x ∈ Y₀, bit (P x) ≤ 4 * u ^ 3 * mass ν P * #Y := by
      calc _ = 1 * ∑ x ∈ Y₀, bit (P x) := (one_mul _).symm
        _ ≤ 4 * u ^ 3 * t * #Y * ∑ x ∈ Y₀, bit (P x) := by gcongr
        _ = 4 * u ^ 3 * (t * ∑ x ∈ Y₀, bit (P x)) * #Y := by ring
        _ ≤ _ := by gcongr
    linarith

/-- Every coset of every proper subgroup has mass at most `index ^ (-c)`. -/
def CosetBound (ν : G → ℝ) (c : ℝ) : Prop :=
  ∀ H : Subgroup G, H ≠ ⊤ → ∀ g, cm ν H g ≤ exp (-c * log H.index)

theorem log_index_le (H : Subgroup G) : log H.index ≤ log (Fintype.card G) :=
  Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite))
    (Nat.cast_le.2 (Nat.le_of_dvd Fintype.card_pos (by
      rw [← Nat.card_eq_fintype_card]; exact H.index_dvd_card)))

theorem CosetBound.nsq_le {ν : G → ℝ} {c : ℝ} (h : CosetBound ν c) (hν : IsProb ν)
    (hW : 0 < log (Fintype.card G)) : nsq ν ≤ exp (-c * log (Fintype.card G)) := by
  have hi : log (⊥ : Subgroup G).index = log (Fintype.card G) := by
    rw [Subgroup.index_bot, Nat.card_eq_fintype_card]
  have hne := ne_top_of_le_log_index hW hi.ge
  have := nsq_le_of_le hν.nonneg fun x => (le_cm_bot hν.nonneg x).trans (h ⊥ hne x)
  rwa [hν.sum_eq, mul_one, hi] at this

/-- The growth property of Varjú's theorem on one group, in logarithmic form. -/
def VGrow (G : Type) [Fintype G] [Group G] [DecidableEq G] (ε δ : ℝ) (C : ℕ) : Prop :=
  ∀ Y : Finset G, (1 : G) ∈ Y → (∀ x ∈ Y, x⁻¹ ∈ Y) →
    log #Y < (1 - ε) * log (Fintype.card G) → NoConc Y ε δ →
      (1 + δ) * log #Y ≤ log #(bfin Y C)

theorem two_le_exp_one : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]

theorem le_exp_neg_of {x a : ℝ} (h : exp a * x ≤ 1) : x ≤ exp (-a) := by
  have := mul_le_mul_of_nonneg_left h (Real.exp_pos (-a)).le
  rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at this

theorem exp_le_of_one_le {x a : ℝ} (h : 1 ≤ exp (-a) * x) : exp a ≤ x := by
  have := mul_le_mul_of_nonneg_left h (Real.exp_pos a).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at this

/-- One step of flattening. -/
theorem vflat_step {C R : ℕ} (hF : Flattens.{0} (C + 1) R) {ε δ c a : ℝ} (hε : 0 < ε)
    (hεc : ε ≤ c) (hε1 : ε ≤ 1 / 4) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ha : 0 < a)
    (hgr : VGrow G ε δ C) {μ : G → ℝ} (hμ : IsProb μ) (hs : IsSymm μ)
    (hK : 2 ≤ exp (a * log (Fintype.card G)))
    (hr : 8 * (R * (a * log (Fintype.card G)) + 1) ≤ δ * (ε * log (Fintype.card G)))
    (hc : CosetBound μ c) (hc4 : CosetBound (cpow μ 4) c) :
    nsq (cpow μ 4) ≤ max (exp (-((1 - 2 * ε) * log (Fintype.card G))))
      (nsq μ / exp (a * log (Fintype.card G))) := by
  set W := log (Fintype.card G) with hWdef
  set r := R * (a * W) with hrdef
  have hW : 0 < W := by
    by_contra h
    have : a * W ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (not_lt.1 h)
    linarith [Real.exp_le_one_iff.2 this]
  have hr0 : 0 ≤ r := by positivity
  by_cases hT : nsq μ ≤ exp (-((1 - 2 * ε) * W))
  · have := hμ.nsq_cpow_anti (m := 1) (n := 4) (by norm_num)
    rw [cpow_one] at this
    exact le_max_of_le_left (this.trans hT)
  by_cases hflat : nsq μ ≤ exp (a * W) * nsq (cpow μ 4)
  swap
  · refine le_max_of_le_right ?_
    rw [le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact (not_le.1 hflat).le
  exfalso
  rw [not_le] at hT
  obtain ⟨S, hS1, hSs, hmass, hsize⟩ := hF G μ hμ hs _ hK hflat
  rw [← Real.exp_nat_mul, ← hrdef] at hmass hsize
  have hball : ((Calculus.wordBall (S : Set G) (C + 1)).ncard : ℝ) = #(bfin S (C + 1)) := by
    rw [← Set.ncard_coe_finset]; congr 2; ext; rw [mem_coe, mem_bfin]
  rw [hball] at hsize
  set E := nsq μ with hEdef
  have hE : 0 < E := (Real.exp_pos _).trans hT
  set e := -log E with hedef
  have hEe : E = exp (-e) := by rw [hedef, neg_neg, Real.exp_log hE]
  have he1 : e < (1 - 2 * ε) * W := by
    rw [hEe, Real.exp_lt_exp] at hT; linarith
  have he0 : ε * W ≤ e := by
    have := hc.nsq_le hμ hW
    rw [← hEdef, ← hWdef, hEe, Real.exp_le_exp] at this
    nlinarith
  have hSB : #S ≤ #(bfin S (C + 1)) := card_le_card fun x hx => mem_bfin_of_mem hx (by omega)
  have hν := isProb_cpow hμ 4
  obtain ⟨Y, hYS, hY1, hYs, hlow, hcnt⟩ := trim_level hν (isSymm_cpow hs 4) hE
    (Real.one_le_exp hr0) (cpow_four_le hμ hs) hS1 hSs hmass
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.2 hSB) hE.le).trans hsize)
  have hY0 : 0 < #Y := card_pos.2 ⟨1, hY1⟩
  have hY0' : (0 : ℝ) < #Y := Nat.cast_pos.2 hY0
  set y := log #Y with hydef
  have hYy : (#Y : ℝ) = exp y := natCast_eq_exp hY0
  have hup : ∀ z : ℕ, 0 < z → z ≤ #(bfin S (C + 1)) → log z ≤ e + r := fun z hz hzb => by
    rw [Real.log_le_iff_le_exp (Nat.cast_pos.2 hz)]
    have := (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hzb) hE.le).trans hsize
    rw [hEe] at this
    have := mul_le_mul_of_nonneg_left this (Real.exp_pos e).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
      ← Real.exp_add] at this
  have hy1 : y ≤ e + r := hup _ hY0 ((card_le_card hYS).trans hSB)
  have h2u : 2 * exp r ≤ exp (r + 1) := by
    rw [Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left two_le_exp_one (Real.exp_pos _).le
  have hylow : e - r - 1 ≤ y := by
    have : exp (e - r - 1) ≤ #Y := by
      refine exp_le_of_one_le (hlow.trans ?_)
      rw [hEe, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h2u
        (Real.exp_pos _).le).trans (exp_mul_exp_le (by linarith))) hY0'.le
    exact (Real.le_log_iff_exp_le hY0').2 this
  have hεW : 0 < ε * W := by positivity
  have hδε : δ * (ε * W) ≤ ε * W := mul_le_of_le_one_left hεW.le hδ1
  have hδW : δ * (ε * W) ≤ δ * W := mul_le_mul_of_nonneg_left (by nlinarith) hδ.le
  have hnc : NoConc Y ε δ := fun g H hH => by
    set ℓ := log H.index
    have hℓ0 : 0 ≤ ℓ := Real.log_natCast_nonneg _
    have hℓ : ℓ ≤ W := log_index_le H
    have hεℓ : ε * ℓ ≤ ε * W := mul_le_mul_of_nonneg_left hℓ hε.le
    have h4u : 4 * exp r ^ 3 ≤ exp (3 * r + 2) := by
      rw [Real.exp_add, ← Real.exp_nat_mul, mul_comm]
      refine mul_le_mul (Real.exp_le_exp.2 (by push_cast; linarith)) ?_ (by norm_num)
        (Real.exp_pos _).le
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [two_le_exp_one]
    have hA : 4 * exp r ^ 3 * cm (cpow μ 4) H g ≤ exp (δ * W - ε * ℓ - 1) := by
      refine (mul_le_mul h4u (hc4 H hH g) (mass_nonneg hν.nonneg _) (Real.exp_pos _).le).trans
        (exp_mul_exp_le ?_)
      have : ε * ℓ ≤ c * ℓ := mul_le_mul_of_nonneg_right hεc hℓ0
      linarith
    have hB : (1 : ℝ) ≤ exp (δ * W - ε * ℓ - 1) * #Y := by
      rw [hYy, ← Real.exp_add, Real.one_le_exp_iff]; linarith
    rw [cm, mass_unif, div_le_iff₀ hY0', ← hWdef]
    refine (hcnt _).trans ?_
    have hC := mul_le_mul_of_nonneg_right hA hY0'.le
    have hD : 2 * (exp (δ * W - ε * ℓ - 1) * #Y) ≤ exp (-ε * ℓ + δ * W) * #Y := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right two_le_exp_one
        (Real.exp_pos _).le).trans (exp_mul_exp_le (by linarith))) hY0'.le
    unfold cm at hC
    linarith
  have hgrow := hgr Y hY1 hYs (by rw [← hWdef, ← hydef]; linarith) hnc
  have hb := hup _ bfin_nonempty.card_pos (card_le_card fun x (hx : x ∈ bfin Y C) =>
    mem_bfin.2 (Calculus.wordBall_mono (coe_subset.2 hYS) (Nat.le_succ C) (mem_bfin.1 hx)))
  rw [← hydef] at hgrow
  have : δ * (ε * W / 2) ≤ δ * y := mul_le_mul_of_nonneg_left (by linarith) hδ.le
  linarith

/-- Iterated flattening. -/
theorem vflat_iter {C R : ℕ} (hF : Flattens.{0} (C + 1) R) {ε δ c a : ℝ} (hε : 0 < ε)
    (hεc : ε ≤ c) (hε1 : ε ≤ 1 / 4) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ha : 0 < a)
    (hgr : VGrow G ε δ C) {w : G → ℝ} (hw : IsProb w) (hs : IsSymm w)
    (hK : 2 ≤ exp (a * log (Fintype.card G)))
    (hr : 8 * (R * (a * log (Fintype.card G)) + 1) ≤ δ * (ε * log (Fintype.card G)))
    {n₀ : ℕ} (hc : ∀ n, n₀ ≤ n → CosetBound (cpow w n) c) (J : ℕ) :
    nsq (cpow w (n₀ * 4 ^ J)) ≤ max (exp (-((1 - 2 * ε) * log (Fintype.card G))))
      (exp (-(J * (a * log (Fintype.card G))))) := by
  induction J with
  | zero => exact le_max_of_le_right (by simpa using (isProb_cpow hw n₀).nsq_le_one)
  | succ J ih =>
    have hn : n₀ ≤ n₀ * 4 ^ J := Nat.le_mul_of_pos_right _ (by positivity)
    rw [pow_succ, ← mul_assoc, cpow_mul]
    refine (vflat_step hF hε hεc hε1 hδ hδ1 ha hgr (isProb_cpow hw _) (isSymm_cpow hs _) hK hr
      (hc _ hn) ?_).trans (max_le (le_max_left _ _) ?_)
    · rw [← cpow_mul]; exact hc _ (by omega)
    rw [div_le_iff₀ (Real.exp_pos _)]
    refine ih.trans (max_le ?_ ?_)
    · exact (le_mul_of_one_le_right (Real.exp_pos _).le (by linarith)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · refine le_trans (le_exp_mul_exp ?_)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
      push_cast; linarith

end Trim

section Prod
variable {n : ℕ} {G : Fin n → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)]

/-- Varjú's conclusion in logarithmic form, for a possibly smaller exponent. -/
theorem vgrow_of {ε δ δ' : ℝ} {C : ℕ} (hδ' : δ' ≤ δ)
    (h : ∀ X : Set (∀ i, G i), 1 ∈ X → (∀ x ∈ X, x⁻¹ ∈ X) →
        (X.ncard : ℝ) < (Fintype.card (∀ i, G i) : ℝ) ^ (1 - ε) →
        (∀ (g : ∀ i, G i) (H : Subgroup (∀ i, G i)), H ≠ ⊤ →
          ({x ∈ X | g⁻¹ * x ∈ H}.ncard : ℝ) ≤
            (H.index : ℝ) ^ (-ε) * (Fintype.card (∀ i, G i) : ℝ) ^ δ * X.ncard) →
        (X.ncard : ℝ) ^ (1 + δ) ≤ (Shared.ball X C).ncard) :
    VGrow (∀ i, G i) ε δ' C := by
  classical
  intro Y hY1 hYs hsize hnc
  have hY0 : 0 < #Y := card_pos.2 ⟨1, hY1⟩
  have hY0' : (0 : ℝ) < #Y := Nat.cast_pos.2 hY0
  have hG0 : 0 < Fintype.card (∀ i, G i) := Fintype.card_pos
  have := h Y hY1 hYs (by
    rw [Set.ncard_coe_finset, rpow_eq_exp hG0]; exact (Real.log_lt_iff_lt_exp hY0').1 hsize)
    fun g H hH => by
      have hi0 : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      have h1 := hnc g H hH
      rw [cm, mass_unif, div_le_iff₀ hY0'] at h1
      rw [Set.ncard_coe_finset, rpow_eq_exp hi0, rpow_eq_exp hG0, ← Real.exp_add]
      have e : ({x ∈ (Y : Set (∀ i, G i)) | g⁻¹ * x ∈ H}).ncard = #{x ∈ Y | g⁻¹ * x ∈ H} := by
        rw [← Set.ncard_coe_finset]; congr 1; ext; simp
      rw [e, card_filter, Nat.cast_sum]
      refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) (h1.trans ?_)
      · by_cases hx : g⁻¹ * x ∈ H <;> simp [hx, bit]
      · gcongr
  rw [Set.ncard_coe_finset, rpow_eq_exp hY0] at this
  have hb : (Shared.ball (Y : Set (∀ i, G i)) C).ncard = #(bfin Y C) := by
    rw [← Set.ncard_coe_finset]; congr 1; ext g; rw [mem_coe, mem_bfin]; rfl
  rw [hb] at this
  exact (mul_le_mul_of_nonneg_right (by linarith) (Real.log_natCast_nonneg _)).trans
    ((Real.le_log_iff_exp_le (Nat.cast_pos.2 bfin_nonempty.card_pos)).2 this)

end Prod

/-- Flattening on products of groups satisfying Varjú's hypotheses. -/
theorem vflat (hV : Shared.VarjuC) {L m : ℕ} {δ₀ c τ : ℝ} (hL : 2 ≤ L) (hδ₀ : 0 < δ₀)
    (hc : 0 < c) (hτ : 0 < τ) :
    ∃ M J : ℕ, ∀ (n : ℕ) (G : Fin n → Type) [∀ i, Group (G i)] [∀ i, Fintype (G i)]
      [∀ i, DecidableEq (G i)], (∀ i, M ≤ Fintype.card (G i) ∧ Shared.VarjuHyp (G i) L m δ₀) →
      ∀ w : (∀ i, G i) → ℝ, IsProb w → IsSymm w → ∀ n₀ : ℕ,
      (∀ k, n₀ ≤ k → CosetBound (cpow w k) c) → ∀ k, n₀ * J ≤ k →
        nsq (cpow w k) ≤ exp (-((1 - τ) * wt G univ)) := by
  set ε := min (min c (τ / 2)) (1 / 4) with hεdef
  have hε : 0 < ε := by positivity
  have hεc : ε ≤ c := (min_le_left _ _).trans (min_le_left _ _)
  have hετ : ε ≤ τ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε1 : ε ≤ 1 / 4 := min_le_right _ _
  obtain ⟨δ, hδ, C, M, hV⟩ := hV L m δ₀ ε hL hδ₀ hε (by linarith)
  obtain ⟨R, hF⟩ := flattening.{0} (C + 1)
  set δ' := min δ 1 with hδ'def
  have hδ' : 0 < δ' := lt_min hδ one_pos
  set a := δ' * ε / (16 * (R + 1)) with hadef
  have ha : 0 < a := by positivity
  have haR : 16 * (R + 1) * a = δ' * ε := by rw [hadef]; field_simp
  refine ⟨max M ⌈exp (1 / a)⌉₊, 4 ^ ⌈1 / a⌉₊, fun n G _ _ _ hG w hw hs n₀ hcb k hk => ?_⟩
  have hW0 := wt_nonneg G univ
  have hT : exp (-((1 - 2 * ε) * wt G univ)) ≤ exp (-((1 - τ) * wt G univ)) :=
    Real.exp_le_exp.2 (by nlinarith)
  refine (hw.nsq_cpow_anti hk).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : wt G univ = 0 := by simp [wt]
    rw [this, mul_zero, neg_zero, Real.exp_zero]
    exact (isProb_cpow hw _).nsq_le_one
  have hW : 1 ≤ a * wt G univ := by
    have h1 : exp (1 / a) ≤ Fintype.card (G ⟨0, hn⟩) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans (hG _).1))
    have h2 : 1 / a ≤ wt G univ := ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h1)).2
      h1).trans (single_le_sum (f := lg G) (fun i _ => lg_nonneg G i) (mem_univ _))
    rw [mul_comm]; exact (div_le_iff₀ ha).1 h2
  have hK : 2 ≤ exp (a * log (Fintype.card (∀ i, G i))) := by
    rw [log_card_pi]; exact two_le_exp_one.trans (Real.exp_le_exp.2 hW)
  have hr : 8 * (R * (a * log (Fintype.card (∀ i, G i))) + 1) ≤
      δ' * (ε * log (Fintype.card (∀ i, G i))) := by
    rw [log_card_pi, ← mul_assoc δ', ← haR]
    nlinarith
  have hgr : VGrow (∀ i, G i) ε δ' C := vgrow_of (min_le_left _ _)
    (hV n G fun i => ⟨(le_max_left _ _).trans (hG i).1, (hG i).2⟩)
  have := vflat_iter hF hε hεc hε1 hδ' (min_le_right _ _) ha hgr hw hs hK hr hcb ⌈1 / a⌉₊
  rw [log_card_pi] at this
  refine this.trans (max_le hT (Real.exp_le_exp.2 ?_))
  have hJ : 1 ≤ ⌈1 / a⌉₊ * a := (div_le_iff₀ ha).1 (Nat.le_ceil _)
  nlinarith

/-- The threefold product of a large set projects onto the product over most coordinates. -/
theorem vfill {L : ℕ} (hL : 2 ≤ L) {σ : ℝ} (hσ : 0 < σ) :
    ∃ M : ℕ, ∀ (m : ℕ) (δ₀ : ℝ) (n : ℕ) (G : Fin n → Type) [∀ i, Group (G i)]
      [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)],
      (∀ i, M ≤ Fintype.card (G i) ∧ Shared.VarjuHyp (G i) L m δ₀) →
      ∀ (B : Finset (∀ i, G i)) (τ : ℝ), exp ((1 - τ) * wt G univ) ≤ #B →
      ∃ I : Finset (Fin n), wt G Iᶜ ≤ 3 * L * ((τ + σ) * wt G univ) ∧
        ∀ x, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, mask I (a * b * c) = mask I x := by
  obtain ⟨x₀, -, hcls⟩ := ev_lin_le_exp 6 hσ
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  refine ⟨⌈exp x₀⌉₊, fun m δ₀ n G _ _ _ hG B τ hB => ?_⟩
  have hB0 : (0 : ℝ) < #B := (Real.exp_pos _).trans_le hB
  have hBne : B.Nonempty := card_pos.1 (Nat.cast_pos.1 hB0)
  obtain ⟨A, hAB, hA, D, hR, -, hloss⟩ := regularize hBne (fun _ => 1) fun _ => le_rfl
  have hA0 : (0 : ℝ) < #A := Nat.cast_pos.2 hA.card_pos
  have hloss' : (1 - τ) * wt G univ ≤ log #A + σ * wt G univ := by
    have : (#B : ℝ) ≤ exp (σ * wt G univ) * #A := by
      refine hloss.trans (mul_le_mul_of_nonneg_right ?_ hA0.le)
      rw [wt, mul_sum, Real.exp_sum]
      refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
      rw [mul_one]
      exact (ncls_le G i).trans (hcls _ ((Real.le_log_iff_exp_le
        (Nat.cast_pos.2 Fintype.card_pos)).2 ((Nat.le_ceil _).trans (Nat.cast_le.2 (hG i).1))))
    have := (Real.le_log_iff_exp_le (by positivity)).2 (hB.trans this)
    rw [Real.log_mul (Real.exp_pos _).ne' hA0.ne', Real.log_exp] at this
    linarith
  set I := ({i | (1 - 1 / (3 * L)) * lg G i ≤ log (D i)} : Finset (Fin n)) with hI
  refine ⟨I, ?_, fun x => ?_⟩
  · have h1 : log #A ≤ (1 - 1 / (3 * L)) * wt G Iᶜ + wt G I := by
      rw [hR.log_card hA, ← sum_compl_add_sum I, wt, mul_sum]
      exact add_le_add (sum_le_sum fun i hi => (not_le.1 fun h =>
        mem_compl.1 hi (mem_filter.2 ⟨mem_univ _, h⟩)).le) (sum_le_sum fun i _ => hR.log_le hA i)
    have h2 := wt_add_compl G I
    have h3 : wt G Iᶜ / (3 * L) ≤ (τ + σ) * wt G univ := by
      have : (1 - 1 / (3 * L)) * wt G Iᶜ = wt G Iᶜ - wt G Iᶜ / (3 * L) := by ring
      linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at h3
  · obtain ⟨a, ha, b, hb, c, hc, h⟩ := exists_triple_lift (fun i => (hG i).2) hA hR (I := I)
      (fun i hi => by
        have h := (mem_filter.1 hi).2
        have hDi : (0 : ℝ) < D i := Nat.cast_pos.2 (hR.pos hA i)
        rw [rpow_eq_exp Fintype.card_pos, ← Real.exp_log hDi, ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        rw [← lg]
        have : (3 - 1 / (L : ℝ)) * lg G i = 3 * ((1 - 1 / (3 * L)) * lg G i) := by ring
        linarith) x
    exact ⟨a, hAB ha, b, hAB hb, c, hAB hc, h⟩

end

end Expansion
