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

public import SuperApproximation.Multiscale.AsymFlatten
public import SuperApproximation.Multiscale.Tree

/-!
# Growth at one scale

`four y k` is the product of four copies of `tree y _ k 0` with distinct letters. `oneScale`:
if every letter is uniform on a set of size `D` and the constants are independent with a law
that is spread over all proper cosets, then the expected Rényi entropy of the value of
`four y (m + 1)` is at least `(1 + γ) log D`.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset
open Real (exp log)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### Absorbing constants -/

/-- Linear functions are eventually below any increasing exponential. -/
theorem ev_lin_le_exp (c : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ x₀ : ℝ, 0 ≤ x₀ ∧ ∀ x, x₀ ≤ x → c * (1 + x) ≤ exp (a * x) := by
  refine ⟨max 1 (4 * c / a ^ 2), le_trans zero_le_one (le_max_left _ _), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx2 : 4 * c ≤ x * a ^ 2 := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hx)
  have h := Real.quadratic_le_exp_of_nonneg (x := a * x) (by positivity)
  rcases le_total c 0 with hc | hc
  · have : c * (1 + x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by linarith)
    linarith [Real.exp_pos (a * x)]
  · nlinarith [mul_le_mul_of_nonneg_right hx2 (by linarith : (0 : ℝ) ≤ x),
      mul_nonneg ha.le (by linarith : (0 : ℝ) ≤ x)]

theorem ev_le_exp (c : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ x₀ : ℝ, 0 ≤ x₀ ∧ ∀ x, x₀ ≤ x → c ≤ exp (a * x) :=
  ⟨max 0 (c / a), le_max_left _ _, fun x hx => by
    have := (div_le_iff₀ ha).1 ((le_max_right _ _).trans hx)
    linarith [Real.add_one_le_exp (a * x)]⟩

theorem exp_mul_exp_le {a b c : ℝ} (h : a + b ≤ c) : exp a * exp b ≤ exp c := by
  rw [← Real.exp_add]; exact Real.exp_le_exp.2 h

theorem le_exp_mul_exp {a b c : ℝ} (h : c ≤ a + b) : exp c ≤ exp a * exp b := by
  rw [← Real.exp_add]; exact Real.exp_le_exp.2 h

theorem natCast_eq_exp {D : ℕ} (hD : 0 < D) : (D : ℝ) = exp (log D) :=
  (Real.exp_log (Nat.cast_pos.2 hD)).symm

/-! ### The word -/

/-- Four copies of the tree with distinct letters. -/
def four {G : Type} (y : ℕ → G) (k : ℕ) : Wd G :=
  .mul (.mul (tree y 0 k 0) (tree y (2 ^ k) k 0))
    (.mul (tree y (2 * 2 ^ k) k 0) (tree y (3 * 2 ^ k) k 0))

theorem vars_four {G : Type} (y : ℕ → G) (k : ℕ) :
    (four y k).vars = List.range' 0 (4 * 2 ^ k) := by
  simp only [four, Wd.vars, vars_tree, add_zero, zero_add]
  have e1 := List.range'_append_1 (s := 0) (m := 2 ^ k) (n := 2 ^ k)
  have e2 := List.range'_append_1 (s := 2 * 2 ^ k) (m := 2 ^ k) (n := 2 ^ k)
  have e3 := List.range'_append_1 (s := 0) (m := 2 ^ k + 2 ^ k) (n := 2 ^ k + 2 ^ k)
  rw [zero_add] at e1 e3
  rw [e1, show 3 * 2 ^ k = 2 * 2 ^ k + 2 ^ k by ring, e2,
    show 2 * 2 ^ k = 2 ^ k + 2 ^ k by ring, e3]
  congr 1; ring

theorem len_four {G : Type} (y : ℕ → G) (k : ℕ) : (four y k).len ≤ 8 * 2 ^ k := by
  simp only [four, Wd.len]
  have := len_tree y 0 k 0; have := len_tree y (2 ^ k) k 0
  have := len_tree y (2 * 2 ^ k) k 0; have := len_tree y (3 * 2 ^ k) k 0
  omega

theorem map_four {G H : Type} (φ : G → H) (y : ℕ → G) (k : ℕ) :
    (four y k).map φ = four (fun j => φ (y j)) k := by
  simp only [four, Wd.map, map_tree]

theorem allC_four {G : Type} {P : G → Prop} {y : ℕ → G} (k : ℕ)
    (h : ∀ j < 2 ^ k, P (y j)) : (four y k).AllC P :=
  have h' : ∀ j, 0 < j → j < 0 + 2 ^ k → P (y j) := fun j _ hj => h j (by omega)
  ⟨⟨allC_tree _ _ _ h', allC_tree _ _ _ h'⟩, allC_tree _ _ _ h', allC_tree _ _ _ h'⟩

variable {G : Type} [Fintype G] [Group G] [DecidableEq G]

theorem nsq_unif (A : Finset G) : nsq (unif A) = 1 / #A := by
  have : nsq (unif A) = ∑ x, unif A x * unif A x := by simp [nsq, sq]
  rw [this, sum_unif_mul, sum_congr rfl (g := fun _ => 1 / (#A : ℝ)) fun x hx => show unif A x = _ from ite_eq_left hx,
    sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos #A with h | h
  · simp [h]
  · field_simp

theorem cm_bot (μ : G → ℝ) (g : G) : cm μ ⊥ g = μ g := by
  rw [← sum_pt_mul g μ, cm, mass]
  refine sum_congr rfl fun x _ => ?_
  rw [pt, mul_comm, bit_congr (Q := x = g) (by rw [Subgroup.mem_bot, inv_mul_eq_one, eq_comm])]

theorem IsProb.nsq_pos {μ : G → ℝ} (hμ : IsProb μ) : 0 < nsq μ := by
  have := sq_sum_le_card_mul_nsq (f := μ) (D := univ) (by simp)
  rw [hμ.sum_eq] at this
  refine (nsq_nonneg μ).lt_of_ne fun h => ?_
  rw [← h] at this; norm_num at this

section Sizes
variable {S : ℕ → Finset G} {D : ℕ} (hD : 0 < D) (hS : ∀ j, #(S j) = D)
include hD hS

theorem nonempty_of_card (j : ℕ) : (S j).Nonempty := card_pos.1 (hS j ▸ hD)

theorem nsq_tree_le (y : ℕ → G) (s k o : ℕ) : nsq ((tree y s k o).law S) ≤ 1 / D := by
  induction k generalizing o with
  | zero => simp only [tree, Wd.law, nsq_unif, hS, le_refl]
  | succ k ih =>
    simp only [tree, Wd.law]
    exact (((isProb_pt _).mul (Wd.isProb_law _ fun j _ => nonempty_of_card hD hS j)).nsq_avg_le_left
      _).trans (ih o)

theorem nsq_four_le' (y : ℕ → G) (k : ℕ) : nsq ((four y k).law S) ≤ 1 / D := by
  have hp : ∀ s, IsProb ((tree y s k 0).law S) := fun s =>
    Wd.isProb_law _ fun j _ => nonempty_of_card hD hS j
  simp only [four, Wd.law]
  exact ((((hp _).mul (hp _)).nsq_avg_le_left _).trans ((hp _).nsq_avg_le_left _)).trans
    (nsq_tree_le hD hS y 0 k 0)

end Sizes

theorem le_neg_log_nsq {μ : G → ℝ} (hμ : IsProb μ) {e : ℝ} (h : nsq μ ≤ exp (-e)) :
    e ≤ -log (nsq μ) := by
  have := (Real.log_le_iff_le_exp hμ.nsq_pos).2 h
  linarith

theorem isProb_four {S : ℕ → Finset G} (hS : ∀ j, (S j).Nonempty) (y : ℕ → G) (k : ℕ) :
    IsProb ((four y k).law S) := Wd.isProb_law _ fun j _ => hS j

/-- The Rényi entropy of the value of `four` is at least `log D`. -/
theorem le_ent_four {S : ℕ → Finset G} {D : ℕ} (hD : 0 < D) (hS : ∀ j, #(S j) = D)
    (y : ℕ → G) (k : ℕ) : log D ≤ -log (nsq ((four y k).law S)) :=
  le_neg_log_nsq (isProb_four (nonempty_of_card hD hS) y k) (by
    rw [Real.exp_neg, ← natCast_eq_exp hD, ← one_div]; exact nsq_four_le' hD hS y k)

/-! ### Flattening of a spread measure -/

/-- The conclusion of `flattening' 3`. -/
def Flattens' (R : ℕ) : Prop := ∀ (G : Type) [Fintype G] [Group G] [DecidableEq G]
    (μ : G → ℝ), IsProb μ → ∀ K : ℝ, 2 ≤ K →
    nsq μ ≤ K * nsq (avg (corr μ) (corr μ)) →
    ∃ S : Finset G, (1 : G) ∈ S ∧ (∀ g ∈ S, g⁻¹ ∈ S) ∧
      1 ≤ K ^ R * ∑ g ∈ S, avg (corr μ) (corr μ) g ∧
      nsq μ * (Calculus.wordBall (S : Set G) 3).ncard ≤ K ^ R

theorem flat_of_spread {R L m : ℕ} {δ₀ : ℝ} (hF : Flattens' R)
    (hG : Shared.VarjuHyp G L m δ₀) {μ : G → ℝ} (hμ : IsProb μ) {d g t : ℝ}
    (hM : nsq μ ≤ exp (-d)) (hsp : Spread μ {H | H ≠ ⊤} (exp (-t)))
    (hg : 0 ≤ g) (hK : 2 ≤ exp (g * d)) (h1 : R * g * d < t)
    (h2 : (1 + g + R * g) * d < log (Fintype.card G))
    (h3 : (1 + g + R * g) * d < (1 + δ₀) * ((1 - R * g) * d)) (hδ₀ : 0 < δ₀) :
    nsq (avg (corr μ) (corr μ)) ≤ exp (-((1 + g) * d)) := by
  have hc := isProb_corr hμ
  have hcc := hc.mul hc
  by_cases hE : nsq μ ≤ exp (-((1 + g) * d))
  · exact ((hc.nsq_avg_le _).trans (nsq_corr_le hμ)).trans hE
  by_contra hQ
  rw [not_le] at hE hQ
  have hKR : exp (g * d) ^ R = exp (R * g * d) := by rw [← Real.exp_nat_mul]; ring_nf
  obtain ⟨S, hS1, hSs, hmass, hsize⟩ := hF G μ hμ _ hK (hM.trans ((le_exp_mul_exp (by linarith)).trans
    (mul_le_mul_of_nonneg_left hQ.le (Real.exp_pos _).le)))
  rw [hKR] at hmass hsize
  set ν := avg (corr μ) (corr μ) with hν
  have hνs : Spread ν {H | H ≠ ⊤} (exp (-t)) :=
    Spread.left (v := corr μ) (hsp.left (isProb_flp hμ)) hc
  have hgen : Subgroup.closure (S : Set G) = ⊤ := by
    by_contra hne
    have h4 : ∑ x ∈ S, ν x ≤ exp (-t) := by
      refine le_trans ?_ (hνs _ hne 1)
      rw [cm_one, ← sum_chi_mul]
      refine sum_le_sum fun x _ => ?_
      by_cases hx : x ∈ S
      · rw [chi_of_mem hx]; dsimp only
        have hm : x ∈ Subgroup.closure (S : Set G) := Subgroup.subset_closure hx
        rw [bit_pos hm]; simp
      · rw [chi_of_notMem hx, zero_mul]; exact mul_nonneg (hcc.nonneg x) (bit_nonneg _)
    have h5 : exp (R * g * d) * exp (-t) < 1 := by
      rw [← Real.exp_add, Real.exp_lt_one_iff]; linarith
    linarith [mul_le_mul_of_nonneg_left h4 (Real.exp_pos (R * g * d)).le]
  have hνle : ∀ x, ν x ≤ exp (-d) := fun x => by
    have := avg_le_of_le hc.nonneg (fun x => (corr_le_nsq μ x).trans hM) x
    rwa [hc.sum_eq, one_mul] at this
  have hSlow : exp ((1 - R * g) * d) ≤ #S := by
    have h4 : ∑ x ∈ S, ν x ≤ #S * exp (-d) := by
      simpa using sum_le_card_nsmul S ν _ fun x _ => hνle x
    have h5 : (1 : ℝ) ≤ #S * exp (-((1 - R * g) * d)) := by
      calc (1 : ℝ) ≤ _ := hmass
        _ ≤ exp (R * g * d) * (#S * exp (-d)) := by gcongr
        _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have := mul_le_mul_of_nonneg_right h5 (Real.exp_pos ((1 - R * g) * d)).le
    rwa [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  set W : ℝ := ((Calculus.wordBall (S : Set G) 3).ncard : ℝ) with hW
  have hWup : W ≤ exp ((1 + g + R * g) * d) := by
    have h4 : exp (-((1 + g) * d)) * W ≤ exp (R * g * d) :=
      (mul_le_mul_of_nonneg_right hE.le (Nat.cast_nonneg _)).trans hsize
    have := mul_le_mul_of_nonneg_left h4 (Real.exp_pos ((1 + g) * d)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
    exact this.trans (exp_mul_exp_le (by linarith))
  have hprod := hG.prod (S : Set G) hS1 hSs hgen
  rw [Set.ncard_coe_finset] at hprod
  change min _ _ ≤ W at hprod
  rcases min_le_iff.1 hprod with h | h
  · have h4 : exp ((1 + δ₀) * ((1 - R * g) * d)) ≤ (#S : ℝ) ^ (1 + δ₀) := by
      rw [mul_comm, Real.exp_mul]
      exact Real.rpow_le_rpow (Real.exp_pos _).le hSlow (by linarith)
    linarith [Real.exp_lt_exp.2 h3]
  · rw [natCast_eq_exp Fintype.card_pos] at h
    linarith [Real.exp_lt_exp.2 h2]

/-! ### The thresholds -/

/-- The numerical conditions on the thresholds `exp (-(a / 8 ^ k))`. -/
theorem th_conds {L K : ℕ} {a b C η : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (h1 : 32 * L ≤ exp (4 * (a / 8 ^ K)))
    (h2 : C * 64 * exp (a / 2 - b) ≤ η) (k : ℕ) (hk : k < K) :
    let th : ℕ → ℝ := fun k => exp (-(a / 8 ^ k))
    0 < th (k + 1) / 2 ∧ th k ≤ 2 * (th (k + 1) / 2) ∧
      2 * (L * th k) ≤ ((th (k + 1) / 2) ^ 2) ^ 2 ∧
      C * ((2 / (th (k + 1) / 2) ^ 2) ^ 2 * exp (-b)) ≤ η := by
  intro th
  set c := a / 8 ^ (k + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  have e0 : a / 8 ^ k = 8 * c := by rw [hc, pow_succ]; ring
  have hca : 8 * c ≤ a := by
    rw [← e0]; exact div_le_self ha (one_le_pow₀ (by norm_num))
  have hcK : a / 8 ^ K ≤ c :=
    div_le_div_of_nonneg_left ha (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
  have e1 : th k = exp (-(8 * c)) := by simp only [th, e0]
  have e2 : th (k + 1) = exp (-c) := rfl
  rw [e1, e2]
  have e3 : ((exp (-c) / 2) ^ 2) ^ 2 = exp (-(4 * c)) / 16 := by
    rw [← pow_mul, div_pow, ← Real.exp_nat_mul]; norm_num
  have e4 : (2 / (exp (-c) / 2) ^ 2) ^ 2 * exp (-b) = 64 * exp (4 * c - b) := by
    have : exp (4 * c - b) = exp (-b) / (exp (-c) ^ 2) ^ 2 := by
      rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; push_cast; ring
    rw [this]; field_simp; norm_num
  rw [e3, e4]
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ two_ne_zero]; exact Real.exp_le_exp.2 (by linarith)
  · have h3 : 32 * L ≤ exp (4 * c) := h1.trans (Real.exp_le_exp.2 (by linarith))
    have h4 : exp (-(4 * c)) = exp (4 * c) * exp (-(8 * c)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h4]
    have := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(8 * c))).le
    linarith
  · refine le_trans ?_ h2
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)

/-- The gain from a choice of constants for which the first and third trees are spread. -/
theorem good_four {R L m : ℕ} {δ₀ : ℝ} (hF : Flattens' R)
    (hG : Shared.VarjuHyp G L m δ₀) {S : ℕ → Finset G} {D : ℕ} (hD : 0 < D)
    (hS : ∀ j, #(S j) = D) (y : ℕ → G) (k : ℕ) {g t : ℝ}
    (hA : Spread ((tree y 0 k 0).law S) {H | H ≠ ⊤} (exp (-t)))
    (hC : Spread ((tree y (2 * 2 ^ k) k 0).law S) {H | H ≠ ⊤} (exp (-t)))
    (hg : 0 ≤ g) (hK : 2 ≤ exp (g * log D)) (h1 : R * g * log D < t)
    (h2 : (1 + g + R * g) * log D < log (Fintype.card G))
    (h3 : (1 + g + R * g) * log D < (1 + δ₀) * ((1 - R * g) * log D)) (hδ₀ : 0 < δ₀) :
    (1 + g / 2) * log D ≤ -log (nsq ((four y k).law S)) := by
  have hne := nonempty_of_card hD hS
  have hp : ∀ s, IsProb ((tree y s k 0).law S) := fun s => Wd.isProb_law _ fun j _ => hne j
  have hM : ∀ s, nsq ((tree y s k 0).law S) ≤ exp (-log D) := fun s => by
    rw [Real.exp_neg, ← natCast_eq_exp hD, ← one_div]; exact nsq_tree_le hD hS y s k 0
  refine le_neg_log_nsq (isProb_four hne y k) ?_
  have h := nsq_four_le (hp 0) (hp (2 ^ k)) (hp (2 * 2 ^ k)) (hp (3 * 2 ^ k)) (hM _) (hM _)
    (flat_of_spread hF hG (hp _) (hM _) hA hg hK h1 h2 h3 hδ₀)
    (flat_of_spread hF hG (hp _) (hM _) hC hg hK h1 h2 h3 hδ₀)
  have e : exp (-((1 + g / 2) * log D)) ^ 2 = exp (-((1 + g) * log D)) * exp (-log D) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [← e] at h
  exact (pow_le_pow_iff_left₀ (nsq_nonneg _) (Real.exp_pos _).le two_ne_zero).1 h

set_option maxHeartbeats 1000000 in
/-- **Growth at one scale.** -/
theorem oneScale {L m : ℕ} {δ₀ β : ℝ} (hL : 2 ≤ L) (hδ₀ : 0 < δ₀) (hβ : 0 < β) :
    ∃ γ d₀ l₀ : ℝ, 0 < γ ∧ 0 < d₀ ∧ 0 ≤ l₀ ∧
    ∀ (G : Type) [Fintype G] [Group G] [DecidableEq G], Shared.VarjuHyp G L m δ₀ →
    l₀ ≤ log (Fintype.card G) → ∀ (D : ℕ) (S : ℕ → Finset G), (∀ j, #(S j) = D) →
    d₀ ≤ log D → log D ≤ (1 - 1 / (3 * L)) * log (Fintype.card G) →
    ∀ {α : Type} [One α] {B : Finset α}, B.Nonempty → ∀ φ : α → G,
    Spread (push B φ) {H | H ≠ ⊤} (exp (-(β * log (Fintype.card G)))) →
    (1 + γ) * log D ≤ mean (box (fun _ => B) (2 ^ (m + 1))) fun y =>
      -log (nsq ((four (fun j => φ (rd y j)) (m + 1)).law S)) := by
  obtain ⟨R, hF⟩ := flattening' 3
  set K := m + 1 with hKdef
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  set t₀ := min (1 / 2) β with ht₀
  have ht₀p : 0 < t₀ := lt_min (by norm_num) hβ
  have ht₀1 : t₀ ≤ 1 / 2 := min_le_left _ _
  have ht₀2 : t₀ ≤ β := min_le_right _ _
  set tK := t₀ / 8 ^ K with htK
  have htKp : 0 < tK := by positivity
  set e := 1 / (3 * (L : ℝ)) with he
  have hep : 0 < e := by positivity
  have he1 : e ≤ 1 / 2 := by rw [he]; gcongr; linarith
  -- the gain
  set R' : ℝ := R + 1 with hR'
  have hR'p : 0 < R' := by positivity
  set g := min (min (tK / 4) (e / 2)) (δ₀ / (2 * (2 + δ₀))) / R' with hgdef
  have hgp : 0 < g := by positivity
  have hgR : R' * g = min (min (tK / 4) (e / 2)) (δ₀ / (2 * (2 + δ₀))) := by
    rw [hgdef]; field_simp
  have g1 : R' * g ≤ tK / 4 := hgR ▸ (min_le_left _ _).trans (min_le_left _ _)
  have g2 : R' * g ≤ e / 2 := hgR ▸ (min_le_left _ _).trans (min_le_right _ _)
  have g3 : R' * g * (2 + δ₀) ≤ δ₀ / 2 := by
    have : R' * g ≤ δ₀ / (2 * (2 + δ₀)) := hgR ▸ min_le_right _ _
    have := (le_div_iff₀ (by positivity)).1 this
    linarith
  have g4 : (R : ℝ) * g ≤ R' * g := by rw [hR']; nlinarith
  have g5 : g + R * g = R' * g := by rw [hR']; ring
  have g6 : (1 + g + R * g) * (1 - e) < 1 := by
    rw [add_assoc, g5]
    nlinarith [mul_le_mul_of_nonneg_right g2 (by linarith : 0 ≤ 1 - e)]
  have g7 : 1 + g + R * g < (1 + δ₀) * (1 - R * g) := by
    rw [add_assoc, g5]; nlinarith
  set η : ℝ := 1 / (4 * 3 ^ K) with hη
  have hηp : 0 < η := by positivity
  obtain ⟨x1, hx1, H1⟩ := ev_le_exp (32 * L) (a := 4 * tK) (by positivity)
  obtain ⟨x2, hx2, H2⟩ := ev_le_exp L (a := tK / 2) (by positivity)
  obtain ⟨x3, hx3, H3⟩ := ev_le_exp 2 hgp
  obtain ⟨x4, hx4, H4⟩ := ev_lin_le_exp (64 / η) (a := β / 2) (by positivity)
  refine ⟨g / 4, max (max x1 x2) (max x3 1), x4, by positivity,
    lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _)), hx4, ?_⟩
  intro G _ _ _ hG hl D S hS hd hdl α _ B hB φ hsp
  have hd1 := H1 _ ((le_max_left _ _).trans ((le_max_left _ _).trans hd))
  have hd2 := H2 _ ((le_max_right _ _).trans ((le_max_left _ _).trans hd))
  have hd3 := H3 _ ((le_max_left _ _).trans ((le_max_right _ _).trans hd))
  have hdpos : 0 < log D :=
    lt_of_lt_of_le one_pos (((le_max_right _ _).trans (le_max_right _ _)).trans hd)
  have hD : 0 < D := by
    rcases Nat.eq_zero_or_pos D with rfl | h
    · simp at hdpos
    · exact h
  have hl4 := H4 _ hl
  set d := log D with hddef
  set l := log (Fintype.card G) with hldef
  have hl0 : 0 ≤ l := hx4.trans hl
  have hdl' : d ≤ l := hdl.trans (by nlinarith [mul_nonneg hep.le hl0])
  have := hG.simple
  obtain ⟨T⟩ := exists_hier hG
  have hne := nonempty_of_card hD hS
  set th : ℕ → ℝ := fun k => exp (-(t₀ * d / 8 ^ k)) with hth
  have h0 : ∀ j, Spread (unif (S j)) {⊥} (th 0) := by
    rintro j H rfl x
    rw [cm_bot, unif, hS]
    simp only [th, pow_zero, div_one]
    split_ifs
    · rw [natCast_eq_exp hD, one_div, ← Real.exp_neg]
      exact Real.exp_le_exp.2 (neg_le_neg (mul_le_of_le_one_left hdpos.le (by linarith)))
    · positivity
  have ea : t₀ * d / 8 ^ K = tK * d := by rw [htK]; ring
  have hcond := th_conds (L := L) (K := K) (a := t₀ * d) (b := β * l) (C := 1 + l) (η := η)
    (by positivity) (by linarith) (by rw [ea, ← mul_assoc]; exact hd1) (by
      have : 64 * (1 + l) ≤ η * exp (β / 2 * l) := by
        have := mul_le_mul_of_nonneg_left hl4 hηp.le
        rwa [← mul_assoc, mul_div_cancel₀ _ hηp.ne'] at this
      calc (1 + l) * 64 * exp (t₀ * d / 2 - β * l)
          ≤ η * exp (β / 2 * l) * exp (-(β / 2 * l)) := by
            rw [mul_comm (1 + l)]
            exact mul_le_mul this (Real.exp_le_exp.2 (by
              have := mul_le_mul ht₀2 hdl' hdpos.le hβ.le
              linarith)) (Real.exp_pos _).le
              (by positivity)
        _ = η := by rw [mul_assoc, ← Real.exp_add]; simp)
  have fail := fun s => T.fail_le (N := 2 ^ K) hB φ hne th h0 (Real.exp_pos _).le hηp.le hsp
    hcond s K le_rfl 0 (by simp)
  set Ω := box (fun _ => B) (2 ^ K) with hΩ
  have hΩne : Ω.Nonempty := box_nonempty fun _ _ => hB
  have hfin : ∀ μ : G → ℝ, IsProb μ → Spread μ (T.lev K) (th K) →
      Spread μ {H | H ≠ ⊤} (exp (-(tK / 2 * d))) := fun μ hμ h =>
    (T.spread_all hμ.nonneg h).mono subset_rfl (by
      simp only [th, ea]
      exact (mul_le_mul_of_nonneg_right hd2 (Real.exp_pos _).le).trans
        (exp_mul_exp_le (by linarith)))
  have n1 : R * g * d < tK / 2 * d := mul_lt_mul_of_pos_right (by linarith) hdpos
  have n2 : (1 + g + R * g) * d < l := by
    have hlpos : 0 < l := by linarith
    calc _ ≤ (1 + g + R * g) * ((1 - e) * l) := mul_le_mul_of_nonneg_left hdl (by positivity)
      _ < 1 * l := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right g6 hlpos
      _ = l := one_mul _
  have n3 : (1 + g + R * g) * d < (1 + δ₀) * ((1 - R * g) * d) := by
    rw [← mul_assoc]; exact mul_lt_mul_of_pos_right g7 hdpos
  let f : ℕ → (Fin (2 ^ K) → α) → ℝ := fun s y =>
    bit (¬ Spread ((tree (fun j => φ (rd y j)) s K 0).law S) (T.lev K) (th K))
  have f1 : mean Ω (f 0) ≤ 1 / 4 := (fail 0).trans_eq (by rw [hη]; field_simp)
  have f2 : mean Ω (f (2 * 2 ^ K)) ≤ 1 / 4 := (fail _).trans_eq (by rw [hη]; field_simp)
  have key : ∀ y ∈ Ω, (1 + g / 2) * d - g / 2 * d * (f 0 y + f (2 * 2 ^ K) y) ≤
      -log (nsq ((four (fun j => φ (rd y j)) K).law S)) := by
    intro y _
    have hgd : 0 ≤ g / 2 * d := by positivity
    have base := le_ent_four hD hS (fun j => φ (rd y j)) K
    have m0 : 0 ≤ f 0 y := bit_nonneg _
    have m2 : 0 ≤ f (2 * 2 ^ K) y := bit_nonneg _
    by_cases a : Spread ((tree (fun j => φ (rd y j)) 0 K 0).law S) (T.lev K) (th K)
    · by_cases c : Spread ((tree (fun j => φ (rd y j)) (2 * 2 ^ K) K 0).law S) (T.lev K) (th K)
      · have := good_four hF hG hD hS _ K
          (hfin _ (Wd.isProb_law _ fun j _ => hne j) a)
          (hfin _ (Wd.isProb_law _ fun j _ => hne j) c) hgp.le hd3 n1 n2 n3 hδ₀
        have := mul_nonneg hgd (add_nonneg m0 m2)
        linarith
      · have : f (2 * 2 ^ K) y = 1 := bit_pos c
        have := le_mul_of_one_le_right hgd (show 1 ≤ f 0 y + f (2 * 2 ^ K) y by linarith)
        linarith
    · have : f 0 y = 1 := bit_pos a
      have := le_mul_of_one_le_right hgd (show 1 ≤ f 0 y + f (2 * 2 ^ K) y by linarith)
      linarith
  refine le_trans ?_ (mean_mono key)
  rw [mean_sub, mean_const hΩne, mean_mul_left, mean_add]
  have hgd : 0 ≤ g / 2 * d := by positivity
  have := mul_le_mul_of_nonneg_left (add_le_add f1 f2) hgd
  linarith

end

end Expansion
