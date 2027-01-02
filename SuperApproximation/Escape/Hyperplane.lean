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

public import SuperApproximation.Expansion.Expectation

/-!
# Escape from subspaces

`decays_subspace`: if the walk escapes cosets of stabilizers of non-invariant subspaces, then
an orbit escapes every subspace that does not contain it.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open SuperApproximation Finset Module
open Shared (act actSub)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### The action on vectors and subspaces -/

section Act
variable {r : ℕ}

theorem act_mul (g h : GL (Fin r) ℚ) (v : Fin r → ℚ) : act (g * h) v = act g (act h v) := by
  simp [act, Matrix.mulVec_mulVec]

theorem act_one (v : Fin r → ℚ) : act 1 v = v := by simp [act]

theorem act_inv_act (g : GL (Fin r) ℚ) (v : Fin r → ℚ) : act g⁻¹ (act g v) = v := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem act_act_inv (g : GL (Fin r) ℚ) (v : Fin r → ℚ) : act g (act g⁻¹ v) = v := by
  rw [← act_mul, mul_inv_cancel, act_one]

theorem mem_actSub {g : GL (Fin r) ℚ} {W : Submodule ℚ (Fin r → ℚ)} {v : Fin r → ℚ} :
    v ∈ actSub g W ↔ act g⁻¹ v ∈ W := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    change act g⁻¹ (act g w) ∈ W
    rwa [act_inv_act]
  · exact fun h => ⟨_, h, act_act_inv g v⟩

theorem actSub_mul (g h : GL (Fin r) ℚ) (W : Submodule ℚ (Fin r → ℚ)) :
    actSub (g * h) W = actSub g (actSub h W) := by
  ext v; simp [mem_actSub, act_mul]

theorem actSub_one (W : Submodule ℚ (Fin r → ℚ)) : actSub 1 W = W := by
  ext v; simp [mem_actSub, act_one]

theorem finrank_actSub (g : GL (Fin r) ℚ) (W : Submodule ℚ (Fin r → ℚ)) :
    finrank ℚ (actSub g W) = finrank ℚ W :=
  (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv.finrank_map_eq W

/-- The kernel of a linear form. -/
def kerForm (l : Fin r → ℚ) : Submodule ℚ (Fin r → ℚ) where
  carrier := {v | l ⬝ᵥ v = 0}
  add_mem' {a b} ha hb := by
    change l ⬝ᵥ (a + b) = 0; rw [dotProduct_add, ha, hb, add_zero]
  zero_mem' := dotProduct_zero _
  smul_mem' c v hv := by
    change l ⬝ᵥ (c • v) = 0; rw [dotProduct_smul, hv, smul_zero]

theorem mem_kerForm {l v : Fin r → ℚ} : v ∈ kerForm l ↔ l ⬝ᵥ v = 0 := Iff.rfl

/-- A vector outside a subspace is detected by a linear form. -/
theorem exists_form_sep {W : Submodule ℚ (Fin r → ℚ)} {v : Fin r → ℚ} (hv : v ∉ W) :
    ∃ l : Fin r → ℚ, W ≤ kerForm l ∧ l ⬝ᵥ v ≠ 0 := by
  obtain ⟨f, hf, hW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  let l : Fin r → ℚ := fun i => f fun j => if i = j then 1 else 0
  have hl : ∀ w, l ⬝ᵥ w = f w := fun w => by
    rw [LinearMap.pi_apply_eq_sum_univ f w]
    exact sum_congr rfl fun i _ => by simp [l, mul_comm]
  refine ⟨l, fun w hw => ?_, by rwa [hl]⟩
  rw [mem_kerForm, hl]
  have : f w ∈ W.map f := ⟨w, hw, rfl⟩
  rwa [hW, Submodule.mem_bot] at this

end Act

/-! ### The second moment argument -/

section Core
variable {Γ : Type*} [Group Γ] {Ω : Finset Γ} {r : ℕ} (ρ : Γ →* GL (Fin r) ℚ) (v : Fin r → ℚ)

/-- The probability that the orbit point lies in `W` after `n` steps. -/
def inSub (Ω : Finset Γ) (n : ℕ) (W : Submodule ℚ (Fin r → ℚ)) : ℝ :=
  pr Ω n fun g => act (ρ g) v ∈ W

theorem inSub_add_sq_le (hΩ : Ω.Nonempty) (hs : ∀ g ∈ Ω, g⁻¹ ∈ Ω) (a b : ℕ)
    (W : Submodule ℚ (Fin r → ℚ)) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hstab : ∀ x : Γ, pr Ω a (fun g => actSub (ρ g) W = actSub (ρ x) W) ≤ δ)
    (hlow : ∀ U : Submodule ℚ (Fin r → ℚ), finrank ℚ U < finrank ℚ W →
      (∃ g, act (ρ g) v ∉ U) → inSub ρ v Ω b U ≤ ε) (hW : ∃ g, act (ρ g) v ∉ W) :
    inSub ρ v Ω (a + b) W ^ 2 ≤ δ + ε := by
  let P : Γ → Γ → Prop := fun g h => act (ρ h) v ∈ actSub (ρ g) W
  have e : inSub ρ v Ω (a + b) W = wex Ω b fun h => pr Ω a fun g => P g h := by
    rw [inSub, pr_add']
    refine wex_congr fun h _ => ?_
    rw [← pr_inv hs]
    exact pr_congr fun g => by
      simp only [P, mem_actSub, map_inv, map_mul, act_mul]
  have hpair : ∀ g g', pr Ω b (fun h => P g h ∧ P g' h) ≤
      bit (actSub (ρ g) W = actSub (ρ g') W) + ε := fun g g' => by
    by_cases heq : actSub (ρ g) W = actSub (ρ g') W
    · rw [bit_pos heq]; linarith [pr_le_one (Ω := Ω) (n := b) fun h => P g h ∧ P g' h]
    rw [bit_neg heq, zero_add]
    refine hlow (actSub (ρ g) W ⊓ actSub (ρ g') W) ?_ ?_
    · have hlt : actSub (ρ g) W ⊓ actSub (ρ g') W < actSub (ρ g) W := by
        refine lt_of_le_of_ne inf_le_left fun h => heq ?_
        exact Submodule.eq_of_le_of_finrank_eq (inf_eq_left.1 h)
          (by rw [finrank_actSub, finrank_actSub])
      exact (Submodule.finrank_lt_finrank_of_lt hlt).trans_eq (finrank_actSub _ _)
    · obtain ⟨x, hx⟩ := hW
      refine ⟨g * x, fun h => hx ?_⟩
      have := (Submodule.mem_inf.1 h).1
      rwa [mem_actSub, ← act_mul, ← map_inv, ← map_mul, inv_mul_cancel_left] at this
  have e2 : (wex Ω b fun h => pr Ω a (fun g => P g h) ^ 2) =
      wex Ω a fun g' => wex Ω a fun g => pr Ω b fun h => P g h ∧ P g' h := by
    have : ∀ h, pr Ω a (fun g => P g h) ^ 2 =
        wex Ω a fun g' => wex Ω a fun g => bit (P g h ∧ P g' h) := fun h => by
      rw [sq, pr, ← wex_mul_left]
      refine wex_congr fun g' _ => ?_
      rw [← wex_mul_right]
      exact wex_congr fun g _ => bit_mul _ _
    simp only [this]
    rw [wex_comm]
    exact wex_congr fun g' _ => wex_comm _
  rw [e]
  refine (sq_wex_le hΩ _).trans (e2.le.trans (wex_le_const hΩ fun g' _ => ?_))
  refine (wex_mono fun g _ => hpair g g').trans ?_
  rw [wex_plus, wex_const hΩ]
  exact add_le_add (hstab g') le_rfl

/-- From a bound on the square over the two halves of the walk to exponential decay. -/
theorem decays_of_sq {f : ℕ → ℝ → Prop} (hmono : ∀ n a b, f n a → a ≤ b → f n b)
    (hone : ∀ n, f n 1) {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c)
    (h : ∀ n, 2 ≤ n → ∀ t : ℝ, 0 ≤ t → C * Real.exp (-c * (n / 2 : ℕ)) ≤ t ^ 2 → f n t) :
    Decays f := by
  refine decays_of hmono hone (C := C * Real.exp (c / 2)) (c := c / 4) (by positivity) 2
    fun n hn => h n hn _ (by positivity) ?_
  have h1 : (n : ℝ) ≤ 2 * (n / 2 : ℕ) + 1 := by exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
  have h2 : (C * Real.exp (c / 2) * Real.exp (-(c / 4) * n)) ^ 2 =
      C ^ 2 * Real.exp (c - c / 2 * n) := by
    rw [mul_assoc, ← Real.exp_add, mul_pow, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  rw [h2]
  exact mul_le_mul (by nlinarith) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
    (by positivity)

/-- Uniform exponential escape of the orbit from subspaces of dimension at most `k`. -/
theorem decays_subspace (hΩ : Ω.Nonempty) (hs : ∀ g ∈ Ω, g⁻¹ ∈ Ω) {c : ℝ} (hc : 0 < c)
    (hesc : ∀ n : ℕ, 1 ≤ n → ∀ W : Submodule ℚ (Fin r → ℚ), (∃ g, actSub (ρ g) W ≠ W) →
      ∀ x : Γ, pr Ω n (fun g => actSub (ρ g) W = actSub (ρ x) W) ≤ Real.exp (-c * n))
    (k : ℕ) :
    Decays fun n t => ∀ W : Submodule ℚ (Fin r → ℚ), finrank ℚ W ≤ k →
      (∃ g, act (ρ g) v ∉ W) → inSub ρ v Ω n W ≤ t := by
  induction k with
  | zero =>
    refine ⟨1, 1, le_rfl, one_pos, fun n W hk ⟨x, hx⟩ => ?_⟩
    rw [Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hk)] at hx ⊢
    rw [inSub, pr_eq_zero fun g _ hg => hx ?_]
    · positivity
    have : v = 0 := by rw [← act_inv_act (ρ g) v, (Submodule.mem_bot ℚ).1 hg]; simp [act]
    rw [this]; simp [act]
  | succ k ih =>
    obtain ⟨C, c', hC, hc', ih⟩ := ih
    set c₀ := min c c' with hc₀
    have hc₀pos : 0 < c₀ := lt_min hc hc'
    refine decays_of_sq (fun n a b h hab W hk hW => (h W hk hW).trans hab)
      (fun n W _ _ => pr_le_one _) (C := C + 1) (c := c₀) (by linarith) hc₀pos
      fun n hn t ht hle W hk ⟨x, hx⟩ => ?_
    by_cases hinv : ∃ g, actSub (ρ g) W ≠ W
    swap
    · push Not at hinv
      rw [inSub, pr_eq_zero fun g _ hg => hx ?_]
      · exact ht
      rw [← hinv x]
      refine ⟨v, ?_, rfl⟩
      have : act (ρ g) v ∈ actSub (ρ g) W := by rwa [hinv g]
      rwa [mem_actSub, act_inv_act] at this
    obtain ⟨b, hb⟩ : ∃ b, n = n / 2 + b := ⟨n - n / 2, by omega⟩
    set a := n / 2 with ha
    have hab : (a : ℝ) ≤ b := Nat.cast_le.2 (by omega)
    have h1 := inSub_add_sq_le ρ v hΩ hs a b W (δ := Real.exp (-c₀ * a))
      (ε := C * Real.exp (-c₀ * a)) (by positivity) (by positivity)
      (fun y => (hesc a (by omega) W hinv y).trans (Real.exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_right (min_le_left c c') (Nat.cast_nonneg (α := ℝ) a)
        linarith)))
      (fun U hU hU' => (ih b U (by omega) hU').trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by
          have := mul_le_mul (min_le_right c c') hab (Nat.cast_nonneg _) hc'.le
          linarith)) (by linarith))) ⟨x, hx⟩
    rw [← hb] at h1
    exact (abs_le_of_sq_le_sq' (h1.trans (by linarith)) ht).2

end Core

/-- Exponential escape of an orbit from hyperplanes. -/
theorem hyperplane (H : Shared.EscapeC) : Shared.HyperplaneC := by
  intro d r Ω ρ v hs hconn
  obtain ⟨c, hc, hesc⟩ := H d r Ω ρ hs hconn
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1, 1, one_pos, fun n l ⟨g, hg⟩ => ?_⟩
    rw [walk_eq_pr, pr_eq_zero fun x _ hx => hg ?_]
    · positivity
    have h1 : ∀ y : gen (∅ : Finset (GL (Fin d) ℚ)), y = 1 := fun y =>
      Subtype.ext (Subgroup.mem_bot.1 ((Subgroup.closure_le ⊥).2 (by simp) y.2))
    rwa [h1 g, ← h1 x]
  obtain ⟨C, c', -, hc', H'⟩ := decays_subspace ρ v (Ω := Shared.gens Ω)
    (hne.attach.image _) (inv_mem_gens hs) hc
    (fun n hn W hW x => (walk_eq_pr _ _ _).symm.le.trans ((hesc n hn).2 W hW x)) r
  refine ⟨C, c', hc', fun n l hl => ?_⟩
  rw [walk_eq_pr]
  exact H' n (kerForm l) ((Submodule.finrank_le _).trans (by simp)) hl

end

end Expansion
