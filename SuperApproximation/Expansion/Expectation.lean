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

public import SuperApproximation.Expansion.Levels
public import SuperApproximation.Expansion.Reduction

/-!
# Expectations along the walk

`wex Ω n f` is the mean of `f` at the endpoint of a walk of `n` steps, and `pr Ω n P` the
probability of `P`.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-- The indicator of a proposition. -/
def bit (P : Prop) : ℝ := @ite _ P (Classical.propDecidable P) 1 0

theorem bit_pos {P : Prop} (h : P) : bit P = 1 := ite_eq_left h
theorem bit_neg {P : Prop} (h : ¬ P) : bit P = 0 := ite_eq_right h
theorem bit_nonneg (P : Prop) : 0 ≤ bit P := by unfold bit; split_ifs <;> norm_num
theorem bit_le_one (P : Prop) : bit P ≤ 1 := by unfold bit; split_ifs <;> norm_num
theorem bit_mul (P Q : Prop) : bit P * bit Q = bit (P ∧ Q) := by
  by_cases h : P <;> by_cases h' : Q <;> simp [bit, h, h']
theorem bit_sq (P : Prop) : bit P ^ 2 = bit P := by rw [sq, bit_mul, and_self]
theorem bit_mono {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  by_cases hP : P
  · rw [bit_pos hP, bit_pos (h hP)]
  · rw [bit_neg hP]; exact bit_nonneg _
theorem bit_congr {P Q : Prop} (h : P ↔ Q) : bit P = bit Q := by rw [propext h]

variable {Γ : Type*} [Group Γ]

/-- The mean of `f` after `n` steps of the walk. -/
def wex (Ω : Finset Γ) (n : ℕ) (f : Γ → ℝ) : ℝ :=
  (∑ v : Fin n → Ω, f (wprod v)) / (#Ω : ℝ) ^ n

/-- The probability of `P` after `n` steps of the walk. -/
def pr (Ω : Finset Γ) (n : ℕ) (P : Γ → Prop) : ℝ := wex Ω n fun g => bit (P g)

theorem walk_eq_pr (Ω : Finset Γ) (n : ℕ) (P : Γ → Prop) : Shared.walk Ω n P = pr Ω n P := by
  classical
  unfold Shared.walk pr wex
  congr 1
  rw [card_filter, Nat.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  dsimp only
  by_cases h : P (wprod v)
  · rw [bit_pos h, ite_eq_left (show P (Shared.wordProd v) from h)]; simp
  · rw [bit_neg h, ite_eq_right (show ¬ P (Shared.wordProd v) from h)]; simp

variable {Ω : Finset Γ} {n : ℕ}

theorem wex_congr {f g : Γ → ℝ} (h : ∀ x ∈ walkSupp Ω n, f x = g x) : wex Ω n f = wex Ω n g := by
  unfold wex; rw [sum_congr rfl fun v _ => h _ (mem_walkSupp v)]

theorem wex_mono {f g : Γ → ℝ} (h : ∀ x ∈ walkSupp Ω n, f x ≤ g x) : wex Ω n f ≤ wex Ω n g :=
  div_le_div_of_nonneg_right (sum_le_sum fun v _ => h _ (mem_walkSupp v)) (by positivity)

theorem wex_nonneg {f : Γ → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ wex Ω n f :=
  div_nonneg (sum_nonneg fun _ _ => h _) (by positivity)

theorem wex_zero : wex Ω n (fun _ => 0) = 0 := by simp [wex]

theorem wex_plus (f g : Γ → ℝ) : wex Ω n (fun x => f x + g x) = wex Ω n f + wex Ω n g := by
  simp [wex, sum_add_distrib, add_div]

theorem wex_mul_left (c : ℝ) (f : Γ → ℝ) : wex Ω n (fun x => c * f x) = c * wex Ω n f := by
  simp [wex, ← mul_sum, mul_div_assoc]

theorem wex_mul_right (c : ℝ) (f : Γ → ℝ) : wex Ω n (fun x => f x * c) = wex Ω n f * c := by
  simp [wex, ← sum_mul, div_mul_eq_mul_div]

theorem wex_sum {ι : Type*} (s : Finset ι) (f : ι → Γ → ℝ) :
    wex Ω n (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, wex Ω n (f i) := by
  unfold wex; rw [sum_comm, sum_div]

theorem wex_comm {m : ℕ} (f : Γ → Γ → ℝ) :
    wex Ω n (fun x => wex Ω m (f x)) = wex Ω m fun y => wex Ω n fun x => f x y := by
  unfold wex; simp only [← sum_div]; rw [sum_comm, div_right_comm]

theorem wex_empty (hn : 1 ≤ n) (f : Γ → ℝ) : wex (∅ : Finset Γ) n f = 0 := by
  simp [wex, zero_pow (show n ≠ 0 by omega)]

theorem card_words (Ω : Finset Γ) (n : ℕ) :
    (Fintype.card (Fin n → Ω) : ℝ) = (#Ω : ℝ) ^ n := by simp

theorem wex_const (hΩ : Ω.Nonempty) (c : ℝ) : wex Ω n (fun _ => c) = c := by
  have : (0 : ℝ) < #Ω := Nat.cast_pos.2 hΩ.card_pos
  simp only [wex, sum_const, card_univ, nsmul_eq_mul, card_words]
  field_simp

theorem wex_le_const (hΩ : Ω.Nonempty) {f : Γ → ℝ} {c : ℝ} (h : ∀ x ∈ walkSupp Ω n, f x ≤ c) :
    wex Ω n f ≤ c := (wex_mono h).trans (wex_const hΩ c).le

theorem wprod_append {a b : ℕ} (u : Fin a → Ω) (v : Fin b → Ω) :
    wprod (Fin.append u v) = wprod u * wprod v := by
  have e : ∀ {k : ℕ} (w : Fin k → Ω), wprod w = ((List.ofFn w).map Subtype.val).prod := fun w => by
    rw [List.map_ofFn]; rfl
  rw [e, e, e, List.ofFn_fin_append, List.map_append, List.prod_append]

theorem wex_add (a b : ℕ) (f : Γ → ℝ) :
    wex Ω (a + b) f = wex Ω a fun x => wex Ω b fun y => f (x * y) := by
  unfold wex
  rw [← (Fin.appendEquiv a b).sum_comp, Fintype.sum_prod_type]
  simp only [← sum_div, div_div, pow_add]
  rw [mul_comm ((#Ω : ℝ) ^ a)]
  congr 1
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => congrArg f (wprod_append u v)

theorem wex_inv (hs : ∀ g ∈ Ω, g⁻¹ ∈ Ω) (f : Γ → ℝ) :
    wex Ω n (fun x => f x⁻¹) = wex Ω n f := by
  let e : (Fin n → Ω) → Fin n → Ω := fun v i => ⟨(v i.rev : Γ)⁻¹, hs _ (v i.rev).2⟩
  have he : Function.Involutive e := fun v => by funext i; simp [e]
  have hw : ∀ v, wprod (e v) = (wprod v)⁻¹ := fun v => by
    rw [wprod, wprod, List.prod_inv_reverse, List.map_ofFn]
    congr 1
    refine List.ext_get (by simp) fun i h1 h2 => ?_
    simp [e, Fin.rev, Nat.sub_sub, add_comm]
  unfold wex
  congr 1
  exact Fintype.sum_equiv he.toPerm _ _ fun v => by simp [hw]

theorem sq_wex_le (hΩ : Ω.Nonempty) (f : Γ → ℝ) : wex Ω n f ^ 2 ≤ wex Ω n fun x => f x ^ 2 := by
  have h0 : (0 : ℝ) < (#Ω : ℝ) ^ n := pow_pos (Nat.cast_pos.2 hΩ.card_pos) _
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n → Ω))) (f := fun v => f (wprod v))
  rw [card_univ, card_words] at this
  unfold wex
  rw [div_pow, div_le_div_iff₀ (by positivity) h0]
  nlinarith

theorem pr_nonneg (P : Γ → Prop) : 0 ≤ pr Ω n P := wex_nonneg fun _ => bit_nonneg _

theorem pr_le_one (P : Γ → Prop) : pr Ω n P ≤ 1 := by
  unfold pr wex
  refine div_le_one_of_le₀ ?_ (by positivity)
  calc _ ≤ ∑ _v : Fin n → Ω, (1 : ℝ) := sum_le_sum fun _ _ => bit_le_one _
    _ = _ := by simp

theorem pr_mono {P Q : Γ → Prop} (h : ∀ x ∈ walkSupp Ω n, P x → Q x) : pr Ω n P ≤ pr Ω n Q :=
  wex_mono fun x hx => bit_mono (h x hx)

theorem pr_congr {P Q : Γ → Prop} (h : ∀ x, P x ↔ Q x) : pr Ω n P = pr Ω n Q :=
  wex_congr fun x _ => bit_congr (h x)

theorem pr_eq_zero {P : Γ → Prop} (h : ∀ x ∈ walkSupp Ω n, ¬ P x) : pr Ω n P = 0 :=
  (wex_congr fun x hx => bit_neg (h x hx)).trans wex_zero

theorem pr_add (a b : ℕ) (P : Γ → Prop) :
    pr Ω (a + b) P = wex Ω a fun x => pr Ω b fun y => P (x * y) := wex_add a b _

theorem pr_add' (a b : ℕ) (P : Γ → Prop) :
    pr Ω (a + b) P = wex Ω b fun y => pr Ω a fun x => P (x * y) :=
  (wex_add a b _).trans (wex_comm _)

theorem pr_inv (hs : ∀ g ∈ Ω, g⁻¹ ∈ Ω) (P : Γ → Prop) :
    pr Ω n (fun x => P x⁻¹) = pr Ω n P := wex_inv hs fun x => bit (P x)

/-! ### Exponential decay -/

/-- `f n ≤ C e^{-c n}` for some constants. -/
def Decays (f : ℕ → ℝ → Prop) : Prop :=
  ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ n, f n (C * Real.exp (-c * n))

theorem decays_of {f : ℕ → ℝ → Prop} (hmono : ∀ n a b, f n a → a ≤ b → f n b)
    (hone : ∀ n, f n 1) {C c : ℝ} (hc : 0 < c) (n₀ : ℕ)
    (h : ∀ n, n₀ ≤ n → f n (C * Real.exp (-c * n))) : Decays f := by
  refine ⟨max C 1 * Real.exp (c * n₀), c, ?_, hc, fun n => ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (le_max_right _ _) (Real.one_le_exp (by positivity))
  rw [mul_assoc, ← Real.exp_add]
  by_cases hn : n₀ ≤ n
  · refine hmono _ _ _ (h n hn) ?_
    exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (by
      have : 0 ≤ c * n₀ := by positivity
      linarith)) (Real.exp_pos _).le (by positivity)
  · refine hmono _ _ _ (hone n) (one_le_mul_of_one_le_of_one_le (le_max_right _ _)
      (Real.one_le_exp ?_))
    have : (n : ℝ) ≤ n₀ := Nat.cast_le.2 (not_le.1 hn).le
    nlinarith

end

end Expansion
