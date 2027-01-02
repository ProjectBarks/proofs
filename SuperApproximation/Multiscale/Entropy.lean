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

public import SuperApproximation.Multiscale.Word

/-!
# Shannon entropy of a function on a uniform finite set

`info Ω f x` is the information content of the value `f x`, `ent Ω f` the entropy of `f`, and
`cinfo Ω f g x` the information content of `g x` given `f x`.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset
open Real (exp log)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

variable {α β γ δ : Type*} {Ω : Finset α}

/-- The points of `Ω` with the same value of `f` as `x`. -/
def fibOf (Ω : Finset α) (f : α → β) (x : α) : Finset α :=
  @filter _ (fun y => f y = f x) (fun _ => Classical.propDecidable _) Ω

theorem mem_fibOf {f : α → β} {x y : α} : y ∈ fibOf Ω f x ↔ y ∈ Ω ∧ f y = f x := by
  unfold fibOf; simp only [mem_filter]

theorem self_mem_fibOf {f : α → β} {x : α} (hx : x ∈ Ω) : x ∈ fibOf Ω f x :=
  mem_fibOf.2 ⟨hx, rfl⟩

theorem fibOf_subset (f : α → β) (x : α) : fibOf Ω f x ⊆ Ω := fun _ h => (mem_fibOf.1 h).1

theorem fibOf_congr {f : α → β} {x y : α} (h : f y = f x) : fibOf Ω f y = fibOf Ω f x := by
  ext z; simp only [mem_fibOf, h]

theorem card_fibOf_pos {f : α → β} {x : α} (hx : x ∈ Ω) : (0 : ℝ) < #(fibOf Ω f x) :=
  Nat.cast_pos.2 (card_pos.2 ⟨x, self_mem_fibOf hx⟩)

/-- The information content of the value `f x`. -/
def info (Ω : Finset α) (f : α → β) (x : α) : ℝ := log #Ω - log #(fibOf Ω f x)

/-- The entropy of `f` on the uniform set `Ω`. -/
def ent (Ω : Finset α) (f : α → β) : ℝ := mean Ω (info Ω f)

/-- The information content of `g x` given `f x`. -/
def cinfo (Ω : Finset α) (f : α → β) (g : α → γ) (x : α) : ℝ := info (fibOf Ω f x) g x

theorem info_eq_zero {f : α → β} (h : ∀ x ∈ Ω, ∀ y ∈ Ω, f x = f y) {x : α} (hx : x ∈ Ω) :
    info Ω f x = 0 := by
  have : fibOf Ω f x = Ω :=
    Subset.antisymm (fibOf_subset f x) fun y hy => mem_fibOf.2 ⟨hy, h y hy x hx⟩
  rw [info, this, sub_self]

/-- The chain rule, pointwise. -/
theorem info_chain {f : α → β} {g : α → γ} {h : α → δ}
    (hh : ∀ x ∈ Ω, ∀ y ∈ Ω, h y = h x ↔ f y = f x ∧ g y = g x) {x : α} (hx : x ∈ Ω) :
    info Ω h x = info Ω f x + cinfo Ω f g x := by
  have : fibOf Ω h x = fibOf (fibOf Ω f x) g x := by
    ext y
    simp only [mem_fibOf, and_assoc]
    exact and_congr_right fun hy => hh x hx y hy
  rw [cinfo, info, info, info, this]; ring

theorem sum_fibOf (f : α → β) (x : α) (F : α → ℝ) :
    ∑ y ∈ fibOf Ω f x, F y = ∑ y ∈ Ω, bit (f y = f x) * F y := by
  rw [← sum_subset (fibOf_subset (Ω := Ω) f x) fun y hy hy' => by
    rw [bit_neg fun h => hy' (mem_fibOf.2 ⟨hy, h⟩), zero_mul]]
  exact sum_congr rfl fun y hy => by rw [bit_pos (mem_fibOf.1 hy).2, one_mul]

theorem sum_bit_fibOf (f : α → β) (x : α) :
    ∑ y ∈ Ω, bit (f x = f y) = #(fibOf Ω f x) := by
  have := sum_fibOf (Ω := Ω) f x fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one] at this
  rw [this]
  exact sum_congr rfl fun y _ => bit_congr eq_comm

/-- Averaging over the fibers of `f` does not change the sum. -/
theorem sum_mean_fibOf (f : α → β) (F : α → ℝ) :
    ∑ x ∈ Ω, mean (fibOf Ω f x) F = ∑ x ∈ Ω, F x := by
  have e : ∀ x ∈ Ω, mean (fibOf Ω f x) F =
      ∑ y ∈ Ω, bit (f y = f x) * (F y / #(fibOf Ω f y)) := fun x _ => by
    rw [mean, sum_div, sum_fibOf]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : f y = f x
    · rw [fibOf_congr h]
    · rw [bit_neg h, zero_mul, zero_mul]
  rw [sum_congr rfl e, sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [← sum_mul, sum_bit_fibOf, mul_div_cancel₀ _ (card_fibOf_pos hy).ne']

theorem mean_mean_fibOf (f : α → β) (F : α → ℝ) :
    mean Ω (fun x => mean (fibOf Ω f x) F) = mean Ω F := by
  rw [mean, sum_mean_fibOf, mean]

theorem mean_cinfo (f : α → β) (g : α → γ) :
    mean Ω (cinfo Ω f g) = mean Ω fun x => ent (fibOf Ω f x) g := by
  rw [← mean_mean_fibOf f (cinfo Ω f g)]
  exact mean_congr fun x _ => mean_congr fun y hy => by rw [cinfo, fibOf_congr (mem_fibOf.1 hy).2]

/-- Gibbs' inequality. -/
theorem gibbs [DecidableEq β] (hne : Ω.Nonempty) {f : α → β} {T : Finset β} (hT : ∀ x ∈ Ω, f x ∈ T) {w : β → ℝ}
    (hw : ∀ b ∈ T, 0 ≤ w b) (hw' : ∀ x ∈ Ω, 0 < w (f x)) :
    mean Ω (fun x => info Ω f x + log (w (f x))) ≤ (∑ b ∈ T, w b) - 1 := by
  have hΩ : (0 : ℝ) < #Ω := Nat.cast_pos.2 hne.card_pos
  have h1 : mean Ω (fun x => info Ω f x + log (w (f x))) ≤
      mean Ω fun x => w (f x) * #Ω / #(fibOf Ω f x) - 1 := by
    refine mean_mono fun x hx => ?_
    have hc := card_fibOf_pos (f := f) hx
    have := Real.log_le_sub_one_of_pos (div_pos (mul_pos (hw' x hx) hΩ) hc)
    rw [Real.log_div (mul_pos (hw' x hx) hΩ).ne' hc.ne', Real.log_mul (hw' x hx).ne' hΩ.ne']
      at this
    rw [info]; linarith
  refine h1.trans ?_
  rw [mean_sub, mean_const hne]
  refine sub_le_sub_right ?_ _
  rw [mean, div_le_iff₀ hΩ, ← sum_fiberwise_of_maps_to hT, sum_mul]
  refine sum_le_sum fun b hb => ?_
  have e : ∀ x ∈ {x ∈ Ω | f x = b}, w (f x) * #Ω / #(fibOf Ω f x) =
      w b * #Ω / #{x ∈ Ω | f x = b} := fun x hx => by
    obtain ⟨-, rfl⟩ := mem_filter.1 hx
    congr 3; ext y; simp [mem_fibOf]
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos #{x ∈ Ω | f x = b} with h | h
  · rw [h, Nat.cast_zero, zero_mul]; exact mul_nonneg (hw b hb) hΩ.le
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h.ne')]

theorem ent_le_cross [DecidableEq β] (hne : Ω.Nonempty) {f : α → β} {T : Finset β}
    (hT : ∀ x ∈ Ω, f x ∈ T) {w : β → ℝ} (hw : ∀ b ∈ T, 0 ≤ w b) (hsum : ∑ b ∈ T, w b ≤ 1)
    (hw' : ∀ x ∈ Ω, 0 < w (f x)) : ent Ω f ≤ mean Ω fun x => -log (w (f x)) := by
  have := gibbs hne hT hw hw'
  rw [mean_add] at this
  have e : (mean Ω fun x => -log (w (f x))) = -1 * mean Ω fun x => log (w (f x)) := by
    rw [← mean_mul_left]; simp
  rw [e, ent]; linarith

/-- Entropy is at most the logarithm of the size of the range. -/
theorem ent_le_log_card [DecidableEq β] (hne : Ω.Nonempty) {f : α → β} {T : Finset β}
    (hT : ∀ x ∈ Ω, f x ∈ T) : ent Ω f ≤ log #T := by
  have hT0 : (0 : ℝ) < #T := Nat.cast_pos.2 (card_pos.2 ((hne.image f).mono
    (image_subset_iff.2 hT)))
  have := ent_le_cross hne hT (w := fun _ => 1 / #T) (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul, mul_one_div_cancel hT0.ne']) fun _ _ => by positivity
  rwa [mean_const hne, one_div, Real.log_inv, neg_neg] at this

/-- The probability of the value `b`. -/
def prob (Ω : Finset α) (f : α → β) (b : β) : ℝ := mean Ω fun y => bit (f y = b)

theorem prob_eq_card (f : α → β) (x : α) : prob Ω f (f x) = #(fibOf Ω f x) / #Ω := by
  rw [prob, mean]
  congr 1
  rw [← sum_bit_fibOf]
  exact sum_congr rfl fun y _ => bit_congr eq_comm

theorem info_eq_neg_log {f : α → β} {x : α} (hx : x ∈ Ω) :
    info Ω f x = -log (prob Ω f (f x)) := by
  have hΩ : (0 : ℝ) < #Ω := Nat.cast_pos.2 (card_pos.2 ⟨x, hx⟩)
  rw [prob_eq_card, Real.log_div (card_fibOf_pos hx).ne' hΩ.ne', info]; ring

section Fintype
variable [Fintype β] [DecidableEq β]

theorem sum_prob_mul (f : α → β) (F : β → ℝ) :
    ∑ b, prob Ω f b * F b = mean Ω fun x => F (f x) := by
  simp only [prob, ← mean_mul_right, ← mean_sum]
  refine mean_congr fun x _ => ?_
  rw [sum_eq_single (f x) (fun b _ hb => by rw [bit_neg (Ne.symm hb), zero_mul]) (by simp),
    bit_pos rfl, one_mul]

theorem sum_prob (hne : Ω.Nonempty) (f : α → β) : ∑ b, prob Ω f b = 1 := by
  simpa [mean_const hne] using sum_prob_mul (Ω := Ω) f fun _ => 1

theorem prob_nonneg (f : α → β) (b : β) : 0 ≤ prob Ω f b := mean_nonneg fun _ _ => bit_nonneg _

theorem prob_pos {f : α → β} {x : α} (hx : x ∈ Ω) : 0 < prob Ω f (f x) := by
  rw [prob_eq_card]
  exact div_pos (card_fibOf_pos hx) (Nat.cast_pos.2 (card_pos.2 ⟨x, hx⟩))

/-- Shannon entropy is at least Rényi entropy. -/
theorem neg_log_nsq_le_ent (hne : Ω.Nonempty) (f : α → β) :
    -log (nsq (prob Ω f)) ≤ ent Ω f := by
  have hp : IsProb (prob Ω f) := ⟨prob_nonneg f, sum_prob hne f⟩
  have hE : 0 < nsq (prob Ω f) := by
    obtain ⟨x, hx⟩ := hne
    exact (pow_pos (prob_pos (f := f) hx) 2).trans_le (sq_le_nsq _ _)
  set E := nsq (prob Ω f) with hEdef
  have := gibbs (Ω := Ω) hne (f := f) (T := univ) (fun _ _ => mem_univ _)
    (w := fun b => prob Ω f b ^ 2 / E) (fun _ _ => by positivity) fun x hx => by
      have := prob_pos (f := f) hx; positivity
  rw [← sum_div, show ∑ b, prob Ω f b ^ 2 = E from rfl, div_self hE.ne', sub_self] at this
  have e : (mean Ω fun x => info Ω f x + log (prob Ω f (f x) ^ 2 / E)) = -log E - ent Ω f := by
    rw [← mean_const hne (-log E), ent, ← mean_sub]
    refine mean_congr fun x hx => ?_
    have := prob_pos (f := f) hx
    rw [Real.log_div (by positivity) hE.ne', Real.log_pow, info_eq_neg_log hx]
    push_cast; ring
  linarith

/-- Conditioning on more does not increase entropy. -/
theorem mean_cinfo_mono {f : α → γ} {h : α → δ} (g : α → β)
    (hfh : ∀ x ∈ Ω, ∀ y ∈ Ω, h y = h x → f y = f x) :
    mean Ω (cinfo Ω h g) ≤ mean Ω (cinfo Ω f g) := by
  rw [mean_cinfo, ← mean_mean_fibOf h (cinfo Ω f g)]
  refine mean_mono fun x hx => ?_
  have hne : (fibOf Ω h x).Nonempty := ⟨x, self_mem_fibOf hx⟩
  have hne' : (fibOf Ω f x).Nonempty := ⟨x, self_mem_fibOf hx⟩
  have hsub : fibOf Ω h x ⊆ fibOf Ω f x := fun y hy =>
    mem_fibOf.2 ⟨(mem_fibOf.1 hy).1, hfh x hx y (mem_fibOf.1 hy).1 (mem_fibOf.1 hy).2⟩
  refine (ent_le_cross hne (T := univ) (fun _ _ => mem_univ _)
    (fun b _ => prob_nonneg g b) (sum_prob hne' g).le
    fun y hy => prob_pos (hsub hy)).trans_eq (mean_congr fun y hy => ?_)
  rw [cinfo, fibOf_congr (mem_fibOf.1 (hsub hy)).2, info_eq_neg_log (hsub hy)]

end Fintype

end

end Expansion
