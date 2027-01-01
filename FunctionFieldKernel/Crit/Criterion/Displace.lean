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

public import FunctionFieldKernel.Crit.Defs

/-!
# Displacement of mean-zero functions on an elementary abelian 2-group

Let `H` be a finite abelian group of exponent two with `|H| ≤ 2 ^ L`. Every element of `H` is
a product of at most `L` elements of any generating set. Consequently, for every function
`f : H → ℂ` of mean zero and every generating set `S`, some `s ∈ S` satisfies
`‖f‖ ≤ L * ‖f (· * s) - f‖` in `ℓ²`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Criterion

open Finset

section Abstract

variable {H : Type*} [CommGroup H] [Fintype H] [DecidableEq H]

/-- Growth of the subgroup generated step by step in a group of exponent two, tracking a
subadditive function `d`. -/
theorem exists_ball (hexp : ∀ g : H, g * g = 1) (S : Set H) (d : H → ℝ) (hd1 : d 1 = 0)
    (hdmul : ∀ g h, d (g * h) ≤ d g + d h) (δ : ℝ) (hδ : 0 ≤ δ) (hS' : ∀ s ∈ S, d s ≤ δ)
    (i : ℕ) :
    ∃ B : Finset H, (1 : H) ∈ B ∧ (∀ g ∈ B, ∀ h ∈ B, g * h ∈ B) ∧
      (∀ g ∈ B, d g ≤ i * δ) ∧ (2 ^ i ≤ B.card ∨ ∀ s ∈ S, s ∈ B) := by
  induction i with
  | zero =>
    refine ⟨{1}, by simp, by simp, ?_, Or.inl (by simp)⟩
    simp [hd1]
  | succ i ih =>
    obtain ⟨B, h1, hmul, hB, hcard⟩ := ih
    have hB' : ∀ g ∈ B, d g ≤ ((i + 1 : ℕ) : ℝ) * δ := fun g hg =>
      (hB g hg).trans (by push_cast; linarith)
    by_cases hall : ∀ s ∈ S, s ∈ B
    · exact ⟨B, h1, hmul, hB', Or.inr hall⟩
    have hcard : 2 ^ i ≤ B.card := hcard.resolve_right hall
    push Not at hall
    obtain ⟨s, hs, hsB⟩ := hall
    have hcancel : ∀ g h, g * s * (h * s) = g * h := fun g h => by
      rw [mul_mul_mul_comm, hexp, mul_one]
    have hdisj : Disjoint B (B.image (· * s)) := by
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨g, hg, rfl⟩ := mem_image.1 hx'
      apply hsB
      have := hmul g hg _ hx
      rwa [← mul_assoc, hexp, one_mul] at this
    refine ⟨B ∪ B.image (· * s), mem_union_left _ h1, ?_, ?_, Or.inl ?_⟩
    · intro g hg h hh
      simp only [mem_union, mem_image] at hg hh ⊢
      rcases hg with hg | ⟨g, hg, rfl⟩ <;> rcases hh with hh | ⟨h, hh, rfl⟩
      · exact Or.inl (hmul _ hg _ hh)
      · exact Or.inr ⟨g * h, hmul _ hg _ hh, mul_assoc _ _ _⟩
      · exact Or.inr ⟨g * h, hmul _ hg _ hh, by rw [mul_right_comm]⟩
      · rw [hcancel]; exact Or.inl (hmul _ hg _ hh)
    · intro x hx
      rcases mem_union.1 hx with hg1 | hg2
      · exact hB' x hg1
      · obtain ⟨g, hg, rfl⟩ := mem_image.1 hg2
        have := hdmul g s
        push_cast
        linarith [hB g hg, hS' s hs]
    · rw [card_union_of_disjoint hdisj, card_image_of_injective _ (mul_left_injective s),
        pow_succ]
      omega

/-- A subadditive function bounded by `δ` on a generating set is bounded by `L * δ`. -/
theorem le_of_gen (hexp : ∀ g : H, g * g = 1) {L : ℕ} (hL : Fintype.card H ≤ 2 ^ L)
    (S : Set H) (hS : Subgroup.closure S = ⊤) (d : H → ℝ) (hd1 : d 1 = 0)
    (hdmul : ∀ g h, d (g * h) ≤ d g + d h)
    {δ : ℝ} (hδ : 0 ≤ δ) (hS' : ∀ s ∈ S, d s ≤ δ) (g : H) : d g ≤ L * δ := by
  obtain ⟨B, h1, hmul, hB, hcard⟩ := exists_ball hexp S d hd1 hdmul δ hδ hS' L
  refine hB g ?_
  rcases hcard with hc | hc
  · have : B = univ := eq_univ_of_card B (le_antisymm (card_le_univ B) (hL.trans hc))
    simp [this]
  · let K : Subgroup H :=
      { carrier := B
        mul_mem' := fun ha hb => hmul _ ha _ hb
        one_mem' := h1
        inv_mem' := fun {g} hg => by rwa [inv_eq_of_mul_eq_one_right (hexp g)] }
    have : (⊤ : Subgroup H) ≤ K := hS ▸ (Subgroup.closure_le K).2 hc
    exact this (Subgroup.mem_top g)

end Abstract

variable {H : Type} [CommGroup H] [Fintype H]

/-- The `ℓ²` distance between `f` and its right translate by `g`. -/
noncomputable def disp (f : H → ℂ) (g : H) : ℝ := l2norm (rtrans g f - f)

omit [CommGroup H] in
theorem l2norm_eq (f : H → ℂ) : l2norm f = ‖(WithLp.toLp 2 f : EuclideanSpace ℂ H)‖ := by
  rw [EuclideanSpace.norm_eq]; rfl

omit [CommGroup H] in
theorem l2norm_nonneg (f : H → ℂ) : 0 ≤ l2norm f := Real.sqrt_nonneg _

omit [CommGroup H] in
theorem l2norm_add_le (f g : H → ℂ) : l2norm (f + g) ≤ l2norm f + l2norm g := by
  simp only [l2norm_eq, WithLp.toLp_add]
  exact norm_add_le _ _

theorem l2norm_rtrans (g : H) (f : H → ℂ) : l2norm (rtrans g f) = l2norm f := by
  unfold l2norm
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight g) _ (fun x => ‖f x‖ ^ 2) fun _ => rfl

theorem disp_one (f : H → ℂ) : disp f 1 = 0 := by
  simp [disp, rtrans, l2norm]

theorem disp_mul_le (f : H → ℂ) (g h : H) : disp f (g * h) ≤ disp f g + disp f h := by
  have e : rtrans (g * h) f - f = rtrans g (rtrans h f - f) + (rtrans g f - f) := by
    funext x; simp [rtrans, mul_assoc]
  unfold disp
  rw [e, add_comm (l2norm _), ← l2norm_rtrans g (rtrans h f - f)]
  exact l2norm_add_le _ _

/-- Averaging over all translates of a mean-zero function. -/
theorem sum_disp_sq (f : H → ℂ) (hf : ∑ x, f x = 0) :
    ∑ g, ∑ x, ‖f (x * g) - f x‖ ^ 2 = 2 * Fintype.card H * ∑ x, ‖f x‖ ^ 2 := by
  have hrow : ∀ x, ∑ g, ‖f (x * g) - f x‖ ^ 2 =
      ∑ y, ‖f y‖ ^ 2 + Fintype.card H * ‖f x‖ ^ 2 := by
    intro x
    have e : ∑ g, ‖f (x * g) - f x‖ ^ 2 = ∑ y, ‖f y - f x‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.mulLeft x) _ (fun y => ‖f y - f x‖ ^ 2) fun _ => rfl
    rw [e]
    simp only [Complex.sq_norm, Complex.normSq_sub, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, ← Complex.re_sum, ← sum_mul, hf]
    simp
  rw [sum_comm]
  simp only [hrow, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  ring

theorem exists_disp_ge (f : H → ℂ) (hf : ∑ x, f x = 0) : ∃ g, l2norm f ≤ disp f g := by
  by_contra hc
  push Not at hc
  have h := sum_lt_sum_of_nonempty univ_nonempty fun g _ =>
    (Real.sqrt_lt_sqrt_iff (sum_nonneg fun _ _ => sq_nonneg _)).1 (hc g)
  change ∑ g, ∑ x, ‖f (x * g) - f x‖ ^ 2 < _ at h
  rw [sum_disp_sq f hf, sum_const, card_univ, nsmul_eq_mul] at h
  have : 0 ≤ (Fintype.card H : ℝ) * ∑ x, ‖f x‖ ^ 2 := by positivity
  linarith

omit [CommGroup H] in
theorem l2norm_pos {f : H → ℂ} (hf : f ≠ 0) : 0 < l2norm f := by
  rw [l2norm_eq, norm_pos_iff]
  intro h
  exact hf (by simpa using congrArg WithLp.ofLp h)

/-- Some generator moves a nonzero mean-zero function `f` by at least `‖f‖ / L`. -/
theorem exists_gen_disp [DecidableEq H] (hexp : ∀ g : H, g * g = 1) {L : ℕ}
    (hL : Fintype.card H ≤ 2 ^ L) (S : Set H) (hS : Subgroup.closure S = ⊤) (f : H → ℂ)
    (hf : ∑ x, f x = 0) (hf0 : f ≠ 0) : ∃ s ∈ S, l2norm f ≤ L * disp f s := by
  classical
  obtain ⟨g, hg⟩ := exists_disp_ge f hf
  set F := univ.filter (· ∈ S)
  rcases F.eq_empty_or_nonempty with hF | hF
  · have := le_of_gen hexp hL S hS (disp f) (disp_one f) (disp_mul_le f) le_rfl (fun s hs => by
      have : s ∈ F := by simp [F, hs]
      simp [hF] at this) g
    have := l2norm_pos hf0
    linarith
  · obtain ⟨s, hs, hmax⟩ := exists_max_image F (disp f) hF
    refine ⟨s, (mem_filter.1 hs).2, hg.trans ?_⟩
    exact le_of_gen hexp hL S hS (disp f) (disp_one f) (disp_mul_le f) (l2norm_nonneg _)
      (fun t ht => hmax t (by simp [F, ht])) g

end Crit.Criterion
