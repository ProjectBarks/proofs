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

public import Fried.Contracts

/-! Conjugates, Lemma 6.1 and Strenner's Lemma 2.2 (arXiv:1604.05614). -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Fried.Fields

open Polynomial IntermediateField

/-- The conclusion shared by both contracts. -/
def Good (α : ℝ) : Prop := IsBiPerron α ∧ OffCircle α ∧ mu α = α

lemma norm_ofReal_of_pos {α : ℝ} (h : 0 < α) : ‖(α : ℂ)‖ = α := by
  rw [Complex.norm_real, Real.norm_of_nonneg h.le]

lemma good_of_conj {α : ℝ} (hα : 1 < α) (hi : IsIntegral ℤ α) (hii : IsIntegral ℤ α⁻¹)
    (hc : ∀ z, IsConj α z → z = α ∨ z = ((α⁻¹ : ℝ) : ℂ) ∨ (α⁻¹ < ‖z‖ ∧ ‖z‖ < α ∧ ‖z‖ ≠ 1)) :
    Good α := by
  have h0 : 0 < α := by linarith
  have hi0 : 0 < α⁻¹ := inv_pos.2 h0
  have hi1 : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  refine ⟨⟨hα, hi, hii, fun z hz hne => ?_⟩, fun z hz => ?_, ?_⟩
  · rcases hc z hz with h | h | h
    · exact absurd h hne
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h.1, h.2.1⟩)
  · rcases hc z hz with rfl | rfl | h
    · rw [norm_ofReal_of_pos h0]; exact hα.ne'
    · rw [norm_ofReal_of_pos hi0]; exact hi1.ne
    · exact h.2.2
  · have hn : ¬ IsConj α ((-α⁻¹ : ℝ) : ℂ) := by
      intro hz
      rcases hc _ hz with h | h | h
      · have := Complex.ofReal_injective h; linarith
      · have := Complex.ofReal_injective h; linarith
      · rw [Complex.ofReal_neg, norm_neg, norm_ofReal_of_pos hi0] at h; exact lt_irrefl _ h.1
    unfold mu
    rw [ite_eq_right hn]

/-- A conjugate of `α` is the image of `α` under an embedding of `ℚ(α)`. -/
lemma exists_algHom {α : ℝ} (hα : IsIntegral ℚ α) {z : ℂ} (hz : IsConj α z) :
    ∃ φ : ℚ⟮α⟯ →ₐ[ℚ] ℂ, φ (AdjoinSimple.gen ℚ α) = z :=
  ⟨(algHomAdjoinIntegralEquiv ℚ hα).symm ⟨z, mem_aroots.2 ⟨minpoly.ne_zero hα, hz⟩⟩,
    algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hα _⟩

lemma isConj_map {α : ℝ} (φ : ℚ⟮α⟯ →ₐ[ℚ] ℂ) (x : ℚ⟮α⟯) : IsConj (x : ℝ) (φ x) := by
  unfold IsConj
  rw [← IntermediateField.minpoly_eq, aeval_algHom_apply, minpoly.aeval, map_zero]

lemma isConj_trace {α : ℝ} (hα : IsIntegral ℚ α) {z : ℂ} (hz : IsConj α z) :
    IsConj (α + α⁻¹) (z + z⁻¹) := by
  obtain ⟨φ, rfl⟩ := exists_algHom hα hz
  have := isConj_map φ (AdjoinSimple.gen ℚ α + (AdjoinSimple.gen ℚ α)⁻¹)
  rw [map_add, map_inv₀] at this
  exact this

lemma isIntegral_of_trace {x : ℝ} (hx : x ≠ 0) (h : IsIntegral ℤ (x + x⁻¹)) : IsIntegral ℤ x := by
  let g : integralClosure ℤ ℝ := ⟨x + x⁻¹, h⟩
  refine isIntegral_trans (A := integralClosure ℤ ℝ) x ⟨X ^ 2 - C g * X + 1, ?_, ?_⟩
  · monicity!
  · have hg : algebraMap (integralClosure ℤ ℝ) ℝ g = x + x⁻¹ := rfl
    simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_one, hg]
    field_simp
    ring

/-- The bound in the proof of Lemma 6.1 for a root outside the unit disc. -/
lemma outer_bound {α : ℝ} {θ : ℂ} (hθ : 1 ≤ ‖θ‖) (h2 : 2 < ‖θ + θ⁻¹‖)
    (h3 : ‖θ + θ⁻¹‖ < α + α⁻¹ - 2) (hα : α⁻¹ < 1) : 1 < ‖θ‖ ∧ ‖θ‖ < α := by
  have hinv : ‖θ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hθ
  constructor
  · refine lt_of_le_of_ne hθ fun e => ?_
    have := norm_add_le θ θ⁻¹
    rw [norm_inv, ← e] at this
    rw [inv_one] at this
    linarith
  · have := norm_sub_le (θ + θ⁻¹) θ⁻¹
    rw [add_sub_cancel_right] at this
    linarith

/-- **Lemma 6.1.** -/
theorem lemma_6_1 {γ α : ℝ} (hγ : 2 < γ) (hi : IsIntegral ℤ γ)
    (hc : ∀ z, IsConj γ z → z ≠ γ → 2 < ‖z‖ ∧ ‖z‖ < γ - 2) (hα : 1 < α) (h : α + α⁻¹ = γ) :
    Good α := by
  subst h
  have h0 : 0 < α := by linarith
  have hi0 : 0 < α⁻¹ := inv_pos.2 h0
  have hi1 : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  have hA : IsIntegral ℤ α := isIntegral_of_trace h0.ne' hi
  have hB : IsIntegral ℤ α⁻¹ := isIntegral_of_trace hi0.ne' (by rwa [inv_inv, add_comm])
  refine good_of_conj hα hA hB fun z hz => ?_
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact minpoly.coeff_zero_ne_zero (A := ℚ) hA.tower_top h0.ne'
      (by simpa [IsConj, ← coeff_zero_eq_aeval_zero'] using hz)
  have hcz := isConj_trace hA.tower_top hz
  by_cases e : z + z⁻¹ = ((α + α⁻¹ : ℝ) : ℂ)
  · have hα0 : (α : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    have : (z - α) * (z - (α : ℂ)⁻¹) = 0 := by
      push_cast at e
      field_simp at e ⊢
      linear_combination e
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (Or.inl (by push_cast; exact sub_eq_zero.1 h))
  · right; right
    obtain ⟨h2, h3⟩ := hc _ hcz e
    have hp : 0 < ‖z‖ := norm_pos_iff.2 hz0
    rcases le_total 1 ‖z‖ with hle | hle
    · obtain ⟨a, b⟩ := outer_bound hle h2 h3 hi1
      exact ⟨by linarith, b, a.ne'⟩
    · have hle' : 1 ≤ ‖z⁻¹‖ := by rw [norm_inv]; exact (one_le_inv₀ hp).2 hle
      rw [add_comm] at h2 h3
      obtain ⟨a, b⟩ := outer_bound (θ := z⁻¹) hle' (by rwa [inv_inv]) (by rwa [inv_inv]) hi1
      rw [norm_inv] at a b
      exact ⟨(inv_lt_comm₀ hp h0).1 b, by linarith, ((one_lt_inv₀ hp).1 a).ne⟩

/-- The root `α > 1` of `α + 1/α = γ`. -/
lemma exists_root {γ : ℝ} (hγ : 2 < γ) : ∃ α : ℝ, 1 < α ∧ α + α⁻¹ = γ := by
  have hs : 0 < Real.sqrt (γ ^ 2 - 4) := Real.sqrt_pos.2 (by nlinarith)
  have hsq := Real.sq_sqrt (show 0 ≤ γ ^ 2 - 4 by nlinarith)
  refine ⟨(γ + Real.sqrt (γ ^ 2 - 4)) / 2, by linarith, ?_⟩
  have hne : (γ + Real.sqrt (γ ^ 2 - 4)) / 2 ≠ 0 := by positivity
  rw [← sub_eq_zero]
  field_simp
  linear_combination hsq

/-- **Strenner, Lemma 2.2**, the direction used in Remark 6.2: if `1/α` is not a conjugate of
`α`, then `ℚ(α + 1/α) = ℚ(α)`. -/
theorem traceField_eq {α : ℝ} (hα : IsIntegral ℚ α) (h0 : α ≠ 0)
    (hn : ¬ IsConj α ((α⁻¹ : ℝ) : ℂ)) : traceField α = ℚ⟮α⟯ := by
  let a : ℚ⟮α⟯ := AdjoinSimple.gen ℚ α
  let t : ℚ⟮α⟯ := a + a⁻¹
  have : FiniteDimensional ℚ ℚ⟮α⟯ := adjoin.finiteDimensional hα
  have ha0 : a ≠ 0 := fun e => h0 (congrArg Subtype.val e)
  let φ0 : ℚ⟮α⟯ →ₐ[ℚ] ℂ := (Complex.ofRealHom.comp (algebraMap ℚ⟮α⟯ ℝ)).toRatAlgHom
  have hφ0 : ∀ x : ℚ⟮α⟯, φ0 x = ((x : ℝ) : ℂ) := fun _ => rfl
  have htop : ℚ⟮t⟯ = ⊤ := by
    rw [Field.primitive_element_iff_algHom_eq_of_eval ℚ ℂ (fun _ => IsAlgClosed.splits _) t φ0]
    intro ψ hψ
    rw [hφ0] at hψ
    have ht : ((t : ℝ) : ℂ) = (α : ℂ) + (α : ℂ)⁻¹ := by simp [t, a]
    rw [ht] at hψ
    simp only [t, map_add, map_inv₀] at hψ
    have hψ0 : ψ a ≠ 0 := (map_ne_zero ψ).2 ha0
    have hα0 : (α : ℂ) ≠ 0 := by exact_mod_cast h0
    have : (ψ a - α) * (ψ a - (α : ℂ)⁻¹) = 0 := by
      field_simp at hψ ⊢
      linear_combination -hψ
    rcases mul_eq_zero.1 this with h | h
    · apply adjoin_algHom_ext ℚ
      rintro x rfl
      exact (sub_eq_zero.1 h).symm
    · have := isConj_map ψ a
      rw [sub_eq_zero.1 h] at this
      exact absurd (by push_cast; exact this) hn
  have := congrArg lift htop
  rw [lift_adjoin_simple, lift_top] at this
  exact this

end Fried.Fields
