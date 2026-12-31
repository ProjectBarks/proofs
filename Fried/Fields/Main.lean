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

public import Fried.Fields.Embeddings

/-! The algebra of Corollary C and of Remark 6.2. -/

@[expose] public section

set_option linter.style.openClassical false

namespace Fried.Fields

open IntermediateField NumberField NumberField.InfinitePlace
open scoped Classical

/-- **Corollary C**, algebraic part. -/
theorem fields : Fried.Contract.Fields := by
  intro K hK
  have : NumberField K := ⟨⟩
  obtain ⟨C, hC, hnear⟩ := exists_near K
  let f : InfinitePlace K → ℝ := fun w => if w = mk (incl K) then 3 * C + 9 else C + 3
  obtain ⟨γ, hi, h0, hw⟩ := hnear f fun w => by simp only [f]; split_ifs <;> linarith
  have hf0 : f (mk (incl K)) = 3 * C + 9 := ite_eq_left rfl
  rw [hf0] at h0
  have hoth : ∀ φ : K →+* ℂ, φ ≠ incl K → 2 < ‖φ γ‖ ∧ ‖φ γ‖ < (γ : ℝ) - 2 := fun φ hφ => by
    have hne : mk φ ≠ mk (incl K) := fun e => hφ (eq_incl_of_mk_eq e)
    have := abs_le.1 (hw (mk φ))
    have hf : f (mk φ) = C + 3 := ite_eq_right hne
    rw [hf] at this
    change _ ≤ ‖φ γ‖ - _ ∧ ‖φ γ‖ - _ ≤ _ at this
    constructor <;> linarith [this.1, this.2]
  have hγ : 2 < (γ : ℝ) := by linarith
  obtain ⟨α, hα, h⟩ := exists_root hγ
  obtain ⟨a, b, c⟩ := lemma_6_1 hγ (isIntegral_coe hi) (fun z hz hne => by
    obtain ⟨φ, rfl⟩ := exists_embedding hz
    exact hoth φ fun e => hne (by rw [e, incl_apply])) hα h
  refine ⟨α, a, b, c, ?_⟩
  unfold traceField
  rw [h]
  exact adjoin_eq_of_lt fun φ hφ => by linarith [(hoth φ hφ).2]

/-- **Remark 6.2**, algebraic part. -/
theorem fieldsSAF : Fried.Contract.FieldsSAF := by
  intro K hK h3
  have : NumberField K := ⟨⟩
  obtain ⟨x, hi, hii, hx, hoth⟩ := exists_pisot_unit K h3
  have hconj : ∀ z, IsConj (x : ℝ) z → z = ((x : ℝ) : ℂ) ∨ ((x : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 1) := by
    intro z hz
    obtain ⟨φ, rfl⟩ := exists_embedding hz
    by_cases e : φ = incl K
    · exact Or.inl (by rw [e, incl_apply])
    · exact Or.inr (hoth φ e)
  obtain ⟨a, b, c⟩ := good_of_conj hx (isIntegral_coe hi) (isIntegral_coe hii)
    fun z hz => (hconj z hz).imp_right fun h => Or.inr ⟨h.1, by linarith [h.2], h.2.ne⟩
  have hgen : ℚ⟮(x : ℝ)⟯ = K := adjoin_eq_of_lt fun φ hφ => by linarith [(hoth φ hφ).2]
  have h0 : 0 < (x : ℝ) := by linarith
  refine ⟨x, a, b, c, hgen, ?_⟩
  refine Eq.trans ?_ hgen
  refine traceField_eq (isIntegral_coe hi).tower_top h0.ne' fun hz => ?_
  have hi0 : 0 < (x : ℝ)⁻¹ := inv_pos.2 h0
  rcases hconj _ hz with h | h
  · have := Complex.ofReal_injective h
    linarith [inv_lt_one_of_one_lt₀ hx]
  · rw [norm_ofReal_of_pos hi0] at h
    exact lt_irrefl _ h.1

end Fried.Fields
