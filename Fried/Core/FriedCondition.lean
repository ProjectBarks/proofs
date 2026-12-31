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

public import Fried.Core.Conjugates

/-! Bi-Perron numbers are exactly the numbers satisfying the hypothesis of Fried's Problem 2. -/

@[expose] public section


namespace Fried.Core

theorem real_of_conj_eq {z : ℂ} (h : starRingEnd ℂ z = z) : ((z.re : ℝ) : ℂ) = z :=
  Complex.conj_eq_iff_re.1 h

theorem isBiPerron_of_friedCondition {b : ℝ} (h : FriedCondition b) : IsBiPerron b := by
  obtain ⟨hb, hi, hii, hin, hout, hinner⟩ := h
  have h0 : 0 < b := by linarith
  have hi0 : 0 < b⁻¹ := inv_pos.2 h0
  refine ⟨hb, hi, hii, fun z hz hne => ?_⟩
  obtain ⟨l, u⟩ := hin z hz
  have u' : ‖z‖ < b := lt_of_le_of_ne u fun e =>
    hne (hout z b hz (isConj_self b) e (norm_ofReal_of_pos h0))
  rcases l.lt_or_eq with l' | l'
  · exact Or.inr (Or.inr ⟨l', u'⟩)
  · have hc : starRingEnd ℂ z = z := hinner _ _ (isConj_conj hz) hz (by rw [Complex.norm_conj, l']) l'.symm
    have hr := real_of_conj_eq hc
    rw [← hr] at l' ⊢
    rw [Complex.norm_real, Real.norm_eq_abs] at l'
    rcases (abs_eq hi0.le).1 l'.symm with e | e
    · left; rw [e]
    · right; left; rw [e]

theorem friedCondition_of_isBiPerron {b : ℝ} (h : IsBiPerron b) : FriedCondition b := by
  have h0 := IsBiPerron.pos h
  have hi0 : 0 < b⁻¹ := inv_pos.2 h0
  have hlt : b⁻¹ < b := (IsBiPerron.inv_lt_one h).trans h.1
  have inner : ∀ z : ℂ, IsConj b z → ‖z‖ = b⁻¹ → z = ((b⁻¹ : ℝ) : ℂ) ∨ z = ((-b⁻¹ : ℝ) : ℂ) := by
    intro z hz e
    have hne : z ≠ b := by rintro rfl; rw [norm_ofReal_of_pos h0] at e; linarith
    rcases h.2.2.2 z hz hne with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · exact absurd e h1.1.ne'
  refine ⟨h.1, h.2.1, h.2.2.1, fun z hz => IsBiPerron.norm_bounds h hz, fun z w hz hw ez ew => ?_,
    fun z w hz hw ez ew => ?_⟩
  · have o : ∀ z : ℂ, IsConj b z → ‖z‖ = b → z = b := fun z hz e => by
      by_contra hne; exact absurd e ((IsBiPerron.isPerron h).2.2 z hz hne).ne
    rw [o z hz ez, o w hw ew]
  · rcases inner z hz ez with rfl | rfl <;> rcases inner w hw ew with rfl | rfl
    · rfl
    · exact (IsBiPerron.not_both h hz hw).elim
    · exact (IsBiPerron.not_both h hw hz).elim
    · rfl

end Fried.Core

namespace Fried

/-- The bi-Perron numbers are exactly the numbers described in Fried's Problem 2. -/
theorem isBiPerron_iff_fried (lam : ℝ) : IsBiPerron lam ↔ FriedCondition lam :=
  ⟨Core.friedCondition_of_isBiPerron, Core.isBiPerron_of_friedCondition⟩

end Fried
