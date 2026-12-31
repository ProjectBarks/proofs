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

public import Fried.Pankau.Conj

@[expose] public section

set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option linter.all false

namespace Fried.Pankau

open Polynomial Finset
open scoped ComplexConjugate

/-- A finite set with a fixed-point-free involution has even cardinality. -/
lemma even_card_of_inv (S : Finset ℂ) (f : ℂ → ℂ) (hf : ∀ x ∈ S, f x ∈ S)
    (hff : ∀ x ∈ S, f (f x) = x) (hne : ∀ x ∈ S, f x ≠ x) : Even S.card := by
  have : ∑ x ∈ S, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun x _ => f x) (fun _ _ => rfl) (fun x hx _ => hne x hx) hf hff
  simpa [ZMod.natCast_eq_zero_iff, even_iff_two_dvd] using this

lemma conj_ne_self {z : ℂ} (hz : z.im ≠ 0) : conj z ≠ z := fun e =>
  hz (Complex.conj_eq_iff_im.1 e)

lemma inv_ne_self {z : ℂ} (h0 : z ≠ 0) (h : z ^ 2 ≠ 1) : z⁻¹ ≠ z := fun e => h (by
  rw [sq]; nth_rewrite 1 [← e]; exact inv_mul_cancel₀ h0)

lemma inv_ne_conj {z : ℂ} (h0 : z ≠ 0) (h : ‖z‖ ≠ 1) : z⁻¹ ≠ conj z := by
  rintro e
  apply h
  have : ‖z‖⁻¹ = ‖z‖ := by rw [← norm_inv, e, Complex.norm_conj]
  have hp : 0 < ‖z‖ := norm_pos_iff.2 h0
  have : ‖z‖ * ‖z‖ = 1 := by nth_rewrite 1 [← this]; exact inv_mul_cancel₀ hp.ne'
  nlinarith

lemma card_four {a b c d : ℂ} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d)
    (h6 : c ≠ d) : ({a, b, c, d} : Finset ℂ).card = 4 := by
  rw [card_insert_of_notMem (by simp [h1, h2, h3]), card_insert_of_notMem (by simp [h4, h5]),
    card_pair h6]

theorem degreeCount : Fried.Contract.DegreeCount := by
  intro lam ⟨hl, hi, _, _⟩ hdeg
  have h : IsIntegral ℚ lam := hi.tower_top
  have h0 : lam ≠ 0 := by positivity
  rw [or_iff_not_imp_left]
  intro hc
  unfold OffCircle at hc
  push Not at hc
  obtain ⟨ζ, hζ, hζ1⟩ := hc
  have hζ0 := conj_ne_zero h h0 hζ
  have hζ2 := conj_ne_pm_one h hl hζ
  have hinv : ∀ w, IsConj lam w → IsConj lam w⁻¹ := fun w hw =>
    conj_inv h h0 hζ (by rw [inv_eq_conj hζ1]; exact conj_conj hζ) hw
  have hmem : ∀ {w}, w ∈ conjs lam ↔ IsConj lam w := mem_conjs h
  have hcard := card_conjs h
  have hle : degree lam ≤ 6 := by
    rcases hdeg with ho | hle
    · exfalso
      rw [← hcard] at ho
      refine Nat.not_even_iff_odd.2 ho (even_card_of_inv _ (·⁻¹) (fun x hx => hmem.2 (hinv x (hmem.1 hx)))
        (fun x _ => inv_inv x) fun x hx => ?_)
      exact inv_ne_self (conj_ne_zero h h0 (hmem.1 hx)) (conj_ne_pm_one h hl (hmem.1 hx))
    · exact hle
  intro w hw
  by_contra hcon
  push Not at hcon
  obtain ⟨hwi, hw1⟩ := hcon
  have hw0 := conj_ne_zero h h0 hw
  have hw2 := conj_ne_pm_one h hl hw
  set c := conj w with hcdef
  have hc1 : ‖c‖ = ‖w‖ := Complex.norm_conj w
  have hc0 : c ≠ 0 := (_root_.map_ne_zero _).2 hw0
  have hcw : c ≠ w := conj_ne_self hwi
  have hiw : w⁻¹ ≠ w := inv_ne_self hw0 hw2
  have hic : w⁻¹ ≠ c := inv_ne_conj hw0 hw1
  have hciw : c⁻¹ ≠ w := by
    have := inv_ne_conj hc0 (hc1 ▸ hw1)
    rwa [hcdef, Complex.conj_conj] at this
  have hcic : c⁻¹ ≠ c := inv_ne_self hc0 (conj_ne_pm_one h hl (conj_conj hw))
  have hii : w⁻¹ ≠ c⁻¹ := fun e => hcw (inv_injective e).symm
  let A : Finset ℂ := {w, c, w⁻¹, c⁻¹}
  let B : Finset ℂ := {(lam : ℂ), (lam : ℂ)⁻¹, ζ, ζ⁻¹}
  have hA : A.card = 4 := card_four hcw.symm hiw.symm hciw.symm hic.symm hcic.symm hii
  have hl1 : ‖(lam : ℂ)‖ = lam := norm_ofReal_pos (by linarith)
  have hli1 : ‖(lam : ℂ)⁻¹‖ < 1 := by rw [norm_inv, hl1]; exact inv_lt_one_of_one_lt₀ hl
  have hζi1 : ‖ζ⁻¹‖ = 1 := by rw [norm_inv, hζ1, inv_one]
  have nne : ∀ {x y : ℂ}, ‖x‖ ≠ ‖y‖ → x ≠ y := fun e e' => e (congrArg _ e')
  have hB : B.card = 4 := card_four (nne (by rw [hl1]; linarith)) (nne (by rw [hl1, hζ1]; linarith))
    (nne (by rw [hl1, hζi1]; linarith)) (nne (by rw [hζ1]; linarith)) (nne (by rw [hζi1]; linarith))
    (inv_ne_self hζ0 hζ2).symm
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have pA : x.im ≠ 0 ∧ ‖x‖ ≠ 1 := by
      simp only [A, mem_insert, mem_singleton] at hxA
      have iim : ∀ {y : ℂ}, y ≠ 0 → y.im ≠ 0 → y⁻¹.im ≠ 0 := fun {y} hy hyi e => by
        have : conj y⁻¹ = y⁻¹ := Complex.conj_eq_iff_im.2 e
        rw [map_inv₀] at this
        exact hyi (Complex.conj_eq_iff_im.1 (inv_injective this))
      rcases hxA with rfl | rfl | rfl | rfl
      · exact ⟨hwi, hw1⟩
      · exact ⟨by simpa [hcdef] using hwi, hc1 ▸ hw1⟩
      · exact ⟨iim hw0 hwi, by rwa [norm_inv, Ne, inv_eq_one]⟩
      · exact ⟨iim hc0 (by simpa [hcdef] using hwi), by rwa [norm_inv, Ne, inv_eq_one, hc1]⟩
    simp only [B, mem_insert, mem_singleton] at hxB
    rcases hxB with rfl | rfl | rfl | rfl
    · simp at pA
    · rw [← Complex.ofReal_inv] at pA; simp at pA
    · exact pA.2 hζ1
    · exact pA.2 hζi1
  have hsub : A ∪ B ⊆ conjs lam := by
    intro x hx
    rw [hmem]
    simp only [A, B, mem_union, mem_insert, mem_singleton] at hx
    rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
    exacts [hw, conj_conj hw, hinv _ hw, hinv _ (conj_conj hw), conj_self lam, hinv _ (conj_self lam),
      hζ, hinv _ hζ]
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hA, hB, hcard] at this
  omega

end Fried.Pankau
