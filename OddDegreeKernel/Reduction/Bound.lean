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

public import OddDegreeKernel.Reduction.Fixed
import all OddDegreeKernel.Reduction.Fixed

/-! Summing the bounds for the fixed forms. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset

noncomputable section

variable {n : ℕ}

open Filter Polynomial

lemma fPoly_inj {N : ℕ} (hN : N ≠ 0) {g g' : ℤ[X]} (hg : g.natDegree = n)
    (hg' : g'.natDegree = n) (h : fPoly N g = fPoly N g') : g = g' := by
  have h' := congrArg (fun f : ℤ[X] => f.comp (Polynomial.X + 1)) h
  simp only [fPoly, comp_assoc, sub_comp, X_comp, one_comp, add_sub_cancel_right, comp_X] at h'
  ext i
  have := congrArg (fun f : ℤ[X] => f.coeff i) h'
  simp only [coeff_scaleRoots, hg, hg'] at this
  exact mul_right_cancel₀ (pow_ne_zero _ (by exact_mod_cast hN)) this

lemma vol_pos {R : Req n} (F : Fam R) : 0 < F.vol := by
  have := F.fits.1
  have : ∏ p ∈ F.N.primeFactors, p ≠ 0 :=
    prod_ne_zero_iff.2 fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  unfold Fam.vol; positivity

/-- Splitting a set of polynomials among the forms. -/
lemma card_le_sum {N : ℕ} (hN : N ≠ 0) (Rep : Finset (Mat n ℤ)) (S : Finset ℤ[X])
    (P : Mat n ℤ → Mat n ℤ → Prop) (b : Mat n ℤ → ℝ)
    (hS : ∀ g ∈ S, g.natDegree = n ∧ ∃ A ∈ Rep, ∃ B, P A B ∧ (A.adjugate * B).charpoly = fPoly N g)
    (hb : ∀ A ∈ Rep, ∀ U : Finset (Mat n ℤ), (∀ B ∈ U, P A B) →
      Set.InjOn (fun B => (A.adjugate * B).charpoly) U → U.card ≤ b A) :
    (S.card : ℝ) ≤ ∑ A ∈ Rep, b A := by
  classical
  have hS' : ∀ g ∈ S, ∃ A, ∃ B, A ∈ Rep ∧ P A B ∧ (A.adjugate * B).charpoly = fPoly N g :=
    fun g hg => by
      obtain ⟨A, hA, B, hB, hc⟩ := (hS g hg).2; exact ⟨A, B, hA, hB, hc⟩
  choose! A B hA hB hc using hS'
  rw [card_eq_sum_card_fiberwise hA, Nat.cast_sum]
  refine sum_le_sum fun A₀ hA₀ => ?_
  have hmem : ∀ g ∈ S.filter fun g => A g = A₀, g ∈ S ∧ A g = A₀ := fun g h => mem_filter.1 h
  have hinj : Set.InjOn B (S.filter fun g => A g = A₀) := fun g hg g' hg' e => by
    obtain ⟨h1, h2⟩ := hmem g hg; obtain ⟨h3, h4⟩ := hmem g' hg'
    refine fPoly_inj hN (hS g h1).1 (hS g' h3).1 ?_
    rw [← hc g h1, ← hc g' h3, h2, h4, e]
  rw [← card_image_of_injOn hinj]
  refine hb A₀ hA₀ _ (fun M hM => ?_) fun M hM M' hM' e => ?_
  · obtain ⟨g, hg, rfl⟩ := mem_image.1 hM
    rw [← (hmem g hg).2]; exact hB g (hmem g hg).1
  · obtain ⟨g, hg, rfl⟩ := mem_image.1 (mem_coe.1 hM)
    obtain ⟨g', hg', rfl⟩ := mem_image.1 (mem_coe.1 hM')
    obtain ⟨h1, h2⟩ := hmem g hg; obtain ⟨h3, h4⟩ := hmem g' hg'
    have e' : (A₀.adjugate * B g).charpoly = (A₀.adjugate * B g').charpoly := e
    rw [← h2, hc g h1, h2, ← h4, hc g' h3] at e'
    rw [fPoly_inj hN (hS g h1).1 (hS g' h3).1 e']

end

end Inputs.BB
