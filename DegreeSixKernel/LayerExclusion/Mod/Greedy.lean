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

public import DegreeSixKernel.Imports
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Greedy selection of disjoint families -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace LayerExclusion.Mod

open Finset

/-- If every member of `T` conflicts with at most `k` members of `T` (itself included), there is
a conflict-free subset `S` with `|T| ≤ k |S|`. -/
theorem exists_indep {α : Type*} (T : Finset α) (R : α → α → Prop) [DecidableRel R] (k : ℕ)
    (hsymm : ∀ a ∈ T, ∀ b ∈ T, R a b → R b a)
    (hk : ∀ a ∈ T, (T.filter (R a)).card ≤ k) (hrefl : ∀ a ∈ T, R a a) :
    ∃ S ⊆ T, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ R a b) ∧ T.card ≤ k * S.card := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨∅, by simp⟩
    have hsub : T.filter (fun b => ¬ R a b) ⊂ T :=
      filter_ssubset.2 ⟨a, ha, not_not.2 (hrefl a ha)⟩
    have hle : T.filter (fun b => ¬ R a b) ⊆ T := filter_subset _ _
    obtain ⟨S, hS, hSi, hSc⟩ := ih _ hsub
      (fun b hb c hc => hsymm b (hle hb) c (hle hc))
      (fun b hb => (card_le_card (filter_subset_filter _ hle)).trans (hk b (hle hb)))
      (fun b hb => hrefl b (hle hb))
    have hna : ∀ b ∈ S, ¬ R a b := fun b hb => (mem_filter.1 (hS hb)).2
    have haS : a ∉ S := fun h => hna a h (hrefl a ha)
    refine ⟨insert a S, insert_subset ha (hS.trans hle), ?_, ?_⟩
    · intro b hb c hc hbc
      rw [mem_insert] at hb hc
      rcases hb with rfl | hb <;> rcases hc with rfl | hc
      · exact absurd rfl hbc
      · exact hna c hc
      · exact fun h => hna b hb (hsymm b (hle (hS hb)) c ha h)
      · exact hSi b hb c hc hbc
    · rw [card_insert_of_notMem haS, ← card_filter_add_card_filter_not (s := T) (R a),
        mul_add, mul_one]
      have := hk a ha
      omega

/-- Selection among families `{f i x | i}` for injective maps `f i`: at least `|T|/|ι|²`
members whose families are pairwise disjoint. -/
theorem exists_disjoint_images {α ι : Type*} [Fintype ι] (T : Finset α) (f : ι → α → α)
    (hf : ∀ i, Function.Injective (f i)) (i₀ : ι) :
    ∃ S ⊆ T, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ i j, f i a ≠ f j b) ∧
      T.card ≤ Fintype.card ι ^ 2 * S.card := by
  classical
  suffices ∃ S ⊆ T, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ ∃ i j, f i a = f j b) ∧
      T.card ≤ Fintype.card ι ^ 2 * S.card by
    obtain ⟨S, hS, h1, h2⟩ := this
    exact ⟨S, hS, fun a ha b hb hab i j h => h1 a ha b hb hab ⟨i, j, h⟩, h2⟩
  refine exists_indep T (fun a b => ∃ i j, f i a = f j b) _ ?_ ?_ (fun a _ => ⟨i₀, i₀, rfl⟩)
  · rintro a - b - ⟨i, j, h⟩; exact ⟨j, i, h.symm⟩
  · intro a _
    have : Nonempty α := ⟨a⟩
    let g : ι × ι → α := fun p => Function.invFun (f p.2) (f p.1 a)
    calc _ ≤ (univ.image g).card := card_le_card fun b hb => by
          obtain ⟨i, j, h⟩ := (mem_filter.1 hb).2
          exact mem_image.2 ⟨(i, j), mem_univ _, by
            simp only [g, h]; exact Function.leftInverse_invFun (hf j) b⟩
      _ ≤ (univ : Finset (ι × ι)).card := card_image_le
      _ = _ := by simp [sq]

end LayerExclusion.Mod
end
