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

public import SuperApproximation.Expansion.MachineBridge
public import SuperApproximation.Expansion.Compare

/-!
# Passing between a group and a finite index subgroup: the upward direction
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open SuperApproximation Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

variable {q₀ q d : ℕ} {Ω Ω' : Finset (GL (Fin d) ℚ)}

theorem gens_nonempty (h : Ω.Nonempty) : (gens Ω).Nonempty :=
  card_pos.1 (card_gens (Ω := Ω) ▸ h.card_pos)

theorem gen_empty : gen (∅ : Finset (GL (Fin d) ℚ)) = ⊥ := by simp

theorem superApprox_empty : SuperApprox q₀ (∅ : Finset (GL (Fin d) ℚ)) :=
  let ⟨c, hc, H⟩ := expandsOn_of_empty (d := d) Set.univ
  ⟨c, hc, fun q _ _ => H q trivial⟩

/-- If all reductions have bounded order, there is super-approximation. -/
theorem superApprox_of_card_le (hΩ : ∀ g ∈ Ω, InGL q₀ g) (M : ℕ)
    (hM : ∀ q : ℕ, ∀ [NeZero q], ∀ hq : q.Coprime q₀, Fintype.card (Q hΩ hq) ≤ M) :
    SuperApprox q₀ Ω := by
  refine (superApprox_iff hΩ).2 ⟨1 / (M + 1), by positivity, fun q _ hq A hA => ?_⟩
  have hS : Subgroup.closure ((qgens hΩ hq : Finset (Q hΩ hq)) : Set (Q hΩ hq)) = ⊤ := by
    rw [qgens, coe_image, ← MonoidHom.map_closure, closure_gens, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.2 (proj_surjective hΩ hq)]
  refine le_trans ?_ (cayleyExpands_of_closure hS A hA)
  have h1 : (Fintype.card (Q hΩ hq) : ℝ) ≤ M := Nat.cast_le.2 (hM q hq)
  have h0 : (0 : ℝ) < Fintype.card (Q hΩ hq) := Nat.cast_pos.2 Fintype.card_pos
  gcongr
  linarith

theorem superApprox_of_finite (hΩ : ∀ g ∈ Ω, InGL q₀ g) (h : Finite (gen Ω)) :
    SuperApprox q₀ Ω :=
  superApprox_of_card_le hΩ (Nat.card (gen Ω)) fun q _ hq => by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective _ (proj_surjective hΩ hq)

/-- Uniform gap form of super-approximation. -/
theorem exists_gap_of_superApprox (hΩ : ∀ g ∈ Ω, InGL q₀ g) (hne : Ω.Nonempty)
    (H : SuperApprox q₀ Ω) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, ∀ [NeZero q], ∀ hq : q.Coprime q₀, Gap (qlaw hΩ hq) c := by
  obtain ⟨c, hc, H⟩ := (superApprox_iff hΩ).1 H
  have : (0 : ℝ) < #(gens Ω) := Nat.cast_pos.2 (gens_nonempty hne).card_pos
  exact ⟨_, by positivity, fun q _ hq => gap_push_of_expands (gens_nonempty hne) _ hc.le (H q hq)⟩

theorem superApprox_of_gap (hΩ : ∀ g ∈ Ω, InGL q₀ g) (hne : Ω.Nonempty) {c : ℝ} (hc : 0 < c)
    (H : ∀ q : ℕ, ∀ [NeZero q], ∀ hq : q.Coprime q₀, Gap (qlaw hΩ hq) c) :
    SuperApprox q₀ Ω :=
  (superApprox_iff hΩ).2 ⟨c / 2, by positivity, fun q _ hq =>
    expands_of_gap_push (gens_nonempty hne) _ hc.le (H q hq)⟩

section Incl

variable (hΩ : ∀ g ∈ Ω, InGL q₀ g) (hΩ' : ∀ g ∈ Ω', InGL q₀ g) (hle : gen Ω' ≤ gen Ω)
  (hq : q.Coprime q₀)

/-- The inclusion `π_q(⟨Ω'⟩) → π_q(⟨Ω⟩)`. -/
def qincl : Q hΩ' hq →* Q hΩ hq :=
  Subgroup.inclusion (by rintro _ ⟨g, rfl⟩; exact ⟨⟨g, hle g.2⟩, rfl⟩)

theorem qincl_injective : Function.Injective (qincl hΩ hΩ' hle hq) :=
  Subgroup.inclusion_injective _

theorem qincl_comp : (qincl hΩ hΩ' hle hq).comp (proj hΩ' hq) =
    (proj hΩ hq).comp (Subgroup.inclusion hle) := rfl

end Incl

theorem finiteIndex_range (hle : gen Ω' ≤ gen Ω)
    (h : ((gen Ω').subgroupOf (gen Ω)).FiniteIndex) : (Subgroup.inclusion hle).range.FiniteIndex := by
  rwa [Subgroup.inclusion_range]

theorem finite_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex]
    [Finite H] : Finite G := by
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  exact Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := H)).symm

/-- Super-approximation passes up from a finite index subgroup. -/
theorem transferUp : Shared.TransferUpC := by
  intro q₀ d Ω ⟨_, hΩ, _⟩
  refine ⟨superApprox_of_finite hΩ, fun Ω' ⟨_, hΩ', _⟩ ⟨hle, hidx⟩ H => ?_⟩
  have := finiteIndex_range hle hidx
  rcases Ω'.eq_empty_or_nonempty with rfl | hne'
  · have : Finite (gen (∅ : Finset (GL (Fin d) ℚ))) := by rw [gen_empty]; infer_instance
    have : Finite (Subgroup.inclusion hle).range :=
      Finite.of_surjective _ (Subgroup.inclusion hle).rangeRestrict_surjective
    exact superApprox_of_finite hΩ (finite_of_finiteIndex (Subgroup.inclusion hle).range)
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · exact superApprox_empty
  obtain ⟨c, hc, H⟩ := exists_gap_of_superApprox hΩ' hne' H
  obtain ⟨c', hc', H'⟩ := gap_up (gens_nonempty hne) (gens_nonempty hne') closure_gens
    (Subgroup.inclusion hle) hc
  exact superApprox_of_gap hΩ hne hc' fun q _ hq =>
    H' _ _ _ _ _ (proj_surjective hΩ hq) (proj_surjective hΩ' hq) (qincl_injective hΩ hΩ' hle hq)
      (qincl_comp hΩ hΩ' hle hq) (H q hq)

end

end Expansion
