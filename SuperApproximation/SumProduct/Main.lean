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

public import SuperApproximation.SumProduct.Outer
public import SuperApproximation.SumProduct.Instance
public import SuperApproximation.SumProduct.CardInterface

@[expose] public section

set_option linter.all false

namespace SumProduct

open Finset
set_option linter.style.openClassical false
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section


open Module (finrank)

/-! # The sum-product theorem -/

section
variable (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Algebra ℚ_[p] L]
  [FiniteDimensional ℚ_[p] L]

/-- The place of `L`. -/
abbrev mkPl : Pl where
  p := p
  L := L
  V := (exists_pl p L).choose
  d := finrank ℚ_[p] L
  e := (exists_pl p L).choose_spec.choose
  d_pos := Module.finrank_pos
  e_pos := (exists_pl p L).choose_spec.choose_spec.choose
  e_le := (exists_pl p L).choose_spec.choose_spec.choose_spec.choose
  co := (exists_pl p L).choose_spec.choose_spec.choose_spec.choose_spec.choose
  co_iff := (exists_pl p L).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  smul := (exists_pl p L).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2

theorem mkPl_iff (n : ℕ) (x : L) :
    (mkPl p L).V.D ((mkPl p L).e * n : ℕ) x ↔ PDeep p n x := by
  rw [Nat.cast_mul]
  exact (exists_pl p L).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1 n x

theorem mkPl_iff0 (x : L) : (mkPl p L).V.D 0 x ↔ PDeep p 0 x := by
  simpa using mkPl_iff p L 0 x

end

/-- **Sum-product bounded generation.** -/
theorem sumProdCard : SumProdCardC := by
  intro D δ Lw hδ
  obtain ⟨τ, hτ, kk, C₁, C₂, C₃, hk, hC, H⟩ := outer D hδ Lw
  refine ⟨τ, 0, hτ, kk, C₁, C₂, C₃, hk, hC, ?_⟩
  intro m p _ L _ _ _ u hp hD hu _ Ω _ x hx hB
  obtain ⟨J, t, s, hJ, hs, hz⟩ := H (fun i => mkPl (p i) (L i)) u x hp hD hu
    (fun ω i => (mkPl_iff0 _ _ _).2 (hx ω i)) fun B h => hB B fun ω =>
      let ⟨ω', h1, h2⟩ := h ω
      ⟨ω', h1, fun i => (mkPl_iff _ _ _ _).1 (h2 i)⟩
  have hne : (Set.range x).Nonempty := by
    by_contra hc
    have := hB ∅ fun ω => absurd ⟨_, ω, rfl⟩ hc
    simp only [card_empty, Nat.cast_zero] at this
    exact absurd this (not_le.2 (Real.exp_pos _))
  refine ⟨J, t, s, hJ, fun i hi => ⟨(mkPl_iff _ _ _ _).1 (hs i hi).1,
    (mkPl_iff _ _ _ _).not.1 (hs i hi).2.1, (hs i hi).2.2⟩, fun z => ?_⟩
  obtain ⟨w, hw, hw'⟩ := hz z
  obtain ⟨a, ha, a', ha', rfl⟩ := hw.toSumProd hne
  exact ⟨a, ha, a', ha', fun i hi => (mkPl_iff _ _ _ _).1 (hw' i hi)⟩

end

end SumProduct
