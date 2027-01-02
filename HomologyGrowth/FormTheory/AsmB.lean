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

public import HomologyGrowth.FormTheory.Unif
public import HomologyGrowth.FormTheory.Indef
public import HomologyGrowth.FormTheory.RealSig

@[expose] public section

/-!
# Assembly of Theorem B
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace FormTheory

open Module Submodule HomologyGrowth Shared NumberField

noncomputable section

attribute [local instance] subAct famAct

variable {X : Sp}

/-- The three kinds of weights in Theorem B. -/
def Row (X : Sp) (v : Place X.F) : Prop :=
  (∀ U, X.wt v U = 0) ∨ (∃ s, 1 ≤ s ∧ ∀ U, X.wt v U = wUnif s (X.dim U)) ∨
    ∃ (w : InfinitePlace X.F) (hw : w.IsReal), (∀ U, X.wt v U = wSig (X.rhoIn U hw)) ∧
      X.ε = 1 ∧ IsCanonical X.ι ∧
      ((∀ c : X.D, c ∈ Set.range (algebraMap X.F X.D)) ∨ ¬ Splits X.D (.inl w : Place X.F))

theorem row_real {v : Place X.F} (h : ∀ U, X.wt v U = X.wRealIn U v) (hε : X.ε = 1)
    (hc : IsCanonical X.ι)
    (hs : (∀ c : X.D, c ∈ Set.range (algebraMap X.F X.D)) ∨ ¬ Splits X.D v) : Row X v := by
  rcases v with w | w
  · by_cases hw : w.IsReal
    · exact Or.inr (Or.inr ⟨w, hw, fun U ↦ by rw [h, Sp.wRealIn, dite_eq_left hw], hε, hc, hs⟩)
    · exact Or.inl fun U ↦ by rw [h, Sp.wRealIn, dite_eq_right hw]
  · exact Or.inl h

theorem row (hX : X.IsB) (v : Place X.F) : Row X v := by
  by_cases hO : X.IsO
  · rcases v with w | w
    · by_cases hw : w.IsReal
      · exact row_real (fun U ↦ by simp [Sp.wt, hO, hw]) hO.2.2.2 (canon_O X hO)
          (Or.inl (surj_O X hO))
      · exact Or.inr (Or.inl ⟨2, by omega, fun U ↦ by simp [Sp.wt, hO, hw]⟩)
    · exact Or.inr (Or.inl ⟨5, by omega, fun U ↦ by simp [Sp.wt, hO]⟩)
  by_cases hU : X.IsU
  · by_cases hsp : Splits X.D v
    · rcases v with w | w <;> exact Or.inl fun U ↦ by simp [Sp.wt, hO, hU, hsp]
    · rcases v with w | w
      · exact row_real (fun U ↦ by simp [Sp.wt, hO, hU, hsp]) hU.2.2.2.2 (canon_U X hU)
          (Or.inr hsp)
      · exact Or.inr (Or.inl ⟨3, by omega, fun U ↦ by simp [Sp.wt, hO, hU, hsp]⟩)
  by_cases hC : X.IsC
  · by_cases hsp : Splits X.D v
    · exact Or.inr (Or.inl ⟨1, le_rfl, fun U ↦ by simp [Sp.wt, hO, hU, hC, hsp]⟩)
    · exact row_real (fun U ↦ by simp [Sp.wt, hO, hU, hC, hsp]) hC.2 hC.1.2.2.2 (Or.inr hsp)
  have hD : X.IsD := by
    rcases hX.1 with h | h | h | h
    exacts [absurd h hO, absurd h hU, absurd h hC, h]
  rcases v with w | w
  · by_cases hc : w.IsReal ∧ ¬ Splits X.D (.inl w : Place X.F)
    · exact Or.inr (Or.inl ⟨2, by omega, fun U ↦ by simp [Sp.wt, hO, hU, hC, hD, hc]⟩)
    · exact Or.inl fun U ↦ by simp [Sp.wt, hO, hU, hC, hD, hc]
  · exact Or.inl fun U ↦ by simp [Sp.wt, hO, hU, hC, hD]

theorem ch_B (hsel : SelC) (hpl : PlanesC) (hinf : InfC) (T : Theory) (hfp : FPAnisoC T)
    (hX : X.IsB) {S : Finset (FinPlace X.F)} {v : Place X.F} (hv : InS S v)
    (hw : 1 ≤ X.wt v ⊤) {Γ : Subgroup X.Grp} (hΓ : X.Arith S Γ) : T.Ch Γ (X.wt v ⊤) := by
  have : Eps X := ⟨eps_cases X (Or.inr hX)⟩
  have ha : (fm X).Aniso := toForm_aniso X.h _ hX.2
  have hfp' : ∀ B : Finset X.Sub, Fam B → T.FP (grp Γ B) := fun B hB ↦
    hfp X (Or.inr hX) hX.2 S Γ hΓ _ _ (blocks_fam ha B hB)
  have hinf' := hinf X hX S v hv Γ hΓ
  rcases row hX v with h | ⟨s, hs, h⟩ | ⟨w, hw', h, hε, hc, hs⟩
  · rw [h] at hw; omega
  · rw [h]
    exact (recUnif hsel ha hs Γ fun U hU ↦ hinf' U (by rwa [h])).ch_top ha T hfp'
  · obtain ⟨s, hs'⟩ := exists_sign hε hX.2 hc hw' hs
    simp only [rhoIn_eq hw' hs'] at h
    rw [h]
    exact (recSig s hpl Γ fun U hU ↦ hinf' U (by rwa [h])).ch_top ha T hfp'

theorem conclB (hcheap : CheapC) (hsel : SelC) (hpl : PlanesC) (hsplit : SplitC)
    (hinf : InfC) (hfp : ∀ T : Theory, FPAnisoC T) (hX : X.IsB) {w : Place X.F → ℕ}
    (hw : ∀ v, X.wt v ⊤ = w v) : ConclB X.E X.d X.h w := by
  refine ⟨hsplit X (Or.inr hX), fun S v hv h1 Γ hΓ ↦ ?_⟩
  obtain ⟨T, hT⟩ := hcheap
  rw [← hw] at h1 ⊢
  apply hT
  rw [Nat.sub_add_cancel h1]
  exact ch_B hsel hpl hinf T (hfp T) hX hv h1 hΓ

theorem wRealIn_top (X : Sp) (v : Place X.F) : X.wRealIn ⊤ v = wReal X.h v := by
  rcases v with w | w
  · simp only [Sp.wRealIn, wReal]; simp only [Sp.rhoIn, rho, Sp.posIn, posIndex, le_top, true_and]; rfl
  · rfl

theorem asmB : AsmB := by
  intro hcheap hsel hpl hsplit hinf hfp F _ _ l
  refine ⟨fun ι h ha ↦ ?_, fun E _ _ _ ι h hE hmv ha ↦ ?_, fun D _ _ _ ι hD hc ↦ ⟨?_, ?_⟩⟩
  · let X : Sp := { F := F, E := F, D := F, d := 1, m := l, ε := 1, ι := ι, h := h }
    have hO : X.IsO := ⟨finrank_self F, rfl, finrank_self F, rfl⟩
    refine conclB (X := X) hcheap hsel hpl hsplit hinf hfp ⟨Or.inl hO, ha⟩ fun v ↦ ?_
    rw [Sp.wt.eq_def, ite_eq_left hO]
    rcases v with w | w
    · simp only [wO, wRealIn_top, dim_top]; rfl
    · simp only [wO, dim_top]; rfl
  · let X : Sp := { F := F, E := E, D := E, d := 1, m := l, ε := 1, ι := ι, h := h }
    have hU : X.IsU := ⟨hE, rfl, finrank_self E, hmv, rfl⟩
    have hO : ¬ X.IsO := fun h ↦ by have := h.1; change finrank F E = 1 at this; omega
    refine conclB (X := X) hcheap hsel hpl hsplit hinf hfp ⟨Or.inr (Or.inl hU), ha⟩ fun v ↦ ?_
    rw [Sp.wt.eq_def, ite_eq_right hO, ite_eq_left hU]
    rcases v with w | w
    · simp only [wU, wRealIn_top]; rfl
    · simp only [wU, dim_top]; rfl
  · intro h ha
    let X : Sp := { F := F, E := F, D := D, d := 2, m := l, ε := 1, ι := ι, h := h }
    have hC : X.IsC := ⟨⟨finrank_self F, rfl, hD, hc⟩, rfl⟩
    have hO : ¬ X.IsO := fun h ↦ absurd h.2.1 (by decide : ¬ (2 : ℕ) = 1)
    have hU : ¬ X.IsU := fun h ↦ absurd h.2.1 (by decide : ¬ (2 : ℕ) = 1)
    refine conclB (X := X) hcheap hsel hpl hsplit hinf hfp ⟨Or.inr (Or.inr (Or.inl hC)), ha⟩
      fun v ↦ ?_
    rw [Sp.wt.eq_def, ite_eq_right hO, ite_eq_right hU, ite_eq_left hC]
    simp only [wC, wRealIn_top, dim_top]; rfl
  · intro h ha
    let X : Sp := { F := F, E := F, D := D, d := 2, m := l, ε := -1, ι := ι, h := h }
    have hD' : X.IsD := ⟨⟨finrank_self F, rfl, hD, hc⟩, rfl⟩
    have hO : ¬ X.IsO := fun h ↦ absurd h.2.1 (by decide : ¬ (2 : ℕ) = 1)
    have hU : ¬ X.IsU := fun h ↦ absurd h.2.1 (by decide : ¬ (2 : ℕ) = 1)
    have hC : ¬ X.IsC := fun h ↦ absurd h.2 (by decide : ¬ (-1 : ℤ) = 1)
    refine conclB (X := X) hcheap hsel hpl hsplit hinf hfp ⟨Or.inr (Or.inr (Or.inr hD')), ha⟩
      fun v ↦ ?_
    rw [Sp.wt.eq_def, ite_eq_right hO, ite_eq_right hU, ite_eq_right hC, ite_eq_left hD']
    rcases v with w | w
    · simp only [wD, dim_top]; rfl
    · rfl

end

end FormTheory
