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

public import HomologyGrowth.FormTheory.Recur

@[expose] public section

/-!
# The indefinite case (Proposition 4.7)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

namespace FormTheory

open Module Submodule HomologyGrowth Shared

noncomputable section

theorem wSig_of_two_le {r : ℕ} (h : 2 ≤ wSig r) : 2 * wSig r ≤ r ∧ wSig r = r / 2 := by
  unfold wSig at *; split_ifs at * <;> omega

theorem wSig_le_add {t r : ℕ} (ht : 1 ≤ t) : (t + r) / 2 ≤ wSig r + t := by
  unfold wSig; split_ifs <;> omega

theorem wSig_pos {r : ℕ} (h : 0 < wSig r) : 0 < r := by
  unfold wSig at h; split_ifs at h <;> omega

theorem wSig_one : wSig 1 = 1 := rfl

attribute [local instance] subAct

open Classical

variable {X : Sp} [Eps X] (s : Sign (fm X))

theorem pos_bot (t : Sign (fm X)) : t.pos ⊥ = 0 := by
  have := t.pos_le ⊥; rw [finrank_bot] at this; omega

/-- The lattice of subspaces with its signature. -/
def sigLat : SigLat X.Sub where
  perp := (fm X).perp
  p := s.pos
  q := s.negIdx
  perp_perp a := (nd s.aniso a).perp_perp (nd s.aniso ⊤)
  perp_anti _ _ := (fm X).perp_anti
  inf_perp a := Disjoint.eq_bot (nd s.aniso a)
  modular _ b _ h := (sup_inf_assoc_of_le b h).symm
  dim_add a b := by
    simp only [s.pos_add_negIdx]; exact finrank_sup_add_finrank_inf_eq a b
  p_bot := pos_bot s
  q_bot := pos_bot s.neg
  eq_bot a h := by
    rw [s.pos_add_negIdx] at h; exact Submodule.finrank_eq_zero.mp h
  p_sup _ _ := s.pos_sup
  q_sup _ _ := s.negIdx_sup
  exists_pos a h := s.exists_le_sig a h (Nat.zero_le _)
  exists_neg a h := s.exists_le_sig a (Nat.zero_le _) h

/-- The action on finite sets of subspaces. -/
abbrev famAct : MulAction X.Grp (Finset X.Sub) where
  smul g σ := σ.image (g • ·)
  one_smul σ := by
    change σ.image _ = σ; simp
  mul_smul g k σ := by
    change σ.image _ = (σ.image _).image _
    rw [Finset.image_image]; congr 1; funext W; exact mul_smul g k W

attribute [local instance] famAct

theorem mem_fam_smul {g : X.Grp} {σ : Finset X.Sub} {W : X.Sub} :
    W ∈ g • σ ↔ ∃ V ∈ σ, g • V = W := Finset.mem_image

theorem fam_smul_eq {g : X.Grp} {σ : Finset X.Sub} (h : ∀ e ∈ σ, g • e = e) : g • σ = σ := by
  change σ.image _ = σ
  rw [Finset.image_congr (g := id) h, Finset.image_id]

theorem fam_of_planes {U : X.Sub} {σ : Finset X.Sub} (h : σ ∈ (sigLat s).planes U) : Fam σ :=
  fun _ he _ hf hne ↦ h.2.2 he hf hne

theorem sig_spanF {σ : Finset X.Sub} (hσ : Fam σ) (h : ∀ e ∈ σ, s.pos e = 1 ∧ s.negIdx e = 1) :
    s.pos (spanF σ) = σ.card ∧ s.negIdx (spanF σ) = σ.card := by
  induction σ using Finset.induction_on with
  | empty => exact ⟨pos_bot s, pos_bot s.neg⟩
  | insert e σ he ih =>
    have ho : spanF σ ≤ (fm X).perp e := spanF_le fun c hc ↦ hσ e (Finset.mem_insert_self _ _) c
      (Finset.mem_insert_of_mem hc) (fun h ↦ he (h ▸ hc))
    obtain ⟨h1, h2⟩ := ih (hσ.mono (Finset.subset_insert _ _)) fun c hc ↦
      h c (Finset.mem_insert_of_mem hc)
    obtain ⟨h3, h4⟩ := h e (Finset.mem_insert_self _ _)
    rw [spanF_insert, s.pos_sup ho, s.negIdx_sup ho, Finset.card_insert_of_notMem he]
    omega

theorem exists_top_chain {α : Type} [PartialOrder α] {l : List α} (hl : l.Pairwise (· < ·))
    (hne : l ≠ []) : ∃ t ∈ l, ∀ x ∈ l, x ≤ t := by
  refine ⟨l.getLast hne, List.getLast_mem hne, fun x hx ↦ ?_⟩
  rw [← List.dropLast_append_getLast hne] at hl hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ((List.pairwise_append.mp hl).2.2 x hx _ (by simp)).le
  · rw [List.mem_singleton.mp hx]

/-- Proposition 4.7. -/
def recSig (hpl : PlanesC) (Γ : Subgroup X.Grp)
    (hinf : ∀ U, 1 ≤ wSig (s.rho U) → ∃ g, X.InU Γ U g ∧ ¬ IsOfFinOrder g) :
    Rec Γ (fun U ↦ wSig (s.rho U)) (Finset X.Sub) where
  pos U h e := by
    subst e
    have := wSig_pos h
    rw [Sign.rho, pos_bot] at this; simp at this
  inf := hinf
  mono g x y h := Finset.image_subset_image h
  P := (sigLat s).planes
  acyc U hw := by
    have := (wSig_of_two_le hw).1
    exact hpl X.Sub (sigLat s) U _ hw (this.trans (min_le_left _ _))
      (this.trans (min_le_right _ _))
  inv U _ g hg σ hσ := by
    refine ⟨hσ.1.image _, fun e he ↦ ?_, fun e he f hf hne ↦ ?_⟩
    · obtain ⟨e, he', rfl⟩ := mem_fam_smul.mp he
      obtain ⟨h1, h2, h3⟩ := hσ.2.1 e he'
      exact ⟨hg ▸ smul_mono X g h1, (s.pos_act (au_mem g) e).trans h2,
        (s.negIdx_act (au_mem g) e).trans h3⟩
    · obtain ⟨e, he', rfl⟩ := mem_fam_smul.mp he
      obtain ⟨f, hf', rfl⟩ := mem_fam_smul.mp hf
      have he := he'
      have hf := hf'
      change g • f ≤ (fm X).perp (g • e)
      rw [perp_smul]
      exact smul_mono X g (hσ.2.2 he hf fun h ↦ hne (by rw [h]))
  triv U _ g hg σ hσ := fam_smul_eq fun e he ↦
    smul_of_fix fun y hy ↦ hg y ((hσ.2.1 e he).1 hy)
  dec U hw l hl h1 _ := by
    obtain ⟨hw2, hwr⟩ := wSig_of_two_le hw
    obtain ⟨σ, hσl, htop⟩ := exists_top_chain hl.1 (by rintro rfl; simp at h1)
    have hσ := hl.2 σ hσl
    have hF := fam_of_planes s hσ
    have hsig : ∀ e ∈ σ, s.pos e = 1 ∧ s.negIdx e = 1 := fun e he ↦ (hσ.2.1 e he).2
    obtain ⟨hp, hq⟩ := sig_spanF s hF hsig
    have hle : spanF σ ≤ U := spanF_le fun e he ↦ (hσ.2.1 e he).1
    set W := (fm X).block (spanF σ) U with hW
    have hpW := s.pos_block hle
    have hqW := s.negIdx_block hle
    rw [← hW] at hpW hqW
    have hrho : s.rho U = σ.card + s.rho W := by
      simp only [Sign.rho]; omega
    have hWo : W ≤ (fm X).perp (spanF σ) := inf_le_right
    have hdimU : 8 ≤ X.dim U := by
      have := s.pos_add_negIdx U
      have : 4 ≤ s.rho U := by omega
      simp only [Sign.rho] at this
      change _ = X.dim U at *; omega
    have hdimE : ∀ e ∈ σ, X.dim e = 2 := fun e he ↦ by
      have := s.pos_add_negIdx e
      rw [(hsig e he).1, (hsig e he).2] at this; exact this.symm
    have hcard : 1 ≤ σ.card := Finset.card_pos.mpr hσ.1
    have hdimW := dim_block (nd s.aniso _) hle
    rw [← hW] at hdimW
    have hdimS : X.dim (spanF σ) = σ.card + σ.card := by
      have := s.pos_add_negIdx (spanF σ); rw [hp, hq] at this; exact this.symm
    have hWσ : W ∉ σ := fun h ↦ by
      have h0 : W = ⊥ := eq_bot_iff.mpr ((le_inf (le_spanF h) hWo).trans
        (Disjoint.le_bot (nd s.aniso _)))
      have := hdimE W h
      rw [h0, dim_bot] at this; omega
    have hE : ∀ e ∈ σ, e < U ∧ e ≠ ⊥ := fun e he ↦ by
      have := hdimE e he
      refine ⟨lt_of_le_of_ne (hσ.2.1 e he).1 fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [h] at this; omega
      · rw [h, dim_bot] at this; omega
    have hsum : ∑ e ∈ σ, wSig (s.rho e) = σ.card := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ 1) fun e he ↦ by
        rw [Sign.rho, (hsig e he).1, (hsig e he).2]; rfl]
      simp
    have hsup : spanF σ ⊔ W = U := sup_block (nd s.aniso _) hle
    have hperm : ∀ g : X.Grp, g ∈ stabL X.Grp l → ∀ c ∈ σ, g • c ∈ σ := fun g hg c hc ↦ by
      rw [← mem_stabL.mp hg σ hσl]; exact mem_fam_smul.mpr ⟨c, hc, rfl⟩
    have hstab : ∀ g : X.Grp, (∀ c ∈ σ, g • c = c) → g ∈ stabL X.Grp l := fun g hg ↦
      mem_stabL.mpr fun τ hτ ↦ fam_smul_eq fun e he ↦ hg e (htop τ hτ he)
    have hwW := wSig_le_add (r := s.rho W) hcard
    by_cases h0 : W = ⊥
    · refine ⟨σ, hF, by rwa [h0, sup_bot_eq] at hsup, hE, ?_, fun g _ ↦ hperm g, hstab⟩
      rw [hsum, hwr]
      have : s.rho W = 0 := by rw [h0, Sign.rho, pos_bot]; rfl
      omega
    · have hmem : ∀ c, c ∈ insert W σ ↔ c = W ∨ c ∈ σ := fun c ↦ Finset.mem_insert
      refine ⟨insert W σ, hF.insert ((fm X).le_perp_comm.mp hWo),
        by rw [spanF_insert, sup_comm, hsup], fun c hc ↦ ?_, ?_, fun g hgU hg c hc ↦ ?_,
        fun g hg ↦ hstab g fun c hc ↦ hg c (Finset.mem_insert_of_mem hc)⟩
      · rcases (hmem c).mp hc with rfl | hc
        · refine ⟨lt_of_le_of_ne inf_le_left fun h ↦ ?_, h0⟩
          rw [h] at hdimW; omega
        · exact hE c hc
      · rw [Finset.sum_insert hWσ, hsum, hwr]; omega
      · rw [hmem]
        rcases (hmem c).mp hc with rfl | hc
        · left
          refine smul_block ?_ hgU
          have : g • spanF σ ≤ spanF σ := by
            rw [smul_def, Form.act, map_le_iff_le_comap]
            exact spanF_le fun b hb ↦ map_le_iff_le_comap.mp (le_spanF (hperm g hg b hb))
          exact eq_of_le_of_dim_le X this (dim_smul X g _).ge
        · exact Or.inr (hperm g hg c hc)

end

end FormTheory
