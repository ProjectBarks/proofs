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

public import HomologyGrowth.FormTheory.Space

@[expose] public section

/-!
# Assembly of Theorem A
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option linter.unusedSectionVars false

namespace FormTheory

open Module Submodule HomologyGrowth Shared NumberField

noncomputable section

attribute [local instance] subAct

/-- The poset of proper nonzero nondegenerate subspaces. -/
def posetA (X : Sp) : Set X.Sub := {W : X.Sub | W ≠ ⊥ ∧ W ≠ ⊤ ∧ X.ND W}

theorem acyc_posetA (hsel : SelC) (hdgm : DGMC) (X : Sp) (hX : X.IsA) :
    Acyc (ordC (posetA X)) (X.m - 1) := by
  obtain ⟨hE, -, hD, hmv, hε, -, hnd, hcase⟩ := hX
  by_cases ha : X.h.Aniso
  · have := hsel X.Dᵐᵒᵖ X.V ⊥ ⊤ (Finset.Ioo (finrank X.Dᵐᵒᵖ (⊥ : X.Sub))
      (finrank X.Dᵐᵒᵖ (⊤ : X.Sub))) bot_le subset_rfl
    have hc : (Finset.Ioo (finrank X.Dᵐᵒᵖ (⊥ : X.Sub)) (finrank X.Dᵐᵒᵖ (⊤ : X.Sub))).card =
        X.m - 1 := by
      rw [Nat.card_Ioo]; change X.dim ⊤ - X.dim ⊥ - 1 = _; rw [dim_top, dim_bot]; rfl
    rw [hc] at this
    convert this using 3
    ext W
    simp only [posetA, Finset.mem_Ioo, bot_lt_iff_ne_bot, lt_top_iff_ne_top]
    constructor
    · rintro ⟨h0, h1, -⟩
      exact ⟨h0, h1, finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr h0),
        finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h1)⟩
    · rintro ⟨h0, h1, -⟩
      exact ⟨h0, h1, fun x hx hp ↦ ha x (hp x hx)⟩
  · have hd : X.d = 1 := hcase.resolve_left ha
    exact hdgm X ⟨hE, hd, by rw [hD, hd]; rfl, hmv, hε⟩ hnd

section

variable {X : Sp} [Eps X]

theorem flagA (hV : (fm X).Nondeg ⊤) {l : List X.Sub} (hl : l ∈ ordC (posetA X)) :
    Flag ⊥ ⊤ l :=
  ⟨(fm X).nondeg_bot, hV, bot_le, hl.1, fun W hW ↦
    ⟨bot_lt_iff_ne_bot.mpr (hl.2 W hW).1, lt_top_iff_ne_top.mpr (hl.2 W hW).2.1,
      nd_iff.mp (hl.2 W hW).2.2⟩⟩

theorem blocks_flagA (hV : (fm X).Nondeg ⊤) {l : List X.Sub} (hl : l ∈ ordC (posetA X)) :
    X.Blocks {b | b ∈ flagBlocks ⊤ ⊥ l} ⊥ := by
  refine ⟨fun x hx _ ↦ (mem_bot _).mp hx, fun b hb ↦ ⟨nd_iff.mpr
    (flagBlocks_spec (flagA hV hl) b hb).2, orth_iff.mpr (by simp)⟩, ?_⟩
  intro b hb c hc hne
  have := (flagBlocks_pairwise (flagA hV hl))
  rw [orth_iff]
  have key : ∀ L : List X.Sub, L.Pairwise (fun b c ↦ c ≤ (fm X).perp b) → b ∈ L → c ∈ L →
      b ≤ (fm X).perp c := by
    intro L hL
    induction hL with
    | nil => simp
    | @cons a L ha _ ih =>
      intro hb hc
      rcases List.mem_cons.mp hb with h1 | h1 <;> rcases List.mem_cons.mp hc with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1]; exact (fm X).le_perp_comm.mp (ha c h2)
      · rw [h2]; exact ha b h1
      · exact ih h1 h2
  exact key _ this hb hc

theorem stab_flagA (hV : (fm X).Nondeg ⊤) (Γ : Subgroup X.Grp) {l : List X.Sub}
    (hl : l ∈ ordC (posetA X)) :
    Γ ⊓ stabL X.Grp l = X.bgrp Γ {b | b ∈ flagBlocks ⊤ ⊥ l} ⊥ := by
  ext g
  rw [Subgroup.mem_inf, mem_stabL, mem_bgrp]
  constructor
  · rintro ⟨hg, hs⟩
    exact ⟨hg, smul_flagBlocks (smul_bot X g) (smul_top X g) hs, fun x hx ↦ by
      rw [(mem_bot _).mp hx]; simp [Sp.mv]⟩
  · rintro ⟨hg, hs, -⟩
    exact ⟨hg, smul_of_flagBlocks (flagA hV hl) (smul_bot X g) hs⟩

theorem ch_A (T : Theory) (hV : (fm X).Nondeg ⊤) (hm : 2 ≤ X.m)
    (hacyc : Acyc (ordC (posetA X)) (X.m - 1)) (Γ : Subgroup X.Grp)
    (hfp : ∀ B : Set X.Sub, X.Blocks B ⊥ → T.FP (X.bgrp Γ B ⊥))
    (htor : ∀ W : X.Sub, X.ND W → W ≠ ⊥ → W ≠ ⊤ →
      ∃ g ∈ Γ, ¬ IsOfFinOrder g ∧ ∃ a b : X.E,
        (∀ x ∈ W, X.mv g x = a • x) ∧ ∀ x, X.Perp W x → X.mv g x = b • x) :
    T.Ch Γ (X.m - 1) := by
  have hΓ : T.FP Γ := by
    have := hfp ∅ ⟨fun x hx _ ↦ (mem_bot _).mp hx, by simp, by simp⟩
    rwa [bgrp_empty] at this
  refine comb' T Γ ⊥ (posetA X) (X.m - 1) (X.m - 1) hΓ (fun g _ _ ↦ smul_mono X g) ?_
    (by omega) le_rfl hacyc bot_le ?_ ?_ ?_ ?_
  · rintro g - W ⟨h0, h1, h2⟩
    refine ⟨fun h ↦ h0 ?_, fun h ↦ h1 ?_, nd_smul g h2⟩
    · rw [← inv_smul_smul g W, h, smul_bot]
    · rw [← inv_smul_smul g W, h, smul_top]
  · intro k _ g hg
    rw [Subgroup.mem_bot] at hg ⊢; simp [hg]
  · intro g hg x _
    rw [Subgroup.mem_bot] at hg; rw [hg, one_smul]
  · intro l hl h1 _
    obtain ⟨W, l, rfl⟩ : ∃ W l', l = W :: l' := by
      cases l with
      | nil => simp at h1
      | cons W l => exact ⟨W, l, rfl⟩
    obtain ⟨h0, ht, hnd⟩ := hl.2 W (by simp)
    have hW := nd_iff.mp hnd
    obtain ⟨g, hg, hinf, a, b, ha, hb⟩ := htor W hnd h0 ht
    have hb' : ∀ x ∈ (fm X).perp W, X.mv g x = b • x := fun x hx ↦ hb x (mem_perp_iff.mp hx)
    refine ch_of_central T (K := Γ ⊓ stabL X.Grp (W :: l)) (g := g)
      (Subgroup.mem_inf.mpr ⟨hg, mem_stabL.mpr fun V hV' ↦ ?_⟩) hinf ?_ ?_ _
    · have hWV : W ≤ V := by
        rcases List.mem_cons.mp hV' with rfl | hV'
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hl.1).1 V hV').le
      refine Form.act_eq_iff.mpr fun x hx ↦ ?_
      change X.mv g x ∈ V
      rw [← sup_block hW hWV] at hx
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp hx
      have : X.mv g (u + v) = X.mv g u + X.mv g v := map_add (au X g) u v
      rw [this, ha u hu, hb' v hv.2]
      exact add_mem (hWV (W.smul_of_tower_mem _ hu)) (V.smul_of_tower_mem _ hv.1)
    · intro k hk
      have hkW : k • W = W := mem_stabL.mp hk.2 W (by simp)
      refine grp_ext X fun x ↦ ?_
      rw [Sp.mv_mul, Sp.mv_mul]
      obtain ⟨u, hu, v, hv, rfl⟩ := Form.exists_split hW.isCompl x
      have e : ∀ (c : X.Grp) u v, X.mv c (u + v) = X.mv c u + X.mv c v :=
        fun c u v ↦ map_add (au X c) u v
      have e' : ∀ (c : X.Grp) (r : X.E) u, X.mv c (r • u) = r • X.mv c u :=
        fun c r u ↦ Matrix.mulVec_smul _ _ _
      have hu' : X.mv k u ∈ W := ((smul_eq_iff X).mp hkW u).mpr hu
      have hv' : X.mv k v ∈ (fm X).perp W := ((smul_eq_iff X).mp (smul_perp hkW) v).mpr hv
      rw [e, e, e, e, ha u hu, hb' v hv, ha _ hu', hb' _ hv', e', e']
    · rw [stab_flagA hV Γ hl]
      exact hfp _ (blocks_flagA hV hl)
  · rw [Nat.sub_self]; exact T.ch_zero _

end

theorem asmA : AsmA := by
  intro hcheap hsel hdgm hsplit htor hfpA hfpI F _ _ E _ _ _ D _ _ _ _ _ d m ι h S hE hd hD hmv hm hnd hcase hS
  let X : Sp := { F := F, E := E, D := D, d := d, m := m, ε := 1, ι := ι, h := h }
  have hX : X.IsA := ⟨hE, hd, hD, hmv, rfl, hm, hnd, hcase⟩
  have : Eps X := ⟨Or.inl rfl⟩
  refine ⟨hsplit X (Or.inl hX), fun Γ hΓ ↦ ?_⟩
  obtain ⟨T, hT⟩ := hcheap
  apply hT
  rw [show m - 2 + 1 = X.m - 1 by change _ = m - 1; omega]
  refine ch_A T (toForm_nondeg h _ hnd) hm (acyc_posetA hsel hdgm X hX) Γ ?_
    (htor X hX S hS Γ hΓ)
  by_cases ha : h.Aniso
  · exact fun B hB ↦ hfpA T X (Or.inl hX) ha S Γ hΓ B ⊥ hB
  · exact hfpI T X hX ha S hS Γ hΓ

end

end FormTheory
