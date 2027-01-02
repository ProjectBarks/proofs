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

public import HomologyGrowth.Shared.Herm

@[expose] public section

/-!
# Finiteness properties in the isotropic case
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open NumberField HomologyGrowth

namespace Shared

noncomputable section

/-- The `S`-arithmetic unitary group is of type `FP_∞`. -/
theorem fp_sgrp (T : Theory) (hT : RetrC T) (hA : IsoArchC T) {X : Sp} (hX : X.IsA)
    (hiso : ¬ X.h.Aniso) (S : Finset (FinPlace X.F)) {L : X.Lat} (hL : X.IsLat L)
    {B : Set X.Sub} (hB : X.Blocks B ⊥) : T.FP (X.sgrp B S L) := by
  classical
  obtain ⟨H⟩ := nonempty_herm hX hiso
  have : FormTheory.Eps X := ⟨.inl H.hε⟩
  obtain ⟨hstab, horb⟩ := hA X hX hiso B hB
  obtain ⟨π, hπ, hπ'⟩ := exists_shift S
  obtain ⟨D, n, rfl, rfl, hn, hinf, hisom, hop, hnear⟩ := H.exists_sys hL hπ.1 hB
  have hLS : ∀ x, InLS S D.o x ↔ ∃ k, D.p k • x ∈ D.o := fun x => inLS_iff hπ hπ'
  have hden : ∀ g : X.GLV, (∀ x ∈ D.o, InLS S D.o (X.act g x)) → ∃ k, D.Le k (img (autF X g) D.o) D.o :=
    fun g hg => by
      obtain ⟨k, hk⟩ := exists_pow_map_mem hπ hπ' D.fg (autF X g : X.V →ₗ[X.F] X.V) hg
      refine ⟨k, fun x hx => ?_⟩
      obtain ⟨x, rfl⟩ := (autF X g).surjective x
      exact hk x (apply_mem_img.1 hx)
  let ρ : X.sgrp B S D.o →* (X.V ≃ₗ[X.F] X.V) := (autF X).comp (Subgroup.subtype _)
  have hρ : ∀ g, D.Aut (ρ g) := fun g => by
    refine ⟨hisom g g.2.1.1, fun f hf => hop f hf g g.2.1, ?_⟩
    obtain ⟨k, hk⟩ := hden g fun x hx => (g.2.2 () x).2 (inLS_of_mem hx)
    obtain ⟨l, hl⟩ := hden (g : X.GLV)⁻¹ fun x hx =>
      (g.2.2 () _).1 (by rw [X.act_act_inv]; exact inLS_of_mem hx)
    refine ⟨k + l, ?_, hk.mono (Nat.le_add_right _ _)⟩
    have := (LSys.le_img (autF X g)).2 (hl.mono (Nat.le_add_left l k))
    rwa [← img_mul, ← map_mul, mul_inv_cancel, map_one, img_one] at this
  -- lattices of the family have the same localization
  have hsame : ∀ A, D.Cm A → ∀ x, InLS S D.o x ↔ ∃ k, D.p k • x ∈ A := by
    rintro A ⟨l, h1, h2⟩ x
    rw [hLS]
    exact ⟨fun ⟨k, hk⟩ => ⟨l + k, by rw [LSys.p_add, mul_smul]; exact h1 _ hk⟩,
      fun ⟨k, hk⟩ => ⟨l + k, by rw [LSys.p_add, mul_smul]; exact h2 _ hk⟩⟩
  have hmem : ∀ A A', D.Cm A → D.Cm A' → ∀ g ∈ X.ugrp B, img (autF X g) A = A' →
      g ∈ X.sgrp B S D.o := fun A A' h1 h2 g hg e => ⟨hg, fun _ x => by
    change InLS S D.o (X.act g x) ↔ InLS S D.o x
    rw [hsame A' h2, hsame A h1, ← e]
    simp only [← autF_apply, ← map_smul, apply_mem_img]⟩
  have hlat : ∀ A, D.Cm A → X.IsLat A := fun A h => by
    obtain ⟨M, hM, h1, -⟩ := h.nat
    refine ⟨h.fg, eq_top_iff.2 (hL.2 ▸ Submodule.span_le.2 fun x hx => ?_)⟩
    have := h1 x hx
    rw [nsmul_eq_f (F := X.F)] at this
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hM)).1 (Submodule.subset_span this)
  refine LSys.fp_of_lsys ρ hρ T hT hinf ?_ fun A hA K hK => ?_
  · obtain ⟨R, hR⟩ := horb n hn
    let Rel : X.Lat → X.Lat → Prop := fun L' A => D.Good A ∧ ∃ g ∈ X.ugrp B, img (autF X g) L' = A
    refine ⟨R.image fun L' => Classical.epsilon (Rel L'), fun A hA => ?_⟩
    obtain ⟨g, hg, L', hL', e⟩ := hR A (hlat A hA.cm) (hnear A hA).1 (hnear A hA).2
    have e0 : img (autF X g) L' = A := img_eq_iff.2 e
    obtain ⟨hG, g', hg', e'⟩ := Classical.epsilon_spec (p := Rel L') ⟨A, hA, g, hg, e0⟩
    have e2 : img (autF X (g' * g⁻¹)) A = Classical.epsilon (Rel L') := by
      rw [← e', ← e0, ← img_mul, ← map_mul, inv_mul_cancel_right]
    exact ⟨⟨_, hmem _ _ hA.cm hG.cm _ (mul_mem hg' (inv_mem hg)) e2⟩,
      Finset.mem_image.2 ⟨L', hL', e2.symm⟩⟩
  · have hle : X.ustab B A ≤ X.sgrp B S D.o := fun g hg =>
      hmem A A hA.cm hA.cm g hg.1 (img_eq_iff.2 (hg.2 ()))
    have : K = (X.ustab B A).subgroupOf (X.sgrp B S D.o) := by
      ext g
      rw [hK, Subgroup.mem_subgroupOf]
      exact ⟨fun e => ⟨g.2.1, fun _ => img_eq_iff.1 e⟩, fun h => img_eq_iff.2 (h.2 ())⟩
    rw [this]
    exact T.fp_iso _ _ (Subgroup.subgroupOfEquivOfLe hle).symm (hstab A (hlat A hA.cm))

theorem fpIsoC (T : Theory) (hT : RetrC T) (hA : IsoArchC T) (hD : IsoDetC T) : FPIsoC T := by
  rintro X hX hiso S - Γ ⟨L, hfg, hsp, hcomm⟩ B hB
  exact hD X hX hiso S L ⟨hfg, hsp⟩ B hB (fp_sgrp T hT hA hX hiso S ⟨hfg, hsp⟩ hB) Γ hcomm

end

end Shared
