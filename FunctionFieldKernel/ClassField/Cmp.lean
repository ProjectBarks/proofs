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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.ClassField.Comp

/-! Comparison of extensions by splitting. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ClassField

open TauCeti Filter
open scoped Topology

noncomputable section

open Polynomial (aeval)

variable {F K L E : Type} [Field F] [Field K] [Field L] [Field E] [Algebra F K] [Algebra F L]
  [Algebra F E] [Algebra K L] [Algebra K E] [IsScalarTower F K L] [IsScalarTower F K E]
  [FiniteDimensional K L] [FiniteDimensional K E] [FF F K] [FF F L] [FF F E] [Finite F]
  [IsGalois K L] [Algebra.IsSeparable K E]

theorem eq_one_of_split {w : Pl F L} (h : Split L (dn K w)) {g : Gal(L/K)} (hg : g • w = w) :
    g = 1 := by
  obtain ⟨he, hf⟩ := (split_dn_iff w).1 h
  have := finite_res w
  have hc := TauCeti.Place.card_decompositionSubgroup K w
  rw [show TauCeti.Place.ramificationIdx K w = 1 from he,
    show TauCeti.Place.relativeDegree F K w = 1 from hf, Subgroup.card_eq_one] at hc
  have : g ∈ dec K w := mem_dec.2 hg
  rwa [dec, hc, Subgroup.mem_bot] at this

theorem split_of_dec {M : Type} [Field M] [Algebra F M] [Algebra E M] [IsScalarTower F E M]
    [FiniteDimensional E M] [FF F M] [IsGalois E M] (W : Pl F M)
    (h : ∀ g : Gal(M/E), g • W = W → g = 1) : Split M (dn E W) := by
  have := finite_res W
  have hc := TauCeti.Place.card_decompositionSubgroup E W
  rw [Subgroup.card_eq_one.2 ((Subgroup.eq_bot_iff_forall _).2 fun g hg => h g (mem_dec.1 hg)),
    eq_comm, mul_eq_one] at hc
  exact (split_dn_iff W).2 hc

/-- Almost all places of `E` of degree one over `K` cannot split in a nontrivial extension. -/
theorem false_of_split_deg1 {M : Type} [Field M] [Algebra F M] [Algebra E M]
    [IsScalarTower F E M] [FiniteDimensional E M] [FF F M] (hM : 1 < Module.finrank E M)
    {S : Set (Pl F K)} (hS : S.Finite)
    (h : ∀ u : Pl F E, dn K u ∉ S → ram K u = 1 → ine K u = 1 → Split M u) : False := by
  obtain ⟨A, hA⟩ := zs_deg1_ge (F := F) (K := K) (L := E)
  obtain ⟨B, hB⟩ := zs_split_le (F := F) (K := E) (L := M)
  obtain ⟨C, hC⟩ := (zsys F E).zs_le_add_finite (A := deg1 K) (B := {u | Split M u})
    ((finite_ram (F := F) (K := K) (L := E)).union (up E hS.toFinset).finite_toSet) fun u hu => by
      by_cases h1 : dn K u ∈ S
      · exact Or.inr (Or.inr (mem_up.2 (hS.mem_toFinset.2 h1)))
      by_cases h2 : ram K u = 1
      · exact Or.inl (h u h1 h2 hu)
      · exact Or.inr (Or.inl h2)
  have hn : (2 : ℝ) ≤ Module.finrank E M := by exact_mod_cast hM
  have : (2 : ℝ) ≤ 1 := le_of_mul_lam_le (M := 2 * (A + C) + B) (by
    filter_upwards [hA, hB, self_mem_nhdsWithin] with s h1 h2 (hs : 1 < s)
    have h3 := mul_le_mul_of_nonneg_right hn ((zsys F E).zs_nonneg {u | Split M u} s)
    linarith [hC s hs])
  norm_num at this

theorem cmp_aux {S : Set (Pl F K)} (hS : S.Finite)
    (h : ∀ u : Pl F E, dn K u ∉ S → ram K u = 1 → ine K u = 1 → Split L (dn K u))
    (M : Type) [Field M] [Algebra K M] [Algebra E M] [IsScalarTower K E M] [FiniteDimensional E M] [IsGalois E M] {a : L}
    (hgen : Algebra.adjoin E ((minpoly K a).rootSet M) = ⊤) (f : L →ₐ[K] M) :
    Nonempty (L →ₐ[K] E) := by
  by_cases hM : Module.finrank E M = 1
  · let e := AlgEquiv.ofBijective (Algebra.ofId E M)
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 hM)
    exact ⟨(e.symm.restrictScalars K).toAlgHom.comp f⟩
  exfalso
  let _ : Algebra L M := f.toRingHom.toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  let _ : Algebra F M := ((algebraMap E M).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply F E M, IsScalarTower.algebraMap_apply F K E,
      IsScalarTower.algebraMap_apply K E M]
  have : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply F K L, IsScalarTower.algebraMap_apply F K M,
      IsScalarTower.algebraMap_apply K L M]
  have : FiniteDimensional K M := Module.Finite.trans E M
  have : FiniteDimensional L M := FiniteDimensional.right K L M
  have := ff_ext F E M
  refine false_of_split_deg1 (M := M)
    (lt_of_le_of_ne Module.finrank_pos (Ne.symm hM)) hS fun u h1 h2 h3 => ?_
  obtain ⟨W, rfl⟩ : ∃ W : Pl F M, dn E W = u := ⟨_, dn_abv u⟩
  have hsp : Split L (dn K (dn L W)) := by rw [dn_dn, ← dn_dn (L := E)]; exact h _ h1 h2 h3
  refine split_of_dec W fun g hg => ?_
  let g' : Gal(M/K) := AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun c => by
    rw [IsScalarTower.algebraMap_apply K E M]; exact g.commutes _
  have hW : g' • W = W := (smul_congr (g := g') (g' := g) (fun _ => rfl) W).trans hg
  have hfix : rs L g' = 1 := eq_one_of_split hsp
    (dn_smul_of (g := g') (rs_apply _) hW)
  refine AlgEquiv.coe_toAlgHom_injective (AlgHom.ext_of_adjoin_eq_top hgen fun y hy => ?_)
  change g y = y
  obtain ⟨z, rfl⟩ := (Normal.splits (F := K) inferInstance a).mem_range_of_isRoot
    (i := algebraMap L M) (Polynomial.map_ne_zero
      (minpoly.ne_zero (Algebra.IsIntegral.isIntegral a))) (by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.IsRoot.def,
        Polynomial.eval_map_algebraMap]; exact (Polynomial.mem_rootSet.1 hy).2)
  exact rs_eq_one.1 hfix z

/-- If `L` splits at almost all places below places of degree one of `E`, then `L` embeds
in `E`. -/
theorem exists_algHom_of_split {S : Set (Pl F K)} (hS : S.Finite)
    (h : ∀ u : Pl F E, dn K u ∉ S → ram K u = 1 → ine K u = 1 → Split L (dn K u)) :
    Nonempty (L →ₐ[K] E) := by
  let pb := Field.powerBasisOfFiniteOfSeparable K L
  let p := minpoly K pb.gen
  let q : Polynomial E := p.map (algebraMap K E)
  have hq : q.Separable := Polynomial.Separable.map (Algebra.IsSeparable.isSeparable K pb.gen)
  have : IsGalois E q.SplittingField := IsGalois.of_separable_splitting_field hq
  have hq0 : q.natDegree ≠ 0 := by
    rw [Polynomial.natDegree_map]; exact (minpoly.natDegree_pos pb.isIntegral_gen).ne'
  obtain ⟨x, hx⟩ := exists_root hq0 (Polynomial.SplittingField.splits q)
  have hgen := Polynomial.IsSplittingField.adjoin_rootSet q.SplittingField q
  rw [Polynomial.rootSet_map] at hgen
  exact cmp_aux hS h q.SplittingField (a := pb.gen) hgen
    (pb.lift x (by rwa [Polynomial.aeval_map_algebraMap] at hx))

end

end ClassField
