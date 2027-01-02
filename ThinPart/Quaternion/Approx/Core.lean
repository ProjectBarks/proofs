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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import ThinPart.Quaternion.Approx.Gen

@[expose] public section

set_option linter.all false

/-!
# Strong approximation for the standard order
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace GapTheory.QF.Approx

open NumberField IsDedekindDomain
open GapTheory.QF.Algebra (emb Splits)

theorem transv_pow {F : Type} [CommRing F] {i j : Fin 2} (h : i ≠ j) (c : F) (n : ℕ) :
    Matrix.SpecialLinearGroup.transvection h c ^ n =
      Matrix.SpecialLinearGroup.transvection h (n * c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← Matrix.SpecialLinearGroup.transvection_add]
    congr 1; push_cast; ring

/-- `SL₂` over a field of characteristic zero has no proper subgroup of finite index. -/
theorem eq_top_of_finiteIndex {F : Type} [Field F] [CharZero F]
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) (hH : H.FiniteIndex) : H = ⊤ := by
  refine eq_top_iff.2 fun g _ => Matrix.SL2.transvection_induction (· ∈ H) (fun i j hij c => ?_)
    (fun _ _ => mul_mem) g
  have hn' : (H.normalCore.index : F) ≠ 0 :=
    Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
  have := H.normalCore.pow_index_mem
    (Matrix.SpecialLinearGroup.transvection hij (c / H.normalCore.index))
  rw [transv_pow, mul_div_cancel₀ _ hn'] at this
  exact H.normalCore_le this

variable {k : Type} [Field k] [NumberField k]

/-- The places of `T` outside `S`. -/
def outOf (S T : Finset (Place k)) : Finset {v // v ∉ S} :=
  open Classical in T.subtype (· ∉ S)

theorem mem_outOf {S T : Finset (Place k)} {v : {v // v ∉ S}} : v ∈ outOf S T ↔ v.1 ∈ T := by
  classical
  exact Finset.mem_subtype

namespace Ctx

variable {X : Ctx k} {S : Finset (Place k)}

/-- Extend a family on the places outside `S` by `1`. -/
def extOut (g : ∀ v : {v // v ∉ S}, X.Gv v.1) (v : Place k) : X.Gv v :=
  open Classical in if h : v ∉ S then g ⟨v, h⟩ else 1

theorem extOut_out (g : ∀ v : {v // v ∉ S}, X.Gv v.1) (v : {v // v ∉ S}) : extOut g v.1 = g v :=
  dite_eq_left v.2

theorem weak_sys (S : Finset (Place k)) : (X.sys S).Weak := fun V g n => by
  obtain ⟨r, hr⟩ := weak (V.map (Function.Embedding.subtype _)) (extOut g) n
  exact ⟨r, fun v hv => by
    have := hr v.1 (Finset.mem_map_of_mem _ hv)
    rwa [extOut_out] at this⟩

theorem mem_ΓV_of {W : Finset {v // v ∉ S}} {r : X.G}
    (h : ∀ v, v ∉ S → (∀ hv : v ∉ S, (⟨v, hv⟩ : {v // v ∉ S}) ∉ W) → At v 1 r.val) :
    r ∈ (X.sys S).ΓV W := fun v hv => toLoc_mem_K_zero.2 (h v.1 v.2 fun _ => hv)

theorem exists_open_fin {γ : X.G} (hγ : γ ∈ X.gam ↑S) (hinf : InfOrd γ)
    (V : Finset {v // v ∉ S}) : ∃ W, V ⊆ W ∧ (X.sys S).OpenG W ∧
      (X.sys S).FinG (fun _ => True) W := by
  classical
  let μ := Mod.mk' (V.map (Function.Embedding.subtype _))
  let A := (finite_above (k := k) μ.pos).toFinset
  have hA : ∀ v, v ∈ A ↔ Above μ.M v := fun v => Set.Finite.mem_toFinset _
  have hW : ∀ v : {v // v ∉ S}, v ∈ outOf S A ↔ Above μ.M v.1 := fun v => mem_outOf.trans (hA _)
  have hout : ∀ {r : X.G}, (∀ v, v ∉ S → ¬ Above μ.M v → At v 1 r.val) →
      r ∈ (X.sys S).ΓV (outOf S A) := fun h =>
    mem_ΓV_of fun v hv hn => h v hv fun ha => hn hv ((hW _).2 ha)
  refine ⟨outOf S A, fun v hv => (hW v).2 (μ.lt _ (Finset.mem_map_of_mem _ hv)), ?_, ?_⟩
  · obtain ⟨d, hd⟩ := exists_open S (A \ S) Finset.sdiff_disjoint hγ hinf
    refine ⟨d, fun g hg e => ?_⟩
    obtain ⟨x, hx, hxe⟩ := hd g (fun v hv => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
      exact hg ⟨v, h2⟩ (mem_outOf.2 h1)) e
    refine ⟨x, hout fun v hv ha => hx v ?_, fun v hv => ?_⟩
    · simp [hv, hA, ha]
    · have := hxe v.1 (Finset.mem_sdiff.2 ⟨mem_outOf.1 hv, v.2⟩)
      rwa [map_mul, map_inv] at this
  · obtain ⟨N, col, hcol⟩ := exists_fin (X := X) μ.pos
    refine ⟨N, col, fun x y _ _ e => ?_⟩
    obtain ⟨r, hr, hrx⟩ := hcol x y e
    exact ⟨r, hout fun v _ ha => hr v ha, fun v hv => toLoc_mem_K_zero.2 (hrx v.1 ((hW v).1 hv))⟩

/-- **Strong approximation** for the standard order. -/
theorem strong (h : X.GamInf S) : (X.sys S).Strong := by
  obtain ⟨γ, hγ, hinf⟩ := exists_infOrd h
  refine Sys.strong_of_global (fun v n => K_cover v.1 n) (weak_sys S) (fun V g => (weak_sys S V g 0).imp fun _ h => ⟨trivial, h⟩)
    (exists_open_fin hγ hinf) (outOf S (GapTheory.QF.Algebra.ramSet X.a_ne X.b_ne)) fun v hv H hH => ?_
  have hs : Splits (emb v.1 X.a) (emb v.1 X.b) :=
    not_not.1 fun hr => hv (mem_outOf.2 (GapTheory.QF.Algebra.mem_ramSet.2 hr))
  obtain ⟨e⟩ := (GapTheory.QF.Algebra.splits_iff_equiv ((map_ne_zero _).2 X.a_ne)
    ((map_ne_zero _).2 X.b_ne)).1 hs
  let φ := (GapTheory.QF.Algebra.slEquiv e).symm
  have := hH
  have : (H.comap φ.toMonoidHom).FiniteIndex := inferInstance

  rw [← Subgroup.map_comap_eq_self_of_surjective (f := φ.toMonoidHom) φ.surjective H,
    eq_top_of_finiteIndex _ this, Subgroup.map_top_of_surjective _ φ.surjective]

end Ctx

end GapTheory.QF.Approx

end
