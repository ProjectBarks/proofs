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

public import SuperApproximation.Shared.Definitions
public import SuperApproximation.Algebraic.Zariski

/-!
# The identity component of a Zariski closed subgroup of `GL_d(ℚ̄)`
-/

@[expose] public section

set_option linter.all false

namespace Shared

open SuperApproximation

noncomputable section

variable {d : ℕ}

/-- `C` is an irreducible component of `G`. -/
def IsComp (G C : Set (GB d)) : Prop :=
  C ⊆ G ∧ ZariskiIrreducible C ∧ ∀ Y ⊆ G, ZariskiIrreducible Y → C ⊆ Y → Y ⊆ C

theorem decomp_cover {G : Set (GB d)} (hG : ZClosed G) :
    ∃ S : Set (Set (GB d)), S.Finite ∧ (∀ Y ∈ S, Y ⊆ G ∧ ZClosed Y ∧ ZariskiIrreducible Y) ∧
      ∀ Y ⊆ G, ZariskiIrreducible Y → ∃ C ∈ S, Y ⊆ C := by
  obtain ⟨S, hS, h1, h2⟩ := exists_decomp hG
  refine ⟨S, hS, fun Y hY => ⟨h2 ▸ Set.subset_sUnion_of_mem hY, h1 Y hY⟩, fun Y hY hi => ?_⟩
  rw [← h2, Set.sUnion_eq_biUnion] at hY
  exact zirr_subset_biUnion hi hS (fun C hC => (h1 C hC).1) hY

theorem exists_comp {G Y : Set (GB d)} (hG : ZClosed G) (hY : Y ⊆ G) (hi : ZariskiIrreducible Y) :
    ∃ C, IsComp G C ∧ Y ⊆ C := by
  obtain ⟨S, hS, h1, h2⟩ := decomp_cover hG
  obtain ⟨C, hC, hYC⟩ := h2 Y hY hi
  obtain ⟨M, ⟨hM, hCM⟩, hmax⟩ := (hS.subset (Set.sep_subset S (C ⊆ ·))).exists_maximal ⟨C, hC, le_rfl⟩
  refine ⟨M, ⟨(h1 M hM).1, (h1 M hM).2.2, fun Z hZ hZi hMZ => ?_⟩, hYC.trans hCM⟩
  obtain ⟨D, hD, hZD⟩ := h2 Z hZ hZi
  exact hZD.trans (hmax ⟨hD, hCM.trans (hMZ.trans hZD)⟩ (hMZ.trans hZD))

theorem finite_comps {G : Set (GB d)} (hG : ZClosed G) : {C | IsComp G C}.Finite := by
  obtain ⟨S, hS, h1, h2⟩ := decomp_cover hG
  refine hS.subset fun C hC => ?_
  obtain ⟨D, hD, hCD⟩ := h2 C hC.1 hC.2.1
  rwa [Set.Subset.antisymm hCD (hC.2.2 D (h1 D hD).1 (h1 D hD).2.2 hCD)]

theorem IsComp.closed {G C : Set (GB d)} (hG : ZClosed G) (hC : IsComp G C) : ZClosed C :=
  hC.2.2 _ (hG.zcl_subset hC.1) (zirr_zcl_iff.2 hC.2.1) (subset_zcl C)

theorem IsComp.eq {G C D : Set (GB d)} (hC : IsComp G C) (hD : IsComp G D) (h : C ⊆ D) : C = D :=
  Set.Subset.antisymm h (hC.2.2 D hD.1 hD.2.1 h)

/-- Some point of a component lies in no other component. -/
theorem IsComp.exists_private {G C : Set (GB d)} (hG : ZClosed G) (hC : IsComp G C) :
    ∃ x ∈ C, ∀ D, IsComp G D → x ∈ D → D = C := by
  by_contra hn
  push Not at hn
  have hfin : ({D | IsComp G D} \ {C}).Finite := (finite_comps hG).subset Set.sdiff_subset
  obtain ⟨D, hD, hCD⟩ := zirr_subset_biUnion hC.2.1 hfin (A := id)
    (fun D hD => IsComp.closed hG hD.1) (fun x hx => by
      obtain ⟨D, hD, hxD, hne⟩ := hn x hx
      exact Set.mem_biUnion (x := D) ⟨hD, hne⟩ hxD)
  exact hD.2 (hC.eq hD.1 hCD).symm

/-- An automorphism of `G` by maps with Zariski continuous inverses permutes components. -/
theorem IsComp.image {G C : Set (GB d)} (hC : IsComp G C) (e : GB d ≃ GB d) (he : ZMap e)
    (he' : ZMap e.symm) (hG : ∀ x, e x ∈ G ↔ x ∈ G) : IsComp G (e '' C) := by
  refine ⟨?_, he.zirr hC.2.1, fun Y hY hi hCY => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact (hG x).2 (hC.1 hx)
  · have := hC.2.2 (e.symm '' Y) (by
      rintro _ ⟨y, hy, rfl⟩; rw [← hG, e.apply_symm_apply]; exact hY hy) (he'.zirr hi)
      (fun x hx => ⟨e x, hCY ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩)
    intro y hy
    exact ⟨e.symm y, this ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

section Group

variable {G : Subgroup (GB d)}

theorem IsComp.mul_left {C : Set (GB d)} (hC : IsComp (G : Set (GB d)) C) {g : GB d} (hg : g ∈ G) :
    IsComp (G : Set (GB d)) ((g * ·) '' C) :=
  hC.image (Equiv.mulLeft g) (zmap_mul_left g) (zmap_mul_left g⁻¹) fun _ => G.mul_mem_cancel_left hg

theorem IsComp.mul_right {C : Set (GB d)} (hC : IsComp (G : Set (GB d)) C) {g : GB d} (hg : g ∈ G) :
    IsComp (G : Set (GB d)) ((· * g) '' C) :=
  hC.image (Equiv.mulRight g) (zmap_mul_right g) (zmap_mul_right g⁻¹) fun _ => G.mul_mem_cancel_right hg

theorem comp_unique (hG : ZClosed (G : Set (GB d))) {C D : Set (GB d)}
    (hC : IsComp (G : Set (GB d)) C) (hD : IsComp (G : Set (GB d)) D) {y : GB d} (hyC : y ∈ C)
    (hyD : y ∈ D) : C = D := by
  obtain ⟨x, hx, hpriv⟩ := hC.exists_private hG
  have hg : x * y⁻¹ ∈ G := G.mul_mem (hC.1 hx) (G.inv_mem (hC.1 hyC))
  have hmem : x ∈ (x * y⁻¹ * ·) '' ({y} : Set (GB d)) := ⟨y, rfl, by simp⟩
  have e1 := hpriv _ (hC.mul_left hg) (Set.image_mono (Set.singleton_subset_iff.2 hyC) hmem)
  have e2 := hpriv _ (hD.mul_left hg) (Set.image_mono (Set.singleton_subset_iff.2 hyD) hmem)
  exact (Set.image_injective.2 (mul_right_injective _)) (e1.trans e2.symm)

theorem one_mem_idComp (G : Subgroup (GB d)) : (1 : GB d) ∈ identityComponent (G : Set (GB d)) :=
  ⟨{1}, ⟨Set.singleton_subset_iff.2 G.one_mem, rfl, zirr_singleton 1⟩, rfl⟩

theorem idComp_subset (G : Set (GB d)) : identityComponent G ⊆ G := fun _ ⟨_, hY, hx⟩ => hY.1 hx

theorem subset_idComp {G Y : Set (GB d)} (hY : Y ⊆ G) (h1 : 1 ∈ Y) (hi : ZariskiIrreducible Y) :
    Y ⊆ identityComponent G := fun _ hx => ⟨Y, ⟨hY, h1, hi⟩, hx⟩

theorem isComp_idComp (hG : ZClosed (G : Set (GB d))) :
    IsComp (G : Set (GB d)) (identityComponent (G : Set (GB d))) := by
  obtain ⟨C, hC, h1⟩ := exists_comp hG (Set.singleton_subset_iff.2 G.one_mem) (zirr_singleton 1)
  have : identityComponent (G : Set (GB d)) = C := by
    apply Set.Subset.antisymm
    · rintro x ⟨Y, ⟨hY, hY1, hi⟩, hx⟩
      obtain ⟨D, hD, hYD⟩ := exists_comp hG hY hi
      rw [comp_unique hG hC hD (h1 rfl) (hYD hY1)]; exact hYD hx
    · exact subset_idComp hC.1 (h1 rfl) hC.2.1
  rwa [this]

theorem mem_idComp_iff (hG : ZClosed (G : Set (GB d))) {g : GB d} :
    g ∈ identityComponent (G : Set (GB d)) ↔
      g ∈ G ∧ (g * ·) '' identityComponent (G : Set (GB d)) = identityComponent (G : Set (GB d)) := by
  have hC := isComp_idComp hG
  constructor
  · intro hg
    have hgG : g ∈ G := hC.1 hg
    exact ⟨hgG, comp_unique hG (hC.mul_left hgG) hC ⟨1, one_mem_idComp G, mul_one g⟩ hg⟩
  · rintro ⟨_, e⟩
    rw [← e]; exact ⟨1, one_mem_idComp G, mul_one g⟩

/-- The identity component as a subgroup. -/
def comp0 (G : Subgroup (GB d)) (hG : ZClosed (G : Set (GB d))) : Subgroup (GB d) where
  carrier := identityComponent (G : Set (GB d))
  one_mem' := one_mem_idComp G
  mul_mem' {a b} ha hb := by
    rw [← ((mem_idComp_iff hG).1 ha).2]; exact ⟨b, hb, rfl⟩
  inv_mem' {a} ha := by
    obtain ⟨haG, e⟩ := (mem_idComp_iff hG).1 ha
    refine (mem_idComp_iff hG).2 ⟨G.inv_mem haG, ?_⟩
    conv_lhs => rw [← e]
    rw [Set.image_image]; simp

variable (hG : ZClosed (G : Set (GB d)))

theorem coe_comp0 : (comp0 G hG : Set (GB d)) = identityComponent (G : Set (GB d)) := rfl
theorem comp0_le : comp0 G hG ≤ G := idComp_subset _
theorem zclosed_comp0 : ZClosed (comp0 G hG : Set (GB d)) := (isComp_idComp hG).closed hG
theorem zirr_comp0 : ZariskiIrreducible (comp0 G hG : Set (GB d)) := (isComp_idComp hG).2.1

theorem conj_mem_comp0 {g h : GB d} (hg : g ∈ G) (hh : h ∈ comp0 G hG) :
    g * h * g⁻¹ ∈ comp0 G hG := by
  refine subset_idComp (Y := (fun x => g * x * g⁻¹) '' (comp0 G hG : Set (GB d))) ?_ ⟨1, (comp0 G hG).one_mem, by simp⟩
    ((zmap_conj g).zirr (zirr_comp0 hG)) ⟨h, hh, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  exact G.mul_mem (G.mul_mem hg (comp0_le hG hx)) (G.inv_mem hg)

theorem finiteIndex_comp0 : ((comp0 G hG).subgroupOf G).FiniteIndex := by
  constructor
  rw [Subgroup.index_ne_zero_iff_finite]
  let F : G ⧸ (comp0 G hG).subgroupOf G → {C | IsComp (G : Set (GB d)) C} :=
    Quotient.lift (fun g : G => ⟨((g : GB d) * ·) '' identityComponent (G : Set (GB d)),
      (isComp_idComp hG).mul_left g.2⟩) (by
      intro a b hab
      have hab' : (a : GB d)⁻¹ * b ∈ identityComponent (G : Set (GB d)) :=
        (QuotientGroup.leftRel_apply.1 hab : a⁻¹ * b ∈ (comp0 G hG).subgroupOf G)
      apply Subtype.ext
      simp only
      have e := ((mem_idComp_iff hG).1 hab').2
      calc _ = ((a : GB d) * ·) '' (((a : GB d)⁻¹ * b * ·) '' identityComponent (G : Set (GB d))) := by
            rw [e]
        _ = _ := by rw [Set.image_image]; congr 1; funext x; group)
  have := (finite_comps hG).to_subtype
  refine Finite.of_injective F fun a b => ?_
  induction a using QuotientGroup.induction_on with | _ a => ?_
  induction b using QuotientGroup.induction_on with | _ b => ?_
  intro e
  have e' : ((a : GB d) * ·) '' identityComponent (G : Set (GB d)) =
      ((b : GB d) * ·) '' identityComponent (G : Set (GB d)) := congrArg Subtype.val e
  apply QuotientGroup.eq.2
  show (a : GB d)⁻¹ * b ∈ identityComponent (G : Set (GB d))
  have : (b : GB d) ∈ ((a : GB d) * ·) '' identityComponent (G : Set (GB d)) := by
    rw [e']; exact ⟨1, one_mem_idComp G, mul_one _⟩
  obtain ⟨x, hx, hxb⟩ := this
  rw [← hxb]; simpa using hx

end Group

/-! ### Dense subgroups -/

/-- A finite set of left coset representatives. -/
theorem exists_reps {Γ Δ : Subgroup (GB d)} (h : (Δ.subgroupOf Γ).FiniteIndex) :
    ∃ T : Set (GB d), T.Finite ∧ T ⊆ Γ ∧ ∀ g ∈ Γ, ∃ t ∈ T, t⁻¹ * g ∈ Δ := by
  refine ⟨Set.range fun c : Γ ⧸ Δ.subgroupOf Γ => ((c.out : Γ) : GB d), Set.finite_range _,
    ?_, fun g hg => ⟨_, ⟨(⟨g, hg⟩ : Γ), rfl⟩, ?_⟩⟩
  · rintro _ ⟨c, rfl⟩; exact c.out.2
  · have := QuotientGroup.eq (s := Δ.subgroupOf Γ) (a := (QuotientGroup.mk (⟨g, hg⟩ : Γ) :
      Γ ⧸ Δ.subgroupOf Γ).out) (b := ⟨g, hg⟩)
    exact this.1 (QuotientGroup.out_eq' _)

theorem zclosed_mul_left (a : GB d) {X : Set (GB d)} (hX : ZClosed X) : ZClosed ((a * ·) '' X) := by
  have : (a * ·) '' X = (a⁻¹ * ·) ⁻¹' X := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨_, hx, by simp⟩
  rw [this]; exact (zmap_mul_left a⁻¹).preimage hX

/-- The closure of a finite index subgroup contains the identity component. -/
theorem comp0_le_zclG {Γ Δ : Subgroup (GB d)} (h : (Δ.subgroupOf Γ).FiniteIndex) :
    comp0 (zclG Γ) (zclosed_zclG Γ) ≤ zclG Δ := by
  obtain ⟨T, hT, -, hrep⟩ := exists_reps h
  have hcov : zariskiClosure (Γ : Set (GB d)) ⊆ ⋃ t ∈ T, (t * ·) '' zariskiClosure (Δ : Set (GB d)) :=
    (zclosed_biUnion hT fun t _ => zclosed_mul_left t (zclosed_zcl _)).zcl_subset fun g hg => by
      obtain ⟨t, ht, hd⟩ := hrep g hg
      exact Set.mem_biUnion ht ⟨_, subset_zcl _ hd, by simp⟩
  obtain ⟨t, -, hsub⟩ := zirr_subset_biUnion (zirr_comp0 (zclosed_zclG Γ)) hT
    (fun t _ => zclosed_mul_left t (zclosed_zcl _)) ((comp0_le (zclosed_zclG Γ) : _ ≤ zclG Γ) |> fun h =>
      (show (_ : Set (GB d)) ⊆ _ from h).trans hcov)
  obtain ⟨u, hu, hut⟩ := hsub (comp0 (zclG Γ) (zclosed_zclG Γ)).one_mem
  have hut' : t * u = 1 := hut
  have ht : t ∈ zclG Δ := by
    rw [eq_inv_of_mul_eq_one_left hut']; exact (zclG Δ).inv_mem hu
  intro x hx
  obtain ⟨v, hv, rfl⟩ := hsub hx
  exact (zclG Δ).mul_mem ht hv

theorem idComp_eq_of_le {H K : Set (GB d)} (h1 : identityComponent K ⊆ H) (h2 : H ⊆ K) :
    identityComponent H = identityComponent K := by
  apply Set.Subset.antisymm
  · rintro x ⟨Y, ⟨hY, a, b⟩, hx⟩; exact ⟨Y, ⟨hY.trans h2, a, b⟩, hx⟩
  · rintro x ⟨Y, ⟨hY, a, b⟩, hx⟩; exact ⟨Y, ⟨(subset_idComp hY a b).trans h1, a, b⟩, hx⟩

theorem zclG_inf_comp0 (Γ : Subgroup (GB d)) :
    zclG (Γ ⊓ comp0 (zclG Γ) (zclosed_zclG Γ)) = comp0 (zclG Γ) (zclosed_zclG Γ) := by
  set H := comp0 (zclG Γ) (zclosed_zclG Γ)
  apply le_antisymm
  · exact (zclosed_comp0 (zclosed_zclG Γ)).zcl_subset fun x hx => hx.2
  · apply comp0_le_zclG
    have := finiteIndex_comp0 (zclosed_zclG Γ)
    have e : (Γ ⊓ H).subgroupOf Γ = (H.subgroupOf (zclG Γ)).comap (Subgroup.inclusion (le_zclG Γ)) := by
      ext x; simp [Subgroup.mem_subgroupOf]
    rw [e]; infer_instance

theorem comp0_eq_bot_iff (Γ : Subgroup (GB d)) :
    comp0 (zclG Γ) (zclosed_zclG Γ) = ⊥ ↔ Finite Γ := by
  constructor
  · intro h
    have := finiteIndex_comp0 (zclosed_zclG Γ)
    rw [h, Subgroup.bot_subgroupOf] at this
    have : Finite (zclG Γ) := by
      have := Subgroup.finiteIndex_iff_finite_quotient.1 this
      exact Finite.of_equiv _ (QuotientGroup.quotientBot (G := zclG Γ)).toEquiv
    exact Finite.of_injective _ (Subgroup.inclusion_injective (le_zclG Γ))
  · intro h
    have hfin : (Γ : Set (GB d)).Finite := Set.toFinite _
    have hc := zirr_comp0 (zclosed_zclG Γ)
    obtain ⟨x, hx, hsub⟩ := zirr_subset_biUnion hc hfin (A := fun x => {x})
      (fun x _ => zclosed_singleton x) (fun y hy => by
        have : y ∈ (Γ : Set (GB d)) := zclosed_of_finite hfin (comp0_le (zclosed_zclG Γ) hy)
        simpa using this)
    have h1 : (1 : GB d) = x := hsub (comp0 (zclG Γ) (zclosed_zclG Γ)).one_mem
    rw [eq_bot_iff]; intro y hy
    exact (show y = x from hsub hy).trans h1.symm

/-! ### The statement on Zariski closures -/

/-- The image of a rational group in `GL_d(ℚ̄)`. -/
abbrev bar (Γ : Subgroup (GL (Fin d) ℚ)) : Subgroup (GB d) := Γ.map toBar

theorem zariskiGroup_eq (Γ : Subgroup (GL (Fin d) ℚ)) :
    zariskiGroup Γ = (zclG (bar Γ) : Set (GB d)) := rfl

theorem toBar_injective : Function.Injective (toBar (d := d)) := fun a b h => by
  apply Units.ext; ext i j
  have := congrArg (fun g : GB d => (g : MB d) i j) h
  simpa [toBar] using this

theorem finiteIndex_bar {Γ Δ : Subgroup (GL (Fin d) ℚ)} (h : (Δ.subgroupOf Γ).FiniteIndex) :
    ((bar Δ).subgroupOf (bar Γ)).FiniteIndex := by
  constructor
  have := Subgroup.relIndex_map_map_of_injective (f := toBar) Δ Γ toBar_injective
  exact fun e => h.index_ne_zero (this.symm.trans e)

theorem bar_inf_comap (Γ : Subgroup (GL (Fin d) ℚ)) (H : Subgroup (GB d)) :
    bar (Γ ⊓ H.comap toBar) = bar Γ ⊓ H := by
  ext x; constructor
  · rintro ⟨g, ⟨hg, hH⟩, rfl⟩; exact ⟨⟨g, hg, rfl⟩, hH⟩
  · rintro ⟨⟨g, hg, rfl⟩, hH⟩; exact ⟨g, ⟨hg, hH⟩, rfl⟩

theorem zariski : ZariskiC := by
  intro d Γ
  have hG := zclosed_zclG (bar Γ)
  refine ⟨zclG (bar Γ), comp0 _ hG, rfl, rfl, comp0_le hG, (zclosed_comp0 hG).eq, zirr_comp0 hG,
    fun g hg h hh => conj_mem_comp0 hG hg hh, finiteIndex_comp0 hG, ?_, ?_, ?_⟩
  · rw [zariskiGroup_eq, bar_inf_comap, zclG_inf_comp0]
  · intro Δ hΔ hfin
    exact idComp_eq_of_le (comp0_le_zclG (finiteIndex_bar hfin))
      (zcl_mono (Subgroup.map_mono hΔ))
  · rw [comp0_eq_bot_iff]
    exact (Subgroup.equivMapOfInjective Γ toBar toBar_injective).toEquiv.finite_iff.symm

end

end Shared
