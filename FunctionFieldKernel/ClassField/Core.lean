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

public import FunctionFieldKernel.ClassField.Herb

/-! The abstract Herbrand computation for the norm index. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ClassField

open Filter
open scoped Topology

noncomputable section

variable {M W G : Type} [CommGroup M] [CommGroup W] [CommGroup G]

theorem map_stable_norm {b : M →* M} {H : Subgroup M} (hH : ∀ x ∈ H, b x ∈ H) (n : ℕ) :
    H.map (normMap b n) ≤ H := by
  rintro _ ⟨x, hx, rfl⟩
  rw [normMap_apply]
  refine prod_mem fun i _ => ?_
  clear * - hx hH
  induction i with
  | zero => exact hx
  | succ i ih => rw [Function.iterate_succ_apply']; exact hH _ ih

theorem map_stable_diff {b : M →* M} {H : Subgroup M} (hH : ∀ x ∈ H, b x ∈ H) :
    H.map (diffMap b) ≤ H := by
  rintro _ ⟨x, hx, rfl⟩
  exact div_mem (hH x hx) hx

/-- The abstract computation behind the two inequalities. `U` plays the role of the `S`-units,
`M ⧸ A` that of the `S`-ideles and `W` that of the lattice of valuations. -/
theorem herbrand_core [Group.FG W] (n : ℕ) (s : M →* M) (hs : HasPeriod s n)
    (A U : Subgroup M) (hA : A ≤ A.comap s) (hU : ∀ x ∈ U, s x ∈ U) (hUA : U ⊓ A = ⊥)
    (w : W →* W) (hw : HasPeriod w n) (hw1 : cardH1 w n = 1)
    (val : M →* W) (hval : ∀ x, val (s x) = w (val x)) (hAv : A ≤ val.ker)
    (hvr : val.range.index ≠ 0) (hvk : A.relIndex val.ker ≠ 0)
    (f : U × Multiplicative ℤ →* W) (hk : Finite f.ker) (hr : f.range.index ≠ 0)
    (hf : ∀ x, f (((restrictStable s U hU).prodMap (MonoidHom.id _)) x) = w (f x))
    (hU1' : cardH1 (restrictStable s U hU) n = 1) :
    let H := (normMap s n).range ⊔ A ⊔ U
    H.relIndex (A.comap (diffMap s)) ≠ 0 ∧
    (H.relIndex (A.comap (diffMap s)) ≤ n →
      H.relIndex (A.comap (diffMap s)) = n ∧
      ∀ u ∈ U, u ∈ (normMap s n).range ⊔ A → u ∈ (normMap s n).range) := by
  intro H
  let e := restrictStable s U hU
  let a := e.prodMap (MonoidHom.id (Multiplicative ℤ))
  have he : HasPeriod e n := hs.of_injective (f := U.subtype) Subtype.val_injective fun _ => rfl
  have ha : HasPeriod a n := ⟨hs.1, fun x => by
    refine Prod.ext ?_ ?_
    · change ((Prod.map e id)^[n] x).1 = x.1
      rw [Prod.map_iterate]; exact he.2 _
    · change ((Prod.map e id)^[n] x).2 = x.2
      rw [Prod.map_iterate]; simp⟩
  have : Group.FG (U × Multiplicative ℤ) := fg_of_ker_fg_of_range_fg f
    ((Group.fg_iff_subgroup_fg _).1 inferInstance) (subgroup_fg_of_commGroup_fg _)
  have : Group.FG U := Group.fg_of_surjective (f := MonoidHom.fst U (Multiplicative ℤ))
    Prod.fst_surjective
  have e1 := cardH_mul_of_finite_ker_of_index_ne_zero n a w ha hw f hk hr hf
  obtain ⟨p0, p1⟩ := cardH_prodMap n e (MonoidHom.id (Multiplicative ℤ))
  obtain ⟨i0, i1⟩ := cardH_id_int n hs.1
  rw [p0, p1, i0, i1, hw1, hU1'] at e1
  -- e1 : cardH0 e n * n * 1 = 1 * 1 * cardH0 w n
  let b : M ⧸ A →* M ⧸ A := QuotientGroup.map A A s hA
  let q := QuotientGroup.mk' A
  have hb : ∀ x, q (s x) = b (q x) := fun _ => rfl
  have hpb : HasPeriod b n := hs.of_surjective (QuotientGroup.mk'_surjective A) hb
  let g : M ⧸ A →* W := QuotientGroup.lift A val hAv
  have hg : ∀ x, g (b x) = w (g x) := fun x => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective A x
    exact hval x
  have hgr : g.range = val.range := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective A x
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨q x, rfl⟩
  have hgk : Finite g.ker := by
    have : g.ker = val.ker.map q := by
      ext y
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective A y
      constructor
      · intro h; exact ⟨x, h, rfl⟩
      · rintro ⟨z, hz, hzx⟩
        change val x = 1
        have : val z = val x := congrArg g hzx
        rw [← this]; exact hz
    rw [this]
    apply Nat.finite_of_card_ne_zero
    rwa [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
  have : Group.FG (M ⧸ A) := fg_of_ker_fg_of_range_fg g
    ((Group.fg_iff_subgroup_fg _).1 inferInstance) (subgroup_fg_of_commGroup_fg _)
  have e2 := cardH_mul_of_finite_ker_of_index_ne_zero n b w hpb hw g hgk (hgr ▸ hvr) hg
  rw [hw1] at e2
  let j : U →* M ⧸ A := q.comp U.subtype
  have hj : Function.Injective j := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have : (x : M) ∈ U ⊓ A := ⟨x.2, (QuotientGroup.eq_one_iff _).1 hx⟩
    rw [hUA] at this
    exact Subtype.ext this
  have hje : ∀ x, j (e x) = b (j x) := fun _ => rfl
  let F := j.range
  have hF : ∀ x ∈ F, b x ∈ F := by rintro _ ⟨x, rfl⟩; exact ⟨e x, rfl⟩
  let c : (M ⧸ A) ⧸ F →* (M ⧸ A) ⧸ F := QuotientGroup.map F F b hF
  have hc : ∀ x, QuotientGroup.mk' F (b x) = c (QuotientGroup.mk' F x) := fun _ => rfl
  have hpc : HasPeriod c n := hpb.of_surjective (QuotientGroup.mk'_surjective F) hc
  have : Group.FG ((M ⧸ A) ⧸ F) := Group.fg_of_surjective (QuotientGroup.mk'_surjective F)
  have e3 := cardH_mul_of_exact n e b c hpb j (QuotientGroup.mk' F) hj
    (QuotientGroup.mk'_surjective F) (QuotientGroup.ker_mk' F).symm hje hc
  obtain ⟨ne0, -⟩ := cardH0_ne_zero_and_cardH1_ne_zero e n he
  obtain ⟨nb0, nb1⟩ := cardH0_ne_zero_and_cardH1_ne_zero b n hpb
  obtain ⟨nc0, nc1⟩ := cardH0_ne_zero_and_cardH1_ne_zero c n hpc
  obtain ⟨n1, n2⟩ := map_range_and_map_ker_of_injective hj (comp_normMap hje n)
  obtain ⟨d1, d2⟩ := map_range_and_map_ker_of_injective hj (comp_diffMap hje)
  obtain ⟨n3, n4⟩ := comap_range_and_comap_ker_of_surjective (QuotientGroup.mk'_surjective F)
    (comp_normMap hc n)
  obtain ⟨d3, d4⟩ := comap_range_and_comap_ker_of_surjective (QuotientGroup.mk'_surjective F)
    (comp_diffMap hc)
  rw [QuotientGroup.ker_mk'] at n3 d4
  have a0 : cardH0 e n = (F.map (normMap b n)).relIndex (F ⊓ (diffMap b).ker) := by
    rw [← n1, ← d2, Subgroup.relIndex_map_map_of_injective _ _ hj]; rfl
  have a1 : cardH1 e n = (F.map (diffMap b)).relIndex (F ⊓ (normMap b n).ker) := by
    rw [← d1, ← n2, Subgroup.relIndex_map_map_of_injective _ _ hj]; rfl
  have c0 : cardH0 c n = ((normMap b n).range ⊔ F).relIndex (F.comap (diffMap b)) := by
    rw [← n3, ← d4, Subgroup.relIndex_comap,
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective F)]; rfl
  have p := relIndex_map_mul_relIndex_comap (diffMap b) (normMap b n) F
    (range_normMap_le_ker_diffMap hpb) (map_stable_norm hF n) (map_stable_diff hF)
  rw [← a0, ← c0] at p
  change _ = cardH0 b n * _ * _ at p
  have hU1'' : cardH1 e n = 1 := hU1'
  rw [hU1''] at e3
  have hcc : (F.map (diffMap b)).relIndex ((diffMap b).range ⊓ F) = 1 :=
    Subgroup.relIndex_eq_one.2 ((le_inf inf_le_right
      (inf_le_left.trans (range_diffMap_le_ker_normMap hpb))).trans
      (Subgroup.relIndex_eq_one.1 (a1 ▸ hU1'')))
  rw [hcc, mul_one] at p
  -- translate back to `M`
  have hN : (normMap b n).range = (normMap s n).range.map q := by
    rw [← MonoidHom.range_comp, comp_normMap hb n, MonoidHom.range_comp,
      MonoidHom.range_eq_top.2 (QuotientGroup.mk'_surjective A), ← MonoidHom.range_eq_map]
  have hFm : F = U.map q := by
    change (q.comp U.subtype).range = _
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hD : (diffMap b).ker.comap q = A.comap (diffMap s) := by
    rw [(comap_range_and_comap_ker_of_surjective (QuotientGroup.mk'_surjective A)
      (comp_diffMap hb)).2, QuotientGroup.ker_mk']
  have hidx : H.relIndex (A.comap (diffMap s)) = cardH0 c n := by
    rw [c0, ← hD]
    have hle : (diffMap b).ker ≤ F.comap (diffMap b) := Subgroup.ker_le_comap _ _
    have hle2 : (normMap b n).range ≤ F.comap (diffMap b) :=
      (range_normMap_le_ker_diffMap hpb).trans hle
    have hle3 : F ≤ F.comap (diffMap b) := Subgroup.map_le_iff_le_comap.1 (map_stable_diff hF)
    have h4 := Subgroup.relIndex_mul_relIndex ((normMap b n).range ⊔ F)
      (((normMap b n).range ⊔ F) ⊔ (diffMap b).ker) (F.comap (diffMap b)) le_sup_left
      (sup_le (sup_le hle2 hle3) hle)
    have h5 : (((normMap b n).range ⊔ F) ⊔ (diffMap b).ker).relIndex (F.comap (diffMap b)) = 1 := by
      rw [← hcc, ← Subgroup.map_comap_eq, Subgroup.relIndex_map_map,
        sup_eq_left.2 (Subgroup.ker_le_comap (diffMap b) F), sup_assoc,
        sup_eq_right.2 ((range_normMap_le_ker_diffMap hpb).trans le_sup_right)]
    rw [h5, mul_one, Subgroup.relIndex_sup_left] at h4
    have hH : H.map q = (normMap b n).range ⊔ F := by
      rw [hN, hFm, ← Subgroup.map_sup]
      change ((normMap s n).range ⊔ A ⊔ U).map q = _
      rw [Subgroup.map_sup, Subgroup.map_sup, Subgroup.map_sup, QuotientGroup.map_mk'_self,
        sup_bot_eq]
    have hAH : A ≤ H := le_sup_right.trans le_sup_left
    have hm : ((diffMap b).ker.comap q).map q = (diffMap b).ker :=
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective A) _
    rw [← h4, ← hH, ← hm, Subgroup.relIndex_map_map, hm,
      QuotientGroup.ker_mk', sup_eq_left.2 hAH,
      sup_eq_left.2 (show A ≤ (diffMap b).ker.comap q by
        rw [hD]; exact Subgroup.map_le_iff_le_comap.1 (map_stable_diff hA))]
  have key : cardH0 c n = n * cardH1 c n := by
    refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mul_ne_zero ne0 nb1)) ?_
    calc cardH0 e n * cardH1 b n * cardH0 c n = cardH0 b n * cardH1 c n := by
          linarith [e3]
      _ = (cardH0 b n * 1) * cardH1 c n := by rw [mul_one]
      _ = (cardH0 e n * n * 1) * cardH1 b n * cardH1 c n := by rw [e2, e1]; ring
      _ = _ := by ring
  rw [hidx]
  refine ⟨nc0, fun hle => ?_⟩
  have h1 : cardH1 c n = 1 := by
    rw [key] at hle
    have := Nat.le_of_mul_le_mul_left (hle.trans_eq (mul_one n).symm) hs.1
    omega
  refine ⟨by rw [key, h1, mul_one], fun u hu hu' => ?_⟩
  have hk1 : (F.map (normMap b n)).relIndex ((normMap b n).range ⊓ F) = 1 := by
    rw [h1, mul_one, mul_one, mul_assoc] at e3
    have : cardH1 b n * (F.map (normMap b n)).relIndex ((normMap b n).range ⊓ F) = 1 := by
      refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero nb0) ?_
      rw [mul_one]
      calc _ = cardH1 b n * (cardH0 e n * cardH0 c n) := by rw [p]; ring
        _ = _ := e3.symm
    exact Nat.eq_one_of_mul_eq_one_left this
  have hmem : q u ∈ (normMap b n).range ⊓ F := by
    refine ⟨?_, ⟨⟨u, hu⟩, rfl⟩⟩
    have : u ∈ ((normMap s n).range.map q).comap q := by
      rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk']
    rw [hN]; exact this
  obtain ⟨_, ⟨z, rfl⟩, hy⟩ := Subgroup.relIndex_eq_one.1 hk1 hmem
  refine ⟨z, ?_⟩
  have h6 : j (normMap e n z) = j ⟨u, hu⟩ := by
    exact (DFunLike.congr_fun (comp_normMap hje n) z).trans hy
  have h7 : ((normMap e n z : U) : M) = u := congrArg Subtype.val (hj h6)
  rw [← h7]
  exact (DFunLike.congr_fun (comp_normMap (f := U.subtype) (a := e) (b := s) (fun _ => rfl) n) z).symm

end

end ClassField
