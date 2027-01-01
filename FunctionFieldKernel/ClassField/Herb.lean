/-
Original code: github.com/constantterm/gln, Apache License 2.0,
ForMathlib/GroupTheory/RelIndex.lean,
ForMathlib/GroupTheory/HerbrandQuotient/Basic.lean,
ForMathlib/GroupTheory/HerbrandQuotient/Quotient.lean.
Copyright 2026 Brandon Barker (modifications).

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

/- Adapted from the code of github.com/constantterm/gln named above. Changes: the declarations
were moved to the namespace `ClassField`, a module docstring and a `module` header were added,
and the three files were merged, one lemma was dropped and some proofs were adjusted to this
version of Mathlib. -/

public import Mathlib

/-! Herbrand quotients of cyclic actions on abelian groups. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ClassField
open scoped Classical

variable {M A B : Type} [CommGroup M] [CommGroup A] [CommGroup B]

theorem subgroup_fg_of_commGroup_fg [Group.FG M] (H : Subgroup M) : H.FG := by
  rw [Subgroup.fg_iff_add_fg]
  have : Module.Finite ℤ (Additive M) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have h := Submodule.fg_toAddSubgroup (IsNoetherian.noetherian (AddSubgroup.toIntSubmodule H.toAddSubgroup))
  simpa using h

theorem fg_of_ker_fg_of_range_fg (f : A →* B) (hk : f.ker.FG) (hr : f.range.FG) : Group.FG A := by
  obtain ⟨S, hS, hSf⟩ := (Subgroup.fg_iff _).1 hr
  obtain ⟨T, hT, hTf⟩ := (Subgroup.fg_iff _).1 hk
  lift S to Finset B using hSf
  lift T to Finset A using hTf
  have hSr : (S : Set B) ⊆ f.range := hS ▸ Subgroup.subset_closure
  choose g hg using fun s : S => hSr s.2
  refine Group.fg_iff'.2 ⟨_, T ∪ Finset.univ.image g, rfl, ?_⟩
  rw [Finset.coe_union, Subgroup.closure_union, hT, sup_comm, ← Subgroup.comap_map_eq,
    MonoidHom.map_closure, eq_top_iff]
  intro x _
  rw [Subgroup.mem_comap]
  have hx : f x ∈ Subgroup.closure (S : Set B) := hS ▸ ⟨x, rfl⟩
  refine Subgroup.closure_mono ?_ hx
  intro s hs
  exact ⟨g ⟨s, hs⟩, by simp, hg ⟨s, hs⟩⟩

theorem fg_of_subgroup_fg_of_index_ne_zero (H : Subgroup M) (hf : H.FG) (h : H.index ≠ 0) : Group.FG M := by
  have : H.FiniteIndex := ⟨h⟩
  have : Finite (M ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  exact fg_of_ker_fg_of_range_fg (QuotientGroup.mk' H) (by rwa [QuotientGroup.ker_mk']) (subgroup_fg_of_commGroup_fg _)

theorem index_range_mk_comp {E M : Type} [CommGroup E] [CommGroup M] (f : E →* M) (A : Subgroup M) :
    ((QuotientGroup.mk' A).comp f).range.index = (f.range ⊔ A).index := by
  rw [MonoidHom.range_comp, Subgroup.index_map, QuotientGroup.ker_mk',
    MonoidHom.range_eq_top.2 (QuotientGroup.mk'_surjective A), Subgroup.index_top, mul_one]

theorem relIndex_ne_zero_of_pow_mem [Group.FG M] {n : ℕ} (hn : n ≠ 0) {H K : Subgroup M} (h : ∀ x ∈ K, x ^ n ∈ H) :
    H.relIndex K ≠ 0 := fun h0 =>
  (Subgroup.isFiniteRelIndex_map_powMonoidHom_of_fg (subgroup_fg_of_commGroup_fg K) hn).relIndex_ne_zero
    (Subgroup.relIndex_eq_zero_of_le_left (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) h0)

theorem card_ker_mul_card_range {G : Type} [CommGroup G] (f : G →* G) :
    Nat.card f.ker * Nat.card f.range = Nat.card G := by
  rw [← Subgroup.index_ker, Subgroup.card_mul_index]

theorem card_mul_relIndex {H K : Subgroup M} (h : H ≤ K) : Nat.card H * H.relIndex K = Nat.card K := by
  rw [← Subgroup.relIndex_bot_left, ← Subgroup.relIndex_bot_left K, Subgroup.relIndex_mul_relIndex _ _ _ bot_le h]

theorem relIndex_prod_prod (H K : Subgroup A) (H' K' : Subgroup B) :
    (H.prod H').relIndex (K.prod K') = H.relIndex K * H'.relIndex K' := by
  let e := K.prodEquiv K'
  have : (H.prod H').subgroupOf (K.prod K')
      = ((H.subgroupOf K).prod (H'.subgroupOf K')).comap (e : K.prod K' →* K × K') := rfl
  rw [Subgroup.relIndex, this, Subgroup.index_comap_of_surjective _ e.surjective, Subgroup.index_prod]
  rfl

theorem index_eq_relIndex_ker_mul_relIndex_range {G D : Type} [CommGroup G] [CommGroup D] (f : G →* D) (H : Subgroup G) :
    H.index = H.relIndex f.ker * (H.map f).relIndex f.range := by
  rw [MonoidHom.range_eq_map, Subgroup.relIndex_map_map, top_sup_eq, Subgroup.relIndex_top_right,
    ← Subgroup.relIndex_sup_left f.ker H, Subgroup.relIndex_mul_index le_sup_left]

theorem le_of_relIndex_le_relIndex {G : Type} [Group G] {A B C : Subgroup G} (hAB : A ≤ B) (hBC : B ≤ C)
    (h0 : A.relIndex C ≠ 0) (h : A.relIndex C ≤ B.relIndex C) : B ≤ A := by
  have e := Subgroup.relIndex_mul_relIndex A B C hAB hBC
  rw [← e] at h h0
  have hB : 0 < B.relIndex C := Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)
  have h1 : A.relIndex B ≤ 1 := Nat.le_of_mul_le_mul_right (by simpa using h) hB
  exact Subgroup.relIndex_eq_one.mp (le_antisymm h1 (Nat.pos_of_ne_zero (left_ne_zero_of_mul h0)))

theorem relIndex_mul_index_sup_and_relIndex_inf_mul {G : Type} [CommGroup G] (P E D : Subgroup G) (hP : P ≤ D) :
    D.relIndex E * (D ⊔ E).index = D.index ∧ P.relIndex (D ⊓ E) * D.relIndex E = P.relIndex E := by
  constructor
  · rw [← Subgroup.relIndex_sup_left E D, Subgroup.relIndex_mul_index le_sup_left]
  · rw [Subgroup.relIndex_inf_mul_relIndex, inf_of_le_left hP]

variable {M A B C : Type} [CommGroup M] [CommGroup A] [CommGroup B] [CommGroup C]

def diffMap (σ : M →* M) : M →* M := σ / MonoidHom.id M

def normMap (σ : M →* M) (n : ℕ) : M →* M := ∏ i ∈ Finset.range n, ((show Monoid.End M from σ) ^ i : Monoid.End M)

def cardH0 (σ : M →* M) (n : ℕ) : ℕ := (normMap σ n).range.relIndex (diffMap σ).ker

def cardH1 (σ : M →* M) (n : ℕ) : ℕ := (diffMap σ).range.relIndex (normMap σ n).ker

def HasPeriod (σ : M →* M) (n : ℕ) : Prop := 0 < n ∧ ∀ x, σ^[n] x = x

theorem normMap_apply (σ : M →* M) (n : ℕ) (x : M) : normMap σ n x = ∏ i ∈ Finset.range n, σ^[i] x := by
  refine (MonoidHom.finsetProd_apply _ _ _).trans ?_
  exact Finset.prod_congr rfl fun i _ => congrFun (Monoid.End.coe_pow M σ i) x

theorem diffMap_apply (σ : M →* M) (x : M) : diffMap σ x = σ x / x := rfl

theorem mem_ker_diffMap {σ : M →* M} {x : M} : x ∈ (diffMap σ).ker ↔ σ x = x := by
  rw [MonoidHom.mem_ker, diffMap_apply, div_eq_one]

theorem comp_normMap {f : A →* B} {a : A →* A} {b : B →* B} (h : ∀ x, f (a x) = b (f x)) (n : ℕ) :
    f.comp (normMap a n) = (normMap b n).comp f := by
  ext x
  simp only [MonoidHom.comp_apply, normMap_apply, map_prod, (Function.Semiconj.iterate_right h _).eq]

theorem comp_diffMap {f : A →* B} {a : A →* A} {b : B →* B} (h : ∀ x, f (a x) = b (f x)) :
    f.comp (diffMap a) = (diffMap b).comp f := by
  ext x
  simp only [MonoidHom.comp_apply, diffMap_apply, map_div, h]

theorem apply_normMap {σ : M →* M} {n : ℕ} (h : HasPeriod σ n) (x : M) : σ (normMap σ n x) = normMap σ n x := by
  have e := Finset.prod_range_succ (fun i => σ^[i] x) n
  rw [Finset.prod_range_succ', h.2 x] at e
  simp only [normMap_apply, map_prod]
  simp only [Function.iterate_zero, id_eq] at e
  rw [← mul_right_cancel e]
  exact Finset.prod_congr rfl fun i _ => (Function.iterate_succ_apply' _ _ _).symm

theorem normMap_apply_apply {σ : M →* M} {n : ℕ} (h : HasPeriod σ n) (x : M) : normMap σ n (σ x) = normMap σ n x := by
  have := DFunLike.congr_fun (comp_normMap (f := σ) (a := σ) (b := σ) (fun _ => rfl) n) x
  exact this.symm.trans (apply_normMap h x)

theorem range_normMap_le_ker_diffMap {σ : M →* M} {n : ℕ} (h : HasPeriod σ n) : (normMap σ n).range ≤ (diffMap σ).ker := by
  rintro _ ⟨x, rfl⟩
  exact mem_ker_diffMap.2 (apply_normMap h x)

theorem range_diffMap_le_ker_normMap {σ : M →* M} {n : ℕ} (h : HasPeriod σ n) : (diffMap σ).range ≤ (normMap σ n).ker := by
  rintro _ ⟨x, rfl⟩
  rw [MonoidHom.mem_ker, diffMap_apply, map_div, normMap_apply_apply h, div_self']

theorem cardH0_ne_zero_and_cardH1_ne_zero [Group.FG M] (σ : M →* M) (n : ℕ) (h : HasPeriod σ n) : cardH0 σ n ≠ 0 ∧ cardH1 σ n ≠ 0 := by
  refine ⟨relIndex_ne_zero_of_pow_mem h.1.ne' fun x hx => ⟨x, ?_⟩, relIndex_ne_zero_of_pow_mem h.1.ne' fun x hx => ?_⟩
  · rw [normMap_apply, Finset.prod_congr rfl fun i _ => Function.iterate_fixed (mem_ker_diffMap.1 hx) i]
    simp
  · have e : x ^ n = ∏ i ∈ Finset.range n, (σ^[i] x / x)⁻¹ := by
      rw [Finset.prod_inv_distrib, Finset.prod_div_distrib, ← normMap_apply, MonoidHom.mem_ker.1 hx]
      simp
    rw [e]
    refine prod_mem fun i _ => inv_mem ?_
    clear * -
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← div_mul_div_cancel (σ (σ^[i] x)) (σ^[i] x) x]
      exact mul_mem ⟨σ^[i] x, rfl⟩ ih

theorem cardH0_eq_cardH1_of_finite [Finite M] (σ : M →* M) (n : ℕ) (h : HasPeriod σ n) : cardH0 σ n = cardH1 σ n := by
  have p := card_mul_relIndex (range_normMap_le_ker_diffMap h)
  have q := card_mul_relIndex (range_diffMap_le_ker_normMap h)
  have e := card_ker_mul_card_range (normMap σ n)
  rw [← card_ker_mul_card_range (diffMap σ), ← p, ← q] at e
  refine Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos (Nat.card_pos (α := (normMap σ n).range)) (Nat.card_pos (α := (diffMap σ).range))) ?_
  unfold cardH0 cardH1
  linarith [e]

theorem relIndex_map_mul_relIndex_comap (D N : M →* M) (F : Subgroup M) (h : N.range ≤ D.ker) (hN : F.map N ≤ F) (hD : F.map D ≤ F) :
    (F.map N).relIndex (F ⊓ D.ker) * (N.range ⊔ F).relIndex (F.comap D)
      = N.range.relIndex D.ker * (F.map N).relIndex (N.range ⊓ F) * (F.map D).relIndex (D.range ⊓ F) := by
  have e1 : (F.map N).relIndex (F ⊓ D.ker)
      = (F.map N).relIndex (N.range ⊓ F) * N.range.relIndex (F ⊓ D.ker) := by
    rw [← Subgroup.inf_relIndex_right N.range (F ⊓ D.ker), show N.range ⊓ (F ⊓ D.ker) = N.range ⊓ F by
      rw [inf_left_comm, inf_eq_left.2 h, inf_comm], Subgroup.relIndex_mul_relIndex]
    · exact le_inf (Subgroup.map_le_range _ _) hN
    · exact le_inf inf_le_right (inf_le_left.trans h)
  have e2 : N.range.relIndex D.ker
      = N.range.relIndex (F ⊓ D.ker) * (N.range ⊔ F ⊓ D.ker).relIndex D.ker := by
    rw [← Subgroup.relIndex_sup_left (K := N.range) (H := F ⊓ D.ker), Subgroup.relIndex_mul_relIndex]
    · exact le_sup_left
    · exact sup_le h inf_le_right
  have hc : F ≤ F.comap D := Subgroup.map_le_iff_le_comap.1 hD
  have e3 : (N.range ⊔ F).relIndex (F.comap D)
      = (N.range ⊔ F ⊓ D.ker).relIndex D.ker * (F.map D).relIndex (D.range ⊓ F) := by
    have a : (F.map D).relIndex (D.range ⊓ F) = (F ⊔ D.ker).relIndex (F.comap D) := by
      rw [← Subgroup.map_comap_eq, Subgroup.relIndex_map_map,
        sup_eq_left.2 (Subgroup.ker_le_comap D F)]
    rw [a, ← sup_inf_assoc_of_le F h, Subgroup.inf_relIndex_right,
      ← Subgroup.relIndex_sup_left (K := N.range ⊔ F) (H := D.ker),
      show F ⊔ D.ker = N.range ⊔ F ⊔ D.ker by rw [sup_comm N.range, sup_assoc, sup_eq_right.2 h],
      Subgroup.relIndex_mul_relIndex]
    · exact le_sup_left
    · exact sup_le (sup_le (h.trans (Subgroup.ker_le_comap D F)) hc) (Subgroup.ker_le_comap D F)
  rw [e1, e2, e3]
  ring

theorem map_range_and_map_ker_of_injective {f : A →* B} {α : A →* A} {β : B →* B} (hf : Function.Injective f)
    (h : f.comp α = β.comp f) : α.range.map f = f.range.map β ∧ α.ker.map f = f.range ⊓ β.ker := by
  refine ⟨?_, ?_⟩
  · rw [← MonoidHom.range_comp, ← MonoidHom.range_comp, h]
  · have e : α.ker = β.ker.comap f := by
      rw [MonoidHom.comap_ker, ← h]
      ext x
      simp [MonoidHom.mem_ker, map_eq_one_iff f hf]
    rw [e, Subgroup.map_comap_eq]

theorem comap_range_and_comap_ker_of_surjective {g : B →* C} {α : B →* B} {β : C →* C} (hg : Function.Surjective g)
    (h : g.comp α = β.comp g) : β.range.comap g = α.range ⊔ g.ker ∧ β.ker.comap g = g.ker.comap α := by
  refine ⟨?_, ?_⟩
  · rw [← Subgroup.comap_map_eq, ← MonoidHom.range_comp, h, MonoidHom.range_comp,
      MonoidHom.range_eq_top.2 hg, ← MonoidHom.range_eq_map]
  · rw [MonoidHom.comap_ker, MonoidHom.comap_ker, h]

theorem cardH_mul_of_exact (n : ℕ) (a : A →* A) (b : B →* B) (c : C →* C) (hb : HasPeriod b n) (f : A →* B) (g : B →* C)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : f.range = g.ker)
    (h1f : ∀ x, f (a x) = b (f x)) (h1g : ∀ x, g (b x) = c (g x)) :
    cardH0 b n * cardH1 a n * cardH1 c n = cardH1 b n * cardH0 a n * cardH0 c n := by
  obtain ⟨n1, n2⟩ := map_range_and_map_ker_of_injective hf (comp_normMap h1f n)
  obtain ⟨d1, d2⟩ := map_range_and_map_ker_of_injective hf (comp_diffMap h1f)
  obtain ⟨n3, n4⟩ := comap_range_and_comap_ker_of_surjective hg (comp_normMap h1g n)
  obtain ⟨d3, d4⟩ := comap_range_and_comap_ker_of_surjective hg (comp_diffMap h1g)
  rw [← hfg] at n3 n4 d3 d4
  have iN : f.range.map (normMap b n) ≤ f.range := n1 ▸ Subgroup.map_le_range _ _
  have iD : f.range.map (diffMap b) ≤ f.range := d1 ▸ Subgroup.map_le_range _ _
  have p := relIndex_map_mul_relIndex_comap (diffMap b) (normMap b n) f.range (range_normMap_le_ker_diffMap hb) iN iD
  have q := relIndex_map_mul_relIndex_comap (normMap b n) (diffMap b) f.range (range_diffMap_le_ker_normMap hb) iD iN
  have a0 : cardH0 a n = (f.range.map (normMap b n)).relIndex (f.range ⊓ (diffMap b).ker) := by
    rw [← n1, ← d2, Subgroup.relIndex_map_map_of_injective _ _ hf]; rfl
  have a1 : cardH1 a n = (f.range.map (diffMap b)).relIndex (f.range ⊓ (normMap b n).ker) := by
    rw [← d1, ← n2, Subgroup.relIndex_map_map_of_injective _ _ hf]; rfl
  have c0 : cardH0 c n = ((normMap b n).range ⊔ f.range).relIndex (f.range.comap (diffMap b)) := by
    rw [← n3, ← d4, Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective hg]; rfl
  have c1 : cardH1 c n = ((diffMap b).range ⊔ f.range).relIndex (f.range.comap (normMap b n)) := by
    rw [← d3, ← n4, Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective hg]; rfl
  rw [mul_assoc, mul_assoc, a0, a1, c0, c1, p, q]
  unfold cardH0 cardH1
  ring

theorem HasPeriod.of_injective {f : A →* B} {a : A →* A} {b : B →* B} {n : ℕ} (hb : HasPeriod b n)
    (hf : Function.Injective f) (h : ∀ x, f (a x) = b (f x)) : HasPeriod a n :=
  ⟨hb.1, fun x => hf (by rw [Function.Semiconj.iterate_right h, hb.2])⟩

theorem HasPeriod.of_surjective {f : A →* B} {a : A →* A} {b : B →* B} (hf : Function.Surjective f)
    (h : ∀ x, f (a x) = b (f x)) {n : ℕ} (ha : HasPeriod a n) : HasPeriod b n :=
  ⟨ha.1, fun y => by obtain ⟨x, rfl⟩ := hf y; rw [← Function.Semiconj.iterate_right h, ha.2]⟩

def restrictStable (σ : M →* M) (H : Subgroup M) (h : ∀ x ∈ H, σ x ∈ H) : H →* H :=
  MonoidHom.restrict (M' := H.toSubmonoid) (N' := H.toSubmonoid) h

theorem cardH_mul_of_finite_ker_of_index_ne_zero [Group.FG B] (n : ℕ) (a : A →* A) (b : B →* B) (ha : HasPeriod a n) (hb : HasPeriod b n)
    (f : A →* B) (hk : Finite f.ker) (hr : f.range.index ≠ 0) (hf : ∀ x, f (a x) = b (f x)) :
    cardH0 a n * cardH1 b n = cardH1 a n * cardH0 b n := by
  let k := restrictStable a f.ker fun x hx => by rw [MonoidHom.mem_ker, hf, MonoidHom.mem_ker.1 hx, map_one]
  have hR : ∀ x ∈ f.range, b x ∈ f.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨a x, hf x⟩
  let r := restrictStable b f.range hR
  have hkp : HasPeriod k n := HasPeriod.of_injective ha Subtype.val_injective (f := f.ker.subtype) fun _ => rfl
  have hrp : HasPeriod r n := HasPeriod.of_injective hb Subtype.val_injective (f := f.range.subtype) fun _ => rfl
  have : Group.FG f.range := (Group.fg_iff_subgroup_fg _).2 (subgroup_fg_of_commGroup_fg _)
  have e := cardH_mul_of_exact n k a r ha f.ker.subtype f.rangeRestrict Subtype.val_injective
    f.rangeRestrict_surjective (by rw [Subgroup.range_subtype, MonoidHom.ker_rangeRestrict])
    (fun _ => rfl) (fun x => Subtype.ext (hf x))
  let c := QuotientGroup.map f.range f.range b hR
  have hcc : ∀ x, QuotientGroup.mk' f.range (b x) = c (QuotientGroup.mk' f.range x) := fun _ => rfl
  have hcp : HasPeriod c n := hb.of_surjective (QuotientGroup.mk'_surjective _) hcc
  have : Finite (B ⧸ f.range) := Nat.finite_of_card_ne_zero hr
  have e' := cardH_mul_of_exact n r b c hb f.range.subtype (QuotientGroup.mk' f.range) Subtype.val_injective
    (QuotientGroup.mk'_surjective _) (by rw [Subgroup.range_subtype, QuotientGroup.ker_mk'])
    (fun _ => rfl) hcc
  rw [cardH0_eq_cardH1_of_finite k n hkp] at e
  rw [cardH0_eq_cardH1_of_finite c n hcp] at e'
  have nk : cardH1 k n ≠ 0 := (cardH0_ne_zero_and_cardH1_ne_zero k n hkp).2
  have nc : cardH1 c n ≠ 0 := (cardH0_ne_zero_and_cardH1_ne_zero c n hcp).2
  obtain ⟨nr0, nr1⟩ := cardH0_ne_zero_and_cardH1_ne_zero r n hrp
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero nk nc) (mul_ne_zero nr0 nr1))) ?_
  linear_combination (cardH1 b n * cardH0 r n * cardH1 c n) * e - (cardH1 a n * cardH1 k n * cardH0 r n) * e'

theorem cardH_prodMap (n : ℕ) (a : A →* A) (b : B →* B) :
    cardH0 (a.prodMap b) n = cardH0 a n * cardH0 b n ∧ cardH1 (a.prodMap b) n = cardH1 a n * cardH1 b n := by
  have eN : normMap (a.prodMap b) n = (normMap a n).prodMap (normMap b n) := by
    refine MonoidHom.ext fun x => Prod.ext ?_ ?_ <;>
      simp only [normMap_apply, MonoidHom.coe_prodMap, Prod.map, Prod.fst_prod, Prod.snd_prod] <;>
      exact Finset.prod_congr rfl fun i _ => by rw [Prod.map_iterate]; rfl
  have eD : diffMap (a.prodMap b) = (diffMap a).prodMap (diffMap b) := rfl
  unfold cardH0 cardH1
  rw [eN, eD, MonoidHom.range_prodMap, MonoidHom.range_prodMap, MonoidHom.ker_prodMap,
    MonoidHom.ker_prodMap, relIndex_prod_prod, relIndex_prod_prod]
  exact ⟨rfl, rfl⟩

theorem cardH_id_int (n : ℕ) (hn : 0 < n) :
    cardH0 (MonoidHom.id (Multiplicative ℤ)) n = n ∧ cardH1 (MonoidHom.id (Multiplicative ℤ)) n = 1 := by
  have hD1 : diffMap (MonoidHom.id (Multiplicative ℤ)) = 1 := div_self' _
  have hN1 : ∀ x, normMap (MonoidHom.id (Multiplicative ℤ)) n x = x ^ n := by
    intro x
    have h1 : (show Monoid.End (Multiplicative ℤ) from MonoidHom.id (Multiplicative ℤ)) = 1 := rfl
    simp only [normMap, h1, one_pow]
    refine (MonoidHom.finsetProd_apply _ _ _).trans ?_
    exact (Finset.prod_const x).trans (by rw [Finset.card_range])
  unfold cardH0 cardH1
  rw [hD1, MonoidHom.ker_one, MonoidHom.range_one, Subgroup.relIndex_top_right,
    Subgroup.relIndex_bot_left]
  constructor
  · rw [show normMap _ n = powMonoidHom n from MonoidHom.ext hN1]
    exact (AddSubgroup.index_range_nsmul ℤ n).trans (by simp)
  · rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => Subtype.ext ?_⟩, ⟨1⟩⟩
    have key : ∀ z : (normMap (MonoidHom.id (Multiplicative ℤ)) n).ker, (z : Multiplicative ℤ) = 1 := by
      rintro ⟨z, hz⟩
      rw [MonoidHom.mem_ker, hN1] at hz
      exact (pow_eq_one_iff_left hn.ne').1 hz
    rw [key x, key y]

theorem cardH_mul_of_range_of_ker {E W U : Type} [CommGroup E] [CommGroup W] [CommGroup U] [Group.FG E] [Group.FG W]
    [Group.FG U] (n : ℕ) (e : E →* E) (b : W →* W) (a : U →* U) (he : HasPeriod e n) (hb : HasPeriod b n)
    (ha : HasPeriod a n) (g : E →* W) (hg : ∀ x, g (e x) = b (g x)) (hgi : g.range.index ≠ 0)
    (J : g.ker →* U) (hJ : Function.Injective J) (hJi : J.range.index ≠ 0)
    (hJe : ∀ x y : g.ker, (y : E) = e x → J y = a (J x)) :
    cardH0 e n * cardH1 a n * cardH1 b n = cardH1 e n * cardH0 a n * cardH0 b n := by
  let c' := restrictStable b g.range (by rintro _ ⟨x, rfl⟩; exact ⟨e x, hg x⟩)
  let a' := restrictStable e g.ker fun x hx => by rw [MonoidHom.mem_ker, hg, MonoidHom.mem_ker.1 hx, map_one]
  have : Group.FG g.ker := (Group.fg_iff_subgroup_fg _).2 (subgroup_fg_of_commGroup_fg _)
  have : Group.FG g.range := Group.fg_of_surjective g.rangeRestrict_surjective
  have hpa' : HasPeriod a' n := he.of_injective (f := g.ker.subtype) Subtype.val_injective (fun _ => rfl)
  have hpc : HasPeriod c' n := hb.of_injective (f := g.range.subtype) Subtype.val_injective (fun _ => rfl)
  have h1' := cardH_mul_of_exact n a' e c' he g.ker.subtype g.rangeRestrict Subtype.val_injective
    g.rangeRestrict_surjective (by rw [Subgroup.range_subtype, MonoidHom.ker_rangeRestrict])
    (fun _ => rfl) (fun x => Subtype.ext (hg x))
  have h2 : cardH0 c' n * cardH1 b n = cardH1 c' n * cardH0 b n := cardH_mul_of_finite_ker_of_index_ne_zero n c' b hpc hb g.range.subtype
    (by rw [Subgroup.ker_subtype]; infer_instance) (by rwa [Subgroup.range_subtype]) (fun _ => rfl)
  have h3 : cardH0 a' n * cardH1 a n = cardH1 a' n * cardH0 a n := cardH_mul_of_finite_ker_of_index_ne_zero n a' a hpa' ha J
    (by rw [(MonoidHom.ker_eq_bot_iff J).2 hJ]; infer_instance) hJi fun x => hJe x _ rfl
  have n1 := (cardH0_ne_zero_and_cardH1_ne_zero a' n hpa').2
  have n2 := (cardH0_ne_zero_and_cardH1_ne_zero c' n hpc).2
  refine mul_right_cancel₀ (mul_ne_zero n1 n2) ?_
  calc cardH0 e n * cardH1 a n * cardH1 b n * (cardH1 a' n * cardH1 c' n)
      = cardH0 e n * cardH1 a' n * cardH1 c' n * (cardH1 a n * cardH1 b n) := by ring
    _ = cardH1 e n * (cardH0 a' n * cardH1 a n) * (cardH0 c' n * cardH1 b n) := by rw [h1']; ring
    _ = cardH1 e n * cardH0 a n * cardH0 b n * (cardH1 a' n * cardH1 c' n) := by rw [h2, h3]; ring

theorem index_range_sup_comap_eq_cardH0 {G M : Type} [CommGroup G] [CommGroup M] (ι : G →* M) (Nm : M →* G) (s : M →* M)
    (n : ℕ) (A : Subgroup M) (hA : A ≤ A.comap s) (hfix : ∀ z, s (ι z) = ι z)
    (hN : ∀ x, ι (Nm x) = normMap s n x) (h4 : ∀ x, s x / x ∈ A → ∃ z, x / ι z ∈ A) :
    (Nm.range ⊔ A.comap ι).index = cardH0 (QuotientGroup.map A A s hA) n := by
  let b : M ⧸ A →* M ⧸ A := QuotientGroup.map A A s hA
  have hb : ∀ x, QuotientGroup.mk' A (s x) = b (QuotientGroup.mk' A x) := fun x => rfl
  let q : G →* M ⧸ A := (QuotientGroup.mk' A).comp ι
  have hqr : q.range = (diffMap b).ker := by
    ext y
    rw [MonoidHom.mem_ker]
    change _ ↔ b y / y = 1
    constructor
    · rintro ⟨z, rfl⟩
      change b (QuotientGroup.mk' A _) / _ = 1
      rw [← hb, hfix]
      exact div_self' _
    · intro h
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective A y
      rw [← hb, ← map_div, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h
      obtain ⟨z, hz⟩ := h4 x h
      exact ⟨z, ((QuotientGroup.eq_iff_div_mem).2 hz).symm⟩
  have hqN : ∀ x, q (Nm x) = normMap b n (QuotientGroup.mk' A x) := fun x =>
    (congrArg (QuotientGroup.mk' A) (hN x)).trans (DFunLike.congr_fun (comp_normMap hb n) x)
  have hM : (normMap b n).range.comap q = Nm.range ⊔ A.comap ι := by
    apply le_antisymm
    · rintro z ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective A y
      rw [← hqN] at hy
      rw [← mul_div_cancel (Nm x) z]
      refine Subgroup.mul_mem_sup ⟨x, rfl⟩ ?_
      rw [Subgroup.mem_comap, ← QuotientGroup.eq_one_iff]
      change q (z / Nm x) = 1
      rw [map_div, hy, div_self']
    · refine sup_le ?_ fun z hz => ⟨1, ?_⟩
      · rintro _ ⟨x, rfl⟩
        exact ⟨_, (hqN x).symm⟩
      · rw [map_one]
        exact ((QuotientGroup.eq_one_iff (ι z)).2 hz).symm
  rw [← hM, Subgroup.index_comap, hqr]
  rfl

theorem cardH0_quotient_ne_zero_and_le {M U : Type} [CommGroup M] [CommGroup U] [Group.FG U] (n : ℕ) (S A : Subgroup M)
    [Group.FG S] (s : M →* M) (hs : HasPeriod s n) (hA : A ≤ A.comap s) (e : S →* S) (he : ∀ x, (e x : M) = s x)
    (a : U →* U) (u : U →* M) (hu : Function.Injective u) (ha : ∀ x, u (a x) = s (u x))
    (huS : u.range ≤ S) (hSA : S ⊓ A ≤ u.range) (hidx : (S ⊔ A).index ≠ 0)
    (hrel : A.relIndex u.range ≠ 0) :
    cardH0 (QuotientGroup.map A A s hA) n ≠ 0 ∧
    cardH0 e n * cardH1 a n ≤ cardH1 e n * cardH0 a n * cardH0 (QuotientGroup.map A A s hA) n := by
  have hpe : HasPeriod e n := hs.of_injective (f := S.subtype) Subtype.val_injective he
  have hpa : HasPeriod a n := hs.of_injective hu ha
  let b : M ⧸ A →* M ⧸ A := QuotientGroup.map A A s hA
  have hpb : HasPeriod b n := HasPeriod.of_surjective (f := QuotientGroup.mk' A) (a := s) (QuotientGroup.mk'_surjective A)
    (fun _ => rfl) hs
  let g : S →* M ⧸ A := (QuotientGroup.mk' A).comp S.subtype
  have hg : ∀ x, g (e x) = b (g x) := fun x => congrArg (QuotientGroup.mk' A) (he x)
  have hgr : g.range.index ≠ 0 := by rwa [index_range_mk_comp, Subgroup.range_subtype]
  have : Group.FG (M ⧸ A) := fg_of_subgroup_fg_of_index_ne_zero g.range ((Group.fg_iff_subgroup_fg _).1 (Group.fg_of_surjective g.rangeRestrict_surjective)) hgr
  choose j hj using fun x : g.ker => hSA ⟨x.1.2, (QuotientGroup.eq_one_iff _).1 x.2⟩
  let J : g.ker →* U := MonoidHom.mk' j fun x y => hu <| by
    rw [map_mul, hj, hj, hj]
    rfl
  have hJ : Function.Injective J := fun x y h => Subtype.ext (Subtype.ext
    ((hj x).symm.trans ((congrArg u h).trans (hj y))))
  have hJr : J.range.index ≠ 0 := by
    have hle : A.comap u ≤ J.range := fun z hz =>
      ⟨⟨⟨_, huS ⟨z, rfl⟩⟩, (QuotientGroup.eq_one_iff (u z)).2 hz⟩, hu (hj _)⟩
    intro h0
    have h := Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le hle)
    rw [Subgroup.index_comap] at h
    exact hrel h
  have key := cardH_mul_of_range_of_ker n e b a hpe hpb hpa g hg hgr J hJ hJr fun x y h => hu <| by
    rw [ha]
    exact (hj y).trans (((congrArg Subtype.val h).trans (he _)).trans (congrArg s (hj x)).symm)
  obtain ⟨hb0, hb1⟩ := cardH0_ne_zero_and_cardH1_ne_zero b n hpb
  exact ⟨hb0, (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hb1)).trans key.le⟩

end ClassField
end
