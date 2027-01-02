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

public import ThinPart.Quaternion.Embed.Places
public import ThinPart.Quaternion.Detect.Cheb

@[expose] public section

set_option linter.all false

/-!
# Auxiliary places for the second inequality

The choice of auxiliary places and the injectivity argument follow the proof of the second
inequality in J. S. Milne, *Class Field Theory*, v4.03, Chapter VII, §6, specialized to
quadratic extensions. The places come from Chebotarev's theorem in `ThinPart.Quaternion.Detect.Cheb`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

noncomputable section

namespace GapTheory.QF.Embed

open Subgroup NumberField GapTheory.QF.Squares InfinitePlace
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {S T : Finset (Pl K)}

/-! ### Counting nonsplit places -/

theorem nns_eq (U : Finset (Pl K)) (x : K) :
    nns U x = (U.filter fun v => ¬ SplitAt v x).card +
      (Finset.univ.filter fun w : InfinitePlace K => ¬ SplitInf w x).card := by
  rw [nns, Nat.card_congr (Equiv.subtypeSum (p := fun i : Idx U => ¬ Spl x i)), Nat.card_sum,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  congr 1
  · rw [← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun p => ⟨p.1.1, Finset.mem_filter.2 ⟨p.1.2, p.2⟩⟩,
      fun p => ⟨⟨p.1, (Finset.mem_filter.1 p.2).1⟩, (Finset.mem_filter.1 p.2).2⟩,
      fun _ => rfl, fun _ => rfl⟩
  · exact Fintype.card_subtype _

/-! ### A prime with prescribed behaviour -/

theorem exists_intU (x : Kˣ) : ∃ (b : 𝓞 K) (hb : b ≠ 0),
    x * Units.mk0 _ (coe_ne_zero' hb) ∈ sqs Kˣ := by
  obtain ⟨b, hb, h⟩ := exists_int_rep x.ne_zero
  exact ⟨b, hb, mem_sqs_units.2 h⟩

theorem exists_prime (a x : Kˣ) (hx : x ∉ sqs Kˣ) (hax : a * x ∉ sqs Kˣ)
    (U : Finset (Pl K)) : ∃ v ∉ U, (2 : 𝓞 K) ∉ v.asIdeal ∧ a ∈ lsqF v ∧ x ∉ lsqF v := by
  obtain ⟨b, hb, hab⟩ := exists_intU a
  obtain ⟨c, hc, hxc⟩ := exists_intU x
  set b' : Kˣ := Units.mk0 _ (coe_ne_zero' hb)
  set c' : Kˣ := Units.mk0 _ (coe_ne_zero' hc)
  have hc' : c' ∉ sqs Kˣ := fun h => hx ((mem_iff_of_mul_mem hxc).2 h)
  have hbc : b' * c' ∉ sqs Kˣ := fun h => hax ((mem_iff_of_mul_mem (y := b' * c') (by
    rw [mul_mul_mul_comm]; exact mul_mem hab hxc)).2 h)
  let f : Bool → 𝓞 K := fun t => if t then b else c
  have hcons : GapTheory.QF.Detect.Consistent f id := by
    refine ⟨fun t => by cases t <;> assumption, fun I hI => ?_⟩
    have hI' : IsSquare (up (∏ i ∈ I, f i)) := hI
    have hI4 : ∀ I : Finset Bool, I = ∅ ∨ I = {true} ∨ I = {false} ∨ I = {true, false} := by
      decide
    rcases hI4 I with rfl | rfl | rfl | rfl
    · simp
    · simp [Finset.filter_singleton]
    · rw [Finset.prod_singleton] at hI'
      exact absurd (mem_sqs_units.2 hI') hc'
    · rw [Finset.prod_pair (by decide)] at hI'
      exact absurd (mem_sqs_units.2 hI') hbc
  obtain ⟨v, ⟨h2, hv⟩, hvU⟩ :=
    ((GapTheory.QF.Detect.frobClass_infinite hcons).sdiff U.finite_toSet).nonempty
  refine ⟨v, hvU, h2, ?_, ?_⟩
  · rw [mem_iff_of_mul_mem (sqs_le_lsqF v hab), mem_lsqF_iff_sqAt h2]
    exact (sqAt_coe_iff v (hv true).1).2 ((hv true).2.2 rfl)
  · rw [mem_iff_of_mul_mem (sqs_le_lsqF v hxc), mem_lsqF_iff_sqAt h2]
    exact fun h => by simpa using (hv false).2.1 ((sqAt_coe_iff v (hv false).1).1 h)

/-! ### The auxiliary set -/

theorem mul_mem_lsqF {v : Pl K} (h2 : (2 : 𝓞 K) ∉ v.asIdeal) {x y : Kˣ} (ex : Even (ord v x))
    (ey : Even (ord v y)) (hx : x ∉ lsqF v) (hy : y ∉ lsqF v) : x * y ∈ lsqF v := by
  rw [mem_lsqF_iff_sqAt h2] at hx hy ⊢
  exact (sqAt_mul_iff_iff v x.ne_zero y.ne_zero ex ey).2 (iff_of_false hx hy)

/-- Elements that are squares at every place of `T`. -/
def kr (T : Finset (Pl K)) : Subgroup Kˣ := ⨅ v ∈ T, lsqF v

theorem mem_kr {x : Kˣ} : x ∈ kr T ↔ ∀ v ∈ T, x ∈ lsqF v := by simp [kr, mem_iInf]

/-- `T` is an independent set of odd places outside `S` splitting `a`. -/
structure Aux (S T : Finset (Pl K)) (a : Kˣ) : Prop where
  out : ∀ v ∈ T, v ∉ S
  spl : ∀ v ∈ T, a ∈ lsqF v
  wit : ∀ v ∈ T, ∃ y ∈ sel S, y ∉ lsqF v ∧ ∀ w ∈ T, w ≠ v → y ∈ lsqF w

theorem Aux.card_le {a : Kˣ} (hS : GenCl S) (h : Aux S T a) :
    2 ^ T.card ≤ (kr T).relIndex (sel S) :=
  two_pow_le_relIndex (relIndex_ne_zero_of_le_left (A := sqs Kˣ)
    (fun _ hx => mem_kr.2 fun v _ => sqs_le_lsqF v hx) (relIndex_sel_ne hS)) T lsqF
    (fun v => if hv : v ∈ T then (h.wit v hv).choose else 1)
    (fun _ hv _ hx => mem_kr.1 hx _ hv)
    (fun v hv => by rw [dite_eq_left hv]; exact (h.wit v hv).choose_spec.1)
    (fun v hv => by rw [dite_eq_left hv]; exact (h.wit v hv).choose_spec.2.1)
    (fun v hv w hw hne => by rw [dite_eq_left hv]; exact (h.wit v hv).choose_spec.2.2 w hw hne.symm)

theorem Aux.insert {a x : Kˣ} (hS : Base S) (h : Aux S T a) (hx : x ∈ sel S) (hxT : x ∈ kr T)
    {v : Pl K} (hv : v ∉ S) (hvT : v ∉ T) (ha : a ∈ lsqF v) (hxv : x ∉ lsqF v) :
    Aux S (insert v T) a where
  out w hw := by
    rcases Finset.mem_insert.1 hw with rfl | hw
    exacts [hv, h.out w hw]
  spl w hw := by
    rcases Finset.mem_insert.1 hw with rfl | hw
    exacts [ha, h.spl w hw]
  wit w hw := by
    rcases Finset.mem_insert.1 hw with rfl | hw
    · refine ⟨x, hx, hxv, fun u hu hne => mem_kr.1 hxT u ?_⟩
      exact (Finset.mem_insert.1 hu).resolve_left hne
    obtain ⟨y, hy, hyw, hy'⟩ := h.wit w hw
    have hwv : w ≠ v := fun e => hvT (e ▸ hw)
    by_cases hyv : y ∈ lsqF v
    · refine ⟨y, hy, hyw, fun u hu hne => ?_⟩
      rcases Finset.mem_insert.1 hu with rfl | hu
      exacts [hyv, hy' u hu hne]
    · refine ⟨y * x, mul_mem hy hx, fun H => hyw ((mul_mem_cancel_right (mem_kr.1 hxT w hw)).1 H),
        fun u hu hne => ?_⟩
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact mul_mem_lsqF (hS.odd _ hv) (hy _ hv) (hx _ hv) hyv hxv
      · exact mul_mem (hy' u hu hne) (mem_kr.1 hxT u hu)

theorem exists_aux_aux {a : Kˣ} (hS : Base S) (n : ℕ) : ∀ T : Finset (Pl K), Aux S T a →
    (sqs Kˣ).relIndex (kr T ⊓ sel S) ≤ n →
    ∃ T : Finset (Pl K), Aux S T a ∧ ∀ x ∈ sel S, x ∈ kr T → x ∈ sqs Kˣ ∨ a * x ∈ sqs Kˣ := by
  induction n with
  | zero =>
    intro T _ hn
    exact absurd (Nat.le_zero.1 hn)
      (fun h => relIndex_sel_ne hS.gen (relIndex_eq_zero_of_le_right inf_le_right h))
  | succ n ih =>
    intro T hT hn
    by_cases H : ∀ x ∈ sel S, x ∈ kr T → x ∈ sqs Kˣ ∨ a * x ∈ sqs Kˣ
    · exact ⟨T, hT, H⟩
    push Not at H
    obtain ⟨x, hx, hxT, h1, h2⟩ := H
    obtain ⟨v, hvU, -, ha, hxv⟩ := exists_prime a x h1 h2 (S ∪ T)
    rw [Finset.mem_union, not_or] at hvU
    refine ih _ (hT.insert hS hx hxT hvU.1 hvU.2 ha hxv) ?_
    have hle : kr (insert v T) ⊓ sel S ≤ kr T ⊓ sel S := fun z hz =>
      ⟨mem_kr.2 fun w hw => mem_kr.1 hz.1 w (Finset.mem_insert_of_mem hw), hz.2⟩
    have hsq : sqs Kˣ ≤ kr (insert v T) ⊓ sel S :=
      le_inf (fun _ hz => mem_kr.2 fun w _ => sqs_le_lsqF w hz) (sqs_le_sel S)
    have hm := relIndex_mul_relIndex _ _ _ hsq hle
    have hne : (sqs Kˣ).relIndex (kr T ⊓ sel S) ≠ 0 :=
      fun h => relIndex_sel_ne hS.gen (relIndex_eq_zero_of_le_right inf_le_right h)
    rw [← hm] at hne hn
    have h3 := two_le_relIndex (right_ne_zero_of_mul hne) (g := x) ⟨hxT, hx⟩
      fun H => hxv (mem_kr.1 H.1 v (Finset.mem_insert_self _ _))
    have := Nat.mul_le_mul_left ((sqs Kˣ).relIndex (kr (insert v T) ⊓ sel S)) h3
    have := Nat.pos_of_ne_zero (left_ne_zero_of_mul hne)
    omega

/-- **Choice of the auxiliary places.** -/
theorem exists_aux {a : Kˣ} (hS : Base S) (ha : a ∈ sel S) (ha' : a ∉ sqs Kˣ) :
    ∃ T : Finset (Pl K), Aux S T a ∧ T.card + 1 = npl S := by
  obtain ⟨T, hT, H⟩ := exists_aux_aux (a := a) hS _ ∅ ⟨by simp, by simp, by simp⟩ le_rfl
  refine ⟨T, hT, ?_⟩
  have hak : a ∈ kr T ⊓ sel S := ⟨mem_kr.2 hT.spl, ha⟩
  have hsq : sqs Kˣ ≤ kr T ⊓ sel S :=
    le_inf (fun _ hz => mem_kr.2 fun w _ => sqs_le_lsqF w hz) (sqs_le_sel S)
  have hm := relIndex_mul_relIndex _ _ _ hsq inf_le_right
  rw [inf_relIndex_right, relIndex_sel hS.gen] at hm
  have hne : (sqs Kˣ).relIndex (kr T ⊓ sel S) ≠ 0 :=
    left_ne_zero_of_mul (hm ▸ pow_ne_zero _ two_ne_zero : _ ≠ 0)
  have h2 : (sqs Kˣ).relIndex (kr T ⊓ sel S) = 2 := le_antisymm
    (Nat.le_of_dvd two_pos (relIndex_dvd_two_iff'.2 ⟨a, hak, fun b hb => (H b hb.2 hb.1).symm⟩))
    (two_le_relIndex hne hak ha')
  rw [h2] at hm
  -- upper bound for the index of `kr T`
  have hup : (kr T).relIndex (sel S) ≤ 2 ^ T.card := by
    have : kr T = ⨅ v : T, lsqF v.1 := by ext; simp [kr, mem_iInf]
    rw [this]
    refine (relIndex_iInf_le _).trans ?_
    rw [← Finset.card_attach, ← Finset.prod_const]
    refine Finset.prod_le_prod fun v _ => Nat.le_of_dvd two_pos ?_
    obtain ⟨y, hy, hyv, -⟩ := hT.wit v v.2
    have hv := hT.out v v.2
    exact relIndex_dvd_two_iff'.2 ⟨y, hy, fun b hb => or_iff_not_imp_right.2 fun hbv =>
      mul_mem_lsqF (hS.odd _ hv) (hy _ hv) (hb _ hv) hyv hbv⟩
  rw [le_antisymm hup (hT.card_le hS.gen), ← pow_succ'] at hm
  exact Nat.pow_right_injective le_rfl hm

/-! ### Injectivity -/

theorem Aux.adjust {a : Kˣ} (hS : Base S) (hT : Aux S T a) (J : Finset (Pl K)) (hJ : J ⊆ T)
    (g : Kˣ) (hg : ∀ v ∈ J, Even (ord v g)) :
    ∃ y ∈ sel S, ∀ v ∈ J, g * y ∈ lsqF v := by
  induction J using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert v J hv ih =>
    have hvT : v ∈ T := hJ (Finset.mem_insert_self _ _)
    have hJT : J ⊆ T := (Finset.subset_insert _ _).trans hJ
    obtain ⟨y, hy, hyJ⟩ := ih hJT fun w hw => hg w (Finset.mem_insert_of_mem hw)
    by_cases hgv : g * y ∈ lsqF v
    · exact ⟨y, hy, (Finset.forall_mem_insert _ _ _).2 ⟨hgv, hyJ⟩⟩
    obtain ⟨z, hz, hzv, hz'⟩ := hT.wit v hvT
    refine ⟨y * z, mul_mem hy hz, (Finset.forall_mem_insert _ _ _).2 ⟨?_, fun w hw => ?_⟩⟩
    · rw [← mul_assoc]
      refine mul_mem_lsqF (hS.odd v (hT.out v hvT)) ?_ (hz v (hT.out v hvT)) hgv hzv
      rw [ord_umul]; exact (hg v (Finset.mem_insert_self _ _)).add (hy v (hT.out v hvT))
    · rw [← mul_assoc]
      exact mul_mem (hyJ w hw) (hz' w (hJT hw) fun e => hv (e ▸ hw))

theorem exists_gen1 (hS : GenCl S) {v : Pl K} (hv : v ∉ S) :
    ∃ g : Kˣ, ord v g = 1 ∧ ∀ w ∉ S, w ≠ v → ord w g = 0 := by
  obtain ⟨b, hb, h⟩ := hS.exists_gen' v.ne_bot
  refine ⟨Units.mk0 _ (coe_ne_zero' hb), ?_, fun w hw hne => ?_⟩
  · rw [Units.val_mk0, h v hv, ex_pl, ite_eq_left rfl]; rfl
  · rw [Units.val_mk0, h w hw, ex_pl, ite_eq_right hne.symm]; rfl

theorem gn_le_nrms (F : K) [Fact (¬ IsSquare F)] (U : Finset (Pl K)) : gn F U ≤ nrms F :=
  fun _ hx => mem_nrms.2 (isNorm_of_mem_gn hx)

theorem Aux.condition {a x : Kˣ} (hS : Base S) (hT : Aux S T a) {v : Pl K} (hv : v ∈ T)
    (hxv : x ∉ lsqF v) : ∃ (C : Subgroup Kˣ) (c : Kˣ), nrms (x : K) ⊔ lsqF v ≤ C ∧
      c ∈ sel (S ∪ T) ∧ c ∉ C ∧ ∀ w ∈ T, w ≠ v → c ∈ lsqF w := by
  have hvS := hT.out v hv
  have h2 := hS.odd v hvS
  have hJ : T.erase v ⊆ T := Finset.erase_subset _ _
  by_cases he : Even (ord v x)
  · obtain ⟨g, hg, hg'⟩ := exists_gen1 hS.gen hvS
    obtain ⟨y, hy, hyJ⟩ := hT.adjust hS _ hJ g fun w hw => by
      rw [hg' w (hT.out w (hJ hw)) (Finset.ne_of_mem_erase hw)]; exact ⟨0, rfl⟩
    refine ⟨evn v, g * y, sup_le (fun n hn => even_ord_of_isNorm x.ne_zero he
      (mt (mem_lsqF_iff_sqAt h2).2 hxv) n.ne_zero (mem_nrms.1 hn))
      (fun n hn => (sqAt_of_splitAt (mem_lsqF_iff.1 hn)).even v), mul_mem ?_
      (sel_mono Finset.subset_union_left hy), fun H => ?_,
      fun w hw hne => hyJ w (Finset.mem_erase.2 ⟨hne, hw⟩)⟩
    · intro w hw
      rw [Finset.mem_union, not_or] at hw
      rw [hg' w hw.1 fun e => hw.2 (e ▸ hv)]; exact ⟨0, rfl⟩
    · have := (mul_mem_cancel_right (show y ∈ evn v from hy v hvS)).1 H
      rw [mem_evn, hg] at this
      exact absurd this (by decide)
  · obtain ⟨y, hy, hyv, hy'⟩ := hT.wit v hv
    refine ⟨nrms (x : K) ⊔ lsqF v, y, le_rfl, sel_mono Finset.subset_union_left hy,
      fun H => ?_, hy'⟩
    obtain ⟨n, hn, s, hs, rfl⟩ := mem_sup.1 H
    have hsev : s ∈ evn v := (sqAt_of_splitAt (mem_lsqF_iff.1 hs)).even v
    have hnev : n ∈ evn v := (mul_mem_cancel_right hsev).1 (show n * s ∈ evn v from hy v hvS)
    exact hyv (mul_mem ((mem_lsqF_iff_sqAt h2).2 (sqAt_of_isNorm x.ne_zero
      (Int.not_even_iff_odd.1 he) n.ne_zero hnev (mem_nrms.1 hn))) hs)

/-- **Injectivity.** An element of the enlarged Selmer group that is a square on `S ∪ Inf` is
a square. -/
theorem Aux.inj {a x : Kˣ} (hS : Base S) (hT : Aux S T a) (hx : x ∈ sel (S ∪ T))
    (hfin : ∀ v ∈ S, x ∈ lsqF v) (hinf : ∀ w, x ∈ lsqI w) : x ∈ sqs Kˣ := by
  by_contra hxs
  have : Fact (¬ IsSquare (x : K)) := ⟨mt mem_sqs_units.2 hxs⟩
  have hU : Base (S ∪ T) := hS.mono Finset.subset_union_left
  have h1 := first_ineq (x : K) hU (inB_iff.2 hx)
  set R := T.filter fun v => x ∉ lsqF v
  have hR : nns (S ∪ T) x = R.card := by
    have e1 : (Finset.univ.filter fun w : InfinitePlace K => ¬ SplitInf w x) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun w _ h => h (hinf w)
    have e2' : (S.filter fun v => ¬ SplitAt v (x : K)) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun v hv h => h (mem_lsqF_iff.1 (hfin v hv))
    rw [nns_eq, e1, Finset.card_empty, add_zero, Finset.filter_union, e2', Finset.empty_union]
    congr 1
    exact Finset.filter_congr fun v _ => not_congr mem_lsqF_iff.symm
  rw [hR] at h1
  have hne : (gn (x : K) (S ∪ T)).relIndex (sel (S ∪ T)) ≠ 0 :=
    relIndex_ne_zero_of_le_left (sqs_le_gn _ _) (relIndex_sel_ne hU.gen)
  have key : ∀ v : Pl K, ∃ (C : Subgroup Kˣ) (c : Kˣ), v ∈ R → nrms (x : K) ⊔ lsqF v ≤ C ∧
      c ∈ sel (S ∪ T) ∧ c ∉ C ∧ ∀ w ∈ T, w ≠ v → c ∈ lsqF w := fun v => by
    by_cases hv : v ∈ R
    · obtain ⟨C, c, h⟩ := hT.condition hS (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hv).2
      exact ⟨C, c, fun _ => h⟩
    · exact ⟨⊤, 1, fun h => absurd h hv⟩
  choose C c hC using key
  have h2 := two_pow_le_relIndex hne R C c
    (fun v hv => ((gn_le_nrms _ _).trans le_sup_left).trans (hC v hv).1) (fun v hv => (hC v hv).2.1)
    (fun v hv => (hC v hv).2.2.1) (fun v hv w hw hne => (hC w hw).1
      (mem_sup_right ((hC v hv).2.2.2 w (Finset.mem_filter.1 hw).1 hne.symm)))
  have := Nat.pos_of_ne_zero hne
  omega

end GapTheory.QF.Embed

end
