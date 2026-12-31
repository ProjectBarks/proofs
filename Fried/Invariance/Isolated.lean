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

public import Fried.Invariance.Transverse

/-! Every curve of a filling pair is crossed, and the crossing graph is connected. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Metric Function
open Fried.Growth (Fr mem01 mem11 one_sub_mem one_sub_mem' exists_int_add zpow_succ_apply
  zpow_add_apply zpow_nat_apply)
open Fried.NormalForm (Cross Cyc)

noncomputable section

/-- The disjoint union of two webs. -/
def Web.sum {Δ Δ' : Type} {S : Surface} (W : Web Δ S) (W' : Web Δ' S)
    (h : Disjoint W.K W'.K) : Web (Δ ⊕ Δ') S where
  finite := haveI := W.finite; haveI := W'.finite; inferInstance
  edge := Sum.elim W.edge W'.edge
  cont := Sum.rec W.cont W'.cont
  opp := Sum.map W.opp W'.opp
  opp_opp := by rintro (d | d) <;> simp [W.opp_opp, W'.opp_opp]
  opp_ne := by rintro (d | d) <;> simp [W.opp_ne, W'.opp_ne]
  edge_opp := by rintro (d | d); exacts [W.edge_opp d, W'.edge_opp d]
  inj := by
    rintro (d | d) (e | e) s hs t ht e'
    · simpa using W.inj d e s hs t ht e'
    · change W.edge d s = W'.edge e t at e'
      exact absurd (W'.mem_K e (Ico_subset_Icc_self ht))
        (disjoint_left.1 h (e' ▸ W.mem_K d (Ico_subset_Icc_self hs)))
    · change W'.edge d s = W.edge e t at e'
      exact absurd (W'.mem_K d (Ico_subset_Icc_self hs))
        (disjoint_left.1 h (e' ▸ W.mem_K e (Ico_subset_Icc_self ht)))
    · simpa using W'.inj d e s hs t ht e'
  other := by
    rintro (d | d)
    · obtain ⟨e, h1, h2⟩ := W.other d; exact ⟨.inl e, by simpa using h1, h2⟩
    · obtain ⟨e, h1, h2⟩ := W'.other d; exact ⟨.inr e, by simpa using h1, h2⟩

lemma Web.sum_K {Δ Δ' : Type} {S : Surface} (W : Web Δ S) (W' : Web Δ' S)
    (h : Disjoint W.K W'.K) : (W.sum W' h).K = W.K ∪ W'.K := iUnion_sum

variable {S : Surface} {A B : Type} (P : FillingPair S A B)

/-- The curve `v` carries no crossing. -/
def Iso (v : A ⊕ B) : Prop := ∀ k q, (cycK P k).lab q ≠ v

variable {P}

lemma iso_disjoint {v w : A ⊕ B} (hv : Iso P v) (hne : v ≠ w) :
    Disjoint (range (P.curve v)) (range (P.curve w)) := by
  rcases v with a | b <;> rcases w with a' | b'
  · exact P.disjoint _ _ hne rfl
  · exact disjoint_left.2 fun _ ⟨s, hs⟩ ⟨t, ht⟩ => hv false ⟨a, b', s, t, hs.trans ht.symm⟩ rfl
  · exact disjoint_left.2 fun _ ⟨t, ht⟩ ⟨s, hs⟩ => hv true ⟨a', b, s, t, hs.trans ht.symm⟩ rfl
  · exact P.disjoint _ _ hne rfl

/-- Darts of the curves without crossings, each cut into two halves. -/
abbrev IDart (P : FillingPair S A B) := {v // Iso P v} × Bool × Bool

/-- The position of a vertex on its curve, in half turns. -/
def ipos (i : Bool) : ℝ := if i then 1 else 0

/-- The parameter along the curve, in half turns. -/
def ipar (d : IDart P) (t : ℝ) : ℝ := if d.2.2 then ipos d.2.1 + t else ipos d.2.1 - t

def iedge (d : IDart P) (t : ℝ) : S := P.curve d.1.1 ((ipar d t / 2 : ℝ) : UnitAddCircle)

def iopp (d : IDart P) : IDart P := (d.1, !d.2.1, !d.2.2)

lemma iedge_opp (d : IDart P) (t : ℝ) : iedge (iopp d) t = iedge d (1 - t) := by
  obtain ⟨v, _ | _, _ | _⟩ := d <;> simp only [iedge, iopp, ipar, ipos, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, if_false, if_true] <;> congr 1 <;>
    first | (congr 1; ring1) | exact Growth.coe_eq_coe.2 ⟨1, by push_cast; ring1⟩ |
      exact Growth.coe_eq_coe.2 ⟨-1, by push_cast; ring1⟩

/-- The forward dart of the half edge and the parameter on it. -/
def ifwd (d : IDart P) (t : ℝ) : Bool × ℝ := if d.2.2 then (d.2.1, t) else (!d.2.1, 1 - t)

lemma iedge_fwd (d : IDart P) (t : ℝ) :
    iedge d t = iedge (d.1, (ifwd d t).1, true) (ifwd d t).2 := by
  obtain ⟨v, i, _ | _⟩ := d
  · exact (iedge_opp (v, !i, true) t).symm ▸ by simp [ifwd, iopp]
  · rfl

lemma ifwd_inj {v : {v // Iso P v}} {i j : Bool} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : iedge (v, i, true) s = iedge (v, j, true) t) :
    (i = j ∧ s = t) ∨ (i ≠ j ∧ ((s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1))) := by
  obtain ⟨k, hk⟩ := Growth.coe_eq_coe.1 ((P.essential _).1 h)
  obtain ⟨hs0, hs1⟩ := hs; obtain ⟨ht0, ht1⟩ := ht
  have key : ∀ x : ℝ, -2 ≤ x → x ≤ 2 → x / 2 = k → k = -1 ∨ k = 0 ∨ k = 1 := fun x h1 h2 e => by
    have : (-1 : ℝ) ≤ k := by linarith
    have : (k : ℝ) ≤ 1 := by linarith
    have : -1 ≤ k := by exact_mod_cast ‹(-1 : ℝ) ≤ k›
    have : k ≤ 1 := by exact_mod_cast ‹(k : ℝ) ≤ 1›
    omega
  have := key (ipar (v, i, true) s - ipar (v, j, true) t)
    (by cases i <;> cases j <;> simp [ipar, ipos] <;> linarith)
    (by cases i <;> cases j <;> simp [ipar, ipos] <;> linarith) (by linarith)
  rcases this with rfl | rfl | rfl <;> cases i <;> cases j <;> simp [ipar, ipos] at hk ⊢ <;>
    first | linarith | (constructor <;> linarith) | (left; constructor <;> linarith) |
      (right; constructor <;> linarith)

lemma ifwd_mem (d : IDart P) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (ifwd d t).2 ∈ Icc (0 : ℝ) 1 := by
  unfold ifwd; split_ifs; exacts [ht, one_sub_mem ht]

variable (P) in
/-- The web of the curves without crossings. -/
def iweb : Web (IDart P) S where
  finite := haveI := P.finite; inferInstance
  edge := iedge
  cont d := by
    unfold iedge ipar
    split_ifs <;> fun_prop
  opp := iopp
  opp_opp d := by simp [iopp]
  opp_ne d h := by
    have := congrArg (fun d : IDart P => d.2.2) h; simp [iopp] at this
  edge_opp d t _ := iedge_opp d t
  inj d e s hs t ht h := by
    obtain ⟨v, i, f⟩ := d; obtain ⟨w, j, g⟩ := e
    obtain rfl : v = w := by
      by_contra hne
      exact disjoint_left.1 (iso_disjoint v.2 (Subtype.coe_ne_coe.2 hne)) ⟨_, rfl⟩ ⟨_, h.symm⟩
    have hs' := Ico_subset_Icc_self hs
    have ht' := Ico_subset_Icc_self ht
    rw [iedge_fwd (v, i, f), iedge_fwd (v, j, g)] at h
    have := ifwd_inj (ifwd_mem _ hs') (ifwd_mem _ ht') h
    obtain ⟨hs0, hs1⟩ := hs; obtain ⟨ht0, ht1⟩ := ht
    have fin : (s = 0 ∧ t = 0) ∨ (i = j ∧ f = g ∧ s = t) ∨ (j = !i ∧ g = !f ∧ t = 1 - s) := by
      cases i <;> cases f <;> cases j <;> cases g <;> simp [ifwd] at this ⊢ <;>
        first | linarith | (right; linarith) | (left; constructor <;> linarith) |
          (right; constructor <;> linarith) | (constructor <;> linarith) |
          (rcases this with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith)
    rcases fin with e | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩
    · exact .inl e
    · exact .inr (.inl ⟨rfl, e⟩)
    · exact .inr (.inr ⟨rfl, e⟩)
  other d := ⟨(d.1, d.2.1, !d.2.2),
    fun h => by have := congrArg (fun d : IDart P => d.2.2) h; simp at this,
    by obtain ⟨v, i, _ | _⟩ := d <;> simp [iedge, ipar]⟩


lemma iedge_mem (d : IDart P) (t : ℝ) : iedge d t ∈ range (P.curve d.1.1) := ⟨_, rfl⟩

lemma iweb_vert {d e : IDart P} (h : iedge d 0 = iedge e 0) : d.1 = e.1 ∧ d.2.1 = e.2.1 := by
  obtain ⟨v, i, f⟩ := d; obtain ⟨w, j, g⟩ := e
  obtain rfl : v = w := by
    by_contra hne
    exact disjoint_left.1 (iso_disjoint v.2 (Subtype.coe_ne_coe.2 hne)) ⟨_, rfl⟩ ⟨_, h.symm⟩
  refine ⟨rfl, ?_⟩
  have e0 : ∀ i f, iedge (v, i, f) 0 = iedge (v, i, true) 0 := fun i f => by
    cases f <;> simp [iedge, ipar]
  rw [e0 i f, e0 j g] at h
  rcases ifwd_inj mem01 mem01 h with ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩
  · exact h
  · norm_num at h
  · norm_num at h

lemma iweb_step (v : {v // Iso P v}) (i : Bool) :
    (iweb P).step (v, i, true) = (v, !i, true) := by
  refine (iweb P).step_eq_of_nxt ?_
  have hne := (iweb P).nxt_ne (v, !i, true)
  obtain ⟨h1, h2⟩ := iweb_vert ((iweb P).nxt_vert (v, !i, true))
  change (iweb P).nxt (v, !i, true) = (v, !i, false)
  generalize (iweb P).nxt (v, !i, true) = e at hne h1 h2
  obtain ⟨w, j, g⟩ := e
  dsimp only at h1 h2; subst h1 h2
  cases g
  · rfl
  · exact absurd rfl hne

lemma iweb_rim (v : {v // Iso P v}) :
    SameClass (P.curve v.1) ((iweb P).rimPer (v, false, true)).loop := by
  have h2 : (iweb P).step ((iweb P).step (v, false, true)) = (v, false, true) := by
    rw [iweb_step, iweb_step]; rfl
  have hlen : ((iweb P).len (v, false, true) : ℝ) = 2 := by
    rw [(iweb P).len_eq_two h2 (by rw [iweb_step]; simp)]; norm_num
  refine .inl (homotopic_of_Icc (fun _ t => P.curve v.1 t) (by fun_prop) (fun _ _ => by simp)
    (fun _ _ => rfl) fun t ht => ?_)
  rw [Per.loop_apply]
  change _ = (iweb P).loop _ (((iweb P).len (v, false, true) : ℝ) * t)
  rw [hlen]
  rcases le_total (2 * t) 1 with h | h
  · rw [(iweb P).loop_zero _ ⟨by linarith [ht.1], h⟩]
    change _ = iedge _ _
    simp only [iedge, ipar, ipos, if_true, Bool.false_eq_true, if_false]
    congr 2; ring
  · rw [show 2 * t = 1 + (2 * t - 1) by ring, (iweb P).loop_one _ ⟨by linarith, by linarith [ht.2]⟩,
      iweb_step]
    change _ = iedge _ _
    simp only [iedge, ipar, ipos, if_true, Bool.not_false]
    congr 2; ring

lemma cweb_mem {sg : Cross P → Bool} {y : S} (hy : y ∈ (cweb P sg).K) :
    ∃ k q, y ∈ range (P.curve ((cycK P k).lab q)) := by
  obtain ⟨d, t, -, rfl⟩ := mem_iUnion.1 hy
  obtain ⟨k, q, rfl | rfl⟩ := dart_cases' (sg := sg) d
  · rw [cweb_edge, cedge_f]; exact ⟨k, q, _, rfl⟩
  · rw [cweb_edge, cedge_o]; exact ⟨k, q, _, rfl⟩

lemma disjoint_iweb (sg : Cross P → Bool) : Disjoint (cweb P sg).K (iweb P).K :=
  disjoint_left.2 fun y hy hy' => by
    obtain ⟨k, q, h⟩ := cweb_mem hy
    obtain ⟨d, t, -, rfl⟩ := mem_iUnion.1 hy'
    exact disjoint_left.1 (iso_disjoint d.1.2 (Ne.symm (d.1.2 k q))) (iedge_mem d t) h

lemma exists_cross_of_not_iso {v : A ⊕ B} (h : ¬ Iso P v) : ∃ k q, (cycK P k).lab q = v := by
  unfold Iso at h; push Not at h; exact h

lemma fills_sum (sg : Cross P → Bool) : Fills ((cweb P sg).sum (iweb P) (disjoint_iweb sg)).K := by
  convert P.fills using 1
  rw [Web.sum_K]
  ext y
  constructor
  · rintro (h | h)
    · obtain ⟨k, q, h⟩ := cweb_mem h; exact mem_iUnion.2 ⟨_, h⟩
    · obtain ⟨d, t, -, rfl⟩ := mem_iUnion.1 h; exact mem_iUnion.2 ⟨_, iedge_mem d t⟩
  · intro h
    obtain ⟨v, x, rfl⟩ := mem_iUnion.1 h
    by_cases hv : Iso P v
    · right
      obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico (0 : ℝ) 1, (t : UnitAddCircle) = x :=
        ⟨_, NormalForm.crep_mem x, NormalForm.coe_crep x⟩
      rcases le_total (2 * t) 1 with h | h
      · have := (iweb P).mem_K (⟨v, hv⟩, false, true) (t := 2 * t) ⟨by linarith [ht.1], h⟩
        convert this using 1
        change _ = iedge _ _
        simp only [iedge, ipar, ipos, if_true, Bool.false_eq_true, if_false]
        congr 2; ring
      · have := (iweb P).mem_K (⟨v, hv⟩, true, true) (t := 2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
        convert this using 1
        change _ = iedge _ _
        simp only [iedge, ipar, ipos, if_true]
        congr 2; ring
    · obtain ⟨k, q, rfl⟩ := exists_cross_of_not_iso hv
      exact .inl (range_sub_cweb P sg k q ⟨x, rfl⟩)

/-- No curve of a filling pair is free of crossings. -/
lemma not_iso (v : A ⊕ B) : ¬ Iso P v := fun hv => by
  let sg : Cross P → Bool := fun _ => false
  let l : Dart (Cross P) ⊕ IDart P → Option (A ⊕ B) := Sum.elim (fun _ => none) fun d => some d.1.1
  have hl : ∀ d e, l d = l e := ((cweb P sg).sum (iweb P) (disjoint_iweb sg)).const_label
    (fills_sum sg) l (by
      rintro (d | d) (e | e) h
      · rfl
      · exact absurd (show cedge P sg d 0 ∈ (iweb P).K from
          (show cedge P sg d 0 = iedge e 0 from h) ▸ (iweb P).mem_K e mem01)
          (disjoint_left.1 (disjoint_iweb sg) ((cweb P sg).mem_K d mem01))
      · exact absurd (show cedge P sg e 0 ∈ (iweb P).K from
          (show iedge d 0 = cedge P sg e 0 from h) ▸ (iweb P).mem_K d mem01)
          (disjoint_left.1 (disjoint_iweb sg) ((cweb P sg).mem_K e mem01))
      · exact congrArg (fun w : {v // Iso P v} => some w.1) (iweb_vert h).1)
    (by rintro (d | d) <;> rfl)
  have hall : ∀ w, w = v := fun w => by
    by_cases hw : Iso P w
    · exact Option.some_injective _ (hl (.inr (⟨w, hw⟩, false, true)) (.inr (⟨v, hv⟩, false, true)))
    · obtain ⟨k, q, -⟩ := exists_cross_of_not_iso hw
      exact absurd (hl (.inl ((q, false), false)) (.inr (⟨v, hv⟩, false, true))) (by simp [l])
  have hK : (iweb P).K = ((cweb P sg).sum (iweb P) (disjoint_iweb sg)).K := by
    rw [Web.sum_K]
    refine (union_eq_right.2 fun y hy => ?_).symm
    obtain ⟨k, q, -⟩ := cweb_mem hy
    exact absurd (hall _) (hv k q)
  have hF : Fills (iweb P).K := hK ▸ fills_sum sg
  exact not_nullhomotopic (P.essential v) (iweb_rim ⟨v, hv⟩) ((iweb P).nullhomotopic_rim hF _)

lemma exists_cross (v : A ⊕ B) : ∃ k q, (cycK P k).lab q = v :=
  exists_cross_of_not_iso (not_iso v)

lemma fills_cweb (sg : Cross P → Bool) : Fills (cweb P sg).K := by
  convert P.fills using 1
  ext y
  constructor
  · intro h; obtain ⟨k, q, h⟩ := cweb_mem h; exact mem_iUnion.2 ⟨_, h⟩
  · intro h
    obtain ⟨v, h⟩ := mem_iUnion.1 h
    obtain ⟨k, q, rfl⟩ := exists_cross (P := P) v
    exact range_sub_cweb P sg k q h

lemma nonempty_cross : Nonempty (Cross P) := by
  by_contra h
  refine not_fills_empty S ?_
  convert fills_cweb (P := P) fun _ => false using 1
  exact (eq_empty_of_forall_notMem fun y hy => by
    obtain ⟨k, q, -⟩ := cweb_mem hy; exact h ⟨q⟩).symm

lemma connected_cross (q r : Cross P) :
    Relation.EqvGen (fun q r : Cross P => q.a = r.a ∨ q.b = r.b) q r := by
  let sg : Cross P → Bool := fun _ => false
  let R : Cross P → Cross P → Prop := fun q r => q.a = r.a ∨ q.b = r.b
  refine Quot.eq.1 ((cweb P sg).const_label (fills_cweb sg) (fun d => Quot.mk R d.1.1)
    (fun d e h => by rw [(drawn P sg).vert_iff.1 h]) (fun d => ?_) ((q, false), false)
    ((r, false), false))
  refine Quot.sound ?_
  have : (cycK P d.2).lab ((gridP P sg).fwd d.2 d.1).1 = (cycK P d.2).lab d.1.1 := by
    rw [fwd_gridP]
    exact (((cycK P d.2).sameCycle _ _).1
      ((NormalForm.lift2_sameCycle _ _ _ _).1 (.inl (NormalForm.sameCycle_apply' _ _)))).symm
  change R ((gridP P sg).fwd d.2 d.1).1 d.1.1
  generalize ((gridP P sg).fwd d.2 d.1).1 = c at this
  obtain ⟨x, _ | _⟩ := d
  · exact .inl (Sum.inl_injective this)
  · exact .inr (Sum.inr_injective this)

/-- The crossing graph of a filling pair with its signs is good. -/
lemma good_sgn : NormalForm.Good P (sgn P) where
  nonempty := nonempty_cross
  row_surj a := by
    obtain ⟨_ | _, q, h⟩ := exists_cross (P := P) (.inl a)
    · exact ⟨q, Sum.inl_injective h⟩
    · exact nomatch h
  col_surj b := by
    obtain ⟨_ | _, q, h⟩ := exists_cross (P := P) (.inr b)
    · exact nomatch h
    · exact ⟨q, Sum.inr_injective h⟩
  connected := connected_cross
  noBigon := noBigon_sgn (fills_cweb _)

end
end Fried.Invariance
