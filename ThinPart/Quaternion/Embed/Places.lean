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

public import ThinPart.Quaternion.Embed.First
public import ThinPart.Quaternion.Embed.LocNorm

@[expose] public section

set_option linter.all false

/-!
# Local squares and local norms inside `Kˣ`
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GapTheory.QF.Embed

open Subgroup NumberField GapTheory.QF.Squares InfinitePlace
open GapTheory.QF.Local (emb val_emb vl Sm)

variable {K : Type} [Field K] [NumberField K]

/-! ### Generalities -/

theorem sqs_le_nrms {L : Type*} [Field L] (a : L) : sqs Lˣ ≤ nrms a := by
  rintro _ ⟨x, rfl⟩
  exact mem_nrms.2 (isNorm_sq a x)

theorem mem_iff_of_mul_mem {G : Type*} [CommGroup G] {A : Subgroup G} {x y : G}
    (h : x * y ∈ A) : x ∈ A ↔ y ∈ A :=
  ⟨fun hx => (mul_mem_cancel_left hx).1 h, fun hy => (mul_mem_cancel_right hy).1 h⟩

theorem sqs_le_of_isSquare {G : Type*} [CommGroup G] {A : Subgroup G}
    (h : ∀ g : G, g * g ∈ A) : sqs G ≤ A := by
  rintro _ ⟨g, rfl⟩
  rw [powMonoidHom_apply, sq]; exact h g

/-! ### Finite places -/

/-- The completion at `v`. -/
abbrev Kv' (v : Pl K) : Type := v.adicCompletion K

/-- The embedding `Kˣ → K_vˣ`. -/
def embU (v : Pl K) : Kˣ →* (Kv' v)ˣ := Units.map (emb v : K →* Kv' v)

/-- Local squares at `v`. -/
def lsqF (v : Pl K) : Subgroup Kˣ := (sqs (Kv' v)ˣ).comap (embU v)

/-- Local norms at `v`. -/
def lnmF (a : K) (v : Pl K) : Subgroup Kˣ := (nrms (emb v a)).comap (embU v)

theorem mem_lsqF {v : Pl K} {x : Kˣ} : x ∈ lsqF v ↔ IsSquare (emb v x) := mem_sqs_units

theorem mem_lnmF {a : K} {v : Pl K} {x : Kˣ} : x ∈ lnmF a v ↔ IsNorm (emb v a) (emb v x) :=
  mem_nrms

theorem sqs_le_lsqF (v : Pl K) : sqs Kˣ ≤ lsqF v :=
  sqs_le_of_isSquare fun g => by rw [lsqF, mem_comap, map_mul]; exact mul_self_mem_sqs _

theorem lsqF_le_lnmF (a : K) (v : Pl K) : lsqF v ≤ lnmF a v := comap_mono (sqs_le_nrms _)

theorem emb_ne_zero (v : Pl K) {x : K} (hx : x ≠ 0) : emb v x ≠ 0 := (_root_.map_ne_zero _).2 hx

theorem val_four_le (v : Pl K) (x : K) : v.valuation K (4 * x) ≤ v.valuation K x := by
  rw [map_mul]; exact mul_le_of_le_one_left' (intAt_ofNat v 4)

/-- Adapted from `GapTheory.QF.Squares.splitAt_of`. -/
theorem splitAt_of_lt {v : Pl K} {F y : K} (hF : F ≠ 0)
    (h : v.valuation K (F - y ^ 2) < v.valuation K (4 * F)) : SplitAt v F := by
  rw [sq] at h
  have hlt : v.valuation K (F - y * y) < v.valuation K F := h.trans_le (val_four_le v F)
  have he : v.valuation K (y * y) = v.valuation K F :=
    Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  refine ⟨y, fun h0 => ?_, ?_⟩
  · rw [h0, mul_zero, map_zero] at he; exact val_ne_zero v hF he.symm
  · rwa [Valuation.map_sub_swap, map_mul _ 4, he, ← map_mul]

theorem lt_of_splitAt {v : Pl K} {F : K} (h : SplitAt v F) :
    ∃ y : K, v.valuation K (F - y ^ 2) < v.valuation K (4 * F) := by
  obtain ⟨y, -, h⟩ := h
  have hlt : v.valuation K (y * y - F) < v.valuation K (y * y) := h.trans_le (val_four_le v _)
  have he : v.valuation K F = v.valuation K (y * y) :=
    Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  exact ⟨y, by rwa [sq, Valuation.map_sub_swap, map_mul _ 4, he, ← map_mul]⟩

theorem splitAt_iff {v : Pl K} {F : K} (hF : F ≠ 0) : SplitAt v F ↔ IsSquare (emb v F) := by
  rw [GapTheory.QF.Local.isSquare_iff_exists_sqrt, GapTheory.QF.Local.exists_sqrt_emb_iff v hF]
  exact ⟨lt_of_splitAt, fun ⟨_, h⟩ => splitAt_of_lt hF h⟩

theorem mem_lsqF_iff {v : Pl K} {x : Kˣ} : x ∈ lsqF v ↔ SplitAt v x := by
  rw [mem_lsqF, splitAt_iff x.ne_zero]

/-! ### Odd places -/

theorem val_four {v : Pl K} (h2 : (2 : 𝓞 K) ∉ v.asIdeal) : v.valuation K 4 = 1 := by
  have : v.valuation K 2 = 1 := (ord_eq_zero_iff v two_ne_zero).1 (ord_two h2)
  rw [show (4 : K) = 2 * 2 by norm_num, map_mul, this, mul_one]

theorem splitAt_of_sqAt {v : Pl K} (h2 : (2 : 𝓞 K) ∉ v.asIdeal) {x : K} (h : GapTheory.QF.Squares.SqAt v x) :
    SplitAt v x := by
  have hx := h.ne_zero v
  obtain ⟨c, hc, hu, ho, r, hr⟩ := h
  obtain ⟨r, rfl⟩ := red_surj v r
  have hcc := mul_ne_zero hc hc
  have hv1 : v.valuation K (x * (c * c)) = 1 := (ord_eq_zero_iff v hu).1 ho
  have hrr : IntAt v (up r * up r) := (intAt_coe v r).mul v (intAt_coe v r)
  have hlt : v.valuation K (x * (c * c) - up r * up r) < 1 := by
    rw [← res_eq_zero_iff v (IntAt.sub v hv1.le hrr), res_sub v hv1.le hrr,
      res_mul v (intAt_coe v r) (intAt_coe v r), res_coe, hr, sub_self]
  refine splitAt_of_lt (y := up r / c) hx ?_
  rw [show x - (up r / c) ^ 2 = (x * (c * c) - up r * up r) / (c * c) by field_simp,
    map_mul _ 4, val_four h2, one_mul, map_div₀,
    div_lt_iff₀ (zero_lt_iff.2 (val_ne_zero v hcc)), ← map_mul (v.valuation K) x, hv1]
  exact hlt

theorem sqAt_of_splitAt {v : Pl K} {x : K} (h : SplitAt v x) : GapTheory.QF.Squares.SqAt v x := by
  obtain ⟨r, hr, h⟩ := h
  have := sqAt_add_of_lt (sqAt_sq v hr) (y := x - r * r)
    (by rw [Valuation.map_sub_swap]; exact h.trans_le (val_four_le v _))
  rwa [add_sub_cancel] at this

theorem splitAt_iff_sqAt {v : Pl K} (h2 : (2 : 𝓞 K) ∉ v.asIdeal) {x : K} :
    SplitAt v x ↔ GapTheory.QF.Squares.SqAt v x := ⟨sqAt_of_splitAt, splitAt_of_sqAt h2⟩

theorem mem_lsqF_iff_sqAt {v : Pl K} (h2 : (2 : 𝓞 K) ∉ v.asIdeal) {x : Kˣ} :
    x ∈ lsqF v ↔ GapTheory.QF.Squares.SqAt v x := mem_lsqF_iff.trans (splitAt_iff_sqAt h2)

/-- At an inert place, norms have even valuation. -/
theorem even_ord_of_isNorm {v : Pl K} {F n : K} (hF : F ≠ 0) (he : Even (ord v F))
    (hs : ¬ GapTheory.QF.Squares.SqAt v F) (hn : n ≠ 0) (h : IsNorm F n) : Even (ord v n) := by
  obtain ⟨x, y, rfl⟩ := h
  rw [sq, sq] at hn ⊢
  have hB : Even (ord v (F * (y * y))) := by
    by_cases hy : y = 0
    · simp [hy]
    rw [ord_mul v hF (mul_ne_zero hy hy)]
    exact he.add (even_ord_sq v y)
  rcases lt_trichotomy (v.valuation K (x * x)) (v.valuation K (F * (y * y))) with hlt | heq | hlt
  · rwa [ord, Valuation.map_sub_eq_of_lt_right _ hlt]
  · by_cases heq' : v.valuation K (x * x - F * (y * y)) = v.valuation K (x * x)
    · rw [ord, heq']; exact even_ord_sq v x
    have hlt := lt_of_le_of_ne ((Valuation.map_sub _ _ _).trans (by rw [heq, max_self])) heq'
    have hx : x ≠ 0 := by rintro rfl; simp at hlt
    have hy : y ≠ 0 := by rintro rfl; simp at heq; exact hx heq
    exfalso
    apply hs
    have := sqAt_add_of_lt (sqAt_sq v (div_ne_zero hx hy)) (y := F - x / y * (x / y)) (by
      rw [show F - x / y * (x / y) = -(x * x - F * (y * y)) / (y * y) by field_simp; ring,
        show x / y * (x / y) = x * x / (y * y) by ring, map_div₀, map_div₀, Valuation.map_neg]
      exact div_lt_div_of_pos_right hlt (zero_lt_iff.2 (val_ne_zero v (mul_ne_zero hy hy))))
    rwa [add_sub_cancel] at this
  · rw [ord, Valuation.map_sub_eq_of_lt_left _ hlt]; exact even_ord_sq v x

theorem sqAt_of_isNorm {v : Pl K} {F n : K} (hF : F ≠ 0) (ho : Odd (ord v F)) (hn : n ≠ 0)
    (he : Even (ord v n)) (h : IsNorm F n) : GapTheory.QF.Squares.SqAt v n := by
  obtain ⟨x, y, rfl⟩ := h
  have : nm (⟨x, y⟩ : QF F) = x ^ 2 - F * y ^ 2 := by rw [nm]; ring
  rw [← this] at hn he ⊢
  exact sqAt_nm_of_odd hF ho hn he

/-! ### Infinite places -/

theorem re_eq {w : InfinitePlace K} (hw : w.IsReal) (x : K) :
    (w.embedding x).re = embedding_of_isReal hw x := by rw [← embedding_of_isReal_apply hw x]; rfl

theorem splitInf_iff {w : InfinitePlace K} (hw : w.IsReal) (x : K) :
    SplitInf w x ↔ 0 < embedding_of_isReal hw x := by
  rw [SplitInf, re_eq hw, or_iff_right (not_isComplex_iff_isReal.2 hw)]

theorem re_emb_ne_zero {w : InfinitePlace K} (hw : w.IsReal) {x : K} (hx : x ≠ 0) :
    embedding_of_isReal hw x ≠ 0 := (_root_.map_ne_zero _).2 hx

/-- Elements positive at `w`. -/
def lsqI (w : InfinitePlace K) : Subgroup Kˣ where
  carrier := {x | SplitInf w x}
  one_mem' := Or.inr (by simp)
  mul_mem' {x y} hx hy := by
    rcases w.isReal_or_isComplex with hw | hw
    · change SplitInf w _ at hx hy ⊢
      rw [splitInf_iff hw] at hx hy ⊢
      rw [Units.val_mul, map_mul]; exact mul_pos hx hy
    · exact Or.inl hw
  inv_mem' {x} hx := by
    rcases w.isReal_or_isComplex with hw | hw
    · change SplitInf w _ at hx ⊢
      rw [splitInf_iff hw] at hx ⊢
      rw [Units.val_inv_eq_inv_val, map_inv₀]; exact inv_pos.2 hx
    · exact Or.inl hw

theorem mem_lsqI {w : InfinitePlace K} {x : Kˣ} : x ∈ lsqI w ↔ SplitInf w x := Iff.rfl

theorem sqs_le_lsqI (w : InfinitePlace K) : sqs Kˣ ≤ lsqI w := by
  refine sqs_le_of_isSquare fun g => ?_
  rcases w.isReal_or_isComplex with hw | hw
  · rw [mem_lsqI, splitInf_iff hw, Units.val_mul, map_mul]
    exact mul_self_pos.2 (re_emb_ne_zero hw g.ne_zero)
  · exact Or.inl hw

theorem neg_of_not_splitInf {w : InfinitePlace K} (hw : w.IsReal) {x : K} (hx : x ≠ 0)
    (h : ¬ SplitInf w x) : embedding_of_isReal hw x < 0 :=
  lt_of_le_of_ne (not_lt.1 (mt (splitInf_iff hw x).2 h)) (re_emb_ne_zero hw hx)

theorem isReal_of_not_splitInf {w : InfinitePlace K} {x : K} (h : ¬ SplitInf w x) :
    w.IsReal := not_isComplex_iff_isReal.1 fun h' => h (Or.inl h')

theorem mul_mem_lsqI {w : InfinitePlace K} {x y : Kˣ} (hx : x ∉ lsqI w) (hy : y ∉ lsqI w) :
    x * y ∈ lsqI w := by
  have hw := isReal_of_not_splitInf hx
  rw [mem_lsqI, splitInf_iff hw, Units.val_mul, map_mul]
  exact mul_pos_of_neg_of_neg (neg_of_not_splitInf hw x.ne_zero hx)
    (neg_of_not_splitInf hw y.ne_zero hy)

theorem relIndex_lsqI_le (w : InfinitePlace K) (B : Subgroup Kˣ) :
    (lsqI w).relIndex B ≠ 0 ∧ (lsqI w).relIndex B ≤ 2 := by
  have : (lsqI w).relIndex B ∣ 2 := by
    rw [relIndex_dvd_two_iff]
    by_cases h : ∃ a ∈ B, a ∉ lsqI w
    · obtain ⟨a, ha, ha'⟩ := h
      exact ⟨a, ha, fun b _ => or_iff_not_imp_right.2 fun hb => mul_mem_lsqI hb ha'⟩
    · push Not at h
      exact ⟨1, one_mem _, fun b hb => Or.inr (h b hb)⟩
  exact ⟨ne_zero_of_dvd_ne_zero two_ne_zero this, Nat.le_of_dvd two_pos this⟩

open Classical in
/-- Local norms at `w`. -/
def lnmI (a : K) (w : InfinitePlace K) : Subgroup Kˣ := if SplitInf w a then ⊤ else lsqI w

theorem mem_lnmI {a : K} {w : InfinitePlace K} {x : Kˣ} :
    x ∈ lnmI a w ↔ SplitInf w a ∨ SplitInf w x := by
  unfold lnmI; split_ifs with h <;> simp [h, mem_lsqI]

theorem lsqI_le_lnmI (a : K) (w : InfinitePlace K) : lsqI w ≤ lnmI a w :=
  fun _ hx => mem_lnmI.2 (Or.inr hx)

theorem mem_lnmI_of_isNorm {a : K} (ha : a ≠ 0) {w : InfinitePlace K} {x : Kˣ}
    (h : IsNorm a x) : x ∈ lnmI a w := by
  rw [mem_lnmI]
  by_contra! H
  have hw := isReal_of_not_splitInf H.1
  have h1 := neg_of_not_splitInf hw ha H.1
  have h2 := neg_of_not_splitInf hw x.ne_zero H.2
  obtain ⟨p, q, hpq⟩ := h.map (embedding_of_isReal hw)
  nlinarith [sq_nonneg p, sq_nonneg q]

/-! ### All places -/

/-- All places of `K`. -/
abbrev Plc (K : Type) [Field K] [NumberField K] := Pl K ⊕ InfinitePlace K

def lsq : Plc K → Subgroup Kˣ
  | .inl v => lsqF v
  | .inr w => lsqI w

def lnm (a : K) : Plc K → Subgroup Kˣ
  | .inl v => lnmF a v
  | .inr w => lnmI a w

def Splits (a : K) : Plc K → Prop
  | .inl v => SplitAt v a
  | .inr w => SplitInf w a

/-- The place of an index. -/
def plc {S : Finset (Pl K)} : Idx S → Plc K := Sum.map Subtype.val id

theorem spl_iff {S : Finset (Pl K)} (a : K) (i : Idx S) : Spl a i ↔ Splits a (plc i) := by
  rcases i with i | i <;> rfl

theorem sqs_le_lsq (i : Plc K) : sqs Kˣ ≤ lsq i := by
  rcases i with i | i
  · exact sqs_le_lsqF i
  · exact sqs_le_lsqI i

theorem lsq_le_lnm (a : K) (i : Plc K) : lsq i ≤ lnm a i := by
  rcases i with i | i
  · exact lsqF_le_lnmF a i
  · exact lsqI_le_lnmI a i

theorem mem_lnm_of_isNorm {a : K} (ha : a ≠ 0) (i : Plc K) {x : Kˣ} (h : IsNorm a x) :
    x ∈ lnm a i := by
  rcases i with i | i
  · exact mem_lnmF.2 (h.map _)
  · exact mem_lnmI_of_isNorm ha h

end GapTheory.QF.Embed

end
