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

public import ThinPart.Quaternion.Embed.Second

@[expose] public section

set_option linter.all false

/-!
# The Hasse norm theorem for quadratic extensions

The map from the enlarged Selmer group to the product of local square classes on `S ∪ Inf` is
injective, and the group has `4 ^ s / 2` classes, where `s = |S| + |Inf|` and the product has
at most `4 ^ s`. Comparing the resulting bound on local norms with the first inequality shows
that every element of the group which is a local norm on `S ∪ Inf` is a global norm. For the theorem see J. S. Milne, *Class Field
Theory*, v4.03, Chapter VIII, Theorem 3.1.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

noncomputable section

namespace GapTheory.QF.Embed

open Subgroup NumberField GapTheory.QF.Squares InfinitePlace
open GapTheory.QF.Local (emb val_emb)
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {S T : Finset (Pl K)}

/-! ### The number of local square classes -/

theorem ord_emb (v : Pl K) (x : K) : GapTheory.QF.Local.ord (emb v x) = ord v x := by
  rw [GapTheory.QF.Local.ord, GapTheory.QF.Local.vl_adic, val_emb]; rfl

/-- A bound for the number of square classes at `v`. -/
def bdF (v : Pl K) : ℕ := 4 * Ideal.absNorm v.asIdeal ^ (ord v (2 : K)).toNat

theorem index_sqs_le (v : Pl K) : (sqs (Kv' v)ˣ).index ≠ 0 ∧ (sqs (Kv' v)ˣ).index ≤ bdF v := by
  have h := index_sqs (F := Kv' v)
  rwa [GapTheory.QF.Local.q_adic, e2, show (2 : Kv' v) = emb v 2 from (map_ofNat _ 2).symm,
    ord_emb] at h

theorem prod_q_le (S : Finset (Pl K)) :
    ∏ v ∈ S, Ideal.absNorm v.asIdeal ^ (ord v (2 : K)).toNat ≤ 2 ^ Module.finrank ℚ K := by
  have h2 : ((2 : ℕ) : 𝓞 K) ≠ 0 := by simp
  have hd : pp S (fun v => (ord v (2 : K)).toNat) ∣ Ideal.span {((2 : ℕ) : 𝓞 K)} := by
    rw [dvd_iff_ex (pp_ne _ _) (span_ne h2)]
    intro v
    rw [ex_pp]
    split_ifs
    · have : ord v (2 : K) = ex v (Ideal.span {((2 : ℕ) : 𝓞 K)}) := by
        rw [← ord_eq_ex v h2]; congr 1
      rw [this]; simp
    · exact Nat.zero_le _
  have := map_dvd Ideal.absNorm hd
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, pp, map_prod] at this
  simp only [map_pow] at this
  exact Nat.le_of_dvd (by positivity) this

/-- A bound for the number of square classes at a place. -/
def bd : Plc K → ℕ
  | .inl v => bdF v
  | .inr w => if w.IsReal then 2 else 1

theorem prod_bd_le (S : Finset (Pl K)) : ∏ i : Idx S, bd (plc i) ≤ 4 ^ npl S := by
  rw [Fintype.prod_sum_type]
  have h1 : ∏ v : S, bd (plc (Sum.inl v : Idx S)) ≤ 4 ^ S.card * 2 ^ Module.finrank ℚ K := by
    change ∏ v : S, bdF v.1 ≤ _
    rw [Finset.prod_coe_sort S bdF]
    simp only [bdF]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    exact Nat.mul_le_mul_left _ (prod_q_le S)
  have h2 : ∏ w : InfinitePlace K, bd (plc (Sum.inr w : Idx S)) = 2 ^ nrRealPlaces K := by
    change ∏ w : InfinitePlace K, (if w.IsReal then 2 else 1) = _
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, nrRealPlaces,
      Fintype.card_subtype]
  rw [h2]
  refine (Nat.mul_le_mul_right _ h1).trans_eq ?_
  rw [← card_add_two_mul_card_eq_rank, npl, card_eq_nrRealPlaces_add_nrComplexPlaces,
    show (4 : ℕ) = 2 ^ 2 from rfl]
  simp only [← pow_mul, ← pow_add]
  congr 1; ring

/-- The index of the local norm group. -/
def wt (a : K) (i : Plc K) : ℕ := if Splits a i then 1 else 2

theorem prod_wt (U : Finset (Pl K)) (a : K) : ∏ i : Idx U, wt a (plc i) = 2 ^ nns U a := by
  simp only [wt, ← spl_iff]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, one_mul, nns,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem relIndex_lsq_mul_wt {a : K} (ha : a ≠ 0) (i : Plc K) {B : Subgroup Kˣ}
    (hB : B ≤ lnm a i) : (lsq i).relIndex B * wt a i ≤ bd i := by
  rcases i with v | w
  · obtain ⟨h0, hle⟩ := index_sqs_le v
    have hm := relIndex_mul_index (sqs_le_nrms (emb v a))
    have hne := left_ne_zero_of_mul (hm ▸ h0 : _ ≠ 0)
    have h1 : (lsqF v).relIndex B ≤ (sqs (Kv' v)ˣ).relIndex (nrms (emb v a)) := by
      rw [lsqF, relIndex_comap]
      exact relIndex_le_of_le_right (map_le_iff_le_comap.2 hB) hne
    have h2 : wt a (.inl v) ≤ (nrms (emb v a)).index := by
      unfold wt
      split_ifs with h
      · exact Nat.pos_of_ne_zero (right_ne_zero_of_mul (hm ▸ h0 : _ ≠ 0))
      · exact (index_nrms (mt (splitAt_iff ha).2 h)).ge
    exact (Nat.mul_le_mul h1 h2).trans (hm ▸ hle)
  · change (lsqI w).relIndex B * _ ≤ if w.IsReal then 2 else 1
    have hB' : B ≤ lnmI a w := hB
    unfold wt
    by_cases hs : SplitInf w a
    · rw [ite_eq_left (show Splits a (.inr w) from hs), mul_one]
      split_ifs with hw
      · exact (relIndex_lsqI_le w B).2
      · exact (relIndex_eq_one.2 fun x _ => Or.inl (not_isReal_iff_isComplex.1 hw)).le
    · rw [ite_eq_right (show ¬ Splits a (.inr w) from hs),
        ite_eq_left (isReal_of_not_splitInf hs),
        relIndex_eq_one.2 fun x hx => (mem_lnmI.1 (hB' hx)).resolve_left hs]

/-! ### The Hasse norm theorem -/

theorem Aux.nns_union {a : Kˣ} (hT : Aux S T a) : nns (S ∪ T) a = nns S a := by
  have : (T.filter fun v => ¬ SplitAt v (a : K)) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun v hv h => h (mem_lsqF_iff.1 (hT.spl v hv))
  rw [nns_eq, nns_eq, Finset.filter_union, this, Finset.union_empty]

theorem Aux.mem_gn {a b : Kˣ} [Fact (¬ IsSquare (a : K))] (hS : Base S) (hT : Aux S T a)
    (hcard : T.card + 1 = npl S) (ha : a ∈ sel S) (hb : b ∈ sel (S ∪ T))
    (hloc : ∀ i : Idx S, b ∈ lnm (a : K) (plc i)) : b ∈ gn (a : K) (S ∪ T) := by
  have hU : Base (S ∪ T) := hS.mono Finset.subset_union_left
  set G := sel (S ∪ T)
  set N : Subgroup Kˣ := (⨅ i : Idx S, lnm (a : K) (plc i)) ⊓ G
  set Q : Subgroup Kˣ := (⨅ i : Idx S, lsq (plc i)) ⊓ N
  have hNG : N ≤ G := inf_le_right
  have hQN : Q ≤ N := inf_le_right
  have hQ : Q ≤ sqs Kˣ := fun x hx => hT.inj hS (hNG (hQN hx))
    (fun v hv => mem_iInf.1 hx.1 (.inl ⟨v, hv⟩)) (fun w => mem_iInf.1 hx.1 (.inr w))
  have hsqQ : sqs Kˣ ≤ Q := le_inf (le_iInf fun i => sqs_le_lsq _)
    (le_inf (le_iInf fun i => (sqs_le_lsq _).trans (lsq_le_lnm _ _)) (sqs_le_sel _))
  have hQeq : Q = sqs Kˣ := le_antisymm hQ hsqQ
  have hdisj : Disjoint S T := Finset.disjoint_right.2 hT.out
  have hG : (sqs Kˣ).relIndex G * 2 = 4 ^ npl S := by
    rw [relIndex_sel hU.gen, ← pow_succ, show 4 = 2 ^ 2 from rfl, ← pow_mul]
    congr 1
    have : npl (S ∪ T) = npl S + T.card := by
      rw [npl, npl, Finset.card_union_of_disjoint hdisj]; omega
    omega
  have hm := relIndex_mul_relIndex _ _ _ (hQeq ▸ hQN) hNG
  have hne : (sqs Kˣ).relIndex G ≠ 0 := relIndex_sel_ne hU.gen
  rw [← hm] at hne hG
  -- upper bound for the number of classes of local norms
  have h1 : (sqs Kˣ).relIndex N * 2 ^ nns S a ≤ 4 ^ npl S := by
    rw [← hQeq, inf_relIndex_right, ← prod_wt]
    refine (Nat.mul_le_mul_right _ (relIndex_iInf_le _)).trans ?_
    rw [← Finset.prod_mul_distrib]
    exact (Finset.prod_le_prod fun i _ => relIndex_lsq_mul_wt a.ne_zero (plc i)
      (inf_le_left.trans (iInf_le _ i))).trans (prod_bd_le S)
  have h2 : 2 ^ nns S a ≤ 2 * N.relIndex G := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero (left_ne_zero_of_mul hne))
    calc _ ≤ 4 ^ npl S := h1
      _ = _ := hG.symm
      _ = _ := by ring
  have h3 := first_ineq (a : K) hU (inB_iff.2 (sel_mono Finset.subset_union_left ha))
  rw [hT.nns_union] at h3
  have hgn : gn (a : K) (S ∪ T) ≤ N := le_inf
    (le_iInf fun i x hx => mem_lnm_of_isNorm a.ne_zero _ (isNorm_of_mem_gn hx))
    (gn_le_sel _ hU (inB_iff.2 (sel_mono Finset.subset_union_left ha)))
  have hm2 := relIndex_mul_relIndex _ _ _ hgn hNG
  have hpos := Nat.pos_of_ne_zero (right_ne_zero_of_mul hne)
  have hne2 : (gn (a : K) (S ∪ T)).relIndex N ≠ 0 :=
    relIndex_ne_zero_of_le_left (sqs_le_gn _ _) (left_ne_zero_of_mul hne)
  have hone : (gn (a : K) (S ∪ T)).relIndex N = 1 := by
    rw [← hm2] at h3
    by_contra hc
    have : 2 ≤ (gn (a : K) (S ∪ T)).relIndex N := by omega
    nlinarith
  exact relIndex_eq_one.1 hone ⟨mem_iInf.2 hloc, hb⟩

theorem exists_base (U : Finset (Pl K)) : ∃ S : Finset (Pl K), U ⊆ S ∧ Base S := by
  obtain ⟨T, -, hT⟩ := exists_genCl (K := K) ∅
  refine ⟨U ∪ T ∪ (finite_mem (a := (2 : 𝓞 K)) two_ne_zero).toFinset, ?_, ?_, ?_⟩
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  · exact hT.mono (Finset.subset_union_right.trans Finset.subset_union_left)
  · intro v hv h
    exact hv (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 h))

/-- **The Hasse norm theorem** for quadratic extensions of number fields. -/
theorem isNorm_of_forall_lnm {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ i : Plc K, Units.mk0 b hb ∈ lnm a i) : IsNorm a b := by
  by_cases hsq : IsSquare a
  · exact isNorm_of_isSquare ha hsq b
  have : Fact (¬ IsSquare a) := ⟨hsq⟩
  have : Fact (¬ IsSquare ((Units.mk0 a ha : Kˣ) : K)) := ⟨hsq⟩
  obtain ⟨S, hU, hS⟩ := exists_base ((finite_ord_ne_zero a).toFinset ∪
    (finite_ord_ne_zero b).toFinset)
  have hmem : ∀ x : K, (∀ v, ord v x ≠ 0 → v ∈ S) → ∀ v ∉ S, Even (ord v x) := fun x hx v hv => by
    by_contra H
    exact hv (hx v fun h0 => H (by rw [h0]; exact ⟨0, rfl⟩))
  have haS : Units.mk0 a ha ∈ sel S := hmem a fun v hv =>
    hU (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hv))
  have hbS : Units.mk0 b hb ∈ sel S := hmem b fun v hv =>
    hU (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hv))
  obtain ⟨T, hT, hcard⟩ := exists_aux hS haS (mt mem_sqs_units.1 hsq)
  exact isNorm_of_mem_gn (hT.mem_gn hS hcard haS (sel_mono Finset.subset_union_left hbS)
    fun i => h _)

end GapTheory.QF.Embed

end
