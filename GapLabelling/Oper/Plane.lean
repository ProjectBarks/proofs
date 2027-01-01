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

public import GapLabelling.Oper.Space
public import GapLabelling.Oper.Embed
public import GapLabelling.Oper.Frame

@[expose] public section

section
/-!
# The crossed product of the cut plane: generators, symmetries and the trace
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapLabelling.Oper

open MeasureTheory GapLabelling.Shared GapLabelling.Arith Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

/-! ### Cut functions -/

section Cut

variable {o : Off} {A : Type} [Zero A] {f : Pl → A}

theorem bit_iff {l : Line} {p q : Pl} :
    bit o l p = bit o l q ↔ (0 ≤ side o l p ↔ 0 ≤ side o l q) := by simp [bit]

theorem isCut_lines (hf : IsCut o f) :
    ∃ L : Finset Line, ∀ p q, (∀ l ∈ L, bit o l p = bit o l q) → f p = f q := by
  obtain ⟨_, L, hL⟩ := hf
  exact ⟨L, fun p q h => hL p q fun l hl => bit_iff.1 (h l hl)⟩

/-- The pattern of bits of `p` on `L`. -/
def pat (o : Off) (L : Finset Line) (p : Pl) : L → Bool := fun l => bit o l p

theorem measurable_pat (L : Finset Line) : Measurable (pat o L) :=
  measurable_pi_iff.2 fun l => measurable_bit o l

theorem factors_pat {B : Type*} [Nonempty B] {L : Finset Line} {F : Pl → B}
    (hL : ∀ p q, (∀ l ∈ L, bit o l p = bit o l q) → F p = F q) :
    ∃ G : (L → Bool) → B, ∀ p, F p = G (pat o L p) := by
  refine ⟨Function.extend (pat o L) F fun _ => Classical.arbitrary B, fun p => ?_⟩
  refine (Function.FactorsThrough.extend_apply ?_ _ p).symm
  exact fun p q h => hL p q fun l hl => congrFun h ⟨l, hl⟩

theorem isCut_measurable [MeasurableSpace A] (hf : IsCut o f) : Measurable f := by
  obtain ⟨L, hL⟩ := isCut_lines hf
  obtain ⟨G, hG⟩ := factors_pat hL
  rw [show f = G ∘ pat o L from funext hG]
  exact (measurable_of_finite G).comp (measurable_pat L)

theorem isCut_finite_range (hf : IsCut o f) : (Set.range f).Finite := by
  obtain ⟨L, hL⟩ := isCut_lines hf
  obtain ⟨G, hG⟩ := factors_pat hL
  exact (Set.finite_range G).subset (by rintro _ ⟨p, rfl⟩; exact ⟨_, (hG p).symm⟩)

theorem integrable_cut {f : Pl → ℤ} (hf : IsCut o f) : Integrable fun p => (f p : ℂ) := by
  obtain ⟨C, hC⟩ := ((isCut_finite_range hf).image fun k : ℤ => ‖(k : ℂ)‖).bddAbove
  obtain ⟨⟨R, hR⟩, -⟩ := id hf
  let K : Set Pl := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  have hK : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hfin : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have hm : Measurable fun p => (f p : ℂ) :=
    (measurable_of_countable fun k : ℤ => (k : ℂ)).comp (isCut_measurable hf)
  have h1 : IntegrableOn (fun p => (f p : ℂ)) K :=
    Integrable.of_bound hm.aestronglyMeasurable C (.of_forall fun p => hC ⟨_, ⟨p, rfl⟩, rfl⟩)
  refine (integrableOn_iff_integrable_of_support_subset fun p hp => ?_).1 h1
  have := hR p (by simpa using hp)
  exact ⟨abs_le.1 this.1, abs_le.1 this.2⟩

end Cut

/-! ### Generators -/

instance : SFinite planeMeasure :=
  inferInstanceAs (SFinite ((volume : Measure Pl).prod (Measure.count : Measure Lam)))

theorem planeMeasure_eq : planeMeasure = (volume : Measure Pl).prod Measure.count := rfl

/-- `(q, λ) ↦ (q - π λ', λ - λ')`. -/
def pback (h : Lam) (q : Pl × Lam) : Pl × Lam := (q.1 - proj h, q.2 - h)

theorem mp_pback (h : Lam) : MeasurePreserving (pback h) planeMeasure planeMeasure :=
  (measurePreserving_sub_right volume (proj h)).prod
    (measurePreserving_count_equiv (Equiv.subRight h))

/-- `T` acts as `(T ξ)(q) = c(q) ξ(φ q)`. -/
def ActsW {α : Type*} [MeasurableSpace α] {ν : Measure α} (c : α → ℂ) (φ : α → α)
    (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) : Prop :=
  ∀ ξ : Lp ℂ 2 ν, (T ξ : α → ℂ) =ᵐ[ν] fun q => c q * ξ (φ q)

theorem actsW_gen {f : Pl → ℂ} {h : Lam} {M U : POp} (hM : IsPMul f M) (hU : IsPTrans h U) :
    ActsW (fun q => f q.1) (pback h) (M * U) := fun ξ => by
  filter_upwards [hM (U ξ), hU ξ] with q h1 h2
  rw [mul_ap, h1, h2]; rfl

/-- The generators of `planeAlgebra`. -/
def gens (o : Off) : Set POp := {T | ∃ (f : Pl → ℤ) (h : Lam) (M U : POp),
    IsCut o f ∧ IsPMul (fun p => (f p : ℂ)) M ∧ IsPTrans h U ∧ T = M * U}

theorem planeAlgebra_eq (o : Off) :
    planeAlgebra o = closure (Submodule.span ℂ (gens o) : Set POp) := rfl

/-- Induction principle for `planeAlgebra`. -/
theorem plane_induction {o : Off} {P : POp → Prop} (hP : IsClosed {T | P T})
    (gen : ∀ (f : Pl → ℤ) (h : Lam) (T : POp), IsCut o f →
      ActsW (fun q => (f q.1 : ℂ)) (pback h) T → P T)
    (zero : P 0) (add : ∀ S T, P S → P T → P (S + T)) (smul : ∀ (c : ℂ) T, P T → P (c • T))
    {T : POp} (hT : T ∈ planeAlgebra o) : P T := by
  refine closure_minimal (t := {T | P T}) (fun T hT => ?_) hP hT
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨f, h, M, U, hf, hM, hU, rfl⟩ := hT
    exact gen f h _ hf (actsW_gen hM hU)
  | zero => exact zero
  | add S T _ _ h1 h2 => exact add S T h1 h2
  | smul c T _ h1 => exact smul c T h1

theorem commute_of_mem {o : Off} {R T : POp}
    (gen : ∀ (f : Pl → ℤ) (h : Lam) (T : POp), IsCut o f →
      ActsW (fun q => (f q.1 : ℂ)) (pback h) T → R * T = T * R)
    (hT : T ∈ planeAlgebra o) : R * T = T * R :=
  plane_induction (P := fun T => R * T = T * R) (isClosed_eq (by fun_prop) (by fun_prop)) gen
    (by simp) (fun S T h1 h2 => by rw [mul_add, add_mul, h1, h2])
    (fun c T h => by rw [mul_smul_comm, smul_mul_assoc, h]) hT

/-! ### Right translations and orbit components -/

/-- Right translation in the group coordinate. -/
def rtr (l : Lam) : POp :=
  compOp ((MeasurePreserving.id volume).prod (measurePreserving_count_equiv (Equiv.addRight l)))

theorem mp_rtr (l : Lam) :
    MeasurePreserving (fun q : Pl × Lam => (q.1, q.2 + l)) planeMeasure planeMeasure :=
  (MeasurePreserving.id volume).prod (measurePreserving_count_equiv (Equiv.addRight l))

theorem coeFn_rtr (l : Lam) (ξ : PH) :
    (rtr l ξ : Pl × Lam → ℂ) =ᵐ[planeMeasure] fun q => ξ (q.1, q.2 + l) :=
  actsComp_compOp (mp_rtr l) ξ

theorem rtr_comm {o : Off} {T : POp} (hT : T ∈ planeAlgebra o) (l : Lam) :
    rtr l * T = T * rtr l := by
  refine commute_of_mem (fun f h T _ hT => ?_) hT
  ext1 ξ; apply Lp.ext
  filter_upwards [coeFn_rtr l (T ξ), (mp_rtr l).quasiMeasurePreserving.ae (hT ξ),
    hT (rtr l ξ), (mp_pback h).quasiMeasurePreserving.ae (coeFn_rtr l ξ)] with q h1 h2 h3 h4
  rw [mul_ap, mul_ap, h1, h2, h3, h4]
  simp only [pback, sub_add_eq_add_sub]

theorem rtr_add (l l' : Lam) : rtr (l + l') = rtr l * rtr l' := by
  ext1 ξ; apply Lp.ext
  filter_upwards [coeFn_rtr (l + l') ξ, coeFn_rtr l (rtr l' ξ),
    (mp_rtr l).quasiMeasurePreserving.ae (coeFn_rtr l' ξ)] with q h1 h2 h3
  rw [mul_ap, h1, h2, h3, add_assoc]

theorem rtr_zero : rtr 0 = 1 := by
  ext1 ξ; apply Lp.ext
  filter_upwards [coeFn_rtr 0 ξ] with q h1
  change rtr 0 ξ q = ξ q
  simpa using h1

theorem star_rtr (l : Lam) : star (rtr l) = rtr (-l) := by
  let e : Pl × Lam ≃ᵐ Pl × Lam :=
    { toFun := fun q => (q.1, q.2 + l)
      invFun := fun q => (q.1, q.2 + -l)
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      measurable_toFun := (mp_rtr l).measurable
      measurable_invFun := (mp_rtr (-l)).measurable }
  exact ActsComp.star (e := e) (coeFn_rtr (-l)) (coeFn_rtr l) (mp_rtr l)

variable (o : Off)

/-- The index of the orbit component: the cell of `q - π λ`. -/
def orb (q : Pl × Lam) : Idx := cell o (q.1 - proj q.2)

@[simp] theorem orb_pback (h : Lam) (q : Pl × Lam) : orb o (pback h q) = orb o q := by
  simp only [orb, pback, proj_sub]; congr 1; abel

theorem orb_add (q : Pl × Lam) (m : Idx) : orb o (q.1, q.2 + lift m) = orb o q - m := by
  simp only [orb, proj_add]
  rw [← cell_sub_vec]; congr 1; unfold vec; abel

theorem measurable_orb : Measurable (orb o) :=
  measurable_from_prod_countable_left fun l =>
    (measurable_cell o).comp (measurable_sub_const (proj l))

/-- The orbit component `c`. -/
def comp (c : Idx) : Set (Pl × Lam) := {q | orb o q = c}

theorem measurableSet_comp (c : Idx) : MeasurableSet (comp o c) :=
  measurable_orb o (measurableSet_singleton c)

/-- The projection onto the orbit component `c`. -/
def cmask (c : Idx) : POp := mask (comp o c) (measurableSet_comp o c)

theorem cmask_comm {T : POp} (hT : T ∈ planeAlgebra o) (c : Idx) :
    cmask o c * T = T * cmask o c := by
  refine commute_of_mem (fun f h T _ hT => ?_) hT
  ext1 ξ; apply Lp.ext
  have hs := measurableSet_comp o c
  filter_upwards [coeFn_mask hs (T ξ), hT ξ, hT (cmask o c ξ),
    (mp_pback h).quasiMeasurePreserving.ae (coeFn_mask hs ξ)] with q h1 h2 h3 h4
  change cmask o c (T ξ) q = T (cmask o c ξ) q
  unfold cmask at *
  rw [h1, h3, h4]
  by_cases hq : orb o q = c <;> simp [Set.indicator, comp, hq, h2]
/-! ### Local traces -/

/-- Measurable sets of finite area. -/
def Adm (S : Set Pl) : Prop := MeasurableSet S ∧ volume S ≠ ∞

theorem planeMeasure_slice (S : Set Pl) (l : Lam) :
    planeMeasure (S ×ˢ {l}) = volume S := by
  rw [planeMeasure_eq, Measure.prod_prod, Measure.count_singleton, mul_one]

open Classical in
/-- The indicator of `S × {l}` in `PH`. -/
def ind (S : Set Pl) (l : Lam) : PH :=
  if h : Adm S then indVec (S ×ˢ {l}) (h.1.prod (measurableSet_singleton l))
    (by rw [planeMeasure_slice]; exact h.2) else 0

theorem coeFn_ind {S : Set Pl} (h : Adm S) (l : Lam) :
    (ind S l : Pl × Lam → ℂ) =ᵐ[planeMeasure] (S ×ˢ {l}).indicator fun _ => 1 := by
  rw [ind, dite_eq_left h]; exact coeFn_indVec _ _ _

theorem inner_ind {S : Set Pl} (h : Adm S) (l : Lam) (η : PH) :
    ⟪ind S l, η⟫_ℂ = ∫ p in S, η (p, l) := by
  rw [ind, dite_eq_left h, inner_indVec_left]
  exact setIntegral_prod_count S l _

/-- The local trace of `T` over `S`. -/
def val (T : POp) (S : Set Pl) (l : Lam) : ℂ := ⟪ind S l, T (ind S l)⟫_ℂ

theorem continuous_val' (S : Set Pl) (l : Lam) : Continuous fun T => val T S l := by
  unfold val; fun_prop

theorem rtr_ind {S : Set Pl} (h : Adm S) (l l' : Lam) : rtr l' (ind S (l + l')) = ind S l := by
  apply Lp.ext
  filter_upwards [coeFn_rtr l' (ind S (l + l')),
    (mp_rtr l').quasiMeasurePreserving.ae (coeFn_ind h (l + l')), coeFn_ind h l]
    with q h1 h2 h3
  rw [h1, h2, h3]
  by_cases hq : q.1 ∈ S ∧ q.2 = l <;> simp [Set.indicator, hq]

theorem val_indep {T : POp} (hT : T ∈ planeAlgebra o) {S : Set Pl} (h : Adm S) (l : Lam) :
    val T S l = val T S 0 := by
  have e : rtr l (ind S l) = ind S 0 := by simpa using rtr_ind h 0 l
  rw [val, val, ← e, ← mul_ap, ← rtr_comm hT, mul_ap, ← inner_star_right (rtr l), star_rtr,
    ← mul_ap,
    ← rtr_add, neg_add_cancel, rtr_zero]
  rfl

open Classical in
theorem val_gen {f : Pl → ℤ} {h : Lam} {T : POp}
    (hT : ActsW (fun q => (f q.1 : ℂ)) (pback h) T) {S : Set Pl} (hS : Adm S) :
    val T S 0 = if h = 0 then ∫ p in S, (f p : ℂ) else 0 := by
  rw [val, inner_ind hS]
  have hae : ∀ᵐ p ∂(volume : Measure Pl), T (ind S 0) (p, 0) =
      (f p : ℂ) * (S ×ˢ {(0 : Lam)}).indicator (fun _ => 1) (pback h (p, 0)) := by
    refine ae_slice (μ := volume) (p := fun q => T (ind S 0) q =
      (f q.1 : ℂ) * (S ×ˢ {(0 : Lam)}).indicator (fun _ => 1) (pback h q)) ?_ 0
    filter_upwards [hT (ind S 0),
      (mp_pback h).quasiMeasurePreserving.ae (coeFn_ind hS 0)] with q h1 h2
    rw [h1, h2]
  split_ifs with hh
  · subst hh
    refine setIntegral_congr_ae hS.1 ?_
    filter_upwards [hae] with p hp hpS
    simp [hp, pback, hpS]
  · refine (setIntegral_eq_zero_of_ae_eq_zero ?_)
    filter_upwards [hae] with p hp _
    simp [hp, pback, hh]

theorem val_union {T : POp} (hT : T ∈ planeAlgebra o) {S S' : Set Pl} (hS : Adm S)
    (hS' : Adm S') (hd : Disjoint S S') : val T (S ∪ S') 0 = val T S 0 + val T S' 0 := by
  have hU : Adm (S ∪ S') := ⟨hS.1.union hS'.1, (measure_union_lt_top hS.2.lt_top
    hS'.2.lt_top).ne⟩
  have := continuous_val' S 0
  have := continuous_val' S' 0
  have := continuous_val' (S ∪ S') 0
  refine plane_induction (P := fun T => val T (S ∪ S') 0 = val T S 0 + val T S' 0)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun f h T hf hT => ?_) (by simp [val])
    (fun A B h1 h2 => ?_) (fun c A h1 => ?_) hT
  · simp only [val_gen hT hS, val_gen hT hS', val_gen hT hU]
    split_ifs
    · exact setIntegral_union hd hS'.1 (integrable_cut hf).integrableOn
        (integrable_cut hf).integrableOn
    · simp
  · simp only [val, add_apply, inner_add_right] at *; rw [h1, h2]; ring
  · simp only [val, smul_apply, inner_smul_right] at *; rw [h1]; ring

theorem val_empty (T : POp) : val T ∅ 0 = 0 := by
  rw [val, inner_ind ⟨MeasurableSet.empty, by simp⟩]; simp

theorem Adm.biUnion {κ : Type*} (s : Finset κ) {A : κ → Set Pl} (h : ∀ i ∈ s, Adm (A i)) :
    Adm (⋃ i ∈ s, A i) :=
  ⟨Finset.measurableSet_biUnion s fun i hi => (h i hi).1,
    (measure_biUnion_lt_top s.finite_toSet fun i hi => (h i hi).2.lt_top).ne⟩

theorem val_biUnion {T : POp} (hT : T ∈ planeAlgebra o) {κ : Type*} (s : Finset κ)
    {A : κ → Set Pl} (h : ∀ i ∈ s, Adm (A i)) (hd : (s : Set κ).PairwiseDisjoint A) :
    val T (⋃ i ∈ s, A i) 0 = ∑ i ∈ s, val T (A i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [val_empty]
  | insert i s hi ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at hd
    have h' : ∀ j ∈ s, Adm (A j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi, val_union o hT
      (h i (Finset.mem_insert_self _ _)) (Adm.biUnion s h'), ih h' hd.1]
    exact Set.disjoint_iUnion₂_right.2 fun j hj => hd.2 j hj fun e => hi (e ▸ hj)

/-! ### Changing the tiling -/

/-- A locally finite partition of the plane into admissible pieces. -/
structure Tiling where
  /-- The index of the piece containing a point. -/
  idx : Pl → Idx
  meas : Measurable idx
  /-- Every bounded set meets finitely many pieces. -/
  fin : ∀ R : ℝ, ∃ F : Finset Idx, ∀ p : Pl, |p.1| ≤ R → |p.2| ≤ R → idx p ∈ F
  /-- Every piece is bounded. -/
  bdd : ∀ m, ∃ R : ℝ, ∀ p, idx p = m → |p.1| ≤ R ∧ |p.2| ≤ R

namespace Tiling

variable (A B : Tiling)

/-- The piece `m`. -/
def piece (m : Idx) : Set Pl := {p | A.idx p = m}

theorem adm (m : Idx) : Adm (A.piece m) := by
  refine ⟨A.meas (measurableSet_singleton m), ?_⟩
  obtain ⟨R, hR⟩ := A.bdd m
  refine ne_top_of_le_ne_top (b := volume (Set.Icc (-R) R ×ˢ Set.Icc (-R) R))
    (isCompact_Icc.prod isCompact_Icc).measure_ne_top (measure_mono fun p hp => ?_)
  exact ⟨abs_le.1 (hR p hp).1, abs_le.1 (hR p hp).2⟩

theorem hasSum_split {T : POp} (hT : T ∈ planeAlgebra o) (m : Idx) :
    HasSum (fun l => (val T (A.piece m ∩ B.piece l) 0).re) (val T (A.piece m) 0).re := by
  obtain ⟨R, hR⟩ := A.bdd m
  obtain ⟨F, hF⟩ := B.fin R
  have hout : ∀ l ∉ F, A.piece m ∩ B.piece l = ∅ := fun l hl =>
    Set.eq_empty_of_forall_notMem fun p hp => hl (by
      have : B.idx p = l := hp.2
      exact this ▸ hF p (hR p hp.1).1 (hR p hp.1).2)
  have hin : A.piece m = ⋃ l ∈ F, A.piece m ∩ B.piece l := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    exact ⟨fun hp => ⟨_, hF p (hR p hp).1 (hR p hp).2, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
  have hadm : ∀ l ∈ F, Adm (A.piece m ∩ B.piece l) := fun l _ =>
    ⟨(A.adm m).1.inter (B.adm l).1, measure_ne_top_of_subset Set.inter_subset_left (A.adm m).2⟩
  rw [hin, val_biUnion o hT F hadm fun l _ l' _ hne =>
    Set.disjoint_left.2 fun p h1 h2 => hne (h1.2.symm.trans h2.2), ← hin, Complex.re_sum]
  exact hasSum_sum_of_ne_finset_zero fun l hl => by rw [hout l hl, val_empty]; rfl

/-- The trace of a positive element does not depend on the tiling. -/
theorem transfer {T : POp} (hT : T ∈ planeAlgebra o) (hpos : ∀ S, 0 ≤ (val T S 0).re)
    {r : ℝ} (h : HasSum (fun m => (val T (A.piece m) 0).re) r) :
    HasSum (fun l => (val T (B.piece l) 0).re) r := by
  let w : Idx × Idx → ℝ := fun x => (val T (A.piece x.1 ∩ B.piece x.2) 0).re
  have hw : 0 ≤ w := fun x => hpos _
  have h1 : ∀ m, HasSum (fun l => w (m, l)) (val T (A.piece m) 0).re := A.hasSum_split o B hT
  have hs : Summable w := (summable_prod_of_nonneg hw).2 ⟨fun m => (h1 m).summable, by
    simpa only [fun m => (h1 m).tsum_eq] using h.summable⟩
  have hr : ∑' x, w x = r := (hs.hasSum.prod_fiberwise h1).unique h
  rw [← hr]
  refine ((Equiv.prodComm Idx Idx).hasSum_iff.2 hs.hasSum).prod_fiberwise fun l => ?_
  convert B.hasSum_split o A hT l using 2 with m
  simp [w, Set.inter_comm]

end Tiling

theorem exists_floor_window (R a : ℝ) :
    ∃ F : Finset ℤ, ∀ x : ℝ, |x - a| ≤ R → ⌊x⌋ ∈ F :=
  ⟨Finset.Icc ⌊a - R⌋ ⌊a + R⌋, fun x hx => Finset.mem_Icc.2
    ⟨Int.floor_le_floor (by linarith [(abs_le.1 hx).1]),
      Int.floor_le_floor (by linarith [(abs_le.1 hx).2])⟩⟩

/-- The tiling by unit squares. -/
def squares : Tiling where
  idx p := (⌊p.1⌋, ⌊p.2⌋)
  meas := by fun_prop
  fin R := by
    obtain ⟨F, hF⟩ := exists_floor_window R 0
    exact ⟨F ×ˢ F, fun p h1 h2 => Finset.mem_product.2 ⟨hF _ (by simpa), hF _ (by simpa)⟩⟩
  bdd m := ⟨|(m.1 : ℝ)| + |(m.2 : ℝ)| + 1, fun p hp => by
    subst hp
    have a1 := Int.floor_le p.1
    have a2 := Int.lt_floor_add_one p.1
    have a3 := Int.floor_le p.2
    have a4 := Int.lt_floor_add_one p.2
    have := abs_nonneg (⌊p.1⌋ : ℝ)
    have := abs_nonneg (⌊p.2⌋ : ℝ)
    simp only
    constructor <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (⌊p.1⌋ : ℝ), neg_abs_le (⌊p.1⌋ : ℝ), le_abs_self (⌊p.2⌋ : ℝ),
        neg_abs_le (⌊p.2⌋ : ℝ)]⟩

/-- The tiling by parallelograms. -/
def tiles : Tiling where
  idx := cell o
  meas := measurable_cell o
  fin R := by
    obtain ⟨F, hF⟩ := exists_floor_window R (-o 8)
    obtain ⟨F', hF'⟩ := exists_floor_window (R + |t0| * R) (-o 0)
    refine ⟨F ×ˢ F', fun p h1 h2 => Finset.mem_product.2 ⟨hF _ ?_, hF' _ ?_⟩⟩
    · simpa [crd, ellR_last] using h1
    · have : (crd o p).2 - -o 0 = p.2 - t0 * p.1 := by simp [crd, ellR_zero]
      rw [this]
      refine (abs_sub _ _).trans (add_le_add h2 ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  bdd m := by
    obtain ⟨R, hR⟩ := exists_bound_dom (o := o)
    refine ⟨R + |(vec m).1| + |(vec m).2|, fun p hp => ?_⟩
    obtain ⟨h1, h2⟩ := hR _ (sub_vec_mem_dom.2 hp)
    have e1 := abs_add_le (p.1 - (vec m).1) (vec m).1
    have e2 := abs_add_le (p.2 - (vec m).2) (vec m).2
    simp only [sub_add_cancel, Prod.fst_sub, Prod.snd_sub] at *
    constructor <;> linarith [abs_nonneg (vec m).1, abs_nonneg (vec m).2]

theorem hasSum_tiles {T : POp} (hT : T ∈ planeAlgebra o) (hpos : ∀ S, 0 ≤ (val T S 0).re)
    {r : ℝ} (h : HasPTrace T r) : HasSum (fun m => (val T (tile o m) (lift m)).re) r := by
  obtain ⟨ξ, hξ, hs⟩ := h
  have e : ∀ m, ξ m = ind (squares.piece m) 0 := fun m => by
    apply Lp.ext
    filter_upwards [hξ m, coeFn_ind (squares.adm m) 0] with q h1 h2
    rw [h1, h2]
    by_cases hq : q.2 = 0 ∧ (⌊q.1.1⌋, ⌊q.1.2⌋) = m
    · have hm : q ∈ squares.piece m ×ˢ {(0 : Lam)} := ⟨hq.2, hq.1⟩
      rw [ite_eq_left hq, Set.indicator_of_mem hm]
    · have hm : q ∉ squares.piece m ×ˢ {(0 : Lam)} := fun h => hq ⟨h.2, h.1⟩
      rw [ite_eq_right hq, Set.indicator_of_notMem hm]
  simp only [e] at hs
  have := squares.transfer o (tiles o) hT hpos hs
  convert this using 3 with m
  exact val_indep o hT ((tiles o).adm m) _

end

end GapLabelling.Oper
end
