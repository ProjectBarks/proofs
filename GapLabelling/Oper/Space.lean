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

public import GapLabelling.Oper.Cells
public import GapLabelling.Oper.Operators

@[expose] public section

section
/-!
# The cut torus

`X o` is the closure of the graph of the bit map over the fundamental parallelogram.
-/

set_option linter.unusedSectionVars false

namespace GapLabelling.Oper

open MeasureTheory GapLabelling.Shared GapLabelling.Arith Filter Topology

noncomputable section

/-- Bit patterns. -/
abbrev Bits : Type := Line → Bool

variable (o : Off)

/-- The bit pattern of a point of the plane. -/
def code (p : Pl) : Bits := fun l => bit o l p

/-- The graph point over `p`. -/
def gr (p : Pl) : Pl × Bits := (p, code o p)

/-- The cut torus, as a subset of `ℝ² × {0,1}^𝓛`. -/
def hull : Set (Pl × Bits) := closure (gr o '' dom o)

/-- The cut torus. -/
def X : Type := hull o

instance : TopologicalSpace (X o) := inferInstanceAs (TopologicalSpace (hull o))
instance : MeasurableSpace (X o) := inferInstanceAs (MeasurableSpace (hull o))
instance : BorelSpace (X o) := inferInstanceAs (BorelSpace (hull o))
instance : T2Space (X o) := inferInstanceAs (T2Space (hull o))
instance : SecondCountableTopology (X o) :=
  inferInstanceAs (SecondCountableTopology (hull o))

/-- The point of `X` over `p` (reduced to the fundamental parallelogram). -/
def pt (p : Pl) : X o := ⟨gr o (red o p), subset_closure ⟨_, red_mem p, rfl⟩⟩

instance : Nonempty (X o) := ⟨pt o 0⟩

variable {o}

/-- Position of a point of `X`. -/
def pos (x : X o) : Pl := x.1.1

/-- Bits of a point of `X`. -/
def bits (x : X o) : Bits := x.1.2

@[simp] theorem pos_pt (p : Pl) : pos (pt o p) = red o p := rfl
@[simp] theorem bits_pt (p : Pl) : bits (pt o p) = code o (red o p) := rfl

theorem pos_pt_of_mem {p : Pl} (hp : p ∈ dom o) : pos (pt o p) = p := red_of_mem hp
theorem bits_pt_of_mem {p : Pl} (hp : p ∈ dom o) : bits (pt o p) = code o p := by
  rw [bits_pt, red_of_mem hp]

@[simp] theorem pt_red (p : Pl) : pt o (red o p) = pt o p := Subtype.ext (by simp [pt])
@[simp] theorem pt_add_vec (p : Pl) (m : Idx) : pt o (p + vec m) = pt o p :=
  Subtype.ext (by simp [pt])

theorem X_ext {x y : X o} (h1 : pos x = pos y) (h2 : bits x = bits y) : x = y :=
  Subtype.ext (Prod.ext h1 h2)

theorem continuous_val : Continuous fun x : X o => (x.1 : Pl × Bits) := continuous_subtype_val
theorem continuous_pos : Continuous (pos (o := o)) := continuous_val.fst
theorem continuous_bits : Continuous (bits (o := o)) := continuous_val.snd
theorem continuous_bit (l : Line) : Continuous fun x : X o => bits x l :=
  (continuous_apply l).comp continuous_bits

theorem isClopen_bit (l : Line) (b : Bool) : IsClopen {x : X o | bits x l = b} :=
  (isClopen_discrete {b}).preimage (continuous_bit l)

theorem denseRange_pt : DenseRange fun p : dom o => pt o p := by
  intro x
  have h : (x.1 : Pl × Bits) ∈ closure (gr o '' dom o) := x.2
  refine (Topology.IsInducing.subtypeVal (t := hull o)).closure_eq_preimage_closure_image
    (Set.range fun p : dom o => pt o p) ▸ closure_mono ?_ h
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨pt o p, ⟨⟨p, hp⟩, rfl⟩, by simp [pt, red_of_mem hp]⟩

/-- Closed properties pass from points of the parallelogram to all of `X`. -/
theorem X_induction {P : X o → Prop} (hP : IsClosed {x | P x})
    (h : ∀ p ∈ dom o, P (pt o p)) (x : X o) : P x :=
  denseRange_pt.induction_on x hP fun p => h p p.2

theorem X_funext {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : X o → Y}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ p ∈ dom o, f (pt o p) = g (pt o p)) :
    f = g :=
  denseRange_pt.equalizer hf hg (funext fun p => h p p.2)

theorem side_nonneg_of_bit {x : X o} {l : Line} (h : bits x l = true) :
    0 ≤ side o l (pos x) := by
  revert h
  refine X_induction (P := fun x => bits x l = true → 0 ≤ side o l (pos x)) ?_ ?_ x
  · have : {x : X o | bits x l = true → 0 ≤ side o l (pos x)} =
        {x | bits x l = false} ∪ {x | 0 ≤ side o l (pos x)} := by
      ext x; simp [imp_iff_not_or]
    rw [this]
    exact (isClopen_bit l false).isClosed.union
      (isClosed_le continuous_const ((continuous_side o l).comp continuous_pos))
  · intro p hp h
    rw [bits_pt_of_mem hp] at h; rw [pos_pt_of_mem hp]
    exact (bit_eq_true o).1 h

theorem side_nonpos_of_bit {x : X o} {l : Line} (h : bits x l = false) :
    side o l (pos x) ≤ 0 := by
  revert h
  refine X_induction (P := fun x => bits x l = false → side o l (pos x) ≤ 0) ?_ ?_ x
  · have : {x : X o | bits x l = false → side o l (pos x) ≤ 0} =
        {x | bits x l = true} ∪ {x | side o l (pos x) ≤ 0} := by
      ext x; simp [imp_iff_not_or]
    rw [this]
    exact (isClopen_bit l true).isClosed.union
      (isClosed_le ((continuous_side o l).comp continuous_pos) continuous_const)
  · intro p hp h
    rw [bits_pt_of_mem hp] at h; rw [pos_pt_of_mem hp]
    exact ((bit_eq_false o).1 h).le

theorem bit_eq_of_strict {x : X o} {l : Line} {p : Pl}
    (h : if bit o l p then 0 < side o l (pos x) else side o l (pos x) < 0) :
    bits x l = bit o l p := by
  cases hb : bit o l p <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h <;>
    cases hx : bits x l
  · rfl
  · exact absurd (side_nonneg_of_bit hx) (not_le.2 h)
  · exact absurd (side_nonpos_of_bit hx) (not_le.2 h)
  · rfl

/-! ### Compactness -/

/-- The closed parallelogram. -/
def cdom (o : Off) : Set Pl := crd o ⁻¹' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)

theorem isCompact_cdom : IsCompact (cdom o) := by
  have : cdom o = uncrd o '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    ext p
    exact ⟨fun h => ⟨_, h, uncrd_crd o p⟩, by rintro ⟨q, hq, rfl⟩; simpa [cdom] using hq⟩
  rw [this]
  exact (isCompact_Icc.prod isCompact_Icc).image (continuous_uncrd o)

theorem dom_subset_cdom : dom o ⊆ cdom o := fun p hp => by
  obtain ⟨⟨a, b⟩, c, d⟩ := mem_dom.1 hp
  exact ⟨⟨a, b.le⟩, c, d.le⟩

theorem hull_subset : hull o ⊆ cdom o ×ˢ Set.univ :=
  closure_minimal (by rintro _ ⟨p, hp, rfl⟩; exact ⟨dom_subset_cdom hp, trivial⟩)
    (isCompact_cdom.isClosed.prod isClosed_univ)

instance : CompactSpace (X o) :=
  isCompact_iff_compactSpace.1
    ((isCompact_cdom.prod isCompact_univ).of_isClosed_subset isClosed_closure hull_subset)

/-! ### Bits determine the position -/

theorem ellR_le_of_bits {x y : X o} (h : bits x = bits y) (i : Fin 9) :
    ellR i (pos x) ≤ ellR i (pos y) := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨_, ⟨a, rfl⟩, h1, h2⟩ := dense_emb.exists_between (sub_lt_sub_right hlt (o i))
  cases hb : bits y (i, a)
  · have := side_nonpos_of_bit (h ▸ hb : bits x (i, a) = false)
    simp only [side] at this; linarith
  · have := side_nonneg_of_bit hb
    simp only [side] at this; linarith

theorem bits_injective : Function.Injective (bits (o := o)) := by
  intro x y h
  refine X_ext (crd_injective o ?_) h
  have e : ∀ i, ellR i (pos x) = ellR i (pos y) := fun i =>
    le_antisymm (ellR_le_of_bits h i) (ellR_le_of_bits h.symm i)
  simp [crd, e]

instance : TotallyDisconnectedSpace (X o) :=
  ⟨isTotallyDisconnected_of_image continuous_bits.continuousOn bits_injective
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

/-! ### Cylinders -/

/-- Points agreeing with the pattern `b` on `L`. -/
def cyl (L : Finset Line) (b : Bits) : Set (X o) := {y | ∀ l ∈ L, bits y l = b l}

theorem isClopen_cyl (L : Finset Line) (b : Bits) : IsClopen (cyl (o := o) L b) := by
  have : cyl (o := o) L b = ⋂ l ∈ L, {y | bits y l = b l} := by ext; simp [cyl]
  rw [this]
  exact isClopen_biInter_finset fun l _ => isClopen_bit l _

theorem cyl_mono {L L' : Finset Line} (h : L ⊆ L') (b : Bits) :
    cyl (o := o) L' b ⊆ cyl L b := fun _ hy l hl => hy l (h hl)

theorem exists_cyl_subset {x : X o} {U : Set (X o)} (hU : U ∈ 𝓝 x) :
    ∃ L : Finset Line, cyl L (bits x) ⊆ U := by
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
  obtain ⟨L, hL⟩ := hV.isClosed_compl.isCompact.elim_directed_family_closed
    (fun L : Finset Line => cyl L (bits x)) (fun L => (isClopen_cyl L _).isClosed)
    (Set.disjoint_left.2 fun y hy hy' => hy (by
      have : y = x := bits_injective (funext fun l => Set.mem_iInter.1 hy' {l} l (by simp))
      rwa [this]))
    (fun L L' => ⟨L ∪ L', cyl_mono Finset.subset_union_left _,
      cyl_mono Finset.subset_union_right _⟩)
  exact ⟨L, fun y hy => hVU (by_contra fun h => Set.disjoint_left.1 hL h hy)⟩

theorem exists_pt_mem_cyl (x : X o) (L : Finset Line) :
    ∃ p ∈ dom o, pt o p ∈ cyl L (bits x) := by
  obtain ⟨p, hp⟩ := denseRange_pt.exists_mem_open (isClopen_cyl L (bits x)).isOpen
    ⟨x, fun _ _ => rfl⟩
  exact ⟨p, p.2, hp⟩

/-! ### Every cell has interior -/

/-- A direction in which all nine forms increase. -/
def up : Pl := (1, 1 + ∑ i : Fin 9, |emb (nrm i).1|)

theorem ellR_up_pos (i : Fin 9) : 0 < ellR i up := by
  have hs : |emb (nrm i).1| ≤ ∑ i : Fin 9, |emb (nrm i).1| :=
    Finset.single_le_sum (f := fun i : Fin 9 => |emb (nrm i).1|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  induction i using Fin.lastCases with
  | last => rw [show Fin.last 8 = (8 : Fin 9) from rfl, ellR_last]; simp [up]
  | cast i =>
    rw [ellR_castSucc]
    simp only [nrm_castSucc, emb_neg, abs_neg] at hs
    simp only [up]
    linarith [le_abs_self (emb (Shared.slope i))]

theorem side_add_smul (l : Line) (p w : Pl) (t : ℝ) :
    side o l (p + t • w) = side o l p + t * ellR l.1 w := by
  simp [side, ellR]; ring

/-- The open set of points strictly on the same side of the lines `L` as `p`. -/
def strict (o : Off) (L : Finset Line) (p : Pl) : Set Pl :=
  {q | ∀ l ∈ L, if bit o l p then 0 < side o l q else side o l q < 0}

theorem isOpen_strict (L : Finset Line) (p : Pl) : IsOpen (strict o L p) := by
  have : strict o L p = ⋂ l ∈ L,
      {q | if bit o l p then 0 < side o l q else side o l q < 0} := by ext; simp [strict]
  rw [this]
  refine isOpen_biInter_finset fun l _ => ?_
  cases bit o l p
  · simpa using isOpen_lt (continuous_side o l) continuous_const
  · simpa using isOpen_lt continuous_const (continuous_side o l)

theorem strict_nonempty (L : Finset Line) (p : Pl) : (strict o L p).Nonempty := by
  have : ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • up ∈ strict o L p := by
    simp only [strict, Set.mem_ofPred_eq, eventually_all_finset]
    intro l _
    simp only [side_add_smul]
    have hu := ellR_up_pos l.1
    by_cases h : 0 ≤ side o l p
    · simp only [(bit_eq_true o).2 h, ↓reduceIte]
      filter_upwards [self_mem_nhdsWithin] with t ht
      have : 0 < t := ht
      positivity
    · simp only [(bit_eq_false o).2 (not_le.1 h), Bool.false_eq_true, ↓reduceIte]
      have hc : Continuous fun t : ℝ => side o l p + t * ellR l.1 up := by fun_prop
      exact nhdsWithin_le_nhds (hc.continuousAt.eventually_lt continuousAt_const
        (by simpa using not_le.1 h))
  obtain ⟨t, ht⟩ := this.exists
  exact ⟨_, ht⟩

theorem bit_of_mem_strict {L : Finset Line} {p q : Pl} (hq : q ∈ strict o L p) {l : Line}
    (hl : l ∈ L) : bit o l q = bit o l p := by
  have := hq l hl
  cases hb : bit o l p <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at this
  · exact (bit_eq_false o).2 this
  · exact (bit_eq_true o).2 this.le

/-- The boundary lines of the fundamental parallelogram. -/
def edges (m : Idx) : Finset Line := Finset.univ.image (edge m)

theorem cell_eq_of_bits {m : Idx} {p q : Pl} (hp : cell o p = m)
    (h : ∀ l ∈ edges m, bit o l q = bit o l p) : cell o q = m := by
  have e : ∀ k, bit o (edge m k) q = bit o (edge m k) p := fun k =>
    h _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have := inCell_bit o m q
  have h2 := inCell_bit o m p
  simp only [inCell, e] at this h2
  rw [this, hp] at h2
  simpa using h2

/-- Every cylinder around a point of the parallelogram contains the full preimage of a
nonempty open subset of the parallelogram. -/
theorem exists_open_of_cyl {p : Pl} (hp : p ∈ dom o) (L : Finset Line) :
    ∃ V : Set Pl, IsOpen V ∧ V.Nonempty ∧ V ⊆ dom o ∧
      ∀ y : X o, pos y ∈ V → y ∈ cyl L (code o p) := by
  refine ⟨strict o (L ∪ edges 0) p, isOpen_strict _ _, strict_nonempty _ _, fun q hq => ?_,
    fun y hy l hl => bit_eq_of_strict (hy l (Finset.mem_union_left _ hl))⟩
  exact cell_eq_of_bits hp fun l hl => bit_of_mem_strict hq (Finset.mem_union_right _ hl)

theorem exists_open_subset {U : Set (X o)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ V : Set Pl, IsOpen V ∧ V.Nonempty ∧ V ⊆ dom o ∧ ∀ y : X o, pos y ∈ V → y ∈ U := by
  obtain ⟨⟨p, hp⟩, hpU⟩ := denseRange_pt.exists_mem_open hU hne
  obtain ⟨L, hL⟩ := exists_cyl_subset (hU.mem_nhds hpU)
  rw [bits_pt_of_mem hp] at hL
  obtain ⟨V, h1, h2, h3, h4⟩ := exists_open_of_cyl hp L
  exact ⟨V, h1, h2, h3, fun y hy => hL (h4 y hy)⟩

instance : PerfectSpace (X o) := by
  refine ⟨fun x _ => accPt_iff_nhds.2 fun U hU => ?_⟩
  obtain ⟨L, hL⟩ := exists_cyl_subset hU
  obtain ⟨p, hp, hpL⟩ := exists_pt_mem_cyl x L
  obtain ⟨V, hV, ⟨q, hq⟩, hVD, hVL⟩ := exists_open_of_cyl hp L
  have hpL' : ∀ l ∈ L, code o p l = bits x l := fun l hl => by
    rw [← bits_pt_of_mem hp]; exact hpL l hl
  have key : ∀ r ∈ V, pt o r ∈ U := fun r hr => hL fun l hl =>
    (hVL _ (by rwa [pos_pt_of_mem (hVD hr)]) l hl).trans (hpL' l hl)
  have hinf : (V \ {pos x}).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
    have : V = {q} := Set.Subset.antisymm (fun r hr => (hne hr).trans (hne hq).symm)
      (Set.singleton_subset_iff.2 hq)
    rw [this] at hV
    exact not_isOpen_singleton q hV
  obtain ⟨r, hr, hrx⟩ := hinf
  exact ⟨pt o r, ⟨key r hr, trivial⟩, fun e => hrx (by rw [← pos_pt_of_mem (hVD hr), e]; rfl)⟩

theorem isCantorSet : IsCantorSet (X o) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-! ### Extending functions that depend on finitely many lines -/

/-- On the fundamental parallelogram, `F` depends only on the sides of the lines in `L`. -/
def DependsOn (o : Off) {A : Type*} (L : Finset Line) (F : Pl → A) : Prop :=
  ∀ p ∈ dom o, ∀ q ∈ dom o, (∀ l ∈ L, bit o l p = bit o l q) → F p = F q

theorem DependsOn.mono {A : Type*} {L L' : Finset Line} {F : Pl → A} (h : DependsOn o L F)
    (hL : L ⊆ L') : DependsOn o L' F :=
  fun p hp q hq e => h p hp q hq fun l hl => e l (hL hl)

/-- A point of the parallelogram in the cylinder of `x`. -/
def rep (L : Finset Line) (x : X o) : Pl := (exists_pt_mem_cyl x L).choose

theorem rep_mem (L : Finset Line) (x : X o) : rep L x ∈ dom o :=
  (exists_pt_mem_cyl x L).choose_spec.1

theorem bit_rep {L : Finset Line} (x : X o) {l : Line} (hl : l ∈ L) :
    bit o l (rep L x) = bits x l := by
  have : bits (pt o (rep L x)) l = bits x l := (exists_pt_mem_cyl x L).choose_spec.2 l hl
  rwa [bits_pt_of_mem (rep_mem L x)] at this

/-- Extension of a function depending on the lines `L` to `X`. -/
def ext' {A : Type*} (L : Finset Line) (F : Pl → A) (x : X o) : A := F (rep L x)

theorem ext'_eq {A : Type*} {L : Finset Line} {F : Pl → A} (hF : DependsOn o L F) {x : X o}
    {p : Pl} (hp : p ∈ dom o) (h : ∀ l ∈ L, bit o l p = bits x l) : ext' L F x = F p :=
  hF _ (rep_mem L x) p hp fun l hl => (bit_rep x hl).trans (h l hl).symm

theorem ext'_pt {A : Type*} {L : Finset Line} {F : Pl → A} (hF : DependsOn o L F) {p : Pl}
    (hp : p ∈ dom o) : ext' L F (pt o p) = F p :=
  ext'_eq hF hp fun l _ => by rw [bits_pt_of_mem hp]; rfl

theorem isLocallyConstant_ext' {A : Type*} {L : Finset Line} {F : Pl → A}
    (hF : DependsOn o L F) : IsLocallyConstant (ext' (o := o) L F) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(isClopen_cyl L (bits x)).isOpen.mem_nhds (fun _ _ => rfl)] with y hy
  exact ext'_eq hF (rep_mem L x) fun l hl => (bit_rep x hl).trans (hy l hl).symm

/-- The continuous extension of `F` to `X`. -/
def extC {A : Type*} [TopologicalSpace A] {L : Finset Line} {F : Pl → A}
    (hF : DependsOn o L F) : C(X o, A) :=
  ⟨ext' L F, (isLocallyConstant_ext' hF).continuous⟩

theorem extC_pt {A : Type*} [TopologicalSpace A] {L : Finset Line} {F : Pl → A}
    (hF : DependsOn o L F) {p : Pl} (hp : p ∈ dom o) : extC hF (pt o p) = F p :=
  ext'_pt hF hp

/-! ### The action -/

/-- The lines deciding in which cell `p + proj g` lies. -/
def shiftLines (g : Lam) : Finset Line := (window (proj g)).biUnion fun m =>
  (edges m).image (pull g)

theorem dependsOn_shift (g : Lam) :
    DependsOn o (shiftLines g) fun p => cell o (p + proj g) := by
  intro p hp q _ h
  refine (cell_eq_of_bits (p := p + proj g) rfl fun l hl => ?_).symm
  rw [← bit_pull, ← bit_pull]
  exact (h _ (Finset.mem_biUnion.2 ⟨_, cell_add_mem_window o hp _,
    Finset.mem_image_of_mem _ hl⟩)).symm

/-- The cell of `pos x + proj g`, read off the bits of `x`. -/
def shift (g : Lam) (x : X o) : Idx := ext' (shiftLines g) (fun p => cell o (p + proj g)) x

theorem shift_pt (g : Lam) {p : Pl} (hp : p ∈ dom o) :
    shift g (pt o p) = cell o (p + proj g) := ext'_pt (dependsOn_shift g) hp

theorem isLocallyConstant_shift (g : Lam) : IsLocallyConstant (shift (o := o) g) :=
  isLocallyConstant_ext' (dependsOn_shift g)

theorem eventually_shift (g : Lam) (x : X o) : ∀ᶠ y in 𝓝 x, shift g y = shift g x :=
  (isLocallyConstant_shift g).eventually_eq x

/-- The raw action of `g ∈ Λ`. -/
def moveRaw (g : Lam) (x : X o) : Pl × Bits :=
  (pos x + proj (g - lift (shift g x)), fun l => bits x (pull (g - lift (shift g x)) l))

theorem continuous_moveRaw (g : Lam) : Continuous (moveRaw (o := o) g) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  let k := g - lift (shift g x)
  have hc : Continuous fun y : X o => ((pos y + proj k, fun l => bits y (pull k l)) :
      Pl × Bits) :=
    (continuous_pos.add continuous_const).prodMk
      (continuous_pi fun l => continuous_bit _)
  refine hc.continuousAt.congr ?_
  filter_upwards [eventually_shift g x] with y hy
  simp only [moveRaw, hy, k]

theorem moveRaw_pt (g : Lam) (p : Pl) : moveRaw g (pt o p) = gr o (red o (p + proj g)) := by
  have hp := red_mem (o := o) p
  have e : pt o p = pt o (red o p) := (pt_red p).symm
  rw [← red_red_add p, e, moveRaw, shift_pt g hp, pos_pt_of_mem hp, bits_pt_of_mem hp]
  have e2 : red o (red o p + proj g) =
      red o p + proj (g - lift (cell o (red o p + proj g))) := by
    rw [proj_sub, ← add_sub_assoc]; rfl
  rw [e2, gr]
  congr 1; funext l; simp [code]

/-- The action of `g ∈ Λ` on `X`. -/
def move (g : Lam) (x : X o) : X o :=
  ⟨moveRaw g x, X_induction (P := fun x => moveRaw g x ∈ hull o)
    (isClosed_closure.preimage (continuous_moveRaw g))
    (fun p _ => by rw [moveRaw_pt]; exact (pt o _).2) x⟩

theorem continuous_move (g : Lam) : Continuous (move (o := o) g) :=
  (continuous_moveRaw g).subtype_mk _

@[simp] theorem move_pt (g : Lam) (p : Pl) : move g (pt o p) = pt o (p + proj g) :=
  Subtype.ext (moveRaw_pt g p)

theorem move_zero (x : X o) : move 0 x = x :=
  congrFun (X_funext (continuous_move 0) continuous_id fun p _ => by simp) x

theorem move_add (g h : Lam) (x : X o) : move (g + h) x = move g (move h x) :=
  congrFun (X_funext (g := fun x => move g (move h x)) (continuous_move _)
    ((continuous_move g).comp (continuous_move h)) fun p _ => by
      simp only [move_pt, proj_add]; congr 1; abel) x

theorem pos_move (g : Lam) (x : X o) : pos (move g x) = pos x + proj (g - lift (shift g x)) :=
  rfl

instance : AddAction G (X o) where
  vadd g x := move (gLam g) x
  zero_vadd x := by change move (gLam 0) x = x; rw [gLam_zero, move_zero]
  add_vadd g h x := by
    change move (gLam (g + h)) x = move (gLam g) (move (gLam h) x); rw [gLam_add, move_add]

theorem vadd_def (g : G) (x : X o) : g +ᵥ x = move (gLam g) x := rfl

@[simp] theorem vadd_pt (g : G) (p : Pl) : g +ᵥ pt o p = pt o (p + proj (gLam g)) :=
  move_pt _ _

instance : ContinuousVAdd G (X o) :=
  ⟨continuous_prod_of_discrete_left.2 fun (g : G) =>
    (continuous_move (gLam g) : Continuous fun x : X o => g +ᵥ x)⟩

theorem isFreeAction : IsFreeAction 10 (X o) := by
  intro g x h
  have h1 := congrArg pos h
  rw [vadd_def, pos_move, add_eq_left, proj_sub, sub_eq_zero] at h1
  exact eq_zero_of_proj_gLam h1

@[simp] theorem move_lift (m : Idx) (x : X o) : move (lift m) x = x :=
  congrFun (X_funext (continuous_move (lift m)) continuous_id fun p _ => by
    rw [move_pt]; exact pt_add_vec p m) x

theorem move_eq_vadd (h : Lam) (x : X o) : move h x = gpart h +ᵥ x := by
  conv_lhs => rw [← lift_add_gLam h]
  rw [move_add, move_lift, vadd_def]

theorem isMinimalAction : IsMinimalAction 10 (X o) := by
  intro x
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨V, hV, ⟨q, hq⟩, hVD, hVU⟩ := exists_open_subset hU hne
  obtain ⟨h, hh⟩ := dense_proj.exists_mem_open
    (hV.preimage (continuous_const.add continuous_id : Continuous fun v : Pl => pos x + v))
    ⟨q - pos x, by simpa using hq⟩
  have hh' : pos x + proj h ∈ V := hh
  have hs : shift h x = 0 := by
    have hc : Continuous fun y : X o => pos y + proj h :=
      continuous_pos.add continuous_const
    obtain ⟨⟨p, hp⟩, h1, h2⟩ := denseRange_pt.exists_mem_open
      (((isLocallyConstant_shift h).isOpen_fiber (shift h x)).inter (hV.preimage hc))
      ⟨x, rfl, hh'⟩
    have h1 : shift h (pt o p) = shift h x := h1
    have h2 : pos (pt o p) + proj h ∈ V := h2
    rw [← h1, shift_pt h hp]
    rw [pos_pt_of_mem hp] at h2
    exact hVD h2
  refine ⟨gpart h +ᵥ x, hVU _ ?_, gpart h, rfl⟩
  rw [← move_eq_vadd, pos_move, hs, lift_zero, sub_zero]
  exact hh'

/-! ### The measure -/

theorem measurable_pt : Measurable (pt o) := by
  have : Measurable fun p => gr o (red o p) :=
    (measurable_red o).prodMk (measurable_pi_iff.2 fun l =>
      (measurable_bit o l).comp (measurable_red o))
  exact this.subtype_mk

variable (o) in
/-- Lebesgue measure on the cut torus. -/
def mu : Measure (X o) := (volume.restrict (dom o)).map (pt o)

theorem measurePreserving_pt : MeasurePreserving (pt o) (volume.restrict (dom o)) (mu o) :=
  ⟨measurable_pt, rfl⟩

instance : IsProbabilityMeasure (mu o) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.map _ _))

theorem measurePreserving_move (h : Lam) : MeasurePreserving (move h) (mu o) (mu o) := by
  refine ⟨(continuous_move h).measurable, ?_⟩
  rw [mu, Measure.map_map (continuous_move h).measurable measurable_pt]
  have : move h ∘ pt o = pt o ∘ fun p => red o (p + proj h) := by funext p; simp
  rw [this, ← Measure.map_map measurable_pt (measurePreserving_red_add o _).measurable,
    (measurePreserving_red_add o _).map_eq]

instance : Invariant 10 (mu o) := ⟨fun g => measurePreserving_move (gLam g)⟩

theorem integral_mu {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X o → E}
    (hF : AEStronglyMeasurable F (mu o)) :
    ∫ x, F x ∂mu o = ∫ p in dom o, F (pt o p) :=
  integral_map measurable_pt.aemeasurable hF

/-- A continuous function with values in a discrete space depends on finitely many bits. -/
theorem exists_dependsOn {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (f : C(X o, A)) : ∃ L : Finset Line, DependsOn o L fun p => f (pt o p) := by
  classical
  choose L hL using fun x : X o => exists_cyl_subset (x := x) (U := {y | f y = f x})
    (((isClopen_discrete ({f x} : Set A)).preimage f.continuous).isOpen.mem_nhds rfl)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => cyl (L x) (bits x))
    (fun x => (isClopen_cyl _ _).isOpen) fun x _ => Set.mem_iUnion.2 ⟨x, fun _ _ => rfl⟩
  refine ⟨s.biUnion L, fun p hp q hq h => ?_⟩
  obtain ⟨x, hx, hpx⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ (pt o p)))
  have hqx : pt o q ∈ cyl (L x) (bits x) := fun l hl => by
    have := hpx l hl
    rw [bits_pt_of_mem hp] at this
    rw [bits_pt_of_mem hq]
    exact (h l (Finset.mem_biUnion.2 ⟨x, hx, hl⟩)).symm.trans this
  exact (hL x hpx).trans (hL x hqx).symm

theorem exists_bound_dom : ∃ R : ℝ, ∀ p ∈ dom o, |p.1| ≤ R ∧ |p.2| ≤ R := by
  obtain ⟨R, hR⟩ := (isCompact_cdom (o := o)).isBounded.exists_norm_le
  refine ⟨R, fun p hp => ?_⟩
  have := hR p (dom_subset_cdom hp)
  exact ⟨(norm_fst_le p).trans this, (norm_snd_le p).trans this⟩

theorem frequencyModule_le_areaGroup : frequencyModule (mu o) ≤ areaGroup o := by
  classical
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨f, rfl⟩
  obtain ⟨L, hL⟩ := exists_dependsOn f
  obtain ⟨R, hR⟩ := exists_bound_dom (o := o)
  refine AddSubgroup.subset_closure ⟨(dom o).indicator fun p => f (pt o p), ⟨⟨R, ?_⟩,
    L ∪ edges 0, ?_⟩, ?_⟩
  · intro p hp
    exact hR p (Set.mem_of_indicator_ne_zero hp)
  · intro p q h
    have hb : ∀ l ∈ L ∪ edges 0, bit o l p = bit o l q := fun l hl => by
      simp [bit, h l hl]
    by_cases hp : p ∈ dom o
    · have hq : q ∈ dom o := cell_eq_of_bits hp fun l hl =>
        (hb l (Finset.mem_union_right _ hl)).symm
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hq]
      exact hL p hp q hq fun l hl => hb l (Finset.mem_union_left _ hl)
    · have hq : q ∉ dom o := fun hq => hp (cell_eq_of_bits hq fun l hl =>
        hb l (Finset.mem_union_right _ hl))
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hq]
  · have hc : Continuous fun x => (f x : ℝ) :=
      continuous_of_discreteTopology.comp f.continuous
    rw [integral_mu hc.aestronglyMeasurable, ← integral_indicator (measurableSet_dom o)]
    congr 1; funext p
    by_cases hp : p ∈ dom o <;> simp [hp]

end

end GapLabelling.Oper
end
