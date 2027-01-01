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

public import GapLabelling.Oper.Plane

@[expose] public section

section
/-!
# Unfolding the crossed product of the cut plane into blocks over `C(X) ⋊ ℤ¹⁰`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapLabelling.Oper

open MeasureTheory GapLabelling.Shared GapLabelling.Arith Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

variable (o : Off)

/-- `L²(X) ⊗ ℓ²(ℤ¹⁰)`. -/
abbrev HX : Type := Hilbert 10 (mu o)

/-- Operators on `HX`. -/
abbrev OpX : Type := Op 10 (mu o)

/-- Lebesgue measure on the parallelogram times counting measure. -/
abbrev base : Measure (Pl × G) := (volume.restrict (dom o)).prod Measure.count

/-- The parametrization of `X × ℤ¹⁰`. -/
def toX (q : Pl × G) : X o × G := (pt o q.1, q.2)

theorem mp_toX : MeasurePreserving (toX o) (base o) (productMeasure 10 (mu o)) :=
  (measurePreserving_pt (o := o)).prod (MeasurePreserving.id _)

/-- The inverse parametrization. -/
def ofX (q : X o × G) : Pl × G := (pos q.1, q.2)

theorem ae_base_mem : ∀ᵐ q ∂base o, q.1 ∈ dom o :=
  ae_of_ae_slice fun _ => ae_restrict_mem (measurableSet_dom o)

theorem ofX_toX : ∀ᵐ q ∂base o, ofX o (toX o q) = q := by
  filter_upwards [ae_base_mem o] with q hq
  simp [ofX, toX, pos_pt_of_mem hq]

theorem mp_ofX : MeasurePreserving (ofX o) (productMeasure 10 (mu o)) (base o) :=
  measurePreserving_inv (mp_toX o)
    ((continuous_pos.measurable.comp measurable_fst).prodMk measurable_snd) (ofX_toX o)

theorem toX_ofX : ∀ᵐ q ∂productMeasure 10 (mu o), toX o (ofX o q) = q := by
  rw [← (mp_toX o).map_eq, ae_map_iff (mp_toX o).measurable.aemeasurable]
  · filter_upwards [ofX_toX o] with q hq; rw [hq]
  · exact measurableSet_eq_fun ((mp_toX o).measurable.comp (mp_ofX o).measurable)
      measurable_id

variable {o}

theorem ae_sliceX {P : X o × G → Prop} (h : ∀ᵐ q ∂productMeasure 10 (mu o), P q) (g : G) :
    ∀ᵐ p ∂volume.restrict (dom o), P (pt o p, g) :=
  ae_slice (μ := volume.restrict (dom o)) (p := fun q => P (toX o q))
    ((mp_toX o).quasiMeasurePreserving.ae h) g

theorem ae_of_sliceX {P : X o × G → Prop}
    (h : ∀ g, ∀ᵐ p ∂volume.restrict (dom o), P (pt o p, g)) :
    ∀ᵐ q ∂productMeasure 10 (mu o), P q := by
  have h' : ∀ᵐ q ∂base o, P (toX o q) := ae_of_ae_slice h
  filter_upwards [(mp_ofX o).quasiMeasurePreserving.ae h', toX_ofX o] with q h1 h2
  rwa [h2] at h1

/-! ### The blocks -/

variable (o)

/-- The group coordinate attached to `(p, g)` in the block `(m, c)`. -/
def lamOf (m c : Idx) (p : Pl) (g : G) : Lam :=
  lift (m - c + cell o (p - proj (gLam g))) + gLam g

@[simp] theorem gpart_lamOf (m c : Idx) (p : Pl) (g : G) : gpart (lamOf o m c p g) = g := by
  simp [lamOf]

theorem orb_lamOf (m c : Idx) (p : Pl) (g : G) : orb o (p + vec m, lamOf o m c p g) = c := by
  have : p + vec m - proj (lamOf o m c p g) =
      p - proj (gLam g) - vec (cell o (p - proj (gLam g))) + vec c := by
    simp only [lamOf, proj_add]
    change _ - (vec _ + _) = _
    rw [vec_add, vec_sub]; abel
  simp only [orb, this, cell_add_vec, cell_sub_vec, sub_self, zero_add]

theorem lamOf_eq {m c : Idx} {p : Pl} {l : Lam} (h : orb o (p + vec m, l) = c) :
    lamOf o m c p (gpart l) = l := by
  refine lam_ext ?_ (by simp)
  rw [← h]
  have : p + vec m - proj l = p - proj (gLam (gpart l)) + vec (m - ipart l) := by
    conv_lhs => rw [← lift_add_gLam l]
    rw [proj_add, vec_sub]; unfold vec; abel
  simp only [lamOf, ipart_add, ipart_lift, ipart_gLam, add_zero, orb, this, cell_add_vec]
  abel

theorem measurable_lamOf (m c : Idx) (g : G) : Measurable fun p => lamOf o m c p g :=
  (measurable_of_countable fun d : Idx => lift (m - c + d) + gLam g).comp
    ((measurable_cell o).comp (measurable_sub_const _))

/-- The block `(m, c)`. -/
def bset (m c : Idx) : Set (Pl × Lam) := {q | cell o q.1 = m ∧ orb o q = c}

theorem measurableSet_bset (m c : Idx) : MeasurableSet (bset o m c) :=
  ((measurableSet_cell o m).preimage measurable_fst).inter (measurableSet_comp o c)

/-- The embedding of the parametrized base into the block `(m, c)`. -/
def upB (m c : Idx) (q : Pl × G) : Pl × Lam := (q.1 + vec m, lamOf o m c q.1 q.2)

theorem mp_upB (m c : Idx) :
    MeasurePreserving (upB o m c) (base o) (planeMeasure.restrict (bset o m c)) :=
  measurePreserving_piece (k := lamOf o m c) (measurableSet_tile o m)
    (measurePreserving_tile o m)
    (measurable_from_prod_countable_left fun g => measurable_lamOf o m c g)
    (measurableSet_bset o m c) (fun _ h => h.1)
    (fun p g g' h => by simpa using congrArg gpart h)
    (by
      filter_upwards [ae_restrict_mem (measurableSet_dom o)] with p hp l
      refine ⟨fun h => ⟨_, lamOf_eq o h.2⟩, ?_⟩
      rintro ⟨g, rfl⟩
      exact ⟨add_vec_mem_dom hp, orb_lamOf o m c p g⟩)
/-- The block `(m, c)` as a copy of `X × ℤ¹⁰`. -/
def piece (m c : Idx) : Piece (productMeasure 10 (mu o)) planeMeasure where
  s := bset o m c
  meas := measurableSet_bset o m c
  up := upB o m c ∘ ofX o
  down q := toX o (red o q.1, gpart q.2)
  mp_up := (mp_upB o m c).comp (mp_ofX o)
  mp_down := (mp_toX o).comp (measurePreserving_inv (ψ := fun q : Pl × Lam =>
      (red o q.1, gpart q.2)) (mp_upB o m c)
    (((measurable_red o).comp measurable_fst).prodMk
      ((measurable_of_countable gpart).comp measurable_snd))
    (by
      filter_upwards [ae_base_mem o] with q hq
      simp [upB, red_add_vec_of_mem m hq]))
  down_up := by
    filter_upwards [toX_ofX o, (mp_ofX o).quasiMeasurePreserving.ae (ae_base_mem o)]
      with q h1 h2
    simp only [Function.comp_apply, upB, gpart_lamOf, red_add_vec_of_mem m h2]
    exact h1

variable {o}

theorem up_toX (m c : Idx) {p : Pl} (hp : p ∈ dom o) (g : G) :
    (piece o m c).up (pt o p, g) = upB o m c (p, g) := by
  simp [piece, ofX, toX, pos_pt_of_mem hp]

/-- A slicewise description of `get`. -/
theorem get_slice (m c : Idx) {ξ : PH} {F : Pl × Lam → ℂ}
    (h : (ξ : Pl × Lam → ℂ) =ᵐ[planeMeasure] F) (g : G) :
    ∀ᵐ p ∂volume.restrict (dom o), (piece o m c).get ξ (pt o p, g) = F (upB o m c (p, g)) := by
  filter_upwards [ae_sliceX ((piece o m c).coeFn_get ξ) g,
    ae_sliceX (ae_pull (piece o m c).mp_up h) g, ae_restrict_mem (measurableSet_dom o)]
    with p h1 h2 hp
  rw [h1, h2, up_toX m c hp]

theorem HX_ext {ξ η : HX o} (h : ∀ g, ∀ᵐ p ∂volume.restrict (dom o),
    ξ (pt o p, g) = η (pt o p, g)) : ξ = η := Lp.ext (ae_of_sliceX h)

/-- The block `(m, l)` of `T` in the component `0`. -/
def blk0 (o : Off) (m l : Idx) (T : POp) : OpX o :=
  (piece o m 0).get ∘L T ∘L (piece o l 0).put

/-! ### Blocks of generators -/

/-- The coefficient of the block `(m, l)` of `f u_h`. -/
def coef (o : Off) (f : Pl → ℤ) (h : Lam) (m l : Idx) (p : Pl) : ℂ :=
  if cell o (p + proj (-h)) = l - m then (f (p + vec m) : ℂ) else 0

theorem dependsOn_coef {f : Pl → ℤ} (hf : IsCut o f) (h : Lam) (m l : Idx) :
    ∃ L, DependsOn o L (coef o f h m l) := by
  obtain ⟨L, hL⟩ := isCut_lines hf
  refine ⟨shiftLines (-h) ∪ L.image (pull (lift m)), fun p hp q hq e => ?_⟩
  have h1 : cell o (p + proj (-h)) = cell o (q + proj (-h)) :=
    dependsOn_shift (-h) p hp q hq fun l hl => e l (Finset.mem_union_left _ hl)
  have h2 : f (p + vec m) = f (q + vec m) := hL _ _ fun l hl => by
    have := e _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (pull (lift m)) hl))
    rwa [bit_pull, bit_pull] at this
  simp only [coef, h1, h2]

theorem pback_upB (m : Idx) (h : Lam) (p : Pl) (g : G) :
    pback h (upB o m 0 (p, g)) =
      upB o (cell o (p + proj (-h)) + m) 0 (red o (p + proj (-h)), g - gpart h) := by
  set q := pback h (upB o m 0 (p, g)) with hq
  have horb : orb o q = 0 := by rw [hq, orb_pback]; exact orb_lamOf o m 0 p g
  have h1 : q.1 = red o (p + proj (-h)) + vec (cell o (p + proj (-h)) + m) := by
    rw [vec_add, ← add_assoc, red_add_vec_cell, hq]
    simp only [pback, upB, proj_neg]; abel
  have h2 : gpart q.2 = g - gpart h := by simp [hq, pback, upB]
  refine Prod.ext h1 ?_
  change q.2 = lamOf o _ 0 _ _
  rw [← h2]
  refine (lamOf_eq o ?_).symm
  rw [← h1]; exact horb

theorem blk0_gen {f : Pl → ℤ} (hf : IsCut o f) {h : Lam} {T : POp}
    (hT : ActsW (fun q => (f q.1 : ℂ)) (pback h) T) (m l : Idx) :
    ∃ F : C(X o, ℂ), blk0 o m l T = mono (mu o) (gpart h) F ∧
      ∀ p ∈ dom o, F (pt o p) = coef o f h m l p := by
  obtain ⟨L, hL⟩ := dependsOn_coef hf h m l
  refine ⟨extC hL, ?_, fun p hp => extC_pt hL hp⟩
  ext1 ξ
  refine HX_ext fun g => ?_
  set η := (piece o l 0).put ξ
  -- values of `η` at the source points
  have hsrc : ∀ᵐ r ∂volume.restrict (dom o), ∀ d ∈ window (proj (-h)),
      η (upB o (d + m) 0 (r, g - gpart h)) =
        if d + m = l then ξ (pt o r, g - gpart h) else 0 := by
    rw [eventually_all_finset]
    intro d _
    by_cases hd : d + m = l
    · subst hd
      filter_upwards [ae_sliceX ((piece o (d + m) 0).coeFn_put_up ξ) (g - gpart h),
        ae_restrict_mem (measurableSet_dom o)] with p h1 hp
      rw [up_toX _ _ hp] at h1
      rw [ite_eq_left rfl]; exact h1
    · have := ae_sliceX (ae_pull (piece o (d + m) 0).mp_up
        ((piece o l 0).coeFn_put_of_notMem ξ)) (g - gpart h)
      filter_upwards [this, ae_restrict_mem (measurableSet_dom o)] with p h1 hp
      rw [up_toX _ _ hp] at h1
      rw [ite_eq_right hd]
      exact h1 fun hin => hd ((add_vec_mem_dom hp).symm.trans hin.1)
  have hsrc' := (measurePreserving_red_add o (proj (-h))).quasiMeasurePreserving.ae hsrc
  filter_upwards [get_slice m 0 (hT η) g, ae_sliceX (coeFn_mono (gpart h) (extC hL) ξ) g,
    hsrc', ae_restrict_mem (measurableSet_dom o)] with p h1 h2 h3 hp
  change (piece o m 0).get (T η) (pt o p, g) = _
  rw [h1, h2, extC_pt hL hp, pback_upB, h3 _ (cell_add_mem_window o hp _)]
  have hb : back (gpart h) (pt o p, g) = (pt o (red o (p + proj (-h))), g - gpart h) := by
    rw [back, ← gpart_neg, ← move_eq_vadd, move_pt, pt_red]
  rw [hb]
  simp only [coef, upB, eq_sub_iff_add_eq]
  split_ifs <;> simp

/-- `T` has finitely many nonzero blocks, all in the crossed product. -/
def FinBlk (o : Off) (T : POp) : Prop :=
  (∀ m l, blk0 o m l T ∈ crossedProduct 10 (mu o)) ∧
    ∃ F : Finset Idx, ∀ m l, m ∉ F ∨ l ∉ F → blk0 o m l T = 0

theorem finBlk_gen {f : Pl → ℤ} (hf : IsCut o f) {h : Lam} {T : POp}
    (hT : ActsW (fun q => (f q.1 : ℂ)) (pback h) T) : FinBlk o T := by
  refine ⟨fun m l => ?_, ?_⟩
  · obtain ⟨F, hF, -⟩ := blk0_gen hf hT m l
    rw [hF]; exact mono_mem _ _
  obtain ⟨⟨R, hR⟩, -⟩ := id hf
  obtain ⟨F, hF⟩ := (tiles o).fin R
  refine ⟨F ∪ F.biUnion fun m => (window (proj (-h))).image (· + m), fun m l hml => ?_⟩
  obtain ⟨C, hC, hCp⟩ := blk0_gen hf hT m l
  have : C = 0 := by
    ext x
    refine congrFun (X_funext C.continuous (0 : C(X o, ℂ)).continuous fun p hp => ?_) x
    rw [hCp p hp, coef]
    change _ = (0 : ℂ)
    split_ifs with hd
    · by_contra hne
      have hne' : f (p + vec m) ≠ 0 := by exact_mod_cast hne
      have hm : m ∈ F := by
        have := hF _ (hR _ hne').1 (hR _ hne').2
        rwa [show (tiles o).idx (p + vec m) = m from add_vec_mem_dom hp] at this
      rcases hml with hml | hml
      · exact hml (Finset.mem_union_left _ hm)
      · refine hml (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨m, hm, ?_⟩))
        exact Finset.mem_image.2 ⟨_, cell_add_mem_window o hp _, by rw [hd, sub_add_cancel]⟩
    · rfl
  rw [hC, this, mono_zero]

theorem finBlk_of_mem_span {T : POp} (hT : T ∈ Submodule.span ℂ (gens o)) : FinBlk o T := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨f, h, M, U, hf, hM, hU, rfl⟩ := hT
    exact finBlk_gen hf (actsW_gen hM hU)
  | zero =>
    have : ∀ m l, blk0 o m l 0 = 0 := fun m l => by ext1; simp [blk0]
    exact ⟨fun m l => by rw [this]; exact zero_mem _, ∅, fun m l _ => this m l⟩
  | add S T _ _ h1 h2 =>
    have : ∀ m l, blk0 o m l (S + T) = blk0 o m l S + blk0 o m l T := fun m l => by
      ext1; simp [blk0]
    obtain ⟨F, hF⟩ := h1.2
    obtain ⟨F', hF'⟩ := h2.2
    refine ⟨fun m l => by rw [this]; exact add_mem (h1.1 m l) (h2.1 m l), F ∪ F',
      fun m l hml => ?_⟩
    simp only [Finset.mem_union, not_or] at hml
    rw [this, hF m l (by tauto), hF' m l (by tauto), add_zero]
  | smul c T _ h1 =>
    have : ∀ m l, blk0 o m l (c • T) = c • blk0 o m l T := fun m l => by ext1; simp [blk0]
    obtain ⟨F, hF⟩ := h1.2
    exact ⟨fun m l => by rw [this]; exact SMulMemClass.smul_mem c (h1.1 m l), F,
      fun m l hml => by rw [this, hF m l hml]; exact smul_zero (A := OpX o) c⟩

theorem put_traceVec (m : Idx) :
    (piece o m 0).put (traceVec 10 (mu o)) = ind (tile o m) (lift m) := by
  have hadm : Adm (tile o m) := (tiles o).adm m
  have hsub : ∀ q ∈ tile o m ×ˢ {lift m}, q ∈ bset o m 0 := by
    rintro ⟨p, l⟩ ⟨hp, hl⟩
    obtain rfl : l = lift m := hl
    refine ⟨hp, ?_⟩
    change cell o (p - vec m) = 0
    exact sub_vec_mem_dom.2 hp
  have hmask : mask (bset o m 0) (measurableSet_bset o m 0) (ind (tile o m) (lift m)) =
      ind (tile o m) (lift m) := by
    apply Lp.ext
    filter_upwards [coeFn_mask (measurableSet_bset o m 0) (ind (tile o m) (lift m)),
      coeFn_ind hadm (lift m)] with q h1 h2
    rw [h1]
    by_cases hq : q ∈ bset o m 0
    · rw [Set.indicator_of_mem hq]
    · rw [Set.indicator_of_notMem hq, h2, Set.indicator_of_notMem fun h => hq (hsub q h)]
  rw [← hmask]
  refine Eq.trans ?_ ((piece o m 0).put_get _)
  congr 1
  refine (HX_ext fun g => ?_).symm
  filter_upwards [get_slice m 0 (coeFn_ind hadm (lift m)) g,
    ae_sliceX (isTraceVector_traceVec (n := 10) (μ := mu o)) g,
    ae_restrict_mem (measurableSet_dom o)] with p h1 h2 hp
  rw [h1, h2]
  by_cases hg : g = 0
  · subst hg
    have hc : cell o p = 0 := hp
    have : upB o m 0 (p, 0) ∈ tile o m ×ˢ {lift m} :=
      ⟨add_vec_mem_dom hp, by simp [upB, lamOf, hc]⟩
    simp [Set.indicator_of_mem this]
  · have : upB o m 0 (p, g) ∉ tile o m ×ˢ {lift m} := fun h => hg (by
      simpa [upB] using congrArg gpart (show lamOf o m 0 p g = lift m from h.2))
    simp [Set.indicator_of_notMem this, hg]

end

end GapLabelling.Oper
end
