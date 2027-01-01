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

public import GapLabelling.Arith.Basic

@[expose] public section

section
/-!
# Splitting `Λ = ℤ² ⊕ ℤ¹⁰` and the fundamental parallelogram

The plane is tiled by the parallelograms `{i ≤ ℓ₈ - o₈ < i+1, j ≤ ℓ₀ - o₀ < j+1}`.
-/

set_option linter.unusedSectionVars false

namespace GapLabelling.Oper

open MeasureTheory GapLabelling.Shared GapLabelling.Arith

noncomputable section

/-- Index of a parallelogram. -/
abbrev Idx : Type := ℤ × ℤ

/-- The acting group `ℤ¹⁰`. -/
abbrev G : Type := Lattice 10

/-- The integer `k` in `𝒪`. -/
def oint (k : ℤ) : Ord := ![k, 0, 0, 0, 0, 0]

@[simp] theorem emb_oint (k : ℤ) : emb (oint k) = k := emb_int k

@[simp] theorem oint_zero : oint 0 = 0 := emb_injective (by simp)

/-- The slope of the family `0`. -/
def t0 : ℝ := emb (slope 0)

theorem ellR_zero (p : Pl) : ellR 0 p = p.2 - t0 * p.1 := ellR_castSucc 0 p

/-- The complement of `ℤ¹⁰` in `Λ`, adapted to the families `8` and `0`. -/
def lift (m : Idx) : Lam := (oint m.1, ![m.2, 0, 0, m.1, m.1, 0])

theorem emb_lift_snd (m : Idx) : emb (lift m).2 = m.2 + m.1 * t0 := by
  simp [lift, t0, Shared.slope, emb]; ring

@[simp] theorem ell_lift_last (m : Idx) : ell 8 (lift m) = oint m.1 := by simp [ell, lift]
@[simp] theorem ell_lift_zero (m : Idx) : ell 0 (lift m) = oint m.2 := by
  apply emb_injective
  rw [← ellR_proj, ellR_zero]
  change emb (lift m).2 - t0 * emb (oint m.1) = _
  rw [emb_lift_snd, emb_oint, emb_oint]; ring

theorem lift_add (m m' : Idx) : lift (m + m') = lift m + lift m' := by
  ext i <;> fin_cases i <;> simp [lift, oint]

@[simp] theorem lift_zero : lift 0 = 0 := by
  ext i <;> fin_cases i <;> simp [lift, oint]

theorem lift_neg (m : Idx) : lift (-m) = -lift m := by
  rw [eq_neg_iff_add_eq_zero, ← lift_add, neg_add_cancel, lift_zero]

theorem lift_sub (m m' : Idx) : lift (m - m') = lift m - lift m' := by
  rw [sub_eq_add_neg, lift_add, lift_neg, ← sub_eq_add_neg]

/-- The translation of the plane by the cell `m`. -/
def vec (m : Idx) : Pl := proj (lift m)

theorem vec_fst (m : Idx) : (vec m).1 = m.1 := by simp [vec, proj, lift]
theorem vec_snd (m : Idx) : (vec m).2 = m.2 + m.1 * t0 := emb_lift_snd m
@[simp] theorem ellR_vec_last (m : Idx) : ellR 8 (vec m) = m.1 := by simp [vec]
@[simp] theorem ellR_vec_zero (m : Idx) : ellR 0 (vec m) = m.2 := by simp [vec]
@[simp] theorem vec_add (m m' : Idx) : vec (m + m') = vec m + vec m' := by simp [vec, lift_add]
@[simp] theorem vec_sub (m m' : Idx) : vec (m - m') = vec m - vec m' := by simp [vec, lift_sub]
@[simp] theorem vec_neg (m : Idx) : vec (-m) = -vec m := by simp [vec, lift_neg]
@[simp] theorem vec_zero : vec 0 = 0 := by simp [vec]

/-- The embedding `ℤ¹⁰ → Λ`. -/
def gLam (g : G) : Lam :=
  (![0, g 0, g 1, g 2, g 3, g 4], ![0, g 5, g 6, g 7, g 8, g 9])

/-- The `ℤ¹⁰` component of an element of `Λ`. -/
def gpart (h : Lam) : G :=
  ![h.1 1, h.1 2, h.1 3, h.1 4, h.1 5, h.2 1, h.2 2, h.2 3 - h.1 0, h.2 4 - h.1 0,
    h.2 5]

/-- The `ℤ²` component of an element of `Λ`. -/
def ipart (h : Lam) : Idx := (h.1 0, h.2 0)

theorem lift_apply (m : Idx) :
    lift m = (![m.1, 0, 0, 0, 0, 0], ![m.2, 0, 0, m.1, m.1, 0]) := rfl

@[simp] theorem gpart_gLam (g : G) : gpart (gLam g) = g := by
  funext i; fin_cases i <;> simp [gpart, gLam]

@[simp] theorem ipart_gLam (g : G) : ipart (gLam g) = 0 := rfl

@[simp] theorem gpart_lift (m : Idx) : gpart (lift m) = 0 := by
  rw [lift_apply]; funext i; fin_cases i <;> simp [gpart]

@[simp] theorem ipart_lift (m : Idx) : ipart (lift m) = m := by
  rw [lift_apply]; rfl

@[simp] theorem gpart_add (h h' : Lam) : gpart (h + h') = gpart h + gpart h' := by
  funext i; fin_cases i <;> simp [gpart] <;> ring

@[simp] theorem gpart_sub (h h' : Lam) : gpart (h - h') = gpart h - gpart h' := by
  funext i; fin_cases i <;> simp [gpart] <;> ring

@[simp] theorem gpart_neg (h : Lam) : gpart (-h) = -gpart h := by
  funext i; fin_cases i <;> simp [gpart] <;> ring

@[simp] theorem gpart_zero : gpart 0 = 0 := by
  funext i; fin_cases i <;> simp [gpart]

@[simp] theorem ipart_add (h h' : Lam) : ipart (h + h') = ipart h + ipart h' := rfl
@[simp] theorem ipart_sub (h h' : Lam) : ipart (h - h') = ipart h - ipart h' := rfl
@[simp] theorem ipart_neg (h : Lam) : ipart (-h) = -ipart h := rfl
@[simp] theorem ipart_zero : ipart 0 = 0 := rfl

@[simp] theorem gLam_add (g g' : G) : gLam (g + g') = gLam g + gLam g' := by
  ext i <;> fin_cases i <;> simp [gLam]

@[simp] theorem gLam_sub (g g' : G) : gLam (g - g') = gLam g - gLam g' := by
  ext i <;> fin_cases i <;> simp [gLam]

@[simp] theorem gLam_neg (g : G) : gLam (-g) = -gLam g := by
  ext i <;> fin_cases i <;> simp [gLam]

@[simp] theorem gLam_zero : gLam 0 = 0 := by
  ext i <;> fin_cases i <;> simp [gLam]

theorem lift_add_gLam (h : Lam) : lift (ipart h) + gLam (gpart h) = h := by
  rw [lift_apply]; ext i <;> fin_cases i <;> simp [ipart, gLam, gpart]

theorem lam_ext {h h' : Lam} (h1 : ipart h = ipart h') (h2 : gpart h = gpart h') : h = h' := by
  rw [← lift_add_gLam h, h1, h2, lift_add_gLam]

theorem gLam_injective : Function.Injective gLam := fun g g' h => by
  simpa using congrArg gpart h

theorem eq_zero_of_proj_gLam {g : G} {m : Idx} (h : proj (gLam g) = vec m) : g = 0 := by
  simpa using congrArg gpart (proj_injective h)

/-! ### Cells -/

variable (o : Off)

/-- Coordinates adapted to the tiling. -/
def crd (p : Pl) : Pl := (ellR 8 p - o 8, ellR 0 p - o 0)

/-- The inverse of `crd`. -/
def uncrd (q : Pl) : Pl := (q.1 + o 8, q.2 + o 0 + t0 * (q.1 + o 8))

@[simp] theorem crd_uncrd (q : Pl) : crd o (uncrd o q) = q := by
  ext <;> simp [crd, uncrd, ellR_last, ellR_zero]

@[simp] theorem uncrd_crd (p : Pl) : uncrd o (crd o p) = p := by
  ext <;> simp [crd, uncrd, ellR_last, ellR_zero]

theorem continuous_crd : Continuous (crd o) :=
  ((continuous_ellR 8).sub continuous_const).prodMk ((continuous_ellR 0).sub continuous_const)

theorem continuous_uncrd : Continuous (uncrd o) := by unfold uncrd; fun_prop

theorem crd_injective : Function.Injective (crd o) :=
  Function.LeftInverse.injective (uncrd_crd o)

@[simp] theorem crd_add_vec (p : Pl) (m : Idx) : crd o (p + vec m) = crd o p + ((m.1 : ℝ), (m.2 : ℝ)) := by
  ext <;> simp [crd, ellR_add] <;> ring

@[simp] theorem crd_sub_vec (p : Pl) (m : Idx) : crd o (p - vec m) = crd o p - ((m.1 : ℝ), (m.2 : ℝ)) := by
  ext <;> simp [crd, ellR_sub] <;> ring

theorem crd_add (p q : Pl) : crd o (p + q) = crd o p + (ellR 8 q, ellR 0 q) := by
  ext <;> simp [crd, ellR_add] <;> ring

theorem crd_sub (p q : Pl) : crd o (p - q) = crd o p - (ellR 8 q, ellR 0 q) := by
  ext <;> simp [crd, ellR_sub] <;> ring

/-- The index of the parallelogram containing `p`. -/
def cell (p : Pl) : Idx := (⌊(crd o p).1⌋, ⌊(crd o p).2⌋)

/-- The fundamental parallelogram. -/
def dom : Set Pl := {p | cell o p = 0}

/-- The representative of `p` in the fundamental parallelogram. -/
def red (p : Pl) : Pl := p - vec (cell o p)

variable {o}

theorem cell_eq_iff {p : Pl} {m : Idx} : cell o p = m ↔
    ((m.1 : ℝ) ≤ (crd o p).1 ∧ (crd o p).1 < m.1 + 1) ∧
      ((m.2 : ℝ) ≤ (crd o p).2 ∧ (crd o p).2 < m.2 + 1) := by
  rw [cell, Prod.ext_iff, Int.floor_eq_iff, Int.floor_eq_iff]

theorem mem_dom {p : Pl} : p ∈ dom o ↔
    (0 ≤ (crd o p).1 ∧ (crd o p).1 < 1) ∧ (0 ≤ (crd o p).2 ∧ (crd o p).2 < 1) := by
  simp [dom, cell_eq_iff]

@[simp] theorem cell_add_vec (p : Pl) (m : Idx) : cell o (p + vec m) = cell o p + m := by
  ext <;> simp [cell]

@[simp] theorem cell_sub_vec (p : Pl) (m : Idx) : cell o (p - vec m) = cell o p - m := by
  ext <;> simp [cell]

theorem red_mem (p : Pl) : red o p ∈ dom o := by simp [dom, red]

theorem red_of_mem {p : Pl} (hp : p ∈ dom o) : red o p = p := by
  have : cell o p = 0 := hp
  simp [red, this]

@[simp] theorem red_add_vec (p : Pl) (m : Idx) : red o (p + vec m) = red o p := by
  simp only [red, cell_add_vec, vec_add]; abel

@[simp] theorem red_sub_vec (p : Pl) (m : Idx) : red o (p - vec m) = red o p := by
  simp only [red, cell_sub_vec, vec_sub]; abel

@[simp] theorem red_red_add (p q : Pl) : red o (red o p + q) = red o (p + q) := by
  rw [show red o p + q = p + q - vec (cell o p) by rw [red]; abel, red_sub_vec]

@[simp] theorem red_red (p : Pl) : red o (red o p) = red o p := red_of_mem (red_mem p)

theorem red_add_vec_cell (p : Pl) : red o p + vec (cell o p) = p := by simp [red]

theorem sub_vec_mem_dom {p : Pl} {m : Idx} : p - vec m ∈ dom o ↔ cell o p = m := by
  simp [dom, sub_eq_zero]

theorem add_vec_mem_dom {p : Pl} {m : Idx} (hp : p ∈ dom o) : cell o (p + vec m) = m := by
  have : cell o p = 0 := hp
  simp [this]

theorem red_add_vec_of_mem {p : Pl} (m : Idx) (hp : p ∈ dom o) : red o (p + vec m) = p := by
  rw [red_add_vec, red_of_mem hp]

variable (o)

theorem measurable_cell : Measurable (cell o) := by
  have := (continuous_crd o).measurable
  unfold cell; fun_prop

theorem measurable_red : Measurable (red o) :=
  measurable_id.sub ((measurable_of_countable vec).comp (measurable_cell o))

theorem measurableSet_cell (m : Idx) : MeasurableSet {p | cell o p = m} :=
  measurable_cell o (measurableSet_singleton m)

theorem measurableSet_dom : MeasurableSet (dom o) := measurableSet_cell o 0

/-! ### Lines bounding cells -/

/-- The line `l` moved by `-g`, so that `side (pull g l) p = side l (p + proj g)`. -/
def pull (g : Lam) (l : Line) : Line := (l.1, l.2 - ell l.1 g)

@[simp] theorem side_pull (g : Lam) (l : Line) (p : Pl) :
    side o (pull g l) p = side o l (p + proj g) := by
  simp [side, pull, ellR_add]; ring

/-- Whether `p` lies on the upper side of `l`. -/
def bit (l : Line) (p : Pl) : Bool := decide (0 ≤ side o l p)

@[simp] theorem bit_eq_true {l : Line} {p : Pl} : bit o l p = true ↔ 0 ≤ side o l p := by
  simp [bit]

@[simp] theorem bit_eq_false {l : Line} {p : Pl} : bit o l p = false ↔ side o l p < 0 := by
  simp [bit]

@[simp] theorem bit_pull (g : Lam) (l : Line) (p : Pl) :
    bit o (pull g l) p = bit o l (p + proj g) := by simp [bit]

theorem continuous_side (l : Line) : Continuous (side o l) :=
  (continuous_ellR l.1).sub continuous_const

theorem measurable_bit (l : Line) : Measurable (bit o l) := by
  refine measurable_to_bool ?_
  have : bit o l ⁻¹' {true} = {p | 0 ≤ side o l p} := by ext p; simp
  rw [this]
  exact measurableSet_le measurable_const (continuous_side o l).measurable

/-- The four lines bounding the cell `m`. -/
def edge (m : Idx) : Fin 4 → Line :=
  ![(8, oint m.1), (8, oint (m.1 + 1)), (0, oint m.2), (0, oint (m.2 + 1))]

/-- The pattern of bits characterizing the cell. -/
def edgePat : Fin 4 → Bool := ![true, false, true, false]

/-- Whether a bit pattern lies in the cell `m`. -/
def inCell (m : Idx) (b : Line → Bool) : Bool :=
  b (edge m 0) && !b (edge m 1) && b (edge m 2) && !b (edge m 3)

theorem side_oint_last (k : ℤ) (p : Pl) : side o (8, oint k) p = (crd o p).1 - k := by
  simp [side, crd]; ring

theorem side_oint_zero (k : ℤ) (p : Pl) : side o (0, oint k) p = (crd o p).2 - k := by
  simp [side, crd]; ring

theorem inCell_bit (m : Idx) (p : Pl) :
    inCell m (fun l => bit o l p) = decide (cell o p = m) := by
  rw [Bool.eq_iff_iff]
  simp only [inCell, edge, Bool.and_eq_true, Bool.not_eq_true', bit_eq_true, bit_eq_false,
    decide_eq_true_eq, cell_eq_iff, Matrix.cons_val, side_oint_last, side_oint_zero]
  push_cast
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> linarith

/-! ### A finite window of cells met by a translate -/

/-- The cells that `dom + v` can meet. -/
def window (v : Pl) : Finset Idx :=
  Finset.Icc ⌊ellR 8 v⌋ (⌊ellR 8 v⌋ + 1) ×ˢ Finset.Icc ⌊ellR 0 v⌋ (⌊ellR 0 v⌋ + 1)

theorem floor_add_mem {a : ℝ} (b : ℝ) (ha : 0 ≤ a ∧ a < 1) :
    ⌊a + b⌋ ∈ Finset.Icc ⌊b⌋ (⌊b⌋ + 1) := by
  rw [Finset.mem_Icc]
  constructor
  · exact Int.floor_le_floor (by linarith)
  · rw [← Int.floor_add_one]
    exact Int.floor_le_floor (by linarith)

theorem cell_add_mem_window {p : Pl} (hp : p ∈ dom o) (v : Pl) :
    cell o (p + v) ∈ window v := by
  rw [mem_dom] at hp
  rw [cell, crd_add, window, Finset.mem_product]
  exact ⟨floor_add_mem _ hp.1, floor_add_mem _ hp.2⟩

/-! ### Measure theory of the tiling -/

theorem measurePreserving_crd : MeasurePreserving (crd o) volume volume := by
  have h := (measurePreserving_sub_right (volume : Measure ℝ) (o 8)).skew_product
    (μc := volume) (μd := volume) (g := fun x y => y + (-(t0 * x) - o 0)) (by fun_prop)
    (Filter.Eventually.of_forall fun x => (measurePreserving_add_right _ _).map_eq)
  have e : crd o = fun p : Pl => (p.1 - o 8, p.2 + (-(t0 * p.1) - o 0)) := by
    funext p; ext <;> simp [crd, ellR_last, ellR_zero]; ring
  rw [e, Measure.volume_eq_prod]
  exact h

theorem volume_dom : volume (dom o) = 1 := by
  have : dom o = crd o ⁻¹' (Set.Ico 0 1 ×ˢ Set.Ico 0 1) := by
    ext p; simp [mem_dom]
  rw [this, (measurePreserving_crd o).measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod]
  simp

instance : IsProbabilityMeasure (volume.restrict (dom o)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_dom]⟩

/-- The parallelogram with index `m`. -/
def tile (m : Idx) : Set Pl := {p | cell o p = m}

theorem measurableSet_tile (m : Idx) : MeasurableSet (tile o m) := measurableSet_cell o m

theorem tile_eq_preimage (m : Idx) : tile o m = (fun p => p - vec m) ⁻¹' dom o := by
  ext p; simp [tile, sub_vec_mem_dom]

theorem measurePreserving_tile (m : Idx) :
    MeasurePreserving (fun p => p + vec m) (volume.restrict (dom o))
      (volume.restrict (tile o m)) := by
  have h := (measurePreserving_add_right (volume : Measure Pl) (vec m)).restrict_preimage
    (measurableSet_tile o m)
  have e : (fun p => p + vec m) ⁻¹' tile o m = dom o := by ext p; simp [tile, dom]
  rwa [e] at h

theorem volume_tile (m : Idx) : volume (tile o m) = 1 := by
  rw [tile_eq_preimage, (measurePreserving_sub_right _ _).measure_preimage
    (measurableSet_dom o).nullMeasurableSet, volume_dom]

/-- Translation by `v` followed by reduction preserves Lebesgue measure on `dom`. -/
theorem measurePreserving_red_add (v : Pl) :
    MeasurePreserving (fun p => red o (p + v)) (volume.restrict (dom o))
      (volume.restrict (dom o)) := by
  have hm : Measurable fun p => red o (p + v) :=
    (measurable_red o).comp (measurable_add_const v)
  refine ⟨hm, ?_⟩
  ext A hA
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), Measure.restrict_apply hA]
  -- pieces
  let B : Idx → Set Pl := fun m => (fun p => p + (v - vec m)) ⁻¹' (A ∩ dom o) ∩ dom o
  let C : Idx → Set Pl := fun m => (fun p => p - (v - vec m)) ⁻¹' dom o ∩ (A ∩ dom o)
  have hB : (fun p => red o (p + v)) ⁻¹' A ∩ dom o = ⋃ m, B m := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, B]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨cell o (p + v), ⟨?_, ?_⟩, h2⟩ <;> rw [← add_sub_assoc]
      exacts [h1, red_mem _]
    · rintro ⟨m, ⟨h1, h3⟩, h2⟩
      rw [← add_sub_assoc] at h1 h3
      refine ⟨?_, h2⟩
      rwa [red, sub_vec_mem_dom.1 h3]
  have hC : A ∩ dom o = ⋃ m, C m := by
    ext p
    simp only [Set.mem_iUnion, C, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨fun h => ⟨-cell o (p - v), ?_, h⟩, fun ⟨_, _, h⟩ => h⟩
    have : p - (v - vec (-cell o (p - v))) = p - v - vec (cell o (p - v)) := by
      rw [vec_neg]; abel
    rw [this, sub_vec_mem_dom]
  have hAD := hA.inter (measurableSet_dom o)
  rw [hB, hC, measure_iUnion, measure_iUnion]
  · congr 1; funext m
    rw [← (measurePreserving_add_right (volume : Measure Pl) (v - vec m)).measure_preimage
      (s := C m)]
    · congr 1; ext p; simp only [B, C, Set.mem_inter_iff, Set.mem_preimage, add_sub_cancel_right]
      tauto
    · exact (((measurableSet_dom o).preimage (measurable_sub_const _)).inter hAD).nullMeasurableSet
  · intro m m' hne
    refine Set.disjoint_left.2 fun p h1 h2 => hne ?_
    have key : ∀ m, p ∈ C m → cell o (p - v) = -m := by
      intro m hm
      have : p - (v - vec m) ∈ dom o := hm.1
      rw [show p - (v - vec m) = p - v - vec (-m) by rw [vec_neg]; abel] at this
      exact sub_vec_mem_dom.1 this
    exact neg_injective ((key m h1).symm.trans (key m' h2))
  · exact fun m => ((measurableSet_dom o).preimage (measurable_sub_const _)).inter hAD
  · intro m m' hne
    refine Set.disjoint_left.2 fun p h1 h2 => hne ?_
    have key : ∀ m, p ∈ B m → cell o (p + v) = m := by
      intro m hm
      have : p + (v - vec m) ∈ dom o := hm.1.2
      rw [← add_sub_assoc] at this
      exact sub_vec_mem_dom.1 this
    exact (key m h1).symm.trans (key m' h2)
  · exact fun m => (hAD.preimage (measurable_add_const _)).inter (measurableSet_dom o)

end

end GapLabelling.Oper
end
