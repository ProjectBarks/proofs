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

public import GapLabelling.Arith.Sweep
public import GapLabelling.Arith.Basic

@[expose] public section

section
/-!
# Areas of cut functions as a flow on the arrangement

For a simple arrangement, the integral of a cut function is `∑ l m, n l m * pot o l (meet o l m)`
for an antisymmetric integer flow `n` on lines with vanishing row sums.
-/

open MeasureTheory Set GapLabelling.Shared

namespace GapLabelling.Arith

noncomputable section

/-- The level of a line. -/
def lev (o : Off) (l : Line) : ℝ := o l.1 + emb l.2

/-- Determinant of the normals of two families. -/
def ndet (i j : Fin 9) : ℝ := emb (nrm i).1 * emb (nrm j).2 - emb (nrm i).2 * emb (nrm j).1

/-- The intersection point of two lines. -/
def meet (o : Off) (l m : Line) : Pl :=
  ((lev o l * emb (nrm m.1).2 - emb (nrm l.1).2 * lev o m) / ndet l.1 m.1,
   (emb (nrm l.1).1 * lev o m - lev o l * emb (nrm m.1).1) / ndet l.1 m.1)

/-- The base point of a line: on the `y`-axis, or on the `x`-axis for vertical lines. -/
def base (o : Off) (l : Line) : Pl := if l.1 = 8 then (lev o l, 0) else (0, lev o l)

/-- The potential of a point along a line. -/
def pot (o : Off) (l : Line) (v : Pl) : ℝ := ((base o l).1 * v.2 - (base o l).2 * v.1) / 2

/-- No point lies on three lines. -/
def Simple (o : Off) : Prop :=
  ∀ l m k : Line, l.1 ≠ m.1 → k ≠ l → k ≠ m → side o k (meet o l m) ≠ 0

theorem fin9_cases (i : Fin 9) : (∃ j : Fin 8, i = j.castSucc) ∨ i = 8 :=
  Fin.lastCases (Or.inr rfl) (fun j => Or.inl ⟨j, rfl⟩) i

theorem castSucc_ne_eight (j : Fin 8) : j.castSucc ≠ 8 := Fin.castSucc_ne_last j

theorem side_eq (o : Off) (l : Line) (p : Pl) :
    side o l p = emb (nrm l.1).1 * p.1 + emb (nrm l.1).2 * p.2 - lev o l := rfl

theorem ndet_ne_zero {i j : Fin 9} (h : i ≠ j) : ndet i j ≠ 0 := by
  have hs : ∀ a b : Fin 8, a ≠ b → slope a ≠ slope b := by decide +kernel
  rcases fin9_cases i with ⟨a, rfl⟩ | rfl <;> rcases fin9_cases j with ⟨b, rfl⟩ | rfl
  · have : emb (slope a) ≠ emb (slope b) := fun e => hs a b (fun e' => h (e' ▸ rfl)) (emb_injective e)
    simp only [ndet, nrm_castSucc, emb_neg, emb_one]
    intro e; apply this; linarith
  · simp [ndet]
  · simp [ndet]
  · exact absurd rfl h

theorem side_meet_left (o : Off) {l m : Line} (h : l.1 ≠ m.1) : side o l (meet o l m) = 0 := by
  have hD := ndet_ne_zero h
  rw [side_eq]; simp only [meet]
  field_simp
  unfold ndet; ring

theorem side_meet_right (o : Off) {l m : Line} (h : l.1 ≠ m.1) : side o m (meet o l m) = 0 := by
  have hD := ndet_ne_zero h
  rw [side_eq]; simp only [meet]
  field_simp
  unfold ndet; ring

theorem eq_meet (o : Off) {l m : Line} (h : l.1 ≠ m.1) {p : Pl} (hl : side o l p = 0)
    (hm : side o m p = 0) : p = meet o l m := by
  have hD := ndet_ne_zero h
  rw [side_eq] at hl hm
  ext
  · simp only [meet]; rw [eq_div_iff hD]; unfold ndet
    linear_combination emb (nrm m.1).2 * hl - emb (nrm l.1).2 * hm
  · simp only [meet]; rw [eq_div_iff hD]; unfold ndet
    linear_combination emb (nrm l.1).1 * hm - emb (nrm m.1).1 * hl

theorem meet_comm (o : Off) {l m : Line} (h : l.1 ≠ m.1) : meet o l m = meet o m l :=
  eq_meet o h.symm (side_meet_right o h) (side_meet_left o h)

theorem side_base (o : Off) (l : Line) : side o l (base o l) = 0 := by
  rcases fin9_cases l.1 with ⟨a, ha⟩ | ha
  · simp [side_eq, base, ha, castSucc_ne_eight]
  · simp [side_eq, base, ha]

/-! ### The sheared frame -/

/-- The plane point with frame coordinates `(X, Y)`. -/
def frame (ε X Y : ℝ) : Pl := (X + ε * Y, Y)

/-- The frame normal component. -/
def fb (ε : ℝ) (i : Fin 9) : ℝ := emb (nrm i).1 * ε + emb (nrm i).2

theorem side_frame (o : Off) (ε : ℝ) (l : Line) (X Y : ℝ) (hb : fb ε l.1 ≠ 0) :
    side o l (frame ε X Y) =
      fb ε l.1 * (Y - (-emb (nrm l.1).1 / fb ε l.1 * X + lev o l / fb ε l.1)) := by
  rw [side_eq]; simp only [frame]
  field_simp
  unfold fb; ring

theorem integral_frame (ε : ℝ) (F : Pl → ℝ) : ∫ q : Pl, F (frame ε q.1 q.2) = ∫ p, F p := by
  let e : Pl ≃ᵐ Pl :=
    { toFun := fun q => frame ε q.1 q.2
      invFun := fun p => (p.1 - ε * p.2, p.2)
      left_inv := fun q => by simp [frame]
      right_inv := fun p => by simp [frame]
      measurable_toFun := by
        change Measurable fun q : Pl => (q.1 + ε * q.2, q.2); fun_prop
      measurable_invFun := by
        change Measurable fun p : Pl => (p.1 - ε * p.2, p.2); fun_prop }
  have h1 : MeasurePreserving (fun q : Pl => (q.1, q.2 + ε * q.1)) volume volume := by
    have := (MeasurePreserving.id (volume : Measure ℝ)).skew_product (μc := volume) (μd := volume)
      (g := fun y x => x + ε * y) (by fun_prop)
      (Filter.Eventually.of_forall fun y => (measurePreserving_add_right volume (ε * y)).map_eq)
    exact this
  have hsw : MeasurePreserving (Prod.swap : Pl → Pl) volume volume := Measure.measurePreserving_swap
  have h2 : MeasurePreserving e volume volume := by
    have := hsw.comp (h1.comp hsw)
    exact this
  exact h2.integral_comp' F

/-! ### Measurability -/

theorem IsCut.measurable {o : Off} {f : Pl → ℤ} (hf : IsCut o f) : Measurable f := by
  classical
  obtain ⟨-, L, hL⟩ := hf
  let pat : Pl → (L → Bool) := fun p l => decide (0 ≤ side o l p)
  have hpat : Measurable pat := by
    refine measurable_pi_iff.2 fun l => ?_
    have hs : MeasurableSet {p : Pl | 0 ≤ side o l p} :=
      measurableSet_le measurable_const ((continuous_ellR _).sub continuous_const).measurable
    refine measurable_to_bool ?_
    convert hs using 1
    ext p; simp [pat]
  let g : (L → Bool) → ℤ := fun b => if h : ∃ p, pat p = b then f h.choose else 0
  have : f = g ∘ pat := by
    funext p
    have h : ∃ q, pat q = pat p := ⟨p, rfl⟩
    simp only [Function.comp, g, dite_eq_left h]
    refine hL _ _ fun l hl => ?_
    have := congrFun h.choose_spec ⟨l, hl⟩
    simpa [pat, eq_comm] using this
  rw [this]
  exact (measurable_of_finite g).comp hpat

theorem IsCut.integrable_frame {o : Off} {f : Pl → ℤ} (hf : IsCut o f) (ε : ℝ) :
    Integrable fun q : Pl => (f (frame ε q.1 q.2) : ℝ) := by
  obtain ⟨R, hR⟩ := hf.1
  obtain ⟨L, hL⟩ := hf.2
  -- boundedness
  classical
  let pat : Pl → (L → Bool) := fun p l => decide (0 ≤ side o l p)
  have hfin : (Set.range f).Finite := by
    let g : (L → Bool) → ℤ := fun b => if h : ∃ p, pat p = b then f h.choose else 0
    refine (Set.finite_range g).subset ?_
    rintro _ ⟨p, rfl⟩
    refine ⟨pat p, ?_⟩
    have h : ∃ q, pat q = pat p := ⟨p, rfl⟩
    simp only [g, dite_eq_left h]
    refine hL _ _ fun l hl => ?_
    have := congrFun h.choose_spec ⟨l, hl⟩
    simpa [pat] using this
  obtain ⟨C, hC⟩ := (hfin.image fun z : ℤ => |(z : ℝ)|).bddAbove
  have hmeas : Measurable fun q : Pl => (f (frame ε q.1 q.2) : ℝ) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      ((IsCut.measurable hf).comp (by unfold frame; fun_prop))
  set R' := |R| + |ε| * |R|
  have hsupp : ∀ q : Pl, (f (frame ε q.1 q.2) : ℝ) ≠ 0 → |q.1| ≤ R' ∧ |q.2| ≤ R' := by
    intro q hq
    have := hR (frame ε q.1 q.2) (by exact_mod_cast hq)
    simp only [frame] at this
    have h2 : |q.2| ≤ |R| := this.2.trans (le_abs_self R)
    have h1 : |q.1 + ε * q.2| ≤ |R| := this.1.trans (le_abs_self R)
    refine ⟨?_, h2.trans (by simp only [R']; nlinarith [abs_nonneg ε, abs_nonneg R])⟩
    calc |q.1| = |(q.1 + ε * q.2) - ε * q.2| := by ring_nf
      _ ≤ |q.1 + ε * q.2| + |ε * q.2| := abs_sub _ _
      _ ≤ R' := by
        rw [abs_mul]; exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  have hon : IntegrableOn (fun q : Pl => (f (frame ε q.1 q.2) : ℝ)) (Icc (-R') R' ×ˢ Icc (-R') R') := by
    refine Measure.integrableOn_of_bounded (M := C) ?_ hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    · rw [Measure.volume_eq_prod, Measure.prod_prod]; simp [ENNReal.mul_eq_top]
    · rw [Real.norm_eq_abs]; exact hC ⟨_, ⟨_, rfl⟩, rfl⟩
  refine hon.integrable_of_forall_notMem_eq_zero fun q hq => ?_
  by_contra h
  obtain ⟨h1, h2⟩ := hsupp q h
  exact hq ⟨abs_le.1 h1, abs_le.1 h2⟩

/-! ### Choice of the frame -/

theorem exists_frame (o : Off) (L : Finset Line) :
    ∃ ε : ℝ, (∀ i, fb ε i ≠ 0) ∧
      ∀ l ∈ L, ∀ m ∈ L, ∀ l' ∈ L, ∀ m' ∈ L, l.1 ≠ m.1 → l'.1 ≠ m'.1 →
        (meet o l m).1 - ε * (meet o l m).2 = (meet o l' m').1 - ε * (meet o l' m').2 →
        meet o l m = meet o l' m' := by
  classical
  let V : Finset Pl := ((L ×ˢ L).image fun lm => meet o lm.1 lm.2)
  let bad1 : Finset ℝ := Finset.univ.image fun i : Fin 9 => -emb (nrm i).2 / emb (nrm i).1
  let bad2 : Finset ℝ := (V ×ˢ V).image fun uv => (uv.1.1 - uv.2.1) / (uv.1.2 - uv.2.2)
  obtain ⟨ε, hε⟩ := Infinite.exists_notMem_finset (bad1 ∪ bad2)
  rw [Finset.mem_union, not_or] at hε
  refine ⟨ε, fun i h => hε.1 ?_, ?_⟩
  · unfold fb at h
    by_cases ha : emb (nrm i).1 = 0
    · rcases fin9_cases i with ⟨a, rfl⟩ | rfl
      · rw [ha] at h; simp at h
      · simp at ha
    · refine Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩
      rw [div_eq_iff ha]; linarith
  · intro l hl m hm l' hl' m' hm' _ _ h
    by_contra hne
    by_cases hy : (meet o l m).2 = (meet o l' m').2
    · exact hne (Prod.ext (by rw [hy] at h; linarith) hy)
    · refine hε.2 (Finset.mem_image.2 ⟨(meet o l m, meet o l' m'), ?_, ?_⟩)
      · exact Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨(l, m), Finset.mem_product.2 ⟨hl, hm⟩, rfl⟩,
          Finset.mem_image.2 ⟨(l', m'), Finset.mem_product.2 ⟨hl', hm'⟩, rfl⟩⟩
      · simp only
        rw [div_eq_iff (sub_ne_zero.2 hy)]; linarith

end

end GapLabelling.Arith
end
