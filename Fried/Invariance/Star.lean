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

import all TauCeti.Topology.FilledHull

public import Fried.Invariance.Wedge

/-! Rays from the center of the unit disc to its boundary cut the disc into sectors. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Metric Function
open Fried.Surface (polar continuous_polar norm_polar exists_polar)
open Fried.NormalForm (Cyc gap gap_pos gap_le gap_eq add_gap gap_self)
open TauCeti (filledHull)

noncomputable section

lemma circ_eq_coe {s t : ℝ} : circ s = circ t ↔ (s : UnitAddCircle) = t :=
  circ_eq_iff.trans Growth.coe_eq_coe.symm

/-- The first time a path from inside the unit disc reaches the circle. -/
lemma exists_exit {γ : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) (hc : ContinuousOn γ (Icc 0 T))
    (h0 : ‖γ 0‖ < 1) (h1 : 1 ≤ ‖γ T‖) :
    ∃ τ ∈ Ioc 0 T, ‖γ τ‖ = 1 ∧ ∀ t ∈ Ico 0 τ, ‖γ t‖ < 1 := by
  let A := Icc 0 T ∩ (fun t => ‖γ t‖) ⁻¹' Ici 1
  have hA : IsClosed A := hc.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hne : A.Nonempty := ⟨T, ⟨hT, le_rfl⟩, h1⟩
  have hm : sInf A ∈ A := hA.csInf_mem hne ⟨0, fun t ht => ht.1.1⟩
  have hin : ∀ t ∈ Ico 0 (sInf A), ‖γ t‖ < 1 := fun t ht => by
    by_contra h
    exact absurd (csInf_le (s := A) ⟨0, fun t ht => ht.1.1⟩
      (show t ∈ A from ⟨⟨ht.1, ht.2.le.trans hm.1.2⟩, not_lt.1 h⟩)) (not_le.2 ht.2)
  have hpos : 0 < sInf A := hm.1.1.lt_of_ne fun e => by
    have : 1 ≤ ‖γ (sInf A)‖ := hm.2
    rw [← e] at this; linarith
  refine ⟨sInf A, ⟨hpos, hm.1.2⟩, le_antisymm ?_ hm.2, hin⟩
  have hcl : sInf A ∈ closure (Ico 0 (sInf A)) := by
    rw [closure_Ico hpos.ne]; exact ⟨hpos.le, le_rfl⟩
  have hsub : Ico 0 (sInf A) ⊆ Icc 0 T := fun t ht => ⟨ht.1, ht.2.le.trans hm.1.2⟩
  exact closure_minimal (t := Iic 1) (by rintro _ ⟨t, ht, rfl⟩; exact (hin t ht).le) isClosed_Iic
    (((hc.norm _ hm.1).mono hsub).mem_closure_image hcl)

lemma isPreconnected_punctured : IsPreconnected (ball (0 : ℂ) 1 \ {0}) := by
  have : ball (0 : ℂ) 1 \ {0} = kap '' upper := by
    ext z
    constructor
    · rintro ⟨hz, h0⟩
      have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
      obtain ⟨t, ht⟩ := circ_surj (dirC z)
      refine ⟨⟨t, -Real.log ‖z‖ / (2 * Real.pi)⟩, ?_⟩
      have e : kap ⟨t, -Real.log ‖z‖ / (2 * Real.pi)⟩ = z := by
        rw [kap_eq]
        simp only [ht]
        rw [show -(2 * Real.pi) * (-Real.log ‖z‖ / (2 * Real.pi)) = Real.log ‖z‖ by
          field_simp, Real.exp_log hn, smul_dirC]
      refine ⟨?_, e⟩
      change 0 < (⟨t, -Real.log ‖z‖ / (2 * Real.pi)⟩ : ℂ).im
      rw [← norm_kap_lt (z := ⟨t, -Real.log ‖z‖ / (2 * Real.pi)⟩), e]; exact mem_ball_zero_iff.1 hz
    · rintro ⟨w, hw, rfl⟩
      exact ⟨mem_ball_zero_iff.2 (norm_kap_lt.2 hw), Complex.exp_ne_zero _⟩
  rw [this]
  exact (convex_halfSpace_gt (f := Complex.im) ⟨fun _ _ => rfl, fun _ _ => by simp⟩
    0).isPreconnected.image _ continuous_kap.continuousOn

/-- A chosen angle of a point of the circle. -/
def angOf (u : Circ) : ℝ := (circ_surj u).choose

lemma circ_angOf (u : Circ) : circ (angOf u) = u := (circ_surj u).choose_spec

attribute [irreducible] angOf

/-- Rays from the center of the unit disc to the circle, meeting only at the center. -/
structure Rays (ι : Type) where
  r : ι → ℝ → ℂ
  τ : ι → ℝ
  pos : ∀ i, 0 < τ i
  cont : ∀ i, ContinuousOn (r i) (Icc 0 (τ i))
  zero : ∀ i, r i 0 = 0
  inner : ∀ i, ∀ t ∈ Ico 0 (τ i), ‖r i t‖ < 1
  exit : ∀ i, ‖r i (τ i)‖ = 1
  inj : ∀ i j, ∀ s ∈ Icc 0 (τ i), ∀ t ∈ Icc 0 (τ j), r i s = r j t → s = t ∧ (s ≠ 0 → i = j)

namespace Rays
variable {ι : Type} [Finite ι] (R : Rays ι)

/-- The angle at which ray `i` leaves the disc. -/
def ang (i : ι) : ℝ := angOf ⟨R.r i (R.τ i), mem_sphere_zero_iff_norm.2 (R.exit i)⟩

lemma r_exit (i : ι) : R.r i (R.τ i) = circ (R.ang i) := by rw [ang, circ_angOf]

lemma τ_mem (i : ι) : R.τ i ∈ Icc 0 (R.τ i) := ⟨(R.pos i).le, le_rfl⟩

/-- The cyclic order of the exits. -/
def cyc : Cyc ι Unit := ⟨fun _ => (), fun i => R.ang i, fun i j _ h =>
  (R.inj i j _ (R.τ_mem i) _ (R.τ_mem j) (by rw [R.r_exit, R.r_exit, circ_eq_coe.2 h])).2
    (R.pos i).ne'⟩

/-- The next ray counterclockwise. -/
def nxt (i : ι) : ι := R.cyc.next i

/-- The previous ray. -/
def prv (i : ι) : ι := R.cyc.perm.symm i

@[simp] lemma nxt_prv (i : ι) : R.nxt (R.prv i) = i := R.cyc.perm.apply_symm_apply i
@[simp] lemma prv_nxt (i : ι) : R.prv (R.nxt i) = i := R.cyc.perm.symm_apply_apply i

/-- The angle from the exit of `i` to the next exit. -/
def span (i : ι) : ℝ := R.cyc.len i

lemma span_pos (i : ι) : 0 < R.span i := R.cyc.len_pos i

lemma circ_nxt (i : ι) : circ (R.ang i + R.span i) = circ (R.ang (R.nxt i)) :=
  circ_eq_coe.2 (by rw [AddCircle.coe_add]; exact (R.cyc.pos_next i).symm)

lemma span_lt {i j : ι} (h : j ≠ i) : R.span i < 1 := by
  refine (R.cyc.len_le_one i).lt_of_ne fun e => h ?_
  have := R.cyc.len_le (q := i) (s := j) rfl
  rw [show R.cyc.len i = 1 from e] at this
  have h1 := this.antisymm (gap_le _ _)
  have := add_gap (R.cyc.pos i) (R.cyc.pos j)
  rw [← h1] at this
  exact (R.cyc.inj i j rfl (by simpa using this)).symm

/-- No exit lies strictly between consecutive exits. -/
lemma not_between (i j : ι) {u : ℝ} (hu : u ∈ Ioo (R.ang i) (R.ang i + R.span i)) :
    circ u ≠ circ (R.ang j) := fun e =>
  R.cyc.not_inside (q := i) (s := j) rfl (d := u - R.ang i)
    ⟨sub_pos.2 hu.1, by change _ < R.span i; linarith [hu.2]⟩ (by
      change (R.ang i : UnitAddCircle) + _ = _
      rw [← AddCircle.coe_add, add_sub_cancel]; exact circ_eq_coe.1 e)

/-- The crosscut bounding the sector after ray `i`. -/
def cut (i : ι) (t : ℝ) : ℂ := if t ≤ 0 then R.r (R.nxt i) (-t) else R.r i t

lemma cut_nonpos (i : ι) {t : ℝ} (h : t ≤ 0) : R.cut i t = R.r (R.nxt i) (-t) := if_pos h

lemma cut_nonneg (i : ι) {t : ℝ} (h : 0 ≤ t) : R.cut i t = R.r i t := by
  rcases h.eq_or_lt with rfl | h
  · rw [R.cut_nonpos i le_rfl, neg_zero, R.zero, R.zero]
  · exact if_neg (not_le.2 h)

/-- The sector between ray `i` and the next ray. -/
def sec (i : ι) : Set ℂ := wedge (R.cut i) (-R.τ (R.nxt i)) (R.τ i) (R.ang i) (R.ang i + R.span i)

/-- The union of the rays. -/
def spokes : Set ℂ := ⋃ i, R.r i '' Icc 0 (R.τ i)

lemma mem_spokes {i : ι} {t : ℝ} (ht : t ∈ Icc 0 (R.τ i)) : R.r i t ∈ R.spokes :=
  mem_iUnion.2 ⟨i, t, ht, rfl⟩

lemma cut_cases (i : ι) {t : ℝ} (ht : t ∈ Icc (-R.τ (R.nxt i)) (R.τ i)) :
    (t ≤ 0 ∧ -t ∈ Icc 0 (R.τ (R.nxt i)) ∧ R.cut i t = R.r (R.nxt i) (-t)) ∨
      (0 < t ∧ t ∈ Icc 0 (R.τ i) ∧ R.cut i t = R.r i t) := by
  by_cases h : t ≤ 0
  · exact .inl ⟨h, ⟨by linarith, by linarith [ht.1]⟩, R.cut_nonpos i h⟩
  · exact .inr ⟨not_le.1 h, ⟨(not_le.1 h).le, ht.2⟩, if_neg h⟩

lemma cut_mem (i : ι) {t : ℝ} (ht : t ∈ Icc (-R.τ (R.nxt i)) (R.τ i)) : R.cut i t ∈ R.spokes := by
  rcases R.cut_cases i ht with ⟨-, h, e⟩ | ⟨-, h, e⟩ <;> rw [e] <;> exact R.mem_spokes h

lemma ang_inj {i j : ι} (e : circ (R.ang i) = circ (R.ang j)) : i = j :=
  R.cyc.inj i j rfl (circ_eq_coe.1 e)

lemma nxt_ne [Nontrivial ι] (i : ι) : R.nxt i ≠ i := fun e => by
  obtain ⟨j, hj⟩ := exists_ne i
  have := R.span_lt hj
  have h2 : R.span i = 1 := by
    change gap _ (R.cyc.pos (R.nxt i)) = 1; rw [e, gap_self]
  linarith

variable [Nontrivial ι]

lemma isCut (i : ι) : Cut (R.cut i) (-R.τ (R.nxt i)) (R.τ i) (R.ang i) (R.ang i + R.span i) where
  lt := by linarith [R.pos i, R.pos (R.nxt i)]
  lt' := by linarith [R.span_pos i]
  short := by linarith [R.span_lt (R.nxt_ne i)]
  cont := by
    rw [← Icc_union_Icc_eq_Icc (neg_nonpos.2 (R.pos (R.nxt i)).le) (R.pos i).le]
    refine ContinuousOn.union_of_isClosed ?_ ((R.cont i).congr fun t ht => R.cut_nonneg i ht.1)
      isClosed_Icc isClosed_Icc
    have : ContinuousOn (fun t => R.r (R.nxt i) (-t)) (Icc (-R.τ (R.nxt i)) 0) :=
      (R.cont _).comp continuousOn_neg fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact this.congr fun t ht => R.cut_nonpos i ht.2
  inj s hs t ht e := by
    rcases R.cut_cases i hs with ⟨h1, m1, e1⟩ | ⟨h1, m1, e1⟩ <;>
      rcases R.cut_cases i ht with ⟨h2, m2, e2⟩ | ⟨h2, m2, e2⟩ <;> rw [e1, e2] at e <;>
      obtain ⟨e3, e4⟩ := R.inj _ _ _ m1 _ m2 e
    · linarith
    · exact absurd (e4 (e3 ▸ h2.ne')) (R.nxt_ne i)
    · exact absurd (e4 h1.ne').symm (R.nxt_ne i)
    · exact e3
  src := by rw [R.cut_nonpos i (by linarith [R.pos (R.nxt i)]), neg_neg, R.r_exit, R.circ_nxt]
  tgt := by rw [R.cut_nonneg i (R.pos i).le, R.r_exit]
  inner t ht := by
    rcases R.cut_cases i (Ioo_subset_Icc_self ht) with ⟨-, h, e⟩ | ⟨-, h, e⟩ <;> rw [e]
    · exact R.inner _ _ ⟨h.1, by linarith [ht.1]⟩
    · exact R.inner _ _ ⟨h.1, ht.2⟩

lemma sec_sub (i : ι) : R.sec i ⊆ ball 0 1 := (R.isCut i).wedge_sub

/-- An angle in the sector after `k` lies outside the sector after `i ≠ k`. -/
lemma outside {i k : ι} (hik : i ≠ k) :
    ∃ u ∈ Ioo (R.ang i + R.span i) (R.ang i + 1), circ u = circ (R.ang k + R.span k / 2) := by
  obtain ⟨u, hu, e⟩ := exists_circ (circ (R.ang k)) (R.ang i)
  have hge : R.ang i + R.span i ≤ u := by
    by_contra h
    rcases hu.1.eq_or_lt with rfl | h'
    · exact hik (R.ang_inj e)
    · exact R.not_between i k ⟨h', not_le.1 h⟩ e
  have hle : u + R.span k ≤ R.ang i + 1 := by
    have : gap (R.cyc.pos k) (R.cyc.pos i) = R.ang i + 1 - u := gap_eq
      ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by
        change (R.ang k : UnitAddCircle) + _ = (R.ang i : UnitAddCircle)
        rw [← circ_eq_coe.1 e, ← AddCircle.coe_add, add_sub_cancel]
        simpa using circ_eq_coe.1 (circ_add_one (R.ang i)))
    have := R.cyc.len_le (q := k) (s := i) rfl
    change R.span k ≤ _ at this
    linarith
  refine ⟨u + R.span k / 2, ⟨by linarith [R.span_pos k], by linarith [R.span_pos k]⟩, ?_⟩
  rw [circ_eq_coe, AddCircle.coe_add, AddCircle.coe_add, circ_eq_coe.1 e]

lemma mem_closure_sec (k : ι) : (circ (R.ang k + R.span k / 2) : ℂ) ∈ closure (R.sec k) := by
  rw [sec, (R.isCut k).closure_wedge, (R.isCut k).range_loop]
  exact TauCeti.subset_filledHull (.inr ⟨_, ⟨by linarith [R.span_pos k],
    by linarith [R.span_pos k]⟩, rfl⟩)

lemma disjoint_sec_ray (i j : ι) : Disjoint (R.r j '' Ioo 0 (R.τ j)) (R.sec i) := by
  by_cases h1 : j = i
  · subst h1
    refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [← R.cut_nonneg j ht.1.le]
    exact (R.isCut j).notMem_wedge ⟨by linarith [ht.1, R.pos (R.nxt j)], ht.2.le⟩
  by_cases h2 : j = R.nxt i
  · subst h2
    refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩
    have := (R.isCut i).notMem_wedge (t := -t) ⟨by linarith [ht.2], by linarith [ht.1, R.pos i]⟩
    rwa [R.cut_nonpos i (by linarith [ht.1]), neg_neg] at this
  obtain ⟨u, hu, e⟩ := exists_circ (circ (R.ang j)) (R.ang i)
  have hgt : R.ang i + R.span i < u := by
    by_contra h
    rcases hu.1.eq_or_lt with rfl | h'
    · exact h1 (R.ang_inj e).symm
    rcases (not_lt.1 h).eq_or_lt with rfl | h''
    · exact h2 (R.ang_inj (e.symm.trans (R.circ_nxt i)))
    · exact R.not_between i j ⟨h', h''⟩ e
  refine (R.isCut i).disjoint_wedge (u := u)
    (isPreconnected_Ioo.image _ ((R.cont j).mono Ioo_subset_Icc_self)) ?_ ?_ ⟨hgt, hu.2⟩ ?_
  · rintro _ ⟨t, ht, rfl⟩; exact mem_ball_zero_iff.2 (R.inner j t (Ioo_subset_Ico_self ht))
  · refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, e⟩
    rcases R.cut_cases i hs with ⟨-, m, e1⟩ | ⟨-, m, e1⟩ <;> rw [e1] at e
    · exact h2 ((R.inj _ _ _ (Ioo_subset_Icc_self ht) _ m e.symm).2 ht.1.ne')
    · exact h1 ((R.inj _ _ _ (Ioo_subset_Icc_self ht) _ m e.symm).2 ht.1.ne')
  · rw [e, ← R.r_exit]
    exact ((R.cont j _ (R.τ_mem j)).mono Ioo_subset_Icc_self).mem_closure_image
      (by rw [closure_Ioo (R.pos j).ne]; exact R.τ_mem j)

lemma disjoint_spokes (i : ι) : Disjoint (R.sec i) R.spokes := by
  refine disjoint_left.2 fun z hz h => ?_
  obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 h
  rcases ht.2.eq_or_lt with rfl | h2
  · have := mem_ball_zero_iff.1 (R.sec_sub i hz)
    rw [R.exit] at this; exact lt_irrefl _ this
  rcases ht.1.eq_or_lt with rfl | h1
  · have := (R.isCut i).notMem_wedge (t := 0) ⟨by linarith [R.pos (R.nxt i)], (R.pos i).le⟩
    rw [R.cut_nonneg i le_rfl, R.zero] at this
    rw [R.zero] at hz; exact this hz
  exact disjoint_left.1 (R.disjoint_sec_ray i j) ⟨t, ⟨h1, h2⟩, rfl⟩ hz

lemma disjoint_sec {i k : ι} (hik : i ≠ k) : Disjoint (R.sec k) (R.sec i) := by
  obtain ⟨u, hu, e⟩ := R.outside hik
  refine (R.isCut i).disjoint_wedge (R.isCut k).isConnected_wedge.isPreconnected (R.sec_sub k)
    ((R.disjoint_spokes k).mono_right ?_) hu (e ▸ R.mem_closure_sec k)
  rintro _ ⟨t, ht, rfl⟩; exact R.cut_mem i ht

/-- The chart along the boundary of the sector after `i`. -/
def chart (i : ι) : ℂ → ℂ := (R.isCut i).exists_chart.choose

lemma sideChart (i : ι) : SideChart (R.cut i) (-R.τ (R.nxt i)) (R.τ i) (R.sec i) (R.chart i) :=
  (R.isCut i).exists_chart.choose_spec

attribute [irreducible] chart

lemma side (i : ι) {t : ℝ} (ht : t ∈ Ioo (-R.τ (R.nxt i)) (R.τ i)) :
    map (R.chart i) (upAt t) = 𝓝[R.sec i] (R.cut i t) := (R.sideChart i).side t ht

/-- A positive flank along the boundary of a sector whose interior misses the rays lies on
the side of the sector. -/
lemma map_eq (i : ι) {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} (F : PFlank γ a b f) {t : ℝ}
    (ht : t ∈ Ioo a b) (ht' : t ∈ Ioo (-R.τ (R.nxt i)) (R.τ i))
    (hγ : ∀ s ∈ Icc a b, γ s = R.cut i s) (hoff : ∀ᶠ z in upAt t, f z ∉ R.spokes) :
    map f (upAt t) = 𝓝[R.sec i] (R.cut i t) :=
  (R.sideChart i).map_eq F ht ht' hγ (hoff.mono fun z hz s hs e =>
    hz (e ▸ R.cut_mem i (Ioo_subset_Icc_self hs)))

lemma rev_side (k : ι) {t : ℝ} (ht : t ∈ Ioo 0 (R.τ (R.nxt k))) :
    map (R.chart k) (upAt (-t)) = map (fun z => R.chart (R.nxt k) (-z)) (upAt (-t)) := by
  have hd : Disjoint (R.sec k) (R.sec (R.nxt k)) := R.disjoint_sec (i := R.nxt k) (k := k) (R.nxt_ne k)
  have ht' : t ∈ Ioo (-R.τ (R.nxt (R.nxt k))) (R.τ (R.nxt k)) :=
    ⟨by linarith [ht.1, R.pos (R.nxt (R.nxt k))], ht.2⟩
  have hn : -t ∈ Ioo (-R.τ (R.nxt k)) 0 := ⟨neg_lt_neg ht.2, neg_lt_zero.2 ht.1⟩
  have hn' : -t ∈ Ioo (-R.τ (R.nxt k)) (R.τ k) := ⟨hn.1, hn.2.trans (R.pos k)⟩
  have F := (R.sideChart k).flank.restrict le_rfl (neg_lt_zero.2 (R.pos _)) (R.pos k).le
  have hγ : ∀ s ∈ Icc (-R.τ (R.nxt k)) 0, R.cut k s = R.cut (R.nxt k) (-s) := fun s hs => by
    rw [R.cut_nonpos k hs.2, R.cut_nonneg _ (by linarith [hs.2])]
  have hm : ∀ᶠ z in upAt (-t), R.chart k z ∈ R.sec k := (R.sideChart k).mem_wedge hn'
  have hoff : ∀ᶠ z in upAt (-t), R.chart k z ∉ R.sec (R.nxt k) ∧
      ∀ s ∈ Ioo (-R.τ (R.nxt (R.nxt k))) (R.τ (R.nxt k)), R.chart k z ≠ R.cut (R.nxt k) s := by
    refine hm.mono fun z hz => ⟨disjoint_left.1 hd hz, fun s hs e => ?_⟩
    rw [e] at hz
    exact disjoint_left.1 (R.disjoint_spokes k) hz (R.cut_mem _ (Ioo_subset_Icc_self hs))
  exact (R.sideChart (R.nxt k)).map_eq_rev F hn ht' hγ hoff

lemma hull_mem_nhds (k : ι) {t : ℝ} (ht : t ∈ Ioo 0 (R.τ (R.nxt k))) :
    closure (R.sec (R.nxt k)) ∪ closure (R.sec k) ∈ 𝓝 (R.r (R.nxt k) t) := by
  have ht' : t ∈ Ioo (-R.τ (R.nxt (R.nxt k))) (R.τ (R.nxt k)) :=
    ⟨by linarith [ht.1, R.pos (R.nxt (R.nxt k))], ht.2⟩
  have hn' : -t ∈ Ioo (-R.τ (R.nxt k)) (R.τ k) :=
    ⟨neg_lt_neg ht.2, (neg_lt_zero.2 ht.1).trans (R.pos k)⟩
  rw [← R.cut_nonneg (R.nxt k) ht.1.le]
  refine (R.sideChart (R.nxt k)).mem_nhds ht' ?_ ?_ fun s hs => .inl
    ((R.isCut (R.nxt k)).mem_closure_wedge (Ioo_subset_Icc_self hs))
  · exact mem_of_superset ((R.sideChart (R.nxt k)).mem_wedge ht') fun x hx =>
      .inl (subset_closure hx)
  · rw [← R.rev_side k ht]
    exact mem_of_superset ((R.sideChart k).mem_wedge hn') fun x hx => .inr (subset_closure hx)

/-- The sectors fill the disc. -/
lemma exists_sec {z : ℂ} (hz : ‖z‖ < 1) (hs : z ∉ R.spokes) : ∃ i, z ∈ R.sec i := by
  let K := ⋃ i, closure (R.sec i)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have cls : ∀ i, ∀ x ∈ closure (R.sec i), ‖x‖ < 1 → x ∈ R.sec i ∨
      ∃ j, ∃ t ∈ Ico 0 (R.τ j), R.r j t = x := fun i x hx hx1 => by
    by_cases h : x ∈ R.sec i
    · exact .inl h
    right
    rw [sec, (R.isCut i).closure_wedge] at hx
    have : x ∈ range (cutLoop (R.cut i) (-R.τ (R.nxt i)) (R.τ i) (R.ang i)
        (R.ang i + R.span i)) := by by_contra h'; exact h ⟨hx, h'⟩
    rw [(R.isCut i).range_loop] at this
    rcases this with ⟨t, ht, rfl⟩ | ⟨u, -, rfl⟩
    · obtain ⟨j, s, hs, e⟩ := mem_iUnion.1 (R.cut_mem i ht)
      refine ⟨j, s, ⟨hs.1, hs.2.lt_of_ne ?_⟩, e⟩
      rintro rfl; rw [← e, R.exit] at hx1; exact lt_irrefl _ hx1
    · rw [norm_eq_of_mem_sphere] at hx1; exact absurd hx1 (lt_irrefl _)
  have hopen : K ∩ (ball 0 1 \ {0}) ⊆ interior K := by
    rintro x ⟨hx, hx1, hx0⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [mem_interior_iff_mem_nhds]
    rcases cls i x hi (mem_ball_zero_iff.1 hx1) with h | ⟨j, t, ht, rfl⟩
    · exact mem_of_superset ((R.isCut i).isOpen_wedge.mem_nhds h)
        (subset_closure.trans (subset_iUnion (fun i => closure (R.sec i)) i))
    · have ht0 : 0 < t := ht.1.lt_of_ne fun e => hx0 (by rw [← e, R.zero]; rfl)
      obtain ⟨k, rfl⟩ : ∃ k, R.nxt k = j := ⟨_, R.nxt_prv j⟩
      exact mem_of_superset (R.hull_mem_nhds k ⟨ht0, ht.2⟩) (union_subset
        (subset_iUnion (fun i => closure (R.sec i)) _)
        (subset_iUnion (fun i => closure (R.sec i)) _))
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  obtain ⟨x, hx⟩ := (R.isCut i).isConnected_wedge.nonempty
  have hne : ∀ x, x ∉ R.spokes → x ≠ 0 := fun x h e => h (by
    rw [e, ← R.zero i]; exact R.mem_spokes ⟨le_rfl, (R.pos i).le⟩)
  have hall : ball (0 : ℂ) 1 \ {0} ⊆ interior K :=
    isPreconnected_punctured.subset_left_of_subset_union isOpen_interior hK.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset)
      (fun y hy => (em (y ∈ K)).imp (fun h => hopen ⟨h, hy⟩) id)
      ⟨x, ⟨R.sec_sub i hx, hne x (disjoint_left.1 (R.disjoint_spokes i) hx)⟩,
        hopen ⟨mem_iUnion.2 ⟨i, subset_closure hx⟩, R.sec_sub i hx,
          hne x (disjoint_left.1 (R.disjoint_spokes i) hx)⟩⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 (interior_subset (hall ⟨mem_ball_zero_iff.2 hz, hne z hs⟩))
  rcases cls k z hk hz with h | ⟨j, t, ht, rfl⟩
  · exact ⟨k, h⟩
  · exact absurd (R.mem_spokes (Ico_subset_Icc_self ht)) hs

end Rays

end
end Fried.Invariance
