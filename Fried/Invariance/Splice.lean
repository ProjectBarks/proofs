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

public import Fried.Invariance.Cells
public import Fried.Invariance.Cover

/-! Replacing a piece of a periodic path, and paths through a cell. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Metric Function
open Fried.Growth (cl cl_mem cl_eq continuous_cl lerp cat cat_apply continuous_cat continuous_cat'
  exists_int_add mem01 mem11 mkLoop mkLoop_apply homotopic_of_per)

noncomputable section

/-! ### Periodic paths -/

/-- A continuous path of period `N`. -/
structure Per (X : Type) [TopologicalSpace X] (N : ℝ) where
  toFun : ℝ → X
  cont : Continuous toFun
  per : Periodic toFun N

instance {X : Type} [TopologicalSpace X] {N : ℝ} : CoeFun (Per X N) fun _ => ℝ → X := ⟨Per.toFun⟩

/-- The loop running once along a path of period `N`. -/
def Per.loop {X : Type} [TopologicalSpace X] {N : ℝ} (γ : Per X N) : Loop X :=
  mkLoop (fun t => γ (N * t)) (γ.cont.comp (by fun_prop)) fun t => by
    simp only; rw [mul_add, mul_one, γ.per]

lemma Per.loop_apply {X : Type} [TopologicalSpace X] {N : ℝ} (γ : Per X N) (t : ℝ) :
    γ.loop t = γ (N * t) := mkLoop_apply _ _ _ t

/-- A homotopy with fixed ends between the paths `p` and `q` on `[a, b]`. -/
def PHom {X : Type} [TopologicalSpace X] (a b : ℝ) (p q : ℝ → X) : Prop :=
  ∃ H : ℝ → ℝ → X, Continuous (fun z : ℝ × ℝ => H (cl z.1) (a + (b - a) * cl z.2)) ∧
    (∀ x ∈ Icc a b, H 0 x = p x) ∧ (∀ x ∈ Icc a b, H 1 x = q x) ∧
    ∀ r ∈ Icc (0 : ℝ) 1, H r a = p a ∧ H r b = p b

/-- Clamp to `[a, b]`. -/
def clI (a b x : ℝ) : ℝ := a + (b - a) * cl ((x - a) / (b - a))

lemma clI_eq {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) : clI a b x = x := by
  have h : 0 < b - a := sub_pos.2 hab
  rw [clI, cl_eq ⟨div_nonneg (sub_nonneg.2 hx.1) h.le, (div_le_one h).2 (by linarith [hx.2])⟩,
    mul_div_cancel₀ _ h.ne']; ring

lemma clI_mem {a b : ℝ} (hab : a < b) (x : ℝ) : clI a b x ∈ Icc a b := by
  have := cl_mem ((x - a) / (b - a))
  unfold clI; constructor <;> nlinarith [this.1, this.2]

lemma continuous_clI (a b : ℝ) : Continuous (clI a b) := by unfold clI; fun_prop

/-- The position of `x` in `[a, a + N)`. -/
def wrap (N a x : ℝ) : ℝ := a + N * Int.fract ((x - a) / N)

lemma wrap_eq {N a x : ℝ} (hN : 0 < N) (hx : x ∈ Ico a (a + N)) : wrap N a x = x := by
  rw [wrap, fract_eq ⟨div_nonneg (sub_nonneg.2 hx.1) hN.le, (div_lt_one hN).2 (by linarith [hx.2])⟩,
    mul_div_cancel₀ _ hN.ne']; ring

lemma exists_wrap {N : ℝ} (hN : 0 < N) (a x : ℝ) :
    ∃ m : ℤ, wrap N a x ∈ Ico a (a + N) ∧ x = wrap N a x + m * N := by
  refine ⟨⌊(x - a) / N⌋, ⟨?_, ?_⟩, ?_⟩
  · have := mul_nonneg hN.le (Int.fract_nonneg ((x - a) / N)); unfold wrap; linarith
  · have := mul_lt_of_lt_one_right hN (Int.fract_lt_one ((x - a) / N)); unfold wrap; linarith
  · unfold wrap Int.fract
    have := mul_div_cancel₀ (x - a) hN.ne'
    linarith

/-- Replacing the piece of `γ` on `[a, b]` in every period. -/
def splice {X : Type} (N a b : ℝ) (γ p : ℝ → X) (x : ℝ) : X :=
  if wrap N a x ≤ b then p (wrap N a x) else γ x

section Splice
variable {X : Type} {N a b : ℝ} {γ p : ℝ → X}

lemma splice_in (hN : 0 < N) (hb : b < a + N) {x : ℝ} (hx : x ∈ Icc a b) :
    splice N a b γ p x = p x := by
  rw [splice, wrap_eq hN ⟨hx.1, hx.2.trans_lt hb⟩, if_pos hx.2]

lemma splice_cases (hN : 0 < N) (x : ℝ) : ∃ m : ℤ, x = wrap N a x + m * N ∧
    ((wrap N a x ∈ Icc a b ∧ splice N a b γ p x = p (wrap N a x)) ∨
      (wrap N a x ∈ Ioo b (a + N) ∧ splice N a b γ p x = γ x)) := by
  obtain ⟨m, hm, e⟩ := exists_wrap hN a x
  refine ⟨m, e, ?_⟩
  unfold splice
  split_ifs with h
  · exact .inl ⟨⟨hm.1, h⟩, rfl⟩
  · exact .inr ⟨⟨not_le.1 h, hm.2⟩, rfl⟩

lemma splice_per (hN : 0 < N) (hγ : Periodic γ N) : Periodic (splice N a b γ p) N := fun x => by
  have : wrap N a (x + N) = wrap N a x := by
    rw [wrap, wrap, add_sub_right_comm, add_div, div_self hN.ne', Int.fract_add_one]
  rw [splice, splice, this, hγ]

lemma splice_self (hN : 0 < N) (hγ : Periodic γ N) (x : ℝ) : splice N a b γ γ x = γ x := by
  rcases (splice_cases (a := a) (b := b) (γ := γ) (p := γ) hN x) with ⟨m, e, ⟨-, h⟩ | ⟨-, h⟩⟩
  · rw [h]; conv_rhs => rw [e]
    exact (hγ.int_mul m _).symm
  · exact h

end Splice

lemma continuous_splice {X : Type} [TopologicalSpace X] {N a b : ℝ} (hab : a < b)
    (hb : b < a + N) {γ : ℝ → X} (hγ : Continuous γ) (hper : Periodic γ N) {H : ℝ → ℝ → X}
    (hH : Continuous fun z : ℝ × ℝ => H (cl z.1) (a + (b - a) * cl z.2))
    (hends : ∀ r ∈ Icc (0 : ℝ) 1, H r a = γ a ∧ H r b = γ b) :
    Continuous fun z : ℝ × ℝ => splice N a b γ (H (cl z.1)) z.2 := by
  have hN : 0 < N := by linarith
  have hl : 0 < b - a := sub_pos.2 hab
  let seg : ℤ → ℝ → ℝ → X := fun _ r t =>
    if a + N * t ≤ b then H (cl r) (clI a b (a + N * t)) else γ (a + N * t)
  have hseg : ∀ k, Continuous fun z : ℝ × ℝ => seg k z.1 (cl z.2) := fun k => by
    have h1 : Continuous fun z : ℝ × ℝ => H (cl z.1) (clI a b (a + N * cl z.2)) :=
      hH.comp (continuous_fst.prodMk (show Continuous fun z : ℝ × ℝ =>
        (a + N * cl z.2 - a) / (b - a) by fun_prop))
    have h2 : Continuous fun z : ℝ × ℝ => γ (a + N * cl z.2) := hγ.comp (by fun_prop)
    refine Continuous.if_le h1 h2 (by fun_prop) continuous_const fun z hz => ?_
    rw [hz, clI_eq hab (right_mem_Icc.2 hab.le), (hends _ (cl_mem _)).2]
  have hj : ∀ k r, seg k r 1 = seg (k + 1) r 0 := fun k r => by
    simp only [seg, mul_one, mul_zero, add_zero, if_neg (not_le.2 hb), if_pos hab.le]
    rw [clI_eq hab (left_mem_Icc.2 hab.le), (hends _ (cl_mem _)).1, hper]
  refine ((continuous_cat hseg hj).comp (continuous_fst.prodMk
    (show Continuous fun z : ℝ × ℝ => (z.2 - a) / N by fun_prop))).congr fun z => ?_
  obtain ⟨m, hm, e⟩ := exists_wrap hN a z.2
  change seg 0 z.1 (Int.fract ((z.2 - a) / N)) = splice N a b γ _ z.2
  simp only [seg, splice]
  change (if wrap N a z.2 ≤ b then _ else _) = _
  split_ifs with h
  · exact congrArg _ (clI_eq hab ⟨hm.1, h⟩)
  · conv_rhs => rw [e]
    exact (hper.int_mul m _).symm

/-- Splicing a homotopic piece into a periodic path. -/
lemma PHom.cut {X : Type} [TopologicalSpace X] {N a b : ℝ} (hab : a < b) (hb : b < a + N)
    (γ : Per X N) {q : ℝ → X} (h : PHom a b γ q) :
    ∃ γ' : Per X N, γ'.toFun = splice N a b γ q ∧ γ.loop.Homotopic γ'.loop := by
  have hN : 0 < N := by linarith
  obtain ⟨H, hH, h0, h1, hends⟩ := h
  have hc := continuous_splice hab hb γ.cont γ.per hH hends
  have e : ∀ {r : ℝ} {p : ℝ → X}, (∀ x ∈ Icc a b, H r x = p x) →
      splice N a b γ (H r) = splice N a b γ p := fun hr => by
    funext x
    obtain ⟨m, hm, -⟩ := exists_wrap hN a x
    unfold splice
    split_ifs with h
    · exact hr _ ⟨hm.1, h⟩
    · rfl
  have hc1 : Continuous (splice N a b γ q) := by
    have := hc.comp (show Continuous fun x : ℝ => ((1 : ℝ), x) by fun_prop)
    rw [← e h1]
    exact this.congr fun x => congrFun (congrArg (splice N a b γ) (congrArg H (cl_eq mem11))) x
  refine ⟨⟨_, hc1, splice_per hN γ.per⟩, rfl, homotopic_of_per
    (fun r t => splice N a b γ (H (cl r)) (N * t)) ?_ ?_ ?_ ?_⟩
  · exact hc.comp (f := fun z : unitInterval × ℝ => ((z.1 : ℝ), N * z.2)) (by fun_prop)
  · intro r _ t
    change splice N a b γ (H (cl r)) (N * (t + 1)) = splice N a b γ (H (cl r)) (N * t)
    rw [mul_add, mul_one]; exact splice_per hN γ.per _
  · intro t
    change splice N a b γ (H (cl 0)) (N * t) = _
    rw [cl_eq mem01, e h0, splice_self hN γ.per, Per.loop_apply]
  · intro t
    change splice N a b γ (H (cl 1)) (N * t) = _
    rw [cl_eq mem11, e h1, Per.loop_apply]

/-! ### Paths through a cell -/

/-- Linear interpolation in the plane. -/
def mix (r : ℝ) (z w : ℂ) : ℂ := ((1 - r : ℝ) : ℂ) * z + (r : ℂ) * w

@[simp] lemma mix_zero (z w : ℂ) : mix 0 z w = z := by simp [mix]
@[simp] lemma mix_one (z w : ℂ) : mix 1 z w = w := by simp [mix]
@[simp] lemma mix_self (r : ℝ) (z : ℂ) : mix r z z = z := by simp only [mix]; push_cast; ring

lemma continuous_mix {X : Type} [TopologicalSpace X] {r : X → ℝ} {z w : X → ℂ}
    (hr : Continuous r) (hz : Continuous z) (hw : Continuous w) :
    Continuous fun x => mix (r x) (z x) (w x) := by unfold mix; fun_prop

lemma mix_eq_lineMap (r : ℝ) (z w : ℂ) : mix r z w = AffineMap.lineMap z w r := by
  rw [AffineMap.lineMap_apply_module, mix, Complex.real_smul, Complex.real_smul]

lemma norm_mix_le {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖mix r z w‖ ≤ 1 := by
  rw [mix_eq_lineMap, ← mem_closedBall_zero_iff]
  exact (convex_closedBall (0 : ℂ) 1).lineMap_mem (mem_closedBall_zero_iff.2 hz)
    (mem_closedBall_zero_iff.2 hw) hr

lemma norm_mix_lt {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hne : z ≠ w) : ‖mix r z w‖ < 1 := by
  rw [mix_eq_lineMap, ← mem_ball_zero_iff, ← interior_closedBall (0 : ℂ) one_ne_zero]
  exact (strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset
    (mem_closedBall_zero_iff.2 hz) (mem_closedBall_zero_iff.2 hw) hne
    (lineMap_mem_openSegment ℝ z w hr)

namespace Web
variable {Δ : Type} {S : Surface} (W : Web Δ S) (hF : Fills W.K)

/-- The point of the boundary of the cell of `d` at position `u` of `loop d`. -/
def bpt (d : Δ) (u : ℝ) : ℂ := circ (u / W.len d)

lemma len_pos (d : Δ) : (0 : ℝ) < W.len d := one_pos.trans_le (W.one_le_len d)

lemma continuous_bpt (d : Δ) : Continuous (W.bpt d) := by unfold bpt; fun_prop

lemma norm_bpt (d : Δ) (u : ℝ) : ‖W.bpt d u‖ = 1 := norm_polar1 _

lemma cell_bpt (d : Δ) (u : ℝ) : W.cell hF d 0 (W.bpt d u) = W.loop d u := by
  rw [bpt, (W.isCell hF d 0).bdry, rim, mul_div_cancel₀ _ (W.len_pos d).ne', add_zero]

lemma bpt_ne (d : Δ) {u v : ℝ} (h : u < v) (h' : v < u + W.len d) : W.bpt d u ≠ W.bpt d v :=
  fun e => by
    have := W.len_pos d
    have e' := circ_inj (abs_lt.2 ⟨by rw [← sub_div, lt_div_iff₀ this]; linarith,
      by rw [← sub_div, div_lt_iff₀ this]; linarith⟩) (Subtype.ext e)
    rw [div_left_inj' this.ne'] at e'; linarith

lemma cell_mem (d : Δ) {z : ℂ} (hz : ‖z‖ < 1) : W.cell hF d 0 z ∈ W.face d :=
  (W.isCell hF d 0).image ▸ mem_image_of_mem _ (mem_ball_zero_iff.2 hz)

/-- Paths in a cell with the same ends are homotopic. -/
lemma phom_cell (d : Δ) {a b : ℝ} {p q : ℝ → ℂ} (hp : Continuous p) (hq : Continuous q)
    (hp1 : ∀ x, ‖p x‖ ≤ 1) (hq1 : ∀ x, ‖q x‖ ≤ 1) (ha : p a = q a) (hb : p b = q b) :
    PHom a b (fun x => W.cell hF d 0 (p x)) fun x => W.cell hF d 0 (q x) :=
  ⟨fun r x => W.cell hF d 0 (mix r (p x) (q x)),
    (W.isCell hF d 0).cont.comp_continuous
      (continuous_mix (continuous_cl.comp continuous_fst) (hp.comp (by fun_prop))
        (hq.comp (by fun_prop)))
      fun z => mem_closedBall_zero_iff.2 (norm_mix_le (cl_mem _) (hp1 _) (hq1 _)),
    fun x _ => by simp, fun x _ => by simp, fun r _ => by simp [ha, hb]⟩

end Web

lemma PHom.congr {X : Type} [TopologicalSpace X] {a b : ℝ} {p q p' q' : ℝ → X} (hab : a ≤ b)
    (h : PHom a b p q) (hp : ∀ x ∈ Icc a b, p x = p' x) (hq : ∀ x ∈ Icc a b, q x = q' x) :
    PHom a b p' q' := by
  obtain ⟨H, hH, h0, h1, he⟩ := h
  exact ⟨H, hH, fun x hx => (h0 x hx).trans (hp x hx), fun x hx => (h1 x hx).trans (hq x hx),
    fun r hr => ⟨(he r hr).1.trans (hp a (left_mem_Icc.2 hab)),
      (he r hr).2.trans (hp b (right_mem_Icc.2 hab))⟩⟩

/-! ### Removing crossings -/

/-- A loop `c` read along a path `γ` of period `N` which meets `d` only at integers. -/
structure Track {X : Type} [TopologicalSpace X] (c d : Loop X) (N : ℕ) (γ : Per X N) : Prop where
  pos : 0 < N
  cls : SameClass c γ.loop
  cross : ∀ x, γ x ∈ range d → ∃ k : ℤ, x = k
  mem : ∀ k : ℤ, γ k ∈ range c
  inj : ∀ k l : ℤ, γ k = γ l → ∃ m : ℤ, k = l + m * N

lemma crossings_rev {X : Type} [TopologicalSpace X] (c d : Loop X) :
    crossings (Loop.rev c) d = crossings c d := by
  unfold crossings
  rw [← ((Equiv.neg UnitAddCircle).prodCongr (Equiv.refl UnitAddCircle)).injective.encard_image]
  congr 1; ext ⟨s, t⟩
  exact ⟨fun ⟨⟨s', t'⟩, h, e⟩ => by cases e; exact h, fun h => ⟨(-s, t), by simpa using h, by simp⟩⟩

/-- Replacing a piece of a track containing a crossing by a path off `d` lowers the number of
crossings. -/
lemma Track.fewer {X : Type} [TopologicalSpace X] {c d : Loop X} {N : ℕ} {γ γ' : Per X N}
    (T : Track c d N γ) (hc : Injective c) (hd : Injective d) (hfin : crossings c d ≠ ⊤)
    {a b : ℝ} (hab : a < b) (hb : b < a + N) {q : ℝ → X} (hγ' : γ'.toFun = splice N a b γ q)
    (hhom : γ.loop.Homotopic γ'.loop) (hq : ∀ x ∈ Icc a b, q x ∉ range d)
    {k₀ : ℤ} (hk : (k₀ : ℝ) ∈ Icc a b)
    (hk₀ : γ k₀ ∈ range d) : intersectionNumber c d < crossings c d := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 T.pos
  have hper : ∀ (m : ℤ) (x : ℝ), γ (x + m * N) = γ x := fun m x => γ.per.int_mul m x
  have key : ∀ t : ℝ, γ' (N * t) ∈ range d → ∃ l m : ℤ, (N : ℝ) * t = l + m * N ∧
      γ' (N * t) = γ l ∧ (l : ℝ) ∈ Ioo b (a + N) := fun t ht => by
    rw [hγ'] at ht ⊢
    obtain ⟨m, e, ⟨hm, e'⟩ | ⟨hm, e'⟩⟩ := splice_cases (a := a) (b := b) (γ := γ) (p := q) hN _
    · rw [e'] at ht; exact absurd ht (hq _ hm)
    · rw [e', e, hper] at ht
      obtain ⟨l, hl⟩ := T.cross _ ht
      rw [hl] at e hm
      exact ⟨l, m, e, by rw [e', e, hper], hm⟩
  have hsame : ∀ {l l' : ℤ}, (l : ℝ) ∈ Ico a (a + N) → (l' : ℝ) ∈ Ico a (a + N) →
      γ l = γ l' → l = l' := fun {l l'} hl hl' e => by
    obtain ⟨m, rfl⟩ := T.inj _ _ e
    push_cast at hl
    have : m = 0 := by
      have h1 : (m : ℝ) < 1 := by nlinarith [hl.1, hl.2, hl'.1, hl'.2]
      have h2 : (-1 : ℝ) < m := by nlinarith [hl.1, hl.2, hl'.1, hl'.2]
      have h1' : m < 1 := by exact_mod_cast h1
      have h2' : -1 < m := by exact_mod_cast h2
      omega
    simp [this]
  let C := {st : UnitAddCircle × UnitAddCircle | γ'.loop st.1 = d st.2}
  have hC : ∀ st ∈ C, ∃ t : ℝ, (t : UnitAddCircle) = st.1 ∧ ∃ l m : ℤ, (N : ℝ) * t = l + m * N ∧
      γ'.loop st.1 = γ l ∧ (l : ℝ) ∈ Ioo b (a + N) := fun st hst => by
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective st.1
    have h : γ'.loop st.1 ∈ range d := ⟨st.2, Eq.symm hst⟩
    rw [← ht, Per.loop_apply] at h ⊢
    exact ⟨t, rfl, key t h⟩
  have hsub : (fun st => γ'.loop st.1) '' C ⊆ (range c ∩ range d) \ {γ k₀} := by
    rintro _ ⟨st, hst, rfl⟩
    obtain ⟨t, -, l, m, -, e, hl⟩ := hC st hst
    refine ⟨⟨?_, st.2, Eq.symm hst⟩, fun h => ?_⟩
    · simp only [e]; exact T.mem l
    · have := hsame ⟨by linarith [hl.1], hl.2⟩ ⟨hk.1, hk.2.trans_lt hb⟩ (e.symm.trans h)
      rw [this] at hl; exact lt_irrefl _ (hl.1.trans_le hk.2)
  have hinj : InjOn (fun st => γ'.loop st.1) C := fun st hst st' hst' e => by
    simp only at e
    obtain ⟨t, ht, l, m, et, el, hl⟩ := hC st hst
    obtain ⟨t', ht', l', m', et', el', hl'⟩ := hC st' hst'
    obtain rfl := hsame ⟨by linarith [hl.1], hl.2⟩ ⟨by linarith [hl'.1], hl'.2⟩
      (el.symm.trans (e.trans el'))
    have : st.1 = st'.1 := by
      rw [← ht, ← ht', Growth.coe_eq_coe]
      exact ⟨m - m', mul_left_cancel₀ hN.ne' (by push_cast; linarith)⟩
    exact Prod.ext this (hd ((Eq.symm hst).trans (e.trans hst')))
  have hlt : crossings γ'.loop d < crossings c d := by
    rw [crossings_eq_encard hc hd] at hfin ⊢
    have h1 : crossings γ'.loop d ≤ ((range c ∩ range d) \ {γ k₀}).encard := by
      rw [crossings, ← hinj.encard_image]; exact encard_le_encard hsub
    exact h1.trans_lt (((encard_ne_top_iff.1 hfin).subset sdiff_subset).encard_lt_encard
      (sdiff_singleton_ssubset.2 (show γ k₀ ∈ range c ∩ range d from ⟨T.mem k₀, hk₀⟩)))
  rcases T.cls.trans (.inl hhom) with h | h
  · exact (intersectionNumber_le d h).trans_lt hlt
  · refine (intersectionNumber_le d h).trans_lt ?_
    rwa [crossings_rev]

end
end Fried.Invariance
