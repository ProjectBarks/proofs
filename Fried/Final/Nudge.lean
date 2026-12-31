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

public import Fried.Invariance.Drawn

/-! `HalfRealization.oriented` asks that the center of every cell be covered by the atlas of
`S`, which may miss finitely many points. This file removes that hypothesis from
`Invariance.realize_of_fill` by moving the center of each cell slightly inside the cell. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Final.Nudge

open Set Filter Topology Function
open Fried.Growth Fried.Invariance
open Fried.NormalForm (Param)
open HalfGluing (unturn)

noncomputable section

/-! ### A small reparametrization of the square -/

/-- A reparametrization of `[0, 1]` fixing the ends. -/
def bend (a t : ℝ) : ℝ := t + a * (t * (1 - t))

/-- The weight of the second coordinate. -/
def wt (a x : ℝ) : ℝ := a * (x * (1 - x))

/-- A reparametrization of the unit square fixing its boundary. -/
def nudge (a : ℝ) (p : Plane) : Plane := (bend (wt a p.2) p.1, bend (wt a p.1) p.2)

@[fun_prop] lemma continuous_bend {X : Type} [TopologicalSpace X] {a t : X → ℝ}
    (ha : Continuous a) (ht : Continuous t) : Continuous fun x => bend (a x) (t x) := by
  unfold bend; fun_prop
@[fun_prop] lemma continuous_wt {X : Type} [TopologicalSpace X] {a t : X → ℝ}
    (ha : Continuous a) (ht : Continuous t) : Continuous fun x => wt (a x) (t x) := by
  unfold wt; fun_prop
@[fun_prop] lemma continuous_nudge {X : Type} [TopologicalSpace X] {a : X → ℝ} {p : X → Plane}
    (ha : Continuous a) (hp : Continuous p) : Continuous fun x => nudge (a x) (p x) := by
  unfold nudge; fun_prop

@[simp] lemma bend_zero (a : ℝ) : bend a 0 = 0 := by simp [bend]
@[simp] lemma bend_one (a : ℝ) : bend a 1 = 1 := by simp [bend]
@[simp] lemma nudge_zero (p : Plane) : nudge 0 p = p := by simp [nudge, bend, wt]

/-- `p` lies on the boundary lines of the square. -/
def Bd (p : Plane) : Prop := p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1

lemma nudge_bd (a : ℝ) {p : Plane} (h : Bd p) : nudge a p = p := by
  obtain ⟨x, y⟩ := p
  rcases h with h | h | h | h <;> simp only at h <;> subst h <;> simp [nudge, bend, wt]

lemma bd_of_not_mem {p : Plane} (hp : p ∈ unitSq) (h : p ∉ openSq) : Bd p := by
  obtain ⟨⟨x0, x1⟩, y0, y1⟩ := hp
  by_contra hn
  simp only [Bd, not_or] at hn
  exact h ⟨⟨lt_of_le_of_ne x0 (Ne.symm hn.1), lt_of_le_of_ne x1 hn.2.1⟩,
    lt_of_le_of_ne y0 (Ne.symm hn.2.2.1), lt_of_le_of_ne y1 hn.2.2.2⟩

variable {a : ℝ}

lemma wt_mem (ha : a ∈ Icc (0 : ℝ) (1 / 2)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    wt a x ∈ Icc (0 : ℝ) (1 / 2) := by
  have h0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.2 hx.2)
  have h1 : x * (1 - x) ≤ 1 := by nlinarith [hx.1, hx.2]
  exact ⟨mul_nonneg ha.1 h0, (mul_le_of_le_one_right ha.1 h1).trans ha.2⟩

section
variable (ha : a ∈ Icc (0 : ℝ) (1 / 2))
include ha

lemma bend_mono : StrictMonoOn (bend a) (Icc 0 1) := fun s hs t ht h => by
  have : 0 < 1 + a * (1 - s - t) := by nlinarith [ha.1, ha.2, hs.1, ht.2]
  have := mul_pos (sub_pos.2 h) this
  unfold bend; nlinarith

lemma bend_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : bend a t ∈ Icc (0 : ℝ) 1 :=
  ⟨by simpa using (bend_mono ha).monotoneOn mem01 ht ht.1,
    by simpa using (bend_mono ha).monotoneOn ht mem11 ht.2⟩

lemma bend_mem' {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : bend a t ∈ Ioo (0 : ℝ) 1 :=
  ⟨by simpa using bend_mono ha mem01 (Ioo_subset_Icc_self ht) ht.1,
    by simpa using bend_mono ha (Ioo_subset_Icc_self ht) mem11 ht.2⟩

lemma bend_surj {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∃ s ∈ Icc (0 : ℝ) 1, bend a s = t :=
  intermediate_value_Icc zero_le_one (by fun_prop : Continuous (bend a)).continuousOn
    (by simpa using ht)

lemma nudge_mem {p : Plane} (hp : p ∈ unitSq) : nudge a p ∈ unitSq :=
  ⟨bend_mem (wt_mem ha hp.2) hp.1, bend_mem (wt_mem ha hp.1) hp.2⟩

lemma nudge_mem' {p : Plane} (hp : p ∈ openSq) : nudge a p ∈ openSq :=
  ⟨bend_mem' (wt_mem ha (sq_sub hp).2) hp.1, bend_mem' (wt_mem ha (sq_sub hp).1) hp.2⟩

/-- The displacement is a contraction for the sup norm. -/
lemma bend_lip {x x' y y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) {m : ℝ} (h1 : |x - x'| ≤ m)
    (h2 : |y - y'| ≤ m) :
    |bend (wt a y) x - bend (wt a y') x' - (x - x')| ≤ m / 2 := by
  have b1 : |1 - x - x'| ≤ 1 := abs_le.2 ⟨by linarith [hx.2, hx'.2], by linarith [hx.1, hx'.1]⟩
  have b2 : |1 - y - y'| ≤ 1 := abs_le.2 ⟨by linarith [hy.2, hy'.2], by linarith [hy.1, hy'.1]⟩
  have c1 : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → |t * (1 - t)| ≤ 1 / 2 := fun {t} ht => by
    rw [abs_of_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2))]; nlinarith [sq_nonneg (t - 1 / 2)]
  have key : ∀ {u v w : ℝ}, |u| ≤ 1 / 2 → |v| ≤ 1 → |w| ≤ m → |u * v * w| ≤ m / 2 :=
    fun {u v w} hu hv hw => by
      rw [abs_mul, abs_mul]
      calc _ ≤ 1 / 2 * 1 * m := by gcongr
        _ = m / 2 := by ring
  have k1 := key (c1 hy) b1 h1
  have k2 := key (c1 hx') b2 h2
  rw [show bend (wt a y) x - bend (wt a y') x' - (x - x') =
    a * (y * (1 - y) * (1 - x - x') * (x - x') + x' * (1 - x') * (1 - y - y') * (y - y')) by
      unfold bend wt; ring, abs_mul, abs_of_nonneg ha.1]
  have hm : 0 ≤ m := (abs_nonneg _).trans h1
  calc _ ≤ 1 / 2 * (m / 2 + m / 2) :=
        mul_le_mul ha.2 ((abs_add_le _ _).trans (add_le_add k1 k2)) (abs_nonneg _) (by norm_num)
    _ = m / 2 := by ring

lemma nudge_lip {p q : Plane} (hp : p ∈ unitSq) (hq : q ∈ unitSq) {m : ℝ}
    (h1 : |p.1 - q.1| ≤ m) (h2 : |p.2 - q.2| ≤ m) :
    |(nudge a p).1 - (nudge a q).1 - (p.1 - q.1)| ≤ m / 2 ∧
      |(nudge a p).2 - (nudge a q).2 - (p.2 - q.2)| ≤ m / 2 :=
  ⟨bend_lip ha hp.1 hq.1 hp.2 hq.2 h1 h2, bend_lip ha hp.2 hq.2 hp.1 hq.1 h2 h1⟩

/-- No convex combination of `nudge a` with the identity collapses two points. -/
lemma nudge_sep {p q : Plane} (hp : p ∈ unitSq) (hq : q ∈ unitSq) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1)
    (e : (1 - s) • (p - q) + s • (nudge a p - nudge a q) = 0) : p = q := by
  obtain ⟨l1, l2⟩ := nudge_lip ha hp hq (le_max_left |p.1 - q.1| |p.2 - q.2|) (le_max_right _ _)
  have key : ∀ {u w m : ℝ}, |w - u| ≤ m / 2 → (1 - s) * u + s * w = 0 → |u| ≤ m / 2 :=
    fun {u w m} h e => by
      rw [show u = -(s * (w - u)) by linarith, abs_neg, abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans h
  have k := max_le (key l1 (congrArg Prod.fst e)) (key l2 (congrArg Prod.snd e))
  have z : max |p.1 - q.1| |p.2 - q.2| ≤ 0 := by linarith
  exact Prod.ext (sub_eq_zero.1 (abs_nonpos_iff.1 ((le_max_left _ _).trans z)))
    (sub_eq_zero.1 (abs_nonpos_iff.1 ((le_max_right _ _).trans z)))

lemma nudge_inj : InjOn (nudge a) unitSq := fun p hp q hq e =>
  nudge_sep ha hp hq mem11 (by rw [e]; simp)

lemma nudge_surj {p : Plane} (hp : p ∈ unitSq) : ∃ q ∈ unitSq, nudge a q = p := by
  -- For each `y`, solve for `x`; then solve for `y` by the intermediate value theorem.
  let X : ℝ → ℝ := fun y => (bend_surj (wt_mem ha (cl_mem y)) hp.1).choose
  have hX : ∀ y, X y ∈ Icc (0 : ℝ) 1 ∧ bend (wt a (cl y)) (X y) = p.1 := fun y =>
    (bend_surj (wt_mem ha (cl_mem y)) hp.1).choose_spec
  have cX : Continuous X := by
    refine (LipschitzWith.of_dist_le_mul (K := 2) fun y y' => ?_).continuous
    have h1 := bend_lip ha (hX y).1 (hX y').1 (cl_mem y) (cl_mem y')
      (m := max |X y - X y'| |cl y - cl y'|) (le_max_left _ _) (le_max_right _ _)
    rw [(hX y).2, (hX y').2, sub_self, zero_sub, abs_neg] at h1
    have h2 : |cl y - cl y'| ≤ |y - y'| := abs_max_sub_max_le_max _ _ _ _ |>.trans
      (max_le (by simp) (abs_min_sub_min_le_max _ _ _ _ |>.trans (max_le (by simp) le_rfl)))
    have h3 : |X y - X y'| ≤ |cl y - cl y'| := by
      rcases le_total |X y - X y'| |cl y - cl y'| with h | h
      · exact h
      · rw [max_eq_left h] at h1; linarith [abs_nonneg (cl y - cl y')]
    simp only [Real.dist_eq, NNReal.coe_ofNat]
    linarith [abs_nonneg (y - y')]
  obtain ⟨y, hy, e⟩ := intermediate_value_Icc (f := fun y => bend (wt a (X y)) y) zero_le_one
    (by fun_prop) (by simpa using hp.2)
  refine ⟨(X y, y), ⟨(hX y).1, hy⟩, Prod.ext ?_ e⟩
  simpa [nudge, cl_eq hy] using (hX y).2

lemma locEmb_nudge : Thurston.LocEmb (nudge a) openSq :=
  ⟨(continuous_nudge continuous_const continuous_id).continuousOn,
    (nudge_inj ha).mono fun _ => sq_sub⟩

lemma locDeg_nudge {p : Plane} (hp : p ∈ openSq) : Thurston.LocDeg (nudge a) openSq p 1 := by
  refine locDeg_of_near (M := 1) (by simp) (locEmb_nudge ha)
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp) ?_
  have t : Tendsto (fun v : Plane => p + v) (𝓝 0) (𝓝 p) := by
    simpa using (show Continuous fun v : Plane => p + v by fun_prop).tendsto 0
  filter_upwards [t.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)] with v hv hv0 s hs e
  have : act 1 v = v := by ext <;> simp [act]
  rw [this] at e
  exact hv0 (by simpa using nudge_sep ha (sq_sub hv) (sq_sub hp) hs (by rwa [add_sub_cancel_left]))

end

/-! ### Cells without the orientation clause -/

variable {A B Q : Type} {G : HalfGluing A B Q} {S : Surface}

lemma bd_unturn (x : Fr Q) {p : Plane} (h : Bd p) : Bd (unturn x p).2 := by
  obtain ⟨q, _ | _⟩ := x
  · exact h
  · obtain ⟨s, t⟩ := p
    rcases h with h | h | h | h <;> simp only at h <;> subst h <;> simp [unturn, turnPt, Bd]

lemma eqv_bd {z w : Q × Plane} (h : Relation.EqvGen G.Glue z w) : z = w ∨ Bd z.2 ∧ Bd w.2 := by
  induction h with
  | rel _ _ h =>
    cases h with
    | right x y _ => exact .inr ⟨bd_unturn _ (.inr (.inl rfl)), bd_unturn _ (.inl rfl)⟩
    | up x s _ =>
      exact .inr ⟨bd_unturn _ (.inr (.inr (.inr rfl))), bd_unturn _ (.inr (.inr (.inl rfl)))⟩
  | refl => exact .inl rfl
  | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
  | trans _ _ _ _ _ ih ih' =>
    rcases ih with rfl | h
    · exact ih'
    · rcases ih' with rfl | h'
      exacts [.inr h, .inr ⟨h.1, h'.2⟩]

/-- A realization in which every cell is positively oriented somewhere. -/
structure Cells (G : HalfGluing A B Q) (S : Surface) where
  cell : Q → Plane → S
  continuousOn : ∀ q, ContinuousOn (cell q) unitSq
  surj : ∀ x, ∃ q, ∃ p ∈ unitSq, cell q p = x
  eq_iff : ∀ q q', ∀ p ∈ unitSq, ∀ p' ∈ unitSq,
    cell q p = cell q' p' ↔ Relation.EqvGen G.Glue (q, p) (q', p')
  pos : ∀ q, ∃ p ∈ openSq, S.PositiveAt (cell q) openSq p

lemma not_bd {p : Plane} (m : p ∈ openSq) : ¬ Bd p := by
  rintro (b | b | b | b)
  exacts [m.1.1.ne' b, m.1.2.ne b, m.2.1.ne' b, m.2.2.ne b]

namespace Cells
variable (C : Cells G S)

lemma isOpen_sq : IsOpen openSq := isOpen_Ioo.prod isOpen_Ioo

lemma param (q : Q) : Param (C.cell q) openSq :=
  ⟨isOpen_sq, (C.continuousOn q).mono fun _ => sq_sub, fun p hp r hr e =>
    (eqv_bd ((C.eq_iff q q p (sq_sub hp) r (sq_sub hr)).1 e)).elim (congrArg Prod.snd)
      fun b => (not_bd hp b.1).elim⟩

lemma exists_shift (q : Q) :
    ∃ a ∈ Icc (0 : ℝ) (1 / 2), Covered S (C.cell q (nudge a (1 / 2, 1 / 2))) := by
  let m : ℝ → Plane := fun a => nudge a (1 / 2, 1 / 2)
  have hm : ∀ a ∈ Icc (0 : ℝ) (1 / 2), m a ∈ openSq := fun a ha =>
    nudge_mem' ha ⟨half_mem', half_mem'⟩
  have hi : InjOn (fun a => C.cell q (m a)) (Icc 0 (1 / 2)) := fun a ha b hb e => by
    have := congrArg Prod.fst ((C.param q).inj (hm a ha) (hm b hb) e)
    simp only [m, nudge, bend, wt] at this; linarith
  have hf := Finite.of_finite_image (s := Icc 0 (1 / 2) ∩ (fun a => C.cell q (m a)) ⁻¹'
    {x | ¬ Covered S x}) (finite_uncovered.subset (image_subset_iff.2 inter_subset_right))
    (hi.mono inter_subset_left)
  obtain ⟨a, ha, hn⟩ := ((Icc_infinite (show (0 : ℝ) < 1 / 2 by norm_num)).sdiff hf).nonempty
  exact ⟨a, ha, by_contra fun h => hn ⟨ha, h⟩⟩

/-- The shift used in cell `q`. -/
def shift (q : Q) : ℝ := (C.exists_shift q).choose

lemma shift_mem (q : Q) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : r * C.shift q ∈ Icc (0 : ℝ) (1 / 2) :=
  have h := (C.exists_shift q).choose_spec.1
  ⟨mul_nonneg hr.1 h.1, (mul_le_of_le_one_left h.1 hr.2).trans h.2⟩

lemma shift_mem1 (q : Q) : C.shift q ∈ Icc (0 : ℝ) (1 / 2) := (C.exists_shift q).choose_spec.1

/-- Cell `q` with its center moved. -/
def cell' (q : Q) (p : Plane) : S := C.cell q (nudge (C.shift q) p)

lemma cont' (q : Q) : ContinuousOn (C.cell' q) unitSq :=
  (C.continuousOn q).comp (continuous_nudge continuous_const continuous_id).continuousOn
    fun _ => nudge_mem (C.shift_mem1 q)

lemma eqv_nudge {z w : Q × Plane} (hz : z.2 ∈ unitSq) (hw : w.2 ∈ unitSq) :
    Relation.EqvGen G.Glue (z.1, nudge (C.shift z.1) z.2) (w.1, nudge (C.shift w.1) w.2) ↔
      Relation.EqvGen G.Glue z w := by
  have fix : ∀ {z : Q × Plane}, z.2 ∈ unitSq → Bd (nudge (C.shift z.1) z.2) →
      nudge (C.shift z.1) z.2 = z.2 := fun {z} hz b => by
    by_cases h : z.2 ∈ openSq
    · exact (not_bd (nudge_mem' (C.shift_mem1 z.1) h) b).elim
    · exact nudge_bd _ (bd_of_not_mem hz h)
  constructor
  · intro h
    rcases eqv_bd h with e | ⟨b1, b2⟩
    · obtain ⟨q, p⟩ := z; obtain ⟨q', r⟩ := w
      obtain ⟨rfl, e⟩ := Prod.mk.inj e
      obtain rfl : p = r := nudge_inj (C.shift_mem1 q) hz hw e
      exact .refl _
    · rwa [fix hz b1, fix hw b2] at h
  · intro h
    rcases eqv_bd h with rfl | ⟨b1, b2⟩
    · exact .refl _
    · rwa [nudge_bd _ b1, nudge_bd _ b2]

lemma eq_iff' (q q' : Q) (p : Plane) (hp : p ∈ unitSq) (p' : Plane) (hp' : p' ∈ unitSq) :
    C.cell' q p = C.cell' q' p' ↔ Relation.EqvGen G.Glue (q, p) (q', p') :=
  (C.eq_iff q q' _ (nudge_mem (C.shift_mem1 q) hp) _ (nudge_mem (C.shift_mem1 q') hp')).trans
    (C.eqv_nudge (z := (q, p)) (w := (q', p')) hp hp')

lemma oriented' (q : Q) : S.PositiveAt (C.cell' q) openSq (1 / 2, 1 / 2) := by
  have ha := C.shift_mem1 q
  have H : Param (C.cell' q) openSq := ⟨isOpen_sq, (C.cont' q).mono fun _ => sq_sub,
    fun p hp r hr e => (C.param q).inj (nudge_mem' ha hp) (nudge_mem' ha hr) e |>
      nudge_inj ha (sq_sub hp) (sq_sub hr)⟩
  have hcov : Covered S (C.cell' q (1 / 2, 1 / 2)) := (C.exists_shift q).choose_spec.2
  have hm : ((1 / 2, 1 / 2) : Plane) ∈ openSq := ⟨half_mem', half_mem'⟩
  obtain ⟨p, -, hp⟩ := C.pos q
  exact (C.param q).pos_comp (locEmb_nudge ha) (isOpen_sq.mem_nhds hm) (locDeg_nudge ha hm)
    (propagate_all (C.param q) ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected hp (nudge_mem' ha hm) hcov)
    (Eventually.of_forall fun _ => rfl) H hm

/-- The realization with moved centers. -/
def realize : HalfRealization G S where
  cell := C.cell'
  continuousOn := C.cont'
  surj x := by
    obtain ⟨q, p, hp, rfl⟩ := C.surj x
    obtain ⟨r, hr, rfl⟩ := nudge_surj (C.shift_mem1 q) hp
    exact ⟨q, r, hr, rfl⟩
  eq_iff := C.eq_iff'
  oriented := C.oriented'

/-! ### Cores -/

/-- The point of `x` in the frame of `d`, with the centers moved by the fraction `r`. -/
def pt (r : ℝ) (d : Bool) (x : Fr Q) (u : ℝ) : S :=
  C.cell x.1 (nudge (cl r * C.shift x.1) (unturn x (sw d (cl u, 1 / 2))).2)

lemma continuous_pt (d : Bool) (x : Fr Q) : Continuous fun z : ℝ × ℝ => C.pt z.1 d x z.2 := by
  have : Continuous fun u : ℝ => (unturn x (sw d (cl u, 1 / 2))).2 := by
    obtain ⟨q, _ | _⟩ := x
    · change Continuous fun u : ℝ => sw d (cl u, 1 / 2); fun_prop
    · change Continuous fun u : ℝ => turnPt (sw d (cl u, 1 / 2)); unfold turnPt; fun_prop
  exact (C.continuousOn x.1).comp_continuous (continuous_nudge (by fun_prop) (this.comp continuous_snd))
    fun z => nudge_mem (C.shift_mem _ (cl_mem _)) (unturn_mem x (sw_mem.2 ⟨cl_mem _, half_mem⟩))

lemma pt_zero (d : Bool) (x : Fr Q) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    C.pt 0 d x u = C.cell x.1 (unturn x (sw d (u, 1 / 2))).2 := by
  simp [pt, cl_eq hu, cl_eq mem01]

lemma pt_one (d : Bool) (x : Fr Q) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    C.pt 1 d x u = Growth.P C.realize d x (u, 1 / 2) := by
  simp only [pt, cl_eq hu, cl_eq mem11, one_mul]; rfl

lemma join (d : Bool) (x : Fr Q) (k : ℤ) (r : ℝ) :
    C.pt r d ((fwd G d ^ k) x) 1 = C.pt r d ((fwd G d ^ (k + 1)) x) 0 := by
  rw [pt, pt, cl_eq mem11, cl_eq mem01, zpow_succ_apply,
    nudge_bd _ (bd_unturn _ (by cases d; exacts [.inr (.inl rfl), .inr (.inr (.inr rfl))])),
    nudge_bd _ (bd_unturn _ (by cases d; exacts [.inl rfl, .inr (.inr (.inl rfl))]))]
  refine (C.eq_iff _ _ _ (unturn_mem _ (sw_mem.2 ⟨mem11, half_mem⟩)) _
    (unturn_mem _ (sw_mem.2 ⟨mem01, half_mem⟩))).2 (.rel _ _ ?_)
  cases d
  exacts [.right _ _ half_mem, .up _ _ half_mem]

/-- The middle line of the cylinder through `x`. -/
def line (r : ℝ) (d : Bool) (x : Fr Q) : ℝ → S := cat fun k => C.pt r d ((fwd G d ^ k) x)

lemma continuous_line (d : Bool) (x : Fr Q) : Continuous fun z : ℝ × ℝ => C.line z.1 d x z.2 :=
  continuous_cat (seg := fun k r u => C.pt r d ((fwd G d ^ k) x) u)
    (fun k => ((C.continuous_pt d ((fwd G d ^ k) x)).comp (f := fun z : ℝ × ℝ => (z.1, cl z.2)) (by fun_prop)).congr
      fun z => by simp only [comp, pt, cl_eq (cl_mem z.2)])
    (C.join d x)

lemma line_apply (r : ℝ) (d : Bool) (x : Fr Q) (k : ℤ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    C.line r d x (k + u) = C.pt r d ((fwd G d ^ k) x) u := cat_apply (fun k => C.join d x k r) k hu

lemma line_per (r : ℝ) (d : Bool) (x : Fr Q) (s : ℝ) :
    C.line r d x (s + per' G d x) = C.line r d x s := by
  obtain ⟨k, u, hu, rfl⟩ := exists_int_add s
  have := zpow_mul_per' (G := G) d x 1
  rw [mul_one] at this
  rw [show (k : ℝ) + u + per' G d x = ((k + per' G d x : ℤ) : ℝ) + u by push_cast; ring,
    C.line_apply _ _ _ _ hu, C.line_apply _ _ _ _ hu, zpow_add_apply, this]

/-- A loop running once along the middle line of the unmoved cells is in the class of the
core curve. -/
lemma sameClass {v : A ⊕ B} {x : Fr Q} (hx : lab G (ax v) x.1 = v) {c : Loop S} {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) (hρM : ∀ t, ρ (t + 1) = ρ t + per' G (ax v) x)
    (hc : ∀ t : ℝ, c t = C.line 0 (ax v) x (ρ t)) : SameClass c (core C.realize v) := by
  have hper : ∀ r, Periodic (fun t => C.line r (ax v) x (ρ t)) 1 := fun r t => by
    simp only [hρM, C.line_per]
  have hcont : Continuous fun z : ℝ × ℝ => C.line z.1 (ax v) x (ρ z.2) :=
    (C.continuous_line (ax v) x).comp (f := fun z : ℝ × ℝ => (z.1, ρ z.2)) (by fun_prop)
  let e : Loop S := mkLoop _ (hcont.comp (f := fun t : ℝ => ((1 : ℝ), t)) (by fun_prop)) (hper 1)
  have he : ∀ t : ℝ, e t = C.line 1 (ax v) x (ρ t) := mkLoop_apply _ _ _
  refine (SameClass.of_homotopic (d := e) (homotopic_of_per
    (fun r t => C.line r (ax v) x (ρ t))
    (hcont.comp (f := fun z : unitInterval × ℝ => ((z.1 : ℝ), z.2)) (by fun_prop))
    (fun r _ => hper r) (fun t => (hc t).symm) fun t => (he t).symm)).trans
    (sameClass_core C.realize hx hρ hρM fun t => ?_)
  rw [he]
  obtain ⟨k, u, hu, h⟩ := exists_int_add (ρ t)
  rw [h, C.line_apply _ _ _ _ hu, C.pt_one _ _ hu, dev_apply _ _ _ _ hu half_mem]

end Cells

/-! ### Application to filled drawings -/

section Fill
variable {D : Drawing (gridOf G) S} (F : Fill D)

lemma exists_pos (q : Q) : ∃ p ∈ openSq, S.PositiveAt (F.cell q) openSq p := by
  obtain ⟨r, hr, hpos⟩ := F.pos_quad (dartAt q 0)
  have e : ∀ p : Plane, act ((2 : ℝ) • (1 : Mat2)) p + 0 = (2 * p.1, 2 * p.2) := fun p => by
    ext <;> simp [act]
  have hr2 : ((2 : ℝ) * (r.1 / 2), (2 : ℝ) * (r.2 / 2)) = r := by ext <;> simp <;> ring
  let W : Set Plane := (fun p : Plane => ((2 : ℝ) * p.1, (2 : ℝ) * p.2)) ⁻¹' lowTri
  have hW : IsOpen W := isOpen_lowTri.preimage (by fun_prop)
  have hrW : ((r.1 / 2, r.2 / 2) : Plane) ∈ W := by
    change ((2 : ℝ) * (r.1 / 2), (2 : ℝ) * (r.2 / 2)) ∈ lowTri
    rwa [hr2]
  have ho : ((r.1 / 2, r.2 / 2) : Plane) ∈ openSq := by
    obtain ⟨h1, h2, h3⟩ := hr
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith
  refine ⟨_, ho, (F.param_quad _).pos_affine (M := (2 : ℝ) • (1 : Mat2)) 0 (by simp)
    (by rwa [e, hr2]) (mem_of_superset (hW.mem_nhds hrW) fun p hp => ?_) (F.param_cell q) ho⟩
  have := F.cell_loc q 0 (r := Fried.Surface.unloc 0 p) (lowTri_sub hp)
  rw [Fried.Surface.loc_unloc 0 p] at this
  change F.cell q p = F.quad _ _
  rw [e]; exact this

/-- The cells assembled from the discs. -/
def cells : Cells G S where
  cell := F.cell
  continuousOn := F.continuousOn_cell
  surj := F.surj_cell
  eq_iff q q' _ hp _ hp' := F.cell_eq_iff q q' hp hp'
  pos := exists_pos F

lemma pt_half (k : Bool) (x : Fr Q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    (cells F).pt 0 k x (1 / 2 + t) = D.edge (x, k) t := by
  have hθ : 1 / 2 + t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e : unturn x (sw k (1 / 2 + t, 1 / 2)) = cpos (x, k) (sqp 1 (1 / 2 + t)) := by
    rw [sqp_hi (by linarith [ht.1])]
    cases k <;> simp only [cpos, place, sw, Bool.false_eq_true, ↓reduceIte,
      Prod.swap_prod_mk] <;> congr 1 <;> ext <;> simp only <;> ring
  rw [Cells.pt_zero _ _ _ hθ]
  change F.at' _ = _
  rw [e, F.at_cpos _ (sqp_mem mem11 hθ), F.quad_sqp _ mem11 hθ, F.sec_one _ hθ,
    D.walk_hi _ (by linarith [ht.1]), add_sub_cancel_left]

lemma line_edge (k : Bool) (x : Fr Q) (n : ℤ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (cells F).line 0 k x (n + 1 / 2 + t) = D.edge ((fwd G k ^ n) x, k) t := by
  rcases le_total t (1 / 2) with h | h
  · rw [add_assoc, Cells.line_apply _ _ _ _ n ⟨by linarith [ht.1], by linarith⟩]
    exact pt_half F k _ ⟨ht.1, h⟩
  · have hu : 1 - t ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [ht.2], by linarith⟩
    rw [show (n : ℝ) + 1 / 2 + t = ((n + 1 : ℤ) : ℝ) + (t - 1 / 2) by push_cast; ring,
      Cells.line_apply _ _ _ _ _ ⟨by linarith, by linarith [ht.2]⟩,
      Cells.pt_zero _ _ _ ⟨by linarith, by linarith [ht.2]⟩, zpow_succ_apply,
      ← unturn_turn, ← sw_turnPt, show turnPt (t - 1 / 2, 1 / 2) = (1 / 2 + (1 - t), 1 / 2) by
        ext <;> simp [turnPt] <;> ring]
    refine (Cells.pt_zero (cells F) k (halfTurn (fwd G k ((fwd G k ^ n) x)))
      ⟨by linarith [hu.1], by linarith [hu.2]⟩).symm.trans ((pt_half F k _ hu).trans ?_)
    exact (D.opp ((fwd G k ^ n) x, k) _ (one_sub_mem ht)).trans (by rw [sub_sub_cancel])

end Fill
end

end Fried.Final.Nudge

namespace Fried.Final

open Set Fried.Invariance Fried.Final.Nudge
open Fried.NormalForm (Cross Good gluing crep)
open Fried.Growth (per' fwd)

/-- `Invariance.realize_of_fill` without the hypothesis that the crossings are covered by the
atlas. -/
theorem realize_of_fill' {S : Surface} {A B : Type} {P : FillingPair S A B}
    {sg : Cross P → Bool} (h : Good P sg)
    (F : Fill ((drawn P sg).cast (gridOf_gluing h).symm)) :
    ∃ R : HalfRealization (gluing P h) S, (gluing P h).inter = P.inter ∧
      ∀ v, SameClass (P.curve v) (Growth.core R v) := by
  have hE := (drawn P sg).cast_edge (gridOf_gluing h).symm
  refine ⟨(cells F).realize, NormalForm.gluing_inter P h, fun v => ?_⟩
  obtain ⟨⟨q, b⟩, hq⟩ := Growth.exists_lab (G := gluing P h) v
  generalize hk : Growth.ax v = k at hq
  have hlab : ∀ k q, (cycK P k).lab q = Growth.lab (gluing P h) k q := fun k q => by
    cases k <;> rfl
  obtain ⟨ρ, hρ, hρM, hρe⟩ := exists_unroll (cycK P k) q
  have hper : per' (gluing P h) k (q, dirK P sg k q) = Function.minimalPeriod (cycK P k).perm q := by
    rw [per', fwd_gluing, per_lift2]
  refine (cells F).sameClass (x := (q, dirK P sg k q)) (by rw [hk]; exact hq)
    (ρ := fun t => ρ (t - crep ((cycK P k).pos q)) + 1 / 2) (by fun_prop) (fun t => ?_) fun t => ?_
  · rw [hk, hper, add_sub_right_comm, hρM]; ring
  · obtain ⟨n, u, hu, e1, e2⟩ := hρe (t - crep ((cycK P k).pos q))
    rw [add_sub_cancel] at e2
    rw [hk, e1, add_right_comm, line_edge _ _ _ _ hu, hE, fwd_gluing, zpow_lift2]
    change _ = cedge P sg (fdart sg k _) u
    have := Growth.lab_zpow (G := gluing P h) k n (q, dirK P sg k q)
    rw [fwd_gluing, zpow_lift2] at this
    rw [cedge_f, arcPt, ← e2, hlab, ← hq]
    exact congrArg (fun v => P.curve v _) this.symm

end Fried.Final
