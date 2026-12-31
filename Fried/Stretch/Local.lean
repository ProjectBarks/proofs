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

public import Fried.Stretch.Cut
public import Fried.Final.GeoSeams

/-! Local geometry of a tiling in seam coordinates. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Stretch

open Set Filter Topology Metric Function
open Fried.Invariance Fried.Final

noncomputable section

/-! ### Coordinates -/

lemma co_ap (m : Mot) (d : Bool) (p : Plane) : co d (m.ap p) = sgn m.b * co d p + co d m.c := by
  cases d <;> rfl

lemma ap_mk2 (m : Mot) (d : Bool) (a t : ℝ) :
    m.ap (mk2 d a t) = mk2 d (sgn m.b * a + co d m.c) (sgn m.b * t + co (!d) m.c) := by
  cases d <;> rfl

lemma continuous_mk2 (d : Bool) (a : ℝ) : Continuous (mk2 d a : ℝ → Plane) := by
  cases d <;> unfold mk2 <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

lemma continuous_co (d : Bool) : Continuous (co d : Plane → ℝ) := by
  cases d; exacts [continuous_fst, continuous_snd]

lemma co_swap (d : Bool) (p : Plane) : co d p.swap = co (!d) p := by cases d <;> rfl

/-- Inward displacement from side `s`. -/
def inw (l : ℝ) (s : Bool) (a : ℝ) : ℝ := if s then l - a else a

lemma inw_inw (l : ℝ) (s : Bool) (a : ℝ) : inw l s (inw l s a) = a := by
  cases s <;> simp [inw]

lemma inw_zero (l : ℝ) (s : Bool) : inw l s 0 = sc l s := by cases s <;> simp [inw, sc]

lemma inw_sc (l : ℝ) (s : Bool) : inw l s (sc l s) = 0 := by cases s <;> simp [inw, sc]

@[fun_prop] lemma continuous_inw (l : ℝ) (s : Bool) : Continuous (inw l s) := by
  cases s <;> unfold inw <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

lemma inw_mem {l : ℝ} (s : Bool) (a : ℝ) : inw l s a ∈ Icc 0 l ↔ a ∈ Icc 0 l := by
  cases s
  · rfl
  · simp only [inw, ite_true, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

lemma inw_mem' {l : ℝ} (s : Bool) (a : ℝ) : inw l s a ∈ Ioo 0 l ↔ a ∈ Ioo 0 l := by
  cases s
  · rfl
  · simp only [inw, ite_true, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

lemma sc_mem {l : ℝ} (hl : 0 < l) (s : Bool) : sc l s ∈ Icc 0 l := by
  cases s <;> simp [sc, hl.le]

lemma sc_notMem (l : ℝ) (s : Bool) : sc l s ∉ Ioo 0 l := by cases s <;> simp [sc]

lemma sc_inj {l : ℝ} (hl : 0 < l) {s s' : Bool} (h : sc l s = sc l s') : s = s' := by
  cases s <;> cases s' <;> simp [sc] at h ⊢ <;> linarith

lemma exists_sc {l a : ℝ} (h : a ∈ Icc 0 l) (h' : a ∉ Ioo 0 l) : ∃ s, a = sc l s := by
  rcases h.1.lt_or_eq with h1 | h1
  · exact ⟨true, h.2.eq_or_lt.resolve_right fun h2 => h' ⟨h1, h2⟩⟩
  · exact ⟨false, h1.symm⟩

/-- Near side `s`, membership in `[0, l]` is one-sided. -/
lemma near_side {l : ℝ} (hl : 0 < l) (s : Bool) :
    ∀ᶠ a in 𝓝 (sc l s), (a ∈ Icc 0 l ↔ 0 ≤ inw l s a) ∧ (a ∈ Ioo 0 l ↔ 0 < inw l s a) := by
  have : ∀ᶠ a in 𝓝 (sc l s), inw l s a < l :=
    (continuous_inw l s).continuousAt.eventually (gt_mem_nhds (by rwa [inw_sc]))
  filter_upwards [this] with a ha
  rw [← inw_mem s, ← inw_mem' s]
  exact ⟨and_iff_left ha.le, and_iff_left ha⟩

/-- The coordinate map `t ↦ ± t + c`. -/
def aff (b : Bool) (c t : ℝ) : ℝ := sgn b * t + c

variable {S : Surface} {F : FlatStructure S} {ι : Type}

namespace Tl
variable (T : Tiling F ι)

lemma len_pos (i : ι) (d : Bool) : 0 < T.len i d := by
  cases d; exacts [(T.pos i).2, (T.pos i).1]

/-- The open rectangle in seam coordinates. -/
def obox (i : ι) : Set Plane := orect (T.sz i).swap

lemma mem_box {i : ι} {p : Plane} (d : Bool) :
    p ∈ T.box i ↔ co d p ∈ Icc 0 (T.len i d) ∧ co (!d) p ∈ Icc 0 (T.len i (!d)) := by
  cases d; exacts [Iff.rfl, and_comm]

lemma mem_obox {i : ι} {p : Plane} (d : Bool) :
    p ∈ obox T i ↔ co d p ∈ Ioo 0 (T.len i d) ∧ co (!d) p ∈ Ioo 0 (T.len i (!d)) := by
  cases d; exacts [Iff.rfl, and_comm]

lemma mk2_mem_box {i : ι} {d : Bool} {a t : ℝ} :
    mk2 d a t ∈ T.box i ↔ a ∈ Icc 0 (T.len i d) ∧ t ∈ Icc 0 (T.len i (!d)) := by
  rw [mem_box T d, co_mk2, co_mk2']

lemma mk2_mem_obox {i : ι} {d : Bool} {a t : ℝ} :
    mk2 d a t ∈ obox T i ↔ a ∈ Ioo 0 (T.len i d) ∧ t ∈ Ioo 0 (T.len i (!d)) := by
  rw [mem_obox T d, co_mk2, co_mk2']

lemma obox_sub (i : ι) : obox T i ⊆ T.box i :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

lemma swap_mem {i : ι} {p : Plane} : p.swap ∈ rect (T.sz i) ↔ p ∈ T.box i := and_comm

lemma isCompact_box (i : ι) : IsCompact (T.box i) := isCompact_Icc.prod isCompact_Icc

lemma cont (i : ι) : ContinuousOn (T.gp i) (T.box i) :=
  (T.cont i).comp continuous_swap.continuousOn fun _ h => (swap_mem T).2 h

lemma inj (i : ι) : InjOn (T.gp i) (T.box i) := fun _ hp _ hq e =>
  Prod.swap_injective (T.inj i ((swap_mem T).2 hp) ((swap_mem T).2 hq) e)

lemma disj {i j : ι} {p q : Plane} (hp : p ∈ obox T i) (hq : q ∈ T.box j)
    (e : T.gp i p = T.gp j q) : i = j := T.disj i j p.swap ⟨hp.2, hp.1⟩ _ ((swap_mem T).2 hq) e

/-- The image of tile `i`. -/
def img (i : ι) : Set S := T.gp i '' T.box i

lemma mem_img {i : ι} {p : Plane} (hp : p ∈ T.box i) : T.gp i p ∈ img T i := ⟨p, hp, rfl⟩

lemma cover (x : S) : ∃ i, x ∈ img T i := by
  obtain ⟨i, p, hp, rfl⟩ := T.cover x
  exact ⟨i, p.swap, ⟨hp.2, hp.1⟩, rfl⟩

lemma isClosed_img (i : ι) : IsClosed (img T i) :=
  ((isCompact_box T i).image_of_continuousOn (cont T i)).isClosed

/-- Coordinates of a point in tile `i`. -/
def pos (i : ι) (x : S) : Plane := invFunOn (T.gp i) (T.box i) x

lemma pos_gp {i : ι} {p : Plane} (hp : p ∈ T.box i) : pos T i (T.gp i p) = p :=
  (inj T i).leftInvOn_invFunOn hp

lemma pos_mem {i : ι} {x : S} (hx : x ∈ img T i) : pos T i x ∈ T.box i := invFunOn_mem hx
lemma gp_pos {i : ι} {x : S} (hx : x ∈ img T i) : T.gp i (pos T i x) = x := invFunOn_eq hx

lemma pos_eq {i : ι} {x : S} {p : Plane} (hp : p ∈ T.box i) (e : T.gp i p = x) :
    pos T i x = p := e ▸ pos_gp T hp

/-- A property holding near `p` in the tile holds at the preimages of points near `gp i p`. -/
lemma eventually_img {i : ι} {p : Plane} (hp : p ∈ T.box i) {P : Plane → Prop}
    (h : ∀ᶠ q in 𝓝[T.box i] p, P q) :
    ∀ᶠ y in 𝓝 (T.gp i p), ∀ q ∈ T.box i, T.gp i q = y → P q := by
  obtain ⟨U, hU, hpU, hsub⟩ := mem_nhdsWithin.1 h
  have hC : IsClosed (T.gp i '' (T.box i \ U)) :=
    (((isCompact_box T i).diff hU).image_of_continuousOn ((cont T i).mono sdiff_subset)).isClosed
  have hn : T.gp i p ∉ T.gp i '' (T.box i \ U) := by
    rintro ⟨q, hq, e⟩
    exact hq.2 (inj T i hq.1 hp e ▸ hpU)
  filter_upwards [hC.isOpen_compl.mem_nhds hn] with y hy q hq e
  by_cases hqU : q ∈ U
  · exact hsub ⟨hqU, hq⟩
  · exact absurd ⟨q, ⟨hq, hqU⟩, e⟩ hy

lemma eventually_all_img (x : S) (P : ι → Plane → Prop)
    (h : ∀ i, x ∈ img T i → ∀ᶠ q in 𝓝[T.box i] (pos T i x), P i q) :
    ∀ᶠ y in 𝓝 x, ∀ i, ∀ q ∈ T.box i, T.gp i q = y → x ∈ img T i ∧ P i q := by
  have := T.finite
  refine eventually_all.2 fun i => ?_
  by_cases hi : x ∈ img T i
  · have := eventually_img T (pos_mem T hi) (h i hi)
    rw [gp_pos T hi] at this
    exact this.mono fun y hy q hq e => ⟨hi, hy q hq e⟩
  · filter_upwards [(isClosed_img T i).isOpen_compl.mem_nhds hi] with y hy q hq e
    exact absurd ⟨q, hq, e⟩ hy

/-! ### Vertices -/

/-- The corner of tile `i`. -/
def corner (i : ι) (s t : Bool) : Plane := (sc (T.len i false) s, sc (T.len i true) t)

/-- The vertices of the tiling. -/
def vert : Set S := range fun z : ι × Bool × Bool => T.gp z.1 (corner T z.1 z.2.1 z.2.2)

lemma finite_vert : (vert T).Finite := have := T.finite; finite_range _

lemma mk2_sc_mem_vert (i : ι) (d s t : Bool) :
    T.gp i (mk2 d (sc (T.len i d) s) (sc (T.len i (!d)) t)) ∈ vert T := by
  cases d
  · exact ⟨(i, s, t), rfl⟩
  · exact ⟨(i, t, s), rfl⟩

lemma sing_sub_vert : F.sing ⊆ vert T := by
  intro x hx
  obtain ⟨i, p, hp, rfl⟩ := T.cover x
  obtain ⟨h1, h2⟩ := T.sing i p hp hx
  obtain ⟨s, hs⟩ : ∃ s, p.1 = sc (T.sz i).1 s := h1.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  obtain ⟨t, ht⟩ : ∃ t, p.2 = sc (T.sz i).2 t := h2.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  exact ⟨(i, t, s), congrArg (T.g i) (Prod.ext hs.symm ht.symm)⟩

/-! ### Sides -/

/-- Length of side `σ`. -/
abbrev slen (σ : Side ι) : ℝ := T.len σ.1 (!σ.2.1)

/-- The point at depth `a` inside side `σ` and position `t` along it. -/
def sdep (σ : Side ι) (a t : ℝ) : Plane := mk2 σ.2.1 (inw (T.len σ.1 σ.2.1) σ.2.2 a) t

/-- The surface point at `t` along side `σ`. -/
def sg (σ : Side ι) (t : ℝ) : S := T.gp σ.1 (spt T.len σ t)

lemma sdep_zero (σ : Side ι) (t : ℝ) : sdep T σ 0 t = spt T.len σ t := by rw [sdep, inw_zero]; rfl

lemma sdep_mem {σ : Side ι} {a t : ℝ} :
    sdep T σ a t ∈ T.box σ.1 ↔ a ∈ Icc 0 (T.len σ.1 σ.2.1) ∧ t ∈ Icc 0 (slen T σ) := by
  rw [sdep, mk2_mem_box, inw_mem]

lemma sdep_omem {σ : Side ι} {a t : ℝ} :
    sdep T σ a t ∈ obox T σ.1 ↔ a ∈ Ioo 0 (T.len σ.1 σ.2.1) ∧ t ∈ Ioo 0 (slen T σ) := by
  rw [sdep, mk2_mem_obox, inw_mem']

lemma spt_mem {σ : Side ι} {t : ℝ} (ht : t ∈ Icc 0 (slen T σ)) : spt T.len σ t ∈ T.box σ.1 :=
  (mk2_mem_box T).2 ⟨sc_mem (len_pos T _ _) _, ht⟩

lemma spt_notMem (σ : Side ι) (t : ℝ) : spt T.len σ t ∉ obox T σ.1 := fun h =>
  sc_notMem _ _ ((mk2_mem_obox T).1 h).1

lemma continuous_spt (σ : Side ι) : Continuous (spt T.len σ) := continuous_mk2 _ _

lemma continuousOn_sg (σ : Side ι) : ContinuousOn (sg T σ) (Icc 0 (slen T σ)) :=
  (cont T _).comp (continuous_spt T σ).continuousOn fun _ h => spt_mem T h

lemma spt_inj {σ : Side ι} : Injective (spt T.len σ) := fun a b h => by
  simpa [spt] using congrArg (co (!σ.2.1)) h

lemma sg_inj (σ : Side ι) : InjOn (sg T σ) (Icc 0 (slen T σ)) := fun _ ha _ hb e =>
  spt_inj T (inj T _ (spt_mem T ha) (spt_mem T hb) e)

lemma sg_sc_mem_vert (σ : Side ι) (s : Bool) : sg T σ (sc (slen T σ) s) ∈ vert T :=
  mk2_sc_mem_vert T _ _ _ _

lemma mem_Ioo_of_sg {σ : Side ι} {t : ℝ} (ht : t ∈ Icc 0 (slen T σ)) (h : sg T σ t ∉ vert T) :
    t ∈ Ioo 0 (slen T σ) := by
  by_contra h'
  obtain ⟨s, rfl⟩ := exists_sc ht h'
  exact h (sg_sc_mem_vert T σ s)

/-- A boundary point of a tile that is not a vertex lies inside a side. -/
lemma exists_side {i : ι} {p : Plane} (hp : p ∈ T.box i) (ho : p ∉ obox T i)
    (hv : T.gp i p ∉ vert T) :
    ∃ d s t, t ∈ Ioo 0 (slen T (i, d, s)) ∧ p = spt T.len (i, d, s) t := by
  obtain ⟨h1, h2⟩ := (mem_box T false).1 hp
  rw [mem_obox T false, not_and_or] at ho
  have key : ∀ d, co d p ∈ Icc 0 (T.len i d) → co (!d) p ∈ Icc 0 (T.len i (!d)) →
      co d p ∉ Ioo 0 (T.len i d) →
      ∃ d s t, t ∈ Ioo 0 (slen T (i, d, s)) ∧ p = spt T.len (i, d, s) t := fun d a b c => by
    obtain ⟨s, hs⟩ := exists_sc a c
    have e : p = spt T.len (i, d, s) (co (!d) p) := by rw [spt, ← hs, mk2_co]
    exact ⟨d, s, _, mem_Ioo_of_sg T b (by rwa [sg, ← e]), e⟩
  rcases ho with ho | ho
  exacts [key false h1 h2 ho, key true h2 h1 ho]

lemma side_unique {i : ι} {d s d' s' : Bool} {t t' : ℝ} (ht : t ∈ Ioo 0 (T.len i (!d)))
    (e : spt T.len (i, d, s) t = spt T.len (i, d', s') t') : d = d' ∧ s = s' ∧ t = t' := by
  simp only [spt] at e
  by_cases hd : d = d'
  · subst hd
    have h1 := congrArg (co d) e
    have h2 := congrArg (co (!d)) e
    simp only [co_mk2, co_mk2'] at h1 h2
    exact ⟨rfl, sc_inj (len_pos T i d) h1, h2⟩
  · obtain rfl : d' = !d := by cases d <;> cases d' <;> simp_all
    have h2 := congrArg (co (!d)) e
    simp only [co_mk2, co_mk2'] at h2
    exact absurd (h2 ▸ ht) (sc_notMem _ _)

/-! ### Reading tiles in a chart -/

/-- Near `p`, tile `i` is read in the chart `c`, with swapped axes, through the motion `m`. -/
def Reads (c : Chart S) (i : ι) (p : Plane) (m : Mot) : Prop :=
  ∀ᶠ q in 𝓝[T.box i] p, T.gp i q ∈ c.source ∧ (c (T.gp i q)).swap = m.ap q

lemma exists_reads {c : Chart S} (hc : c ∈ F.atlas) {i : ι} {p : Plane}
    (hp : p ∈ T.box i) (hs : T.gp i p ∈ c.source) : ∃ m, Reads T c i p m := by
  have hp' := (swap_mem T).2 hp
  obtain ⟨c', hc', hs', ε, t, hε, hev⟩ := T.flat i _ hp' (F.atlas_sub c hc hs)
  obtain ⟨b, rfl⟩ := exists_sgn hε
  let m : Mot := ⟨b, t⟩
  have hm : ∀ᶠ q in 𝓝[rect (T.sz i)] p.swap, T.g i q ∈ c'.source ∧ c' (T.g i q) = m.ap q :=
    (hev.and ((T.cont i _ hp').eventually (c'.open_source.mem_nhds hs'))).mono
      fun q h => ⟨h.2, h.1⟩
  obtain ⟨n, hn⟩ := Mot.of_affineNear (FlatStructure.compat hc' hc hs' hs)
  rw [(hm.self_of_nhdsWithin hp').2] at hn
  have hsw : Tendsto Prod.swap (𝓝[T.box i] p) (𝓝[rect (T.sz i)] p.swap) :=
    continuous_swap.continuousWithinAt.tendsto_nhdsWithin fun _ h => (swap_mem T).2 h
  refine ⟨⟨(n.comp m).b, (n.comp m).c.swap⟩, hsw.eventually
    (p := fun q => T.g i q ∈ c.source ∧ (c (T.g i q)).swap = ((n.comp m).ap q).swap) ?_⟩
  filter_upwards [hm, nhdsWithin_le_nhds ((m.continuous_ap.tendsto _).eventually hn),
    (T.cont i _ hp').eventually (c.open_source.mem_nhds hs)] with q h1 h2 h3
  rw [← h1.2, c'.left_inv h1.1, h1.2] at h2
  refine ⟨h3, ?_⟩
  rw [h2, ← Mot.ap_comp]

/-- A local extension of the coordinates of tile `i` around `p`: `g` parametrizes a
neighborhood and `τ j` carries these coordinates to those of tile `j`. -/
structure View (i : ι) (p : Plane) where
  g : Plane → S
  τ : ι → Mot
  self : ∀ᶠ q in 𝓝 p, q ∈ T.box i → T.gp i q = g q
  out : ∀ᶠ q in 𝓝 p, g q ∈ img T i → q ∈ T.box i
  near : ∀ᶠ q in 𝓝 p, ∀ j, (∀ r ∈ T.box j, T.gp j r = g q → T.gp i p ∈ img T j ∧ r = (τ j).ap q) ∧
    (T.gp i p ∈ img T j → (τ j).ap q ∈ T.box j → T.gp j ((τ j).ap q) = g q)

lemma nonempty_view {i : ι} {p : Plane} (hp : p ∈ T.box i) (hs : T.gp i p ∉ F.sing) :
    Nonempty (View T i p) := by
  have := T.finite
  obtain ⟨c, hc, hsrc⟩ := F.atlas_cover _ hs
  obtain ⟨m, hm⟩ := exists_reads T hc hp hsrc
  let g : Plane → S := fun q => c.symm (m.ap q).swap
  have h0 := hm.self_of_nhdsWithin hp
  have hcont : Continuous fun q => (m.ap q).swap := continuous_swap.comp m.continuous_ap
  have hg : Tendsto g (𝓝 p) (𝓝 (T.gp i p)) := by
    have := chart_tendsto_symm c hsrc
    have e : (m.ap p).swap = c (T.gp i p) := by rw [← h0.2]; rfl
    rw [← e] at this
    exact this.comp (hcont.tendsto p)
  have htgt : ∀ᶠ q in 𝓝 p, (m.ap q).swap ∈ c.target := by
    refine (hcont.tendsto p).eventually (c.open_target.mem_nhds ?_)
    rw [← h0.2]; exact c.map_source hsrc
  have hself : ∀ᶠ q in 𝓝 p, q ∈ T.box i → T.gp i q = g q :=
    (eventually_nhdsWithin_iff.1 hm).mono fun q h hq => by
      simp only [g]; rw [← (h hq).2]; exact (c.left_inv (h hq).1).symm
  have key : ∀ j, ∃ τ : Mot, ∀ᶠ q in 𝓝 p,
      (∀ r ∈ T.box j, T.gp j r = g q → T.gp i p ∈ img T j ∧ r = τ.ap q) ∧
      (T.gp i p ∈ img T j → τ.ap q ∈ T.box j → T.gp j (τ.ap q) = g q) := fun j => by
    by_cases hj : T.gp i p ∈ img T j
    · have hr := pos_mem T hj
      obtain ⟨n, hn⟩ := exists_reads T hc hr (by rwa [gp_pos T hj])
      have hn0 := hn.self_of_nhdsWithin hr
      let τ := n.inv.comp m
      have hτ : ∀ q, n.ap (τ.ap q) = m.ap q := fun q => by simp [τ]
      have hτp : τ.ap p = pos T j (T.gp i p) := n.inj (by rw [hτ, ← h0.2, ← hn0.2, gp_pos T hj])
      have ht : Tendsto τ.ap (𝓝 p) (𝓝 (pos T j (T.gp i p))) := hτp ▸ τ.continuous_ap.tendsto p
      have h1 := eventually_img T hr hn
      rw [gp_pos T hj] at h1
      refine ⟨τ, ?_⟩
      filter_upwards [hg.eventually h1, ht.eventually (eventually_nhdsWithin_iff.1 hn), htgt]
        with q a b d
      refine ⟨fun r hr' e => ⟨hj, n.inj ?_⟩, fun _ hr' => ?_⟩
      · rw [← (a r hr' e).2, e, hτ]; simp only [g]; rw [c.right_inv d]; rfl
      · simp only [g]; rw [← hτ, ← (b hr').2]; exact (c.left_inv (b hr').1).symm
    · refine ⟨⟨false, 0⟩, ?_⟩
      filter_upwards [hg.eventually ((isClosed_img T j).isOpen_compl.mem_nhds hj)] with q a
      exact ⟨fun r hr e => absurd ⟨r, hr, e⟩ a, fun h => absurd h hj⟩
  choose τ hτ using key
  refine ⟨⟨g, τ, hself, ?_, eventually_all.2 hτ⟩⟩
  filter_upwards [hg.eventually (eventually_img T hp hm), htgt] with q a d
  rintro ⟨r, hr, e⟩
  have : r = q := m.inj (by rw [← (a r hr e).2, e]; simp only [g]; rw [c.right_inv d]; rfl)
  exact this ▸ hr

namespace View
variable {T} {i : ι} {p : Plane} (V : View T i p)

lemma τ_ap (hp : p ∈ T.box i) {j : ι} {r : Plane} (hr : r ∈ T.box j) (e : T.gp j r = T.gp i p) :
    (V.τ j).ap p = r :=
  ((V.near.self_of_nhds j).1 r hr (e.trans (V.self.self_of_nhds hp))).2.symm

end View

/-! ### Depth from a side -/

/-- Depth of `q` inside side `σ`. -/
def dp (σ : Side ι) (q : Plane) : ℝ := inw (T.len σ.1 σ.2.1) σ.2.2 (co σ.2.1 q)

@[simp] lemma dp_sdep (σ : Side ι) (a t : ℝ) : dp T σ (sdep T σ a t) = a := by
  rw [dp, sdep, co_mk2, inw_inw]

@[simp] lemma dp_spt (σ : Side ι) (t : ℝ) : dp T σ (spt T.len σ t) = 0 := by
  rw [dp, spt, co_mk2, inw_sc]

/-- Near an interior point of a side the tile is a half-plane. -/
lemma near_half {σ : Side ι} {t : ℝ} (ht : t ∈ Ioo 0 (slen T σ)) :
    ∀ᶠ q in 𝓝 (spt T.len σ t), (q ∈ T.box σ.1 ↔ 0 ≤ dp T σ q) ∧
      (q ∈ obox T σ.1 ↔ 0 < dp T σ q) := by
  have h1 := (continuous_co σ.2.1).tendsto (spt T.len σ t)
  have h2 := (continuous_co (!σ.2.1)).tendsto (spt T.len σ t)
  rw [spt, co_mk2] at h1
  rw [spt, co_mk2'] at h2
  filter_upwards [h1.eventually (near_side (len_pos T _ _) σ.2.2),
    h2.eventually (Ioo_mem_nhds ht.1 ht.2)] with q a b
  rw [mem_box T σ.2.1, mem_obox T σ.2.1, a.1, a.2]
  exact ⟨and_iff_left (Ioo_subset_Icc_self b), and_iff_left b⟩

lemma continuous_sdep (σ : Side ι) (k l t : ℝ) :
    Continuous fun ε : ℝ => sdep T σ (k * ε) (t + l * ε) := by
  have := continuous_inw (T.len σ.1 σ.2.1) σ.2.2
  unfold sdep
  generalize σ.2.1 = d
  cases d <;> unfold mk2 <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

/-- A small positive parameter along a ray from a side point. -/
lemma exists_ray {σ : Side ι} {t : ℝ} (k l : ℝ) {P : Plane → Prop}
    (h : ∀ᶠ q in 𝓝 (spt T.len σ t), P q) : ∃ ε > 0, P (sdep T σ (k * ε) (t + l * ε)) := by
  have ht := (continuous_sdep T σ k l t).tendsto 0
  simp only [mul_zero, add_zero, sdep_zero] at ht
  obtain ⟨ε, h1, h2⟩ := (((ht.eventually h).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨ε, h2, h1⟩

/-- Depth in another tile of a point given by depth and offset. -/
lemma dp_ap {i j : ι} {d s d' s' : Bool} {t t' : ℝ} {τ : Mot}
    (hτ : τ.ap (spt T.len (i, d, s) t) = spt T.len (j, d', s') t') (a u : ℝ) :
    dp T (j, d', s') (τ.ap (sdep T (i, d, s) a (t + u))) =
      sgn (xor (xor s' τ.b) (if d' = d then s else false)) * (if d' = d then a else u) := by
  have h := congrArg (dp T (j, d', s')) hτ
  rw [dp_spt] at h
  rw [← sub_zero (dp T (j, d', s') _), ← h]
  simp only [dp, sdep, spt, ap_mk2]
  cases d <;> cases d' <;> cases s <;> cases s' <;> cases τ.b <;>
    simp [co, mk2, inw, sc] <;> ring

/-! ### Matching across a side -/

/-- Side `σ'` lies across side `σ` at `t`, with coordinate map `aff b c`. -/
def Across (σ σ' : Side ι) (b : Bool) (c t : ℝ) : Prop :=
  σ'.1 ≠ σ.1 ∧ σ'.2.1 = σ.2.1 ∧ σ'.2.2 = xor (!σ.2.2) b ∧ aff b c t ∈ Icc 0 (slen T σ') ∧
    sg T σ t = sg T σ' (aff b c t)

/-- Across an interior point of a side that is not a vertex lies exactly one other tile. -/
lemma exists_across {σ : Side ι} {t : ℝ} (ht : t ∈ Icc 0 (slen T σ)) (hv : sg T σ t ∉ vert T) :
    ∃ σ' b c, (∀ᶠ u in 𝓝 t, Across T σ σ' b c u) ∧
      ∀ k, sg T σ t ∈ img T k → k = σ.1 ∨ k = σ'.1 := by
  have ht' := mem_Ioo_of_sg T ht hv
  have hp := spt_mem T ht
  obtain ⟨V⟩ := nonempty_view T hp fun h => hv (sing_sub_vert T h)
  obtain ⟨i, d, s⟩ := σ
  -- each other tile through the point
  have key : ∀ j, sg T (i, d, s) t ∈ img T j → j ≠ i →
      (∀ᶠ u in 𝓝 t, Across T (i, d, s) (j, d, xor (!s) (V.τ j).b) (V.τ j).b (co (!d) (V.τ j).c) u) ∧
      ∀ᶠ q in 𝓝 (spt T.len (i, d, s) t), (V.τ j).ap q ∈ obox T j ↔ dp T (i, d, s) q < 0 := by
    intro j hj hne
    have hr := pos_mem T hj
    have er := gp_pos T hj
    obtain ⟨d', s', t', ht2, e2⟩ := exists_side T hr
      (fun ho => hne (disj T ho hp er)) (by rwa [er])
    rw [e2] at hr er
    have hτ := V.τ_ap hp hr er
    have htend : Tendsto (V.τ j).ap (𝓝 (spt T.len (i, d, s) t)) (𝓝 (spt T.len (j, d', s') t')) :=
      hτ ▸ (V.τ j).continuous_ap.tendsto _
    have hall := (near_half T ht').and ((htend.eventually (near_half T ht2)).and
      (V.self.and (V.near.mono fun q h => h j)))
    -- probe
    have probe : ∀ l : ℝ, ¬ 0 < sgn (xor (xor s' (V.τ j).b) (if d' = d then s else false)) *
        (if d' = d then 1 else l) := by
      intro l hl
      obtain ⟨ε, hε, a1, a2, a3, a4⟩ := exists_ray T 1 l hall
      have o1 : sdep T (i, d, s) (1 * ε) (t + l * ε) ∈ obox T i := a1.2.2 (by simpa using hε)
      have o2 : (V.τ j).ap (sdep T (i, d, s) (1 * ε) (t + l * ε)) ∈ obox T j := by
        rw [a2.2, dp_ap T hτ]
        have := mul_pos hl hε
        split_ifs at this ⊢ <;> linarith
      exact hne (disj T o2 (obox_sub T i o1) ((a4.2 hj (obox_sub T j o2)).trans
        (a3 (obox_sub T i o1)).symm))
    obtain rfl : d' = d := by
      by_contra hd
      have p1 := probe 1
      have p2 := probe (-1)
      simp only [hd, ite_false] at p1 p2
      generalize xor (xor s' (V.τ j).b) false = z at p1 p2
      cases z <;> simp at p1 p2
    obtain rfl : s' = xor (!s) (V.τ j).b := by
      have p1 := probe 0
      revert p1
      cases s <;> cases s' <;> cases (V.τ j).b <;> simp
    refine ⟨?_, hall.mono fun q h => ?_⟩
    · filter_upwards [((continuous_spt T (i, d', s)).tendsto t).eventually hall] with u h
      have e3 : (V.τ j).ap (spt T.len (i, d', s) u) = spt T.len (j, d', xor (!s) (V.τ j).b)
          (aff (V.τ j).b (co (!d') (V.τ j).c) u) := by
        have e5 := congrArg (co d') hτ
        simp only [spt, ap_mk2, co_mk2] at e5
        unfold spt; rw [ap_mk2, aff]; exact congrArg (mk2 d' · _) e5
      have m2 : (V.τ j).ap (spt T.len (i, d', s) u) ∈ T.box j := by
        rw [h.2.1.1, e3, dp_spt]
      refine ⟨hne, rfl, rfl, ?_, ?_⟩
      · rw [e3] at m2; exact ((mk2_mem_box T).1 m2).2
      · rw [sg, sg, ← e3, h.2.2.2.2 hj m2, h.2.2.1 (h.1.1.2 (by simp))]
    · rw [h.2.1.2]
      have e4 : q = sdep T (i, d', s) (dp T (i, d', s) q) (t + (co (!d') q - t)) := by
        simp [sdep, dp, inw_inw]
      conv_lhs => rw [e4, dp_ap T hτ]
      cases s <;> cases (V.τ j).b <;> simp
  -- some other tile
  obtain ⟨ε, hε, a1, a2, a3⟩ := exists_ray T (-1) 0 ((near_half T ht').and (V.out.and V.near))
  obtain ⟨j, r, hr, er⟩ := cover T (V.g (sdep T (i, d, s) (-1 * ε) (t + 0 * ε)))
  have hj : sg T (i, d, s) t ∈ img T j := ((a3 j).1 r hr er).1
  have hji : j ≠ i := by
    rintro rfl
    have := a1.1.1 (a2 ⟨r, hr, er⟩)
    rw [dp_sdep] at this; linarith
  obtain ⟨k1, k2⟩ := key j hj hji
  refine ⟨_, _, _, k1, fun k hk => ?_⟩
  by_cases hki : k = i
  · exact Or.inl hki
  right
  obtain ⟨-, k3⟩ := key k hk hki
  obtain ⟨ε, hε, b1, b2, b3⟩ := exists_ray T (-1) 0 (k2.and (k3.and V.near))
  have hneg : dp T (i, d, s) (sdep T (i, d, s) (-1 * ε) (t + 0 * ε)) < 0 := by simpa using hε
  have o1 := b1.2 hneg
  have o2 := obox_sub T k (b2.2 hneg)
  exact (disj T o1 o2 (((b3 j).2 hj (obox_sub T j o1)).trans
    ((b3 k).2 hk o2).symm)).symm

end Tl
end
end Fried.Stretch
