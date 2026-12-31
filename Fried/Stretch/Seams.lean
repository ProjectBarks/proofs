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

public import Fried.Stretch.Local

/-! Every tiling has a system of seams. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Stretch

open Set Filter Topology Metric Function
open Fried.Invariance Fried.Final

noncomputable section

/-! ### Affine maps of the line -/

lemma continuous_aff (b : Bool) (c : ℝ) : Continuous (aff b c) := by unfold aff; fun_prop

lemma aff_inv (b : Bool) (c t : ℝ) : aff b (-(sgn b * c)) (aff b c t) = t := by
  cases b <;> simp [aff]

lemma aff_inv' (b : Bool) (c t : ℝ) : aff b c (aff b (-(sgn b * c)) t) = t := by
  cases b <;> simp [aff]

lemma aff_sub (b : Bool) (c t u : ℝ) : aff b c t - aff b c u = sgn b * (t - u) := by
  unfold aff; ring

lemma sgn_inj {b b' : Bool} {t : ℝ} (ht : t ≠ 0) (h : sgn b * t = sgn b' * t) : b = b' := by
  cases b <;> cases b' <;> simp at h ⊢ <;> exact absurd (by linarith) ht

lemma aff_ext {b b' : Bool} {c c' t u : ℝ} (htu : t ≠ u) (h1 : aff b c t = aff b' c' t)
    (h2 : aff b c u = aff b' c' u) : b = b' ∧ c = c' := by
  obtain rfl : b = b' := sgn_inj (sub_ne_zero.2 htu) (by rw [← aff_sub b c, ← aff_sub b' c', h1, h2])
  exact ⟨rfl, add_left_cancel h1⟩

/-- Lower end of the image of `[u, v]`. -/
def alo (b : Bool) (c u v : ℝ) : ℝ := if b then aff b c v else aff b c u
/-- Upper end of the image of `[u, v]`. -/
def ahi (b : Bool) (c u v : ℝ) : ℝ := if b then aff b c u else aff b c v

lemma ahi_sub_alo (b : Bool) (c u v : ℝ) : ahi b c u v - alo b c u v = v - u := by
  cases b <;> simp [alo, ahi, aff]; ring

lemma aff_mem_Icc (b : Bool) (c u v t : ℝ) :
    aff b c t ∈ Icc (alo b c u v) (ahi b c u v) ↔ t ∈ Icc u v := by
  cases b <;> simp only [alo, ahi, aff, sgn_false, sgn_true, mem_Icc, Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma aff_mem_Ioo (b : Bool) (c u v t : ℝ) :
    aff b c t ∈ Ioo (alo b c u v) (ahi b c u v) ↔ t ∈ Ioo u v := by
  cases b <;> simp only [alo, ahi, aff, sgn_false, sgn_true, mem_Ioo, Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma aff_end (b : Bool) (c u v : ℝ) (w : Bool) :
    aff b c (if w then v else u) =
      if xor w b then ahi b c u v else alo b c u v := by
  cases b <;> cases w <;> rfl

lemma Gap.aff {X Y : Set ℝ} {u v : ℝ} (h : Gap X u v) (b : Bool) (c : ℝ) (hu : aff b c u ∈ Y)
    (hv : aff b c v ∈ Y) (hY : ∀ t ∈ Ioo u v, aff b c t ∉ Y) :
    Gap Y (alo b c u v) (ahi b c u v) := by
  refine ⟨?_, ?_, by linarith [ahi_sub_alo b c u v, h.2.2.1], fun y hy => ?_⟩
  · unfold alo; split_ifs <;> assumption
  · unfold ahi; split_ifs <;> assumption
  · by_contra hn
    rw [not_or, not_le, not_le] at hn
    rw [← aff_inv' b c y] at hn hy
    exact hY _ ((aff_mem_Ioo b c u v _).1 hn) hy

lemma mid_mem {u v : ℝ} (h : u < v) : (u + v) / 2 ∈ Ioo u v := ⟨by linarith, by linarith⟩

/-- Two distinct points of an interval near one of its points. -/
lemma exists_two {u v t : ℝ} (huv : u < v) (ht : t ∈ Icc u v) {P : ℝ → Prop}
    (h : ∀ᶠ s in 𝓝[Icc u v] t, P s) : ∃ s ∈ Ioo u v, ∃ s' ∈ Ioo u v, s ≠ s' ∧ P s ∧ P s' := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h
  have hlt : max u (t - r) < min v (t + r) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]; refine ⟨⟨huv, ?_⟩, ?_, ?_⟩ <;> linarith [ht.1, ht.2]
  set a := max u (t - r)
  set e := min v (t + r)
  have key : ∀ s ∈ Ioo a e, s ∈ Ioo u v ∧ P s := fun s hs => by
    obtain ⟨h1, h2⟩ := max_lt_iff.1 hs.1
    obtain ⟨h3, h4⟩ := lt_min_iff.1 hs.2
    exact ⟨⟨h1, h3⟩, hsub ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith,
      h1.le, h3.le⟩⟩
  have k1 := key (a + (e - a) / 3) ⟨by linarith, by linarith⟩
  have k2 := key (a + 2 * (e - a) / 3) ⟨by linarith, by linarith⟩
  exact ⟨_, k1.1, _, k2.1, by intro h; linarith, k1.2, k2.2⟩

lemma exists_punctured_S {S : Surface} (x : S) {N : Set S} (hN : N ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, V ⊆ N ∧ IsPreconnected (V \ {x}) := by
  obtain ⟨E, hE⟩ := S.locallyEuclidean x
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (E.open_target.mem_nhds (E.map_source hE)) (chart_tendsto_symm E hE hN))
  have ht : ball (E x) r ⊆ E.target := fun p hp => (hsub hp).1
  have e : E.symm '' ball (E x) r \ {x} = E.symm '' (ball (E x) r \ {E x}) := by
    rw [InjOn.image_sdiff_subset (E.symm.injOn.mono ht) (singleton_subset_iff.2 (mem_ball_self hr)),
      image_singleton, E.left_inv hE]
  refine ⟨E.symm '' ball (E x) r, ?_, ?_, ?_⟩
  · have := E.symm.image_mem_nhds (x := E x) (E.map_source hE) (ball_mem_nhds _ hr)
    rwa [E.left_inv hE] at this
  · rintro _ ⟨p, hp, rfl⟩; exact (hsub hp).2
  rw [e]
  exact (isPreconnected_ball_diff _ _).image _ (E.continuousOn_symm.mono (sdiff_subset.trans ht))

variable {S : Surface} {F : FlatStructure S} {ι : Type}

namespace Tl
variable (T : Tiling F ι)

/-! ### Separation -/

lemma isClosed_union (A : ι → Prop) : IsClosed (⋃ i ∈ {i | A i}, img T i) :=
  have := T.finite
  (toFinite _).isClosed_biUnion fun i _ => isClosed_img T i

lemma subset_of_sep {K : Set S} (hK : IsPreconnected K) (A : ι → Prop)
    (h : ∀ y ∈ K, ∀ i j, y ∈ img T i → y ∈ img T j → A i → A j) {y z : S} {i j : ι}
    (hy : y ∈ K) (hz : z ∈ K) (hi : y ∈ img T i) (hj : z ∈ img T j) (hA : A i) : A j := by
  by_contra hj'
  obtain ⟨w, hw, h1, h2⟩ := isPreconnected_closed_iff.1 hK _ _ (isClosed_union T A)
    (isClosed_union T fun i => ¬ A i) (fun w _ => by
      obtain ⟨k, hk⟩ := cover T w
      by_cases hA' : A k
      · exact Or.inl (mem_iUnion₂.2 ⟨k, hA', hk⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨k, hA', hk⟩))
    ⟨y, hy, mem_iUnion₂.2 ⟨i, hA, hi⟩⟩ ⟨z, hz, mem_iUnion₂.2 ⟨j, hj', hj⟩⟩
  obtain ⟨k, hk, hk'⟩ := mem_iUnion₂.1 h1
  obtain ⟨l, hl, hl'⟩ := mem_iUnion₂.1 h2
  exact hl (h w hw k l hk' hl' hk)

lemma exists_other {i : ι} {x : S} (hx : x ∈ img T i) {V : Set S} (hV : V ∈ 𝓝 x) :
    ∃ y ∈ V \ {x}, y ∈ img T i := by
  obtain ⟨p, hp, rfl⟩ := hx
  have hcl : p ∈ closure (obox T i \ {p}) := by
    have h2 : obox T i ⊆ closure (obox T i ∩ {p}ᶜ) :=
      (dense_compl_singleton p).open_subset_closure_inter (isOpen_Ioo.prod isOpen_Ioo)
    refine closure_minimal h2 isClosed_closure ?_
    rwa [obox, orect, closure_prod_eq, Prod.fst_swap, Prod.snd_swap, closure_Ioo (T.pos i).2.ne, closure_Ioo (T.pos i).1.ne]
  obtain ⟨q, ⟨hq, hne⟩, hqV⟩ := ((mem_closure_iff_frequently.1 hcl).and_eventually
    (eventually_nhdsWithin_iff.1 ((cont T i p hp).eventually hV))).exists
  exact ⟨_, ⟨hqV (obox_sub T i hq), fun e => hne (inj T i (obox_sub T i hq) hp e)⟩,
    mem_img T (obox_sub T i hq)⟩

/-- If near `x`, away from `x`, the tiles in `A` meet no other tiles, then all tiles through
`x` are in `A` once one is. -/
lemma sep_at {x : S} (A : ι → Prop)
    (h : ∀ᶠ y in 𝓝 x, y ≠ x → ∀ i j, y ∈ img T i → y ∈ img T j → A i → A j) {i j : ι}
    (hi : x ∈ img T i) (hj : x ∈ img T j) (hA : A i) : A j := by
  obtain ⟨V, hV, hsub, hK⟩ := exists_punctured_S x h
  obtain ⟨y, hy, hy'⟩ := exists_other T hi hV
  obtain ⟨z, hz, hz'⟩ := exists_other T hj hV
  exact subset_of_sep T hK A (fun w hw => hsub hw.1 hw.2) hy hz hy' hz' hA

/-! ### Continuation along a gap -/

/-- Breakpoints on side `σ`. -/
def brk (σ : Side ι) : Set ℝ := {t ∈ Icc 0 (slen T σ) | sg T σ t ∈ vert T}

lemma finite_brk (σ : Side ι) : (brk T σ).Finite :=
  Finite.of_finite_image ((finite_vert T).subset (by rintro _ ⟨t, ht, rfl⟩; exact ht.2))
    ((sg_inj T σ).mono fun _ h => h.1)

lemma sc_mem_brk (σ : Side ι) (w : Bool) : sc (slen T σ) w ∈ brk T σ :=
  ⟨sc_mem (len_pos T _ _) w, sg_sc_mem_vert T σ w⟩

variable {T}

lemma gap_sub {σ : Side ι} {u v : ℝ} (h : Gap (brk T σ) u v) : Icc u v ⊆ Icc 0 (slen T σ) :=
  Icc_subset_Icc h.1.1.1 h.2.1.1.2

lemma gap_nv {σ : Side ι} {u v t : ℝ} (h : Gap (brk T σ) u v) (ht : t ∈ Ioo u v) :
    sg T σ t ∉ vert T := fun hv =>
  (h.2.2.2 t ⟨gap_sub h (Ioo_subset_Icc_self ht), hv⟩).elim ht.1.not_ge ht.2.not_ge

lemma Across.mem {σ σ' : Side ι} {b : Bool} {c t : ℝ} (h : Across T σ σ' b c t) :
    sg T σ t ∈ img T σ'.1 := ⟨_, spt_mem T h.2.2.2.1, h.2.2.2.2.symm⟩

lemma Across.side_eq {σ σ' σ'' : Side ι} {b b' : Bool} {c c' t : ℝ}
    (ht : t ∈ Icc 0 (slen T σ)) (hv : sg T σ t ∉ vert T)
    (h : Across T σ σ' b c t) (h' : Across T σ σ'' b' c' t) :
    σ' = σ'' ∧ aff b c t = aff b' c' t := by
  obtain ⟨ρ, -, -, -, hρ⟩ := exists_across T ht hv
  have e : σ'.1 = σ''.1 := ((hρ _ h.mem).resolve_left h.1).trans
    ((hρ _ h'.mem).resolve_left h'.1).symm
  obtain ⟨j, d, s⟩ := σ'
  obtain ⟨j', d', s'⟩ := σ''
  obtain rfl : j = j' := e
  obtain ⟨rfl, rfl, e3⟩ := side_unique T (mem_Ioo_of_sg T h.2.2.2.1 (h.2.2.2.2 ▸ hv))
    (inj T j (spt_mem T h.2.2.2.1) (spt_mem T h'.2.2.2.1) (h.2.2.2.2.symm.trans h'.2.2.2.2))
  exact ⟨rfl, e3⟩

lemma across_ext {σ σ' σ'' : Side ι} {b b' : Bool} {c c' t t' : ℝ} (hne : t ≠ t')
    (ht : t ∈ Icc 0 (slen T σ)) (hv : sg T σ t ∉ vert T)
    (ht' : t' ∈ Icc 0 (slen T σ)) (hv' : sg T σ t' ∉ vert T)
    (h : Across T σ σ' b c t) (h' : Across T σ σ'' b' c' t)
    (k : Across T σ σ' b c t') (k' : Across T σ σ'' b' c' t') :
    σ' = σ'' ∧ b = b' ∧ c = c' :=
  have e := h.side_eq ht hv h'
  ⟨e.1, aff_ext hne e.2 (k.side_eq ht' hv' k').2⟩

lemma across_gap {σ σ' : Side ι} {b : Bool} {c u v t : ℝ} (hg : Gap (brk T σ) u v)
    (ht : t ∈ Ioo u v) (h : ∀ᶠ s in 𝓝 t, Across T σ σ' b c s) :
    ∀ s ∈ Ioo u v, Across T σ σ' b c s := by
  intro s hs
  have := Fried.Fields.const_of_locConst isPreconnected_Ioo
    (d := fun r => ∀ᶠ s in 𝓝 r, Across T σ σ' b c s) (fun r hr => ?_) hs ht
  · exact (this ▸ h : ∀ᶠ s in 𝓝 s, Across T σ σ' b c s).self_of_nhds
  obtain ⟨ρ, b', c', hρ, -⟩ := exists_across T (gap_sub hg (Ioo_subset_Icc_self hr)) (gap_nv hg hr)
  have key : ∀ r' ∈ Ioo u v, (∀ᶠ s in 𝓝 r', Across T σ ρ b' c' s) →
      (∀ᶠ s in 𝓝 r', Across T σ σ' b c s) → σ' = ρ ∧ b = b' ∧ c = c' := fun r' hr' h1 h2 => by
    obtain ⟨a, ha, a', ha', hne, k1, k2⟩ := exists_two hg.2.2.1 (Ioo_subset_Icc_self hr')
      (nhdsWithin_le_nhds (h1.and h2))
    exact across_ext hne (gap_sub hg (Ioo_subset_Icc_self ha)) (gap_nv hg ha)
      (gap_sub hg (Ioo_subset_Icc_self ha')) (gap_nv hg ha') k1.2 k1.1 k2.2 k2.1
  filter_upwards [nhdsWithin_le_nhds hρ.eventually_nhds, self_mem_nhdsWithin] with r' h1 hr'
  refine propext ⟨fun h2 => ?_, fun h2 => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := key r' hr' h1 h2; exact hρ
  · obtain ⟨rfl, rfl, rfl⟩ := key r hr hρ h2; exact h1

lemma across_closed {σ σ' : Side ι} {b : Bool} {c u v : ℝ} (hg : Gap (brk T σ) u v)
    (h : ∀ s ∈ Ioo u v, Across T σ σ' b c s) : ∀ s ∈ Icc u v, Across T σ σ' b c s := by
  have h0 := h _ (mid_mem hg.2.2.1)
  have hcl : Icc u v ⊆ closure (Ioo u v) := (closure_Ioo hg.2.2.1.ne).ge
  have hm : MapsTo (aff b c) (Icc u v) (Icc 0 (slen T σ')) := fun s hs =>
    closure_minimal (fun r hr => (h r hr).2.2.2.1) (isClosed_Icc.preimage (continuous_aff b c))
      (hcl hs)
  have he : EqOn (sg T σ) (sg T σ' ∘ aff b c) (Icc u v) :=
    EqOn.of_subset_closure (fun r hr => (h r hr).2.2.2.2) ((continuousOn_sg T σ).mono (gap_sub hg))
      ((continuousOn_sg T σ').comp (continuous_aff b c).continuousOn hm) Ioo_subset_Icc_self hcl
  exact fun s hs => ⟨h0.1, h0.2.1, h0.2.2.1, hm hs, he hs⟩

/-! ### Pieces -/

variable (T)

/-- The pieces of sides. -/
def Pc : Type := {z : Side ι × ℝ × ℝ // Gap (brk T z.1) z.2.1 z.2.2}

instance : Finite (Pc T) := by
  have := T.finite
  have : {z : Side ι × ℝ × ℝ | Gap (brk T z.1) z.2.1 z.2.2}.Finite := by
    refine (finite_iUnion fun σ : Side ι =>
      ((finite_brk T σ).prod (finite_brk T σ)).image fun w => (σ, w)).subset ?_
    rintro ⟨σ, u, v⟩ h
    exact mem_iUnion.2 ⟨σ, (u, v), ⟨h.1, h.2.1⟩, rfl⟩
  exact this.to_subtype

instance : Fintype (Pc T) := Fintype.ofFinite _

variable {T}

def Pc.val (e : Pc T) : Side ι × ℝ × ℝ := Subtype.val e
def Pc.mk (z : Side ι × ℝ × ℝ) (h : Gap (brk T z.1) z.2.1 z.2.2) : Pc T := ⟨z, h⟩

lemma Pc.gap (e : Pc T) : Gap (brk T e.val.1) e.val.2.1 e.val.2.2 := Subtype.property e

lemma Pc.ext' {e f : Pc T} {t : ℝ} (hs : e.val.1 = f.val.1) (he : t ∈ Ioo e.val.2.1 e.val.2.2)
    (hf : t ∈ Icc f.val.2.1 f.val.2.2) : e = f := by
  obtain ⟨⟨σ, u, v⟩, g⟩ := e
  obtain ⟨⟨σ', u', v'⟩, g'⟩ := f
  obtain rfl : σ = σ' := hs
  obtain ⟨rfl, rfl⟩ := g.eq g' he hf
  rfl

lemma Pc.exists_mate (e : Pc T) : ∃ z : Side ι × Bool × ℝ,
    ∀ s ∈ Icc e.val.2.1 e.val.2.2, Across T e.val.1 z.1 z.2.1 z.2.2 s := by
  have hm := mid_mem e.gap.2.2.1
  obtain ⟨σ', b, c, h, -⟩ := exists_across T (gap_sub e.gap (Ioo_subset_Icc_self hm))
    (gap_nv e.gap hm)
  exact ⟨(σ', b, c), across_closed e.gap (across_gap e.gap hm h)⟩

/-- The side across `e`. -/
def Pc.σ' (e : Pc T) : Side ι := e.exists_mate.choose.1
/-- The relative sign across `e`. -/
def Pc.b (e : Pc T) : Bool := e.exists_mate.choose.2.1
/-- The offset across `e`. -/
def Pc.c (e : Pc T) : ℝ := e.exists_mate.choose.2.2

lemma Pc.across (e : Pc T) {s : ℝ} (hs : s ∈ Icc e.val.2.1 e.val.2.2) :
    Across T e.val.1 e.σ' e.b e.c s := e.exists_mate.choose_spec s hs

lemma Pc.across₀ (e : Pc T) : Across T e.val.1 e.σ' e.b e.c ((e.val.2.1 + e.val.2.2) / 2) :=
  e.across (Ioo_subset_Icc_self (mid_mem e.gap.2.2.1))

/-- The mate of `e`. -/
def Pc.mt (e : Pc T) : Pc T :=
  Pc.mk (e.σ', alo e.b e.c e.val.2.1 e.val.2.2, ahi e.b e.c e.val.2.1 e.val.2.2)
    (Gap.aff e.gap e.b e.c
      (by have h := e.across (left_mem_Icc.2 e.gap.2.2.1.le); exact ⟨h.2.2.2.1, h.2.2.2.2 ▸ e.gap.1.2⟩)
      (by have h := e.across (right_mem_Icc.2 e.gap.2.2.1.le); exact ⟨h.2.2.2.1, h.2.2.2.2 ▸ e.gap.2.1.2⟩)
      fun t ht h => gap_nv e.gap ht ((e.across (Ioo_subset_Icc_self ht)).2.2.2.2 ▸ h.2))

lemma Pc.only (e : Pc T) {t : ℝ} (ht : t ∈ Ioo e.val.2.1 e.val.2.2) {k : ι}
    (hk : sg T e.val.1 t ∈ img T k) : k = e.val.1.1 ∨ k = e.σ'.1 := by
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨ρ, _, _, hac, h⟩ := exists_across T (gap_sub e.gap ht') (gap_nv e.gap ht)
  have a := e.across ht'
  rw [(a.side_eq (gap_sub e.gap ht') (gap_nv e.gap ht) (Eventually.self_of_nhds hac)).1]
  exact h k hk

lemma Pc.back (e : Pc T) : e.mt.σ' = e.val.1 ∧ e.mt.b = e.b := by
  obtain ⟨s, hs, s', hs', hne, -⟩ := exists_two (P := fun _ => True) e.gap.2.2.1
    (left_mem_Icc.2 e.gap.2.2.1.le) (Eventually.of_forall fun _ => trivial)
  have key : ∀ r ∈ Ioo e.val.2.1 e.val.2.2, Across T e.σ' e.val.1 e.b (-(sgn e.b * e.c)) (aff e.b e.c r) ∧
      Across T e.σ' e.mt.σ' e.mt.b e.mt.c (aff e.b e.c r) ∧
      aff e.b e.c r ∈ Icc 0 (slen T e.σ') ∧ sg T e.σ' (aff e.b e.c r) ∉ vert T := fun r hr => by
    have a := e.across (Ioo_subset_Icc_self hr)
    refine ⟨⟨a.1.symm, a.2.1.symm, ?_, ?_⟩, e.mt.across ((aff_mem_Icc _ _ _ _ _).2
      (Ioo_subset_Icc_self hr)), a.2.2.2.1, a.2.2.2.2 ▸ gap_nv e.gap hr⟩
    · rw [a.2.2.1]; cases e.val.1.2.2 <;> cases e.b <;> rfl
    · rw [aff_inv]; exact ⟨gap_sub e.gap (Ioo_subset_Icc_self hr), a.2.2.2.2.symm⟩
  obtain ⟨a1, a2, a3, a4⟩ := key s hs
  obtain ⟨b1, b2, b3, b4⟩ := key s' hs'
  have hne' : aff e.b e.c s ≠ aff e.b e.c s' := fun h => hne (by
    rw [← aff_inv e.b e.c s, h, aff_inv])
  exact (across_ext hne' a3 a4 b3 b4 a2 a1 b2 b1).imp_right And.left

lemma Pc.mt_mt (e : Pc T) : e.mt.mt = e := by
  have hm := mid_mem e.gap.2.2.1
  have hm' : aff e.b e.c ((e.val.2.1 + e.val.2.2) / 2) ∈ Ioo e.mt.val.2.1 e.mt.val.2.2 :=
    (aff_mem_Ioo _ _ _ _ _).2 hm
  have a := e.mt.across (Ioo_subset_Icc_self hm')
  have a' := e.across (Ioo_subset_Icc_self hm)
  have h1 : aff e.mt.b e.mt.c (aff e.b e.c ((e.val.2.1 + e.val.2.2) / 2)) = (e.val.2.1 + e.val.2.2) / 2 := by
    have := a.2.2.2
    rw [e.back.1] at this
    exact sg_inj T _ this.1 (gap_sub e.gap (Ioo_subset_Icc_self hm)) (this.2.symm.trans a'.2.2.2.2.symm)
  refine Pc.ext' e.back.1 ((aff_mem_Ioo e.mt.b e.mt.c _ _ _).2 hm') ?_
  rw [h1]; exact Ioo_subset_Icc_self hm

/-! ### Sums -/

open Classical in
lemma sum_pcs (σ : Side ι) :
    ∑ e : Pc T with e.val.1 = σ, (e.val.2.2 - e.val.2.1) = slen T σ := by
  let X := (finite_brk T σ).toFinset
  have hX : ∀ t, t ∈ X ↔ t ∈ brk T σ := fun t => (finite_brk T σ).mem_toFinset
  have hL : 0 < slen T σ := len_pos T _ _
  have h0 : (0 : ℝ) ∈ brk T σ := sc_mem_brk T σ false
  have h1 : slen T σ ∈ brk T σ := sc_mem_brk T σ true
  have lo : ∑ e : Pc T with e.val.1 = σ, e.val.2.1 = ∑ t ∈ X.erase (slen T σ), t := by
    refine Finset.sum_nbij (fun e => e.val.2.1) ?_ ?_ ?_ fun _ _ => rfl
    · rintro ⟨⟨σ', u, v⟩, g⟩ he
      obtain rfl : σ' = σ := (Finset.mem_filter.1 he).2
      exact Finset.mem_erase.2 ⟨(g.2.2.1.trans_le g.2.1.1.2).ne, (hX _).2 g.1⟩
    · rintro ⟨⟨σ', u, v⟩, g⟩ he ⟨⟨σ'', u', v'⟩, g'⟩ he' (rfl : u = u')
      obtain rfl : σ' = σ := (Finset.mem_filter.1 he).2
      obtain rfl : σ'' = σ' := (Finset.mem_filter.1 he').2
      rcases le_total v v' with h | h
      · exact Pc.ext' rfl (mid_mem g.2.2.1) ⟨(mid_mem g.2.2.1).1.le, (mid_mem g.2.2.1).2.le.trans h⟩
      · exact (Pc.ext' (e := Pc.mk _ g') (f := Pc.mk _ g) rfl (mid_mem g'.2.2.1)
          ⟨(mid_mem g'.2.2.1).1.le, (mid_mem g'.2.2.1).2.le.trans h⟩).symm
    · intro t ht
      obtain ⟨hne, ht⟩ := Finset.mem_erase.1 ht
      have ht := (hX t).1 ht
      obtain ⟨u, v, g, -, h2, h3, -⟩ := exists_gap_le (finite_brk T σ) ht h1 le_rfl
        (ht.1.2.lt_of_ne hne)
      obtain rfl : u = t := h2.antisymm ((g.2.2.2 t ht).resolve_right h3.not_ge)
      exact ⟨Pc.mk (σ, u, v) g, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  have hi : ∑ e : Pc T with e.val.1 = σ, e.val.2.2 = ∑ t ∈ X.erase 0, t := by
    refine Finset.sum_nbij (fun e => e.val.2.2) ?_ ?_ ?_ fun _ _ => rfl
    · rintro ⟨⟨σ', u, v⟩, g⟩ he
      obtain rfl : σ' = σ := (Finset.mem_filter.1 he).2
      exact Finset.mem_erase.2 ⟨(g.1.1.1.trans_lt g.2.2.1).ne', (hX _).2 g.2.1⟩
    · rintro ⟨⟨σ', u, v⟩, g⟩ he ⟨⟨σ'', u', v'⟩, g'⟩ he' (rfl : v = v')
      obtain rfl : σ' = σ := (Finset.mem_filter.1 he).2
      obtain rfl : σ'' = σ' := (Finset.mem_filter.1 he').2
      rcases le_total u' u with h | h
      · exact Pc.ext' rfl (mid_mem g.2.2.1) ⟨h.trans (mid_mem g.2.2.1).1.le, (mid_mem g.2.2.1).2.le⟩
      · exact (Pc.ext' (e := Pc.mk _ g') (f := Pc.mk _ g) rfl (mid_mem g'.2.2.1)
          ⟨h.trans (mid_mem g'.2.2.1).1.le, (mid_mem g'.2.2.1).2.le⟩).symm
    · intro t ht
      obtain ⟨hne, ht⟩ := Finset.mem_erase.1 ht
      have ht := (hX t).1 ht
      obtain ⟨u, v, g, -, h3, -, h4⟩ := exists_gap (finite_brk T σ) h0 ht (ht.1.1.lt_of_ne' hne)
        (right_mem_Icc.2 ht.1.1)
      obtain rfl : v = t := h3.antisymm h4
      exact ⟨Pc.mk (σ, u, v) g, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  rw [Finset.sum_sub_distrib, lo, hi, Finset.sum_erase_eq_sub ((hX _).2 h0),
    Finset.sum_erase_eq_sub ((hX _).2 h1)]
  ring

/-! ### Connectedness -/

variable (T)

/-- Tiles joined by a chain of pieces. -/
def Conn (i j : ι) : Prop := Relation.EqvGen (fun i j => ∃ e : Pc T, e.val.1.1 = i ∧ e.mt.val.1.1 = j) i j

lemma conn_nv {x : S} (hv : x ∉ vert T) {i j : ι} (hi : x ∈ img T i) (hj : x ∈ img T j) :
    Conn T i j := by
  by_cases hij : i = j
  · exact hij ▸ .refl _
  obtain ⟨p, hp, rfl⟩ := hi
  obtain ⟨q, hq, eq⟩ := hj
  obtain ⟨d, s, t, ht, rfl⟩ := exists_side T hp (fun ho => hij (disj T ho hq eq.symm)) hv
  obtain ⟨u, v, g, -, -, h⟩ := exists_gap (finite_brk T (i, d, s)) (sc_mem_brk T _ false)
    (sc_mem_brk T _ true) (len_pos T _ _) (Ioo_subset_Icc_self ht)
  let e : Pc T := Pc.mk ((i, d, s), u, v) g
  have ht' : t ∈ Ioo u v := ⟨h.1.lt_of_ne fun e => hv (e ▸ g.1.2), h.2.lt_of_ne fun e => hv (e ▸ g.2.1.2)⟩
  exact .rel _ _ ⟨e, rfl, ((e.only ht' ⟨q, hq, eq⟩).resolve_left (Ne.symm hij)).symm⟩

lemma conn_at {x : S} {i j : ι} (hi : x ∈ img T i) (hj : x ∈ img T j) : Conn T i j := by
  refine sep_at T (Conn T i) ?_ hi hj (.refl _)
  have : (vert T \ {x})ᶜ ∈ 𝓝 x := (finite_vert T).sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [this] with y hy hne k l hk hl h
  exact .trans _ _ _ h (conn_nv T (fun hv => hy ⟨hv, hne⟩) hk hl)

lemma conn (i j : ι) : Conn T i j :=
  subset_of_sep T isPreconnected_univ (Conn T i) (fun _ _ _ _ hk hl h => .trans _ _ _ h (conn_at T hk hl))
    (mem_univ _) (mem_univ _) (mem_img T (spt_mem T (σ := (i, false, false)) (sc_mem (len_pos T _ _) false)))
    (mem_img T (spt_mem T (σ := (j, false, false)) (sc_mem (len_pos T _ _) false))) (.refl _)

/-! ### Corners -/

variable {T}

/-- The end `w` of the piece `e`. -/
def Pc.en (e : Pc T) (w : Bool) : ℝ := if w then e.val.2.2 else e.val.2.1

lemma Pc.en_mem (e : Pc T) (w : Bool) : e.en w ∈ Icc e.val.2.1 e.val.2.2 := by
  cases w
  exacts [left_mem_Icc.2 e.gap.2.2.1.le, right_mem_Icc.2 e.gap.2.2.1.le]

lemma Pc.en_mt (e : Pc T) (w : Bool) : e.mt.en (xor w e.b) = aff e.b e.c (e.en w) :=
  (aff_end e.b e.c _ _ w).symm

lemma Pc.en_eq (e : Pc T) {w : Bool}
    (h : ∀ e' : Pc T, e'.val.1 = e.val.1 → if w then e'.val.2.1 ≤ e.val.2.1 else e.val.2.1 ≤ e'.val.2.1) :
    e.en w = sc (slen T e.val.1) w := by
  have g1 := e.gap.1
  have g2 := e.gap.2.1
  cases w
  · refine le_antisymm (not_lt.1 fun hlt => ?_) g1.1.1
    obtain ⟨u, v, g, -, h2, h3, h4⟩ := exists_gap_le (finite_brk T e.val.1)
      (sc_mem_brk T _ false) g1 le_rfl hlt
    exact ((h2.trans_lt h3).trans_le h4).not_ge (show e.val.2.1 ≤ u from h (Pc.mk (_, u, v) g) rfl)
  · refine le_antisymm g2.1.2 (not_lt.1 fun hlt => ?_)
    obtain ⟨u, v, g, h1, -⟩ := exists_gap_le (finite_brk T e.val.1) g2
      (sc_mem_brk T _ true) le_rfl hlt
    exact (e.gap.2.2.1.trans_le h1).not_ge (h (Pc.mk (_, u, v) g) rfl)

variable (T)

/-- The piece of side `σ` at its end `w` is glued to tile `j` with sign `b`. -/
def CGlue (σ : Side ι) (w : Bool) (j : ι) (b : Bool) : Prop :=
  ∃ e : Pc T, e.val.1 = σ ∧ e.en w = sc (slen T σ) w ∧ e.σ'.1 = j ∧ e.b = b

variable {T}

lemma CGlue.near {σ : Side ι} {w : Bool} {j : ι} {b : Bool} (h : CGlue T σ w j b) :
    ∀ᶠ t in 𝓝[Icc 0 (slen T σ)] (sc (slen T σ) w), t ≠ sc (slen T σ) w →
      ∀ k, sg T σ t ∈ img T k → k = σ.1 ∨ k = j := by
  obtain ⟨e, rfl, he, rfl, -⟩ := h
  have hlt := e.gap.2.2.1
  have : ∀ᶠ t in 𝓝[Icc 0 (slen T e.val.1)] (sc (slen T e.val.1) w), t ≠ sc (slen T e.val.1) w →
      t ∈ Ioo e.val.2.1 e.val.2.2 := by
    rw [← he]
    cases w
    · change e.val.2.1 = 0 at he
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hlt), self_mem_nhdsWithin] with t a c n
      exact ⟨lt_of_le_of_ne (he ▸ c.1) (Ne.symm n), a⟩
    · change e.val.2.2 = slen T e.val.1 at he
      filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hlt), self_mem_nhdsWithin] with t a c n
      exact ⟨a, lt_of_le_of_ne (he ▸ c.2) n⟩
  exact this.mono fun t h n k hk => e.only (h n) hk

/-- The corner `(w false, w true)` of tile `i`. -/
def cpt (T : Tiling F ι) (i : ι) (w : Bool → Bool) : Plane := corner T i (w false) (w true)

lemma cpt_eq (i : ι) (w : Bool → Bool) (d : Bool) :
    cpt T i w = spt T.len (i, d, w d) (sc (slen T (i, d, w d)) (w (!d))) := by
  cases d <;> rfl

lemma cpt_mem (i : ι) (w : Bool → Bool) : cpt T i w ∈ T.box i :=
  ⟨sc_mem (len_pos T i false) _, sc_mem (len_pos T i true) _⟩

lemma corner_near {i j : ι} {w b : Bool → Bool}
    (h : ∀ d, CGlue T (i, d, w d) (w (!d)) j (b d)) :
    ∀ᶠ q in 𝓝[T.box i] (cpt T i w), q ≠ cpt T i w →
      ∀ k, T.gp i q ∈ img T k → k = i ∨ k = j := by
  have side : ∀ d, ∀ᶠ q in 𝓝[T.box i] (cpt T i w),
      co d q ∈ Ioo 0 (T.len i d) ∨ co d q = sc (T.len i d) (w d) := fun d => by
    have h1 : Tendsto (co d) (𝓝[T.box i] (cpt T i w)) (𝓝 (sc (T.len i d) (w d))) := by
      have := (continuous_co d).tendsto (cpt T i w)
      rw [show co d (cpt T i w) = sc (T.len i d) (w d) by cases d <;> rfl] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [h1.eventually (near_side (len_pos T i d) (w d)), self_mem_nhdsWithin]
      with q a c
    refine (a.1.1 ((mem_box T d).1 c).1).lt_or_eq.imp a.2.2 fun e => ?_
    rw [← inw_inw (T.len i d) (w d) (co d q), ← e, inw_zero]
  have glue : ∀ d, ∀ᶠ q in 𝓝[T.box i] (cpt T i w), co (!d) q ≠ sc (T.len i (!d)) (w (!d)) →
      ∀ k, sg T (i, d, w d) (co (!d) q) ∈ img T k → k = i ∨ k = j := fun d => by
    refine Tendsto.eventually (f := co (!d)) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) (h d).near
    · have := (continuous_co (!d)).tendsto (cpt T i w)
      rw [show co (!d) (cpt T i w) = sc (T.len i (!d)) (w (!d)) by cases d <;> rfl] at this
      exact this.mono_left nhdsWithin_le_nhds
    · exact eventually_mem_nhdsWithin.mono fun q hq => ((mem_box T d).1 hq).2
  have use : ∀ d q, co d q = sc (T.len i d) (w d) → sg T (i, d, w d) (co (!d) q) = T.gp i q :=
    fun d q e => by rw [sg, spt]; simp only; rw [← e, mk2_co]
  filter_upwards [side false, side true, glue false, glue true] with q a1 a2 g1 g2 hne k hk
  rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
  · obtain ⟨r, hr, er⟩ := hk
    exact Or.inl (disj T (p := q) ⟨a1, a2⟩ hr er.symm).symm
  · exact g2 (fun e => sc_notMem _ _ (e ▸ a1)) k (by rwa [use true q a2])
  · exact g1 (fun e => sc_notMem _ _ (e ▸ a2)) k (by rwa [use false q a1])
  · exact absurd (Prod.ext a1 a2) hne

lemma CGlue.sign {i j : ι} {d s w b : Bool} (h : CGlue T (i, d, s) w j b) {p : Plane}
    (V : View T i p) (hp : p = spt T.len (i, d, s) (sc (slen T (i, d, s)) w)) :
    b = (V.τ j).b := by
  subst hp
  obtain ⟨e, he, hen, rfl, rfl⟩ := h
  have h1 := ((continuous_spt T e.val.1).tendsto (e.en w)).eventually (by
    rw [hen, he]; exact V.self.and (V.near.mono fun q h => (h e.σ'.1).1))
  obtain ⟨r, hr, r', hr', hne, k1, k2⟩ := exists_two e.gap.2.2.1 (e.en_mem w)
    (nhdsWithin_le_nhds h1)
  have key : ∀ r ∈ Ioo e.val.2.1 e.val.2.2, (spt T.len e.val.1 r ∈ T.box i →
      T.gp i (spt T.len e.val.1 r) = V.g (spt T.len e.val.1 r)) ∧
      (∀ r' ∈ T.box e.σ'.1, T.gp e.σ'.1 r' = V.g (spt T.len e.val.1 r) →
        T.gp i (spt T.len (i, d, s) (sc (slen T (i, d, s)) w)) ∈ img T e.σ'.1 ∧
          r' = (V.τ e.σ'.1).ap (spt T.len e.val.1 r)) →
      sgn (V.τ e.σ'.1).b * r + co (!d) (V.τ e.σ'.1).c = aff e.b e.c r := fun r hr k => by
    have a := e.across (Ioo_subset_Icc_self hr)
    have m := spt_mem T (gap_sub e.gap (Ioo_subset_Icc_self hr))
    have ge : T.gp i (spt T.len e.val.1 r) = sg T e.val.1 r := by rw [sg, he]
    rw [he] at m
    have : (V.τ e.σ'.1).ap (spt T.len e.val.1 r) = spt T.len e.σ' (aff e.b e.c r) :=
      ((k.2 _ (spt_mem T a.2.2.2.1) (a.2.2.2.2.symm.trans (ge.symm.trans
        (k.1 (he ▸ m))))).2).symm
    have h2 := congrArg (co (!d)) this
    have ax : e.σ'.2.1 = d := by rw [a.2.1, he]
    unfold spt at h2
    rwa [co_ap, ax, he, co_mk2', co_mk2'] at h2
  have c1 := key r hr k1
  have c2 := key r' hr' k2
  refine sgn_inj (sub_ne_zero.2 hne) ?_
  rw [← aff_sub e.b e.c, ← c1, ← c2]; ring

/-- Two tiles are not glued along both sides at a common corner. -/
lemma no_bigon {i j : ι} {w w' : Bool → Bool} {b b' : Bool}
    (h : ∀ d, CGlue T (i, d, w d) (w (!d)) j (if d then b' else b))
    (h' : ∀ d, CGlue T (j, d, w' d) (w' (!d)) i (if d then b' else b))
    (hx : T.gp i (cpt T i w) = T.gp j (cpt T j w')) (hb : b ≠ b') : False := by
  by_cases hs : T.gp i (cpt T i w) ∈ F.sing
  · have n1 := eventually_img T (cpt_mem i w) (corner_near (b := fun d => if d then b' else b) h)
    have n2 := eventually_img T (cpt_mem j w') (corner_near (b := fun d => if d then b' else b) h')
    rw [← hx] at n2
    have hi := mem_img T (cpt_mem i w)
    have all : ∀ k, T.gp i (cpt T i w) ∈ img T k → k = i ∨ k = j := fun k hk => by
      refine sep_at T (fun k => k = i ∨ k = j) ?_ hi hk (Or.inl rfl)
      filter_upwards [n1, n2] with y a1 a2 hne l m hl hm hlm
      rcases hlm with rfl | rfl
      · obtain ⟨q, hq, rfl⟩ := hl
        exact a1 q hq rfl (fun e => hne (by rw [e])) m hm
      · obtain ⟨q, hq, rfl⟩ := hl
        exact (a2 q hq rfl (fun e => hne (by rw [e, hx])) m hm).symm
    obtain ⟨k1, k2, k3, n12, n13, n23, m1, m2, m3⟩ := T.three _ hs
    have cv : ∀ k, T.gp i (cpt T i w) ∈ T.g k '' rect (T.sz k) → k = i ∨ k = j :=
      fun k ⟨p, hp, e⟩ => all k ⟨p.swap, ⟨hp.2, hp.1⟩, e⟩
    rcases cv _ m1 with rfl | rfl <;> rcases cv _ m2 with rfl | rfl <;>
      rcases cv _ m3 with rfl | rfl <;> contradiction
  · obtain ⟨V⟩ := nonempty_view T (cpt_mem i w) hs
    have s0 := (h false).sign V (cpt_eq i w false)
    have s1 := (h true).sign V (cpt_eq i w true)
    exact hb (s0.trans s1.symm)

/-! ### The seams -/

variable (T)

/-- The seams of `T`. -/
def seams : Seams ι (Pc T) where
  len := T.len
  len_pos := len_pos T
  side e := e.val.1
  lo e := e.val.2.1
  hi e := e.val.2.2
  lt e := e.gap.2.2.1
  sep e f hs hne := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    have hlt : max e.val.2.1 f.val.2.1 < min e.val.2.2 f.val.2.2 :=
      max_lt (lt_min e.gap.2.2.1 h.2) (lt_min h.1 f.gap.2.2.1)
    obtain ⟨a, b⟩ := mid_mem hlt
    exact hne (Pc.ext' hs ⟨(le_max_left _ _).trans_lt a, b.trans_le (min_le_left _ _)⟩
      ⟨(le_max_right _ _).trans a.le, b.le.trans (min_le_right _ _)⟩)
  sum := sum_pcs
  mt := Pc.mt
  mt_mt := Pc.mt_mt
  mt_ax e := e.across₀.2.1
  mt_ne e := e.across₀.1
  fl := Pc.b
  fl_mt e := e.back.2
  mt_len e := ahi_sub_alo _ _ _ _
  mt_hi e := e.across₀.2.2.1
  conn := conn T
  nonempty := ⟨(cover T (Classical.arbitrary S)).choose⟩

variable {T}

/-- The corner at which `e` and `f` meet. -/
lemma meet_cglue {e f : Pc T} {t t' : Bool} (h : (seams T).Meet e t f t') :
    e.val.1 = (e.val.1.1, false, t') ∧ f.val.1 = (e.val.1.1, true, t) ∧
    (∀ d, CGlue T (e.val.1.1, d, cond d t t') (cond (!d) t t') (if d then f.σ'.1 else e.σ'.1)
      (if d then f.b else e.b)) ∧
    T.gp e.val.1.1 (cpt T e.val.1.1 fun d => cond d t t') = sg T e.val.1 (e.en t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have ee : e.val.1 = (e.val.1.1, false, t') := Prod.ext rfl (Prod.ext h2 h5)
  have ef : f.val.1 = (e.val.1.1, true, t) := Prod.ext h1.symm (Prod.ext h3 h4)
  have ce := e.en_eq h6
  have cf := f.en_eq h7
  refine ⟨ee, ef, fun d => ?_, ?_⟩
  · cases d
    · exact ⟨e, ee, ce.trans (congrArg (fun σ => sc (slen T σ) t) ee), rfl, rfl⟩
    · exact ⟨f, ef, cf.trans (congrArg (fun σ => sc (slen T σ) t') ef), rfl, rfl⟩
  · rw [cpt_eq _ _ false, ce, sg]
    conv_rhs => rw [ee]
    rfl

lemma noBigon : (seams T).NoBigon := by
  intro e t f t' h h'
  obtain ⟨-, -, g1, x1⟩ := meet_cglue h
  obtain ⟨-, -, g2, x2⟩ := meet_cglue h'
  have hj : f.σ'.1 = e.σ'.1 := h'.1.symm
  have hi : e.mt.σ'.1 = e.val.1.1 := congrArg Prod.fst e.back.1
  have hi' : f.mt.σ'.1 = e.val.1.1 := (congrArg Prod.fst f.back.1).trans h.1.symm
  refine no_bigon (T := T) (i := e.val.1.1) (j := e.σ'.1) (b := e.b) (b' := f.b)
    (w := fun d => cond d t t')
    (w' := fun d => cond d (xor t e.b) (xor t' f.b)) (fun d => ?_) (fun d => ?_) ?_ ?_
  · have := g1 d; rwa [hj, ite_self] at this
  · have := g2 d
    change CGlue T (e.σ'.1, d, _) _ (if d then f.mt.σ'.1 else e.mt.σ'.1)
      (if d then f.mt.b else e.mt.b) at this
    rwa [hi, hi', ite_self, e.back.2, f.back.2] at this
  · refine x1.trans (Eq.trans ?_ x2.symm)
    change _ = sg T e.σ' (e.mt.en (xor t e.b))
    rw [Pc.en_mt]; exact (e.across (e.en_mem t)).2.2.2.2
  · rintro hb
    have a := f.across₀.2.2.1
    rw [show f.val.1.2.2 = t from h.2.2.2.1] at a
    have a : xor (!t) f.b = xor t e.b := a.symm.trans h'.2.2.2.1
    rw [hb] at a
    cases t <;> cases f.b <;> simp at a

variable (T)

/-- The geometric seams of `T`. -/
def geoSeams : GeoSeams T (Pc T) where
  Z := seams T
  len_eq := rfl
  noBigon := noBigon
  lo_nonneg e := e.gap.1.1.1
  hi_le e := e.gap.2.1.1.2
  covers σ t ht := by
    obtain ⟨u, v, g, -, -, h⟩ := exists_gap (finite_brk T σ) (sc_mem_brk T σ false)
      (sc_mem_brk T σ true) (len_pos T _ _) ht
    exact ⟨Pc.mk (σ, u, v) g, rfl, h⟩
  glue e t ht := by
    have : (seams T).cm e t = aff e.b e.c t := by
      change (if e.b then ahi e.b e.c e.val.2.1 e.val.2.2 - (t - e.val.2.1)
        else alo e.b e.c e.val.2.1 e.val.2.2 + (t - e.val.2.1)) = _
      cases e.b <;> simp [alo, ahi, aff] <;> ring
    rw [this]; exact (e.across ht).2.2.2.2
  only e t ht k q hq h := e.only ht ⟨q, hq, h⟩

end Tl

/-- Every tiling has a system of seams. -/
theorem exists_geoSeams (T : Tiling F ι) : ∃ (E : Type) (_ : Fintype E), Nonempty (GeoSeams T E) :=
  ⟨Tl.Pc T, inferInstance, ⟨Tl.geoSeams T⟩⟩
end
end Fried.Stretch
