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

public import Fried.Invariance.Turn
public import TauCeti.Geometry.Manifold.Boundary.Collar.Brown

/-! The plane completed by an abstract boundary circle, each point of the circle being
approached along a given filter. Local half-plane charts along the circle give a global
collar. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Metric Function
open Fried.Thurston (cplx continuous_cplx continuous_ofC)
open TauCeti (IsCollar IsLocallyCollared isLocallyCollared_iff)

noncomputable section

/-- The open rectangle `(a, b) × (c, d)`. -/
def rect (a b c d : ℝ) : Set ℂ := {z | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d}

lemma isOpen_rect (a b c d : ℝ) : IsOpen (rect a b c d) :=
  (isOpen_lt continuous_const Complex.continuous_re).and
    ((isOpen_lt Complex.continuous_re continuous_const).and
      ((isOpen_lt continuous_const Complex.continuous_im).and
        (isOpen_lt Complex.continuous_im continuous_const)))

lemma rect_eq (a b c d : ℝ) : rect a b c d = cplx '' (Ioo a b ×ˢ Ioo c d) := by
  ext z
  exact ⟨fun h => ⟨ofC z, ⟨⟨h.1, h.2.1⟩, h.2.2⟩, rfl⟩,
    by rintro ⟨q, h, rfl⟩; exact ⟨h.1.1, h.1.2, h.2⟩⟩

lemma isPreconnected_rect (a b c d : ℝ) : IsPreconnected (rect a b c d) := by
  rw [rect_eq]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ continuous_cplx.continuousOn

/-- The filter of the upper half plane at the real point `t`. -/
def upAt (t : ℝ) : Filter ℂ := 𝓝[upper] (t : ℂ)

lemma rect_mem_upAt {a b c t : ℝ} (ht : t ∈ Ioo a b) (hc : 0 < c) : rect a b 0 c ∈ upAt t := by
  have : rect a b (-1) c ∈ 𝓝 (t : ℂ) := (isOpen_rect _ _ _ _).mem_nhds ⟨ht.1, ht.2, by simp, hc⟩
  filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with z hz hu
  exact ⟨hz.1, hz.2.1, hu, hz.2.2.2⟩

lemma exists_rect_of_mem_upAt {t : ℝ} {W : Set ℂ} (hW : W ∈ upAt t) :
    ∃ ε > 0, rect (t - ε) (t + ε) 0 ε ⊆ W := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1 hW
  refine ⟨ε / 2, half_pos hε, fun z hz => h ⟨?_, hz.2.2.1⟩⟩
  rw [mem_ball, dist_eq_norm]
  have := Complex.norm_le_abs_re_add_abs_im (z - t)
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at this
  rw [abs_of_pos hz.2.2.1] at this
  have : |z.re - t| < ε / 2 := abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
  linarith [hz.2.2.2]

lemma neBot_upAt (t : ℝ) : (upAt t).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε =>
    ⟨⟨t, ε / 2⟩, half_pos hε, ?_⟩)
  rw [dist_comm, dist_eq_norm, show (⟨t, ε / 2⟩ : ℂ) - t = ⟨0, ε / 2⟩ by apply Complex.ext <;> simp,
    norm_mk_zero, abs_of_pos (half_pos hε)]
  linarith

/-- A half-plane chart along the arc `(a, b)` of the boundary circle. -/
structure Patch (side : Circ → Filter ℂ) (a b : ℝ) (f : ℂ → ℂ) : Prop where
  short : b - a ≤ 1
  emb : CEmb f (rect a b 0 1)
  side : ∀ t ∈ Ioo a b, side (circ t) = map f (upAt t)

/-- Boundary filters coming from charts, escaping to infinity and pairwise disjoint. -/
structure Rimmed (side : Circ → Filter ℂ) : Prop where
  patch : ∀ t, ∃ a b f, t ∈ Ioo a b ∧ Patch side a b f
  esc : ∀ θ, side θ ≤ cocompact ℂ
  sep : ∀ θ θ', θ ≠ θ' → Disjoint (side θ) (side θ')

/-- The plane completed by a boundary circle. -/
structure Cap (side : Circ → Filter ℂ) where
  pt : ℂ ⊕ Circ

namespace Cap
variable {side : Circ → Filter ℂ}

def inn (z : ℂ) : Cap side := ⟨.inl z⟩
def rim (θ : Circ) : Cap side := ⟨.inr θ⟩
def val (x : Cap side) : ℂ := x.pt.elim id fun _ => 0

@[simp] lemma val_inn (z : ℂ) : (inn z : Cap side).val = z := rfl
@[simp] lemma inn_inj {z w : ℂ} : (inn z : Cap side) = inn w ↔ z = w := by simp [inn]
@[simp] lemma rim_inj {z w : Circ} : (rim z : Cap side) = rim w ↔ z = w := by simp [rim]
@[simp] lemma inn_ne_rim {z : ℂ} {w : Circ} : (inn z : Cap side) ≠ rim w := by simp [inn, rim]
@[simp] lemma rim_ne_inn {z : ℂ} {w : Circ} : (rim w : Cap side) ≠ inn z := by simp [inn, rim]

lemma cases (x : Cap side) : (∃ z, x = inn z) ∨ ∃ θ, x = rim θ := by
  obtain ⟨z | θ⟩ := x
  exacts [.inl ⟨z, rfl⟩, .inr ⟨θ, rfl⟩]

instance : TopologicalSpace (Cap side) where
  IsOpen U := IsOpen (inn ⁻¹' U) ∧ IsOpen (rim ⁻¹' U) ∧ ∀ θ, rim θ ∈ U → inn ⁻¹' U ∈ side θ
  isOpen_univ := ⟨isOpen_univ, isOpen_univ, fun _ _ => univ_mem⟩
  isOpen_inter _ _ h h' := ⟨h.1.inter h'.1, h.2.1.inter h'.2.1,
    fun θ hθ => inter_mem (h.2.2 θ hθ.1) (h'.2.2 θ hθ.2)⟩
  isOpen_sUnion S h := ⟨by rw [preimage_sUnion]; exact isOpen_biUnion fun U hU => (h U hU).1,
    by rw [preimage_sUnion]; exact isOpen_biUnion fun U hU => (h U hU).2.1,
    fun θ ⟨U, hU, hθ⟩ => mem_of_superset ((h U hU).2.2 θ hθ) (preimage_mono (subset_sUnion_of_mem hU))⟩

lemma isOpen_iff {U : Set (Cap side)} :
    IsOpen U ↔ IsOpen (inn ⁻¹' U) ∧ IsOpen (rim ⁻¹' U) ∧ ∀ θ, rim θ ∈ U → inn ⁻¹' U ∈ side θ :=
  Iff.rfl

lemma continuous_inn : Continuous (inn : ℂ → Cap side) := ⟨fun _ h => h.1⟩
lemma continuous_rim : Continuous (rim : Circ → Cap side) := ⟨fun _ h => h.2.1⟩

lemma isOpenEmbedding_inn : IsOpenEmbedding (inn : ℂ → Cap side) :=
  .of_continuous_injective_isOpenMap continuous_inn (fun _ _ => inn_inj.1) fun U hU =>
    ⟨by rwa [preimage_image_eq _ fun _ _ => inn_inj.1],
      by convert isOpen_empty; ext θ; simp,
      by rintro θ ⟨z, -, e⟩; exact absurd e inn_ne_rim⟩

lemma tendsto_inn (θ : Circ) : Tendsto (inn : ℂ → Cap side) (side θ) (𝓝 (rim θ)) :=
  fun W hW => by
    obtain ⟨U, hU, ho, hθ⟩ := _root_.mem_nhds_iff.1 hW
    exact mem_of_superset (ho.2.2 θ hθ) (preimage_mono hU)

end Cap

namespace Patch
open Cap
variable {side : Circ → Filter ℂ} {a b : ℝ} {f : ℂ → ℂ} (P : Patch side a b f)
include P

lemma inj_t {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (e : circ s = circ t) : s = t :=
  circ_inj (abs_lt.2 ⟨by linarith [hs.1, ht.2, P.short], by linarith [hs.2, ht.1, P.short]⟩) e

omit P in
/-- The point of the completed plane at chart coordinates. -/
def lift (side : Circ → Filter ℂ) (f : ℂ → ℂ) (q : Ioo a b × Ico (0 : ℝ) 1) : Cap side :=
  if (q.2 : ℝ) = 0 then rim (circ q.1) else inn (f ⟨q.1, q.2⟩)

omit P in
lemma lift_zero {q : Ioo a b × Ico (0 : ℝ) 1} (h : (q.2 : ℝ) = 0) :
    lift side f q = rim (circ q.1) := if_pos h
omit P in
lemma lift_pos {q : Ioo a b × Ico (0 : ℝ) 1} (h : (q.2 : ℝ) ≠ 0) :
    lift side f q = inn (f ⟨q.1, q.2⟩) := if_neg h
omit P in
lemma mem_rect {q : Ioo a b × Ico (0 : ℝ) 1} (h : (q.2 : ℝ) ≠ 0) :
    (⟨q.1, q.2⟩ : ℂ) ∈ rect a b 0 1 := ⟨q.1.2.1, q.1.2.2, q.2.2.1.lt_of_ne (Ne.symm h), q.2.2.2⟩

omit P in
/-- Coordinates of a chart point. -/
def co (q : Ioo a b × Ico (0 : ℝ) 1) : ℂ := ⟨q.1, q.2⟩

omit P in
lemma continuous_co : Continuous (co (a := a) (b := b)) :=
  continuous_cplx.comp (f := fun q : Ioo a b × Ico (0 : ℝ) 1 => ((q.1 : ℝ), (q.2 : ℝ))) (by fun_prop)

omit P in
lemma isInducing_co : IsInducing (co (a := a) (b := b)) :=
  (Complex.equivRealProdCLM.symm.toHomeomorph.isInducing).comp
    (IsInducing.subtypeVal.prodMap IsInducing.subtypeVal)

lemma isOpenMap_lift : IsOpenMap (lift (a := a) (b := b) side f) := by
  intro O hO
  obtain ⟨W, hW, rfl⟩ := isInducing_co.isOpen_iff.1 hO
  have e1 : inn ⁻¹' (lift (a := a) (b := b) side f '' (co ⁻¹' W)) = f '' (W ∩ rect a b 0 1) := by
    ext z
    constructor
    · rintro ⟨q, hq, e⟩
      by_cases h : (q.2 : ℝ) = 0
      · rw [lift_zero h] at e; exact absurd e rim_ne_inn
      · rw [lift_pos h] at e; exact ⟨_, ⟨hq, mem_rect h⟩, inn_inj.1 e⟩
    · rintro ⟨z, ⟨hz, hr⟩, rfl⟩
      exact ⟨(⟨z.re, hr.1, hr.2.1⟩, ⟨z.im, hr.2.2.1.le, hr.2.2.2⟩), hz, lift_pos hr.2.2.1.ne'⟩
  have e2 : rim ⁻¹' (lift (a := a) (b := b) side f '' (co ⁻¹' W)) =
      (fun t : Ioo a b => circ t) '' {t | (t : ℂ) ∈ W} := by
    ext θ
    constructor
    · rintro ⟨q, hq, e⟩
      by_cases h : (q.2 : ℝ) = 0
      · rw [lift_zero h] at e
        refine ⟨q.1, ?_, rim_inj.1 e⟩
        have : co q = (q.1 : ℂ) := by apply Complex.ext <;> simp [co, h]
        change (q.1 : ℂ) ∈ W; rwa [← this]
      · rw [lift_pos h] at e; exact absurd e inn_ne_rim
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(t, ⟨0, le_rfl, one_pos⟩), ht, lift_zero rfl⟩
  refine ⟨e1 ▸ (P.emb.mono (hW.inter (isOpen_rect _ _ _ _)) inter_subset_right).isOpen_image,
    e2 ▸ (isOpenEmbedding_circ P.short).isOpenMap _
      (hW.preimage (Complex.continuous_ofReal.comp continuous_subtype_val)), fun θ hθ => ?_⟩
  rw [← mem_preimage, e2] at hθ
  obtain ⟨t, ht, rfl⟩ := hθ
  rw [e1, P.side t t.2]
  exact image_mem_map (inter_mem (nhdsWithin_le_nhds (hW.mem_nhds ht)) (rect_mem_upAt t.2 one_pos))

lemma continuous_lift : Continuous (lift (a := a) (b := b) side f) := by
  refine continuous_def.2 fun U hU => isOpen_iff_mem_nhds.2 fun q hq => ?_
  by_cases h : (q.2 : ℝ) = 0
  · have hθ : rim (circ q.1) ∈ U := by rwa [mem_preimage, lift_zero h] at hq
    have h1 := hU.2.2 _ hθ
    rw [P.side _ q.1.2] at h1
    obtain ⟨W, hW, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
    have hco : co q = (q.1 : ℂ) := by apply Complex.ext <;> simp [co, h]
    have h2 : ∀ᶠ r : Ioo a b × Ico (0 : ℝ) 1 in 𝓝 q, rim (circ r.1) ∈ U :=
      (continuous_rim.comp (continuous_circ.comp (continuous_subtype_val.comp
        continuous_fst))).continuousAt.preimage_mem_nhds (hU.mem_nhds hθ)
    filter_upwards [h2, continuous_co.continuousAt.preimage_mem_nhds (hco ▸ hW)] with r hr hrW
    rw [mem_preimage]
    by_cases h' : (r.2 : ℝ) = 0
    · rwa [lift_zero h']
    · rw [lift_pos h']; exact hsub ⟨hrW, (mem_rect h').2.2.1⟩
  · have hq' : inn (f (co q)) ∈ U := by rwa [mem_preimage, lift_pos h] at hq
    have hc : ContinuousAt (fun r => f (co r)) q :=
      ContinuousAt.comp (g := f) (f := co)
        (P.emb.cont.continuousAt ((isOpen_rect _ _ _ _).mem_nhds (mem_rect h)))
        continuous_co.continuousAt
    have h2 : ∀ᶠ r : Ioo a b × Ico (0 : ℝ) 1 in 𝓝 q, (r.2 : ℝ) ≠ 0 :=
      (continuous_subtype_val.comp continuous_snd).continuousAt.eventually_ne h
    filter_upwards [h2, hc.preimage_mem_nhds (hU.1.mem_nhds hq')] with r hr hrU
    rw [mem_preimage, lift_pos hr]; exact hrU

lemma injective_lift : Injective (lift (a := a) (b := b) side f) := by
  intro q r e
  by_cases h : (q.2 : ℝ) = 0 <;> by_cases h' : (r.2 : ℝ) = 0
  · rw [lift_zero h, lift_zero h'] at e
    exact Prod.ext (Subtype.ext (P.inj_t q.1.2 r.1.2 (rim_inj.1 e))) (Subtype.ext (h.trans h'.symm))
  · rw [lift_zero h, lift_pos h'] at e; exact absurd e rim_ne_inn
  · rw [lift_pos h, lift_zero h'] at e; exact absurd e inn_ne_rim
  · rw [lift_pos h, lift_pos h'] at e
    have := P.emb.inj (mem_rect h) (mem_rect h') (inn_inj.1 e)
    exact Prod.ext (Subtype.ext (congrArg Complex.re this)) (Subtype.ext (congrArg Complex.im this))

lemma isOpenEmbedding_lift : IsOpenEmbedding (lift (a := a) (b := b) side f) :=
  .of_continuous_injective_isOpenMap P.continuous_lift P.injective_lift P.isOpenMap_lift

/-- Basic neighborhoods of a boundary point. -/
lemma exists_nbhd {t : ℝ} (ht : t ∈ Ioo a b) {V : Set ℂ} (hV : V ∈ side (circ t)) :
    ∃ U : Set (Cap side), IsOpen U ∧ rim (circ t) ∈ U ∧ inn ⁻¹' U ⊆ V := by
  rw [P.side t ht] at hV
  obtain ⟨ε, hε, hsub⟩ := exists_rect_of_mem_upAt hV
  let W := rect (t - ε) (t + ε) (-1) ε
  refine ⟨_, P.isOpenMap_lift (co ⁻¹' W) ((isOpen_rect _ _ _ _).preimage continuous_co),
    ⟨(⟨t, ht⟩, ⟨0, le_rfl, one_pos⟩), ⟨?_, ?_, ?_, hε⟩, lift_zero rfl⟩, ?_⟩
  · change t - ε < t; linarith
  · change t < t + ε; linarith
  · change (-1 : ℝ) < 0; norm_num
  · rintro z ⟨q, hq, e⟩
    by_cases h : (q.2 : ℝ) = 0
    · rw [lift_zero h] at e; exact absurd e rim_ne_inn
    · rw [lift_pos h] at e
      rw [← inn_inj.1 e]
      exact hsub ⟨hq.1, hq.2.1, (mem_rect h).2.2.1, hq.2.2.2⟩

lemma isCollar : IsCollar (fun t : Ioo a b => (rim (circ t) : Cap side)) (lift side f) :=
  ⟨P.isOpenEmbedding_lift, fun _ => lift_zero rfl⟩

end Patch

namespace Rimmed
open Cap
variable {side : Circ → Filter ℂ} (R : Rimmed side)
include R

lemma exists_nbhd (θ : Circ) {V : Set ℂ} (hV : V ∈ side θ) :
    ∃ U : Set (Cap side), IsOpen U ∧ rim θ ∈ U ∧ inn ⁻¹' U ⊆ V := by
  obtain ⟨t, rfl⟩ := circ_surj θ
  obtain ⟨a, b, f, ht, P⟩ := R.patch t
  exact P.exists_nbhd ht hV

lemma neBot (θ : Circ) : (side θ).NeBot := by
  obtain ⟨t, rfl⟩ := circ_surj θ
  obtain ⟨a, b, f, ht, P⟩ := R.patch t
  rw [P.side t ht]; have := neBot_upAt t; infer_instance

lemma comap_inn (θ : Circ) : comap (inn : ℂ → Cap side) (𝓝 (rim θ)) = side θ := by
  refine le_antisymm (fun V hV => ?_) (tendsto_inn θ).le_comap
  obtain ⟨U, hU, hθ, hs⟩ := R.exists_nbhd θ hV
  exact ⟨U, hU.mem_nhds hθ, hs⟩

lemma t2 : T2Space (Cap side) := by
  have mix : ∀ (z : ℂ) (θ : Circ), ∃ u v : Set (Cap side), IsOpen u ∧ IsOpen v ∧ inn z ∈ u ∧
      rim θ ∈ v ∧ Disjoint u v := fun z θ => by
    obtain ⟨U, hU, hθ, hs⟩ := R.exists_nbhd θ (R.esc θ (isCompact_closedBall z 1).compl_mem_cocompact)
    refine ⟨inn '' ball z 1, U, isOpenEmbedding_inn.isOpenMap _ isOpen_ball, hU,
      ⟨z, mem_ball_self one_pos, rfl⟩, hθ, disjoint_left.2 ?_⟩
    rintro _ ⟨w, hw, rfl⟩ h
    exact hs h (ball_subset_closedBall hw)
  refine ⟨fun x y hxy => ?_⟩
  rcases Cap.cases x with ⟨z, rfl⟩ | ⟨θ, rfl⟩ <;> rcases Cap.cases y with ⟨w, rfl⟩ | ⟨η, rfl⟩
  · obtain ⟨u, v, hu, hv, hz, hw, hd⟩ := t2_separation (mt (congrArg inn) hxy)
    exact ⟨_, _, isOpenEmbedding_inn.isOpenMap _ hu, isOpenEmbedding_inn.isOpenMap _ hv,
      ⟨z, hz, rfl⟩, ⟨w, hw, rfl⟩, (disjoint_image_iff fun _ _ => inn_inj.1).2 hd⟩
  · exact mix z η
  · obtain ⟨u, v, hu, hv, hz, hw, hd⟩ := mix w θ
    exact ⟨v, u, hv, hu, hw, hz, hd.symm⟩
  · obtain ⟨A, hA, B, hB, hd⟩ := Filter.disjoint_iff.1 (R.sep θ η (mt (congrArg rim) hxy))
    obtain ⟨U, hU, h1, s1⟩ := R.exists_nbhd θ hA
    obtain ⟨V, hV, h2, s2⟩ := R.exists_nbhd η hB
    refine ⟨U, V, hU, hV, h1, h2, disjoint_left.2 fun x hx hy => ?_⟩
    rcases Cap.cases x with ⟨z, rfl⟩ | ⟨ζ, rfl⟩
    · exact disjoint_left.1 hd (s1 hx) (s2 hy)
    · have := R.neBot ζ
      obtain ⟨z, hz⟩ := Filter.nonempty_of_mem (inter_mem (hU.2.2 ζ hx) (hV.2.2 ζ hy))
      exact disjoint_left.1 hd (s1 hz.1) (s2 hz.2)

lemma isLocallyCollared : IsLocallyCollared (rim : Circ → Cap side) := by
  refine isLocallyCollared_iff.2 fun θ => ?_
  obtain ⟨t, rfl⟩ := circ_surj θ
  obtain ⟨a, b, f, ht, P⟩ := R.patch t
  have E := isOpenEmbedding_circ P.short
  let e := E.isEmbedding.toHomeomorph.symm
  have hc : IsCollar (rim ∘ Subtype.val) (Patch.lift side f ∘ Prod.map e id) := by
    convert P.isCollar.comp_homeomorph e using 1
    funext u
    exact congrArg (fun u : range fun t : Ioo a b => circ t => rim (u : Circ))
      (E.isEmbedding.toHomeomorph.apply_symm_apply u).symm
  refine ⟨_, E.isOpen_range, ⟨⟨t, ht⟩, rfl⟩, _, hc, ?_⟩
  rintro ⟨u, s⟩ ⟨η, h⟩
  by_contra h0
  have e' : rim η = Patch.lift (a := a) (b := b) side f (e u, s) := h
  rw [Patch.lift_pos (q := (e u, s)) h0] at e'
  exact rim_ne_inn e'

lemma exists_collar : ∃ c, IsCollar (rim : Circ → Cap side) c :=
  have := R.t2
  TauCeti.isCollared_iff.1 (R.isLocallyCollared.isCollared fun _ _ => rim_inj.1)

end Rimmed
end
end Fried.Invariance
