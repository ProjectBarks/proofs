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

public import Fried.Invariance.Rim

/-! One-sided parametrizations along arcs, and the uniqueness of the left side of an arc. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Metric Function
open Fried.Thurston (cplx continuous_cplx continuous_ofC Wind tau)
open scoped ComplexConjugate

noncomputable section

/-! ### Rectangles and positive embeddings -/

/-- The closed rectangle `[a, b] × [c, d]`. -/
def crect (a b c d : ℝ) : Set ℂ := {z | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d}

lemma crect_eq (a b c d : ℝ) : crect a b c d = cplx '' (Icc a b ×ˢ Icc c d) := by
  ext z
  exact ⟨fun h => ⟨ofC z, ⟨⟨h.1, h.2.1⟩, h.2.2⟩, rfl⟩,
    by rintro ⟨q, h, rfl⟩; exact ⟨h.1.1, h.1.2, h.2⟩⟩

lemma isCompact_crect (a b c d : ℝ) : IsCompact (crect a b c d) := by
  rw [crect_eq]; exact (isCompact_Icc.prod isCompact_Icc).image continuous_cplx

lemma rect_sub_crect (a b c d : ℝ) : rect a b c d ⊆ crect a b c d :=
  fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

lemma real_mem_crect {a b t : ℝ} (h : t ∈ Icc a b) : (t : ℂ) ∈ crect a b 0 1 :=
  ⟨h.1, h.2, le_rfl, zero_le_one⟩

lemma mk_mem_rect {a b c d x y : ℝ} : (⟨x, y⟩ : ℂ) ∈ rect a b c d ↔
    a < x ∧ x < b ∧ c < y ∧ y < d := Iff.rfl

/-- An embedding of degree one at every point. -/
structure PEmb (g : ℂ → ℂ) (U : Set ℂ) : Prop extends CEmb g U where
  deg : ∀ p ∈ U, CDeg g U p 1

namespace PEmb
variable {g h : ℂ → ℂ} {U V : Set ℂ}

lemma of_one (E : CEmb g U) (hU : IsPreconnected U) {p : ℂ} (hp : p ∈ U) (hd : CDeg g U p 1) :
    PEmb g U := ⟨E, E.propagate hU hp hd⟩

lemma mono (E : PEmb g U) (hV : IsOpen V) (hs : V ⊆ U) : PEmb g V :=
  ⟨E.toCEmb.mono hV hs, fun p hp => E.toCEmb.move (E.deg p (hs hp)) .rfl (hV.mem_nhds hp)⟩

lemma comp (E : PEmb g U) (F : PEmb h V) (hm : MapsTo g U V) : PEmb (fun z => h (g z)) U :=
  ⟨E.toCEmb.comp F.toCEmb hm, fun p hp => by
    simpa using E.toCEmb.deg_comp F.toCEmb (E.deg p hp) (F.deg _ (hm hp)) hp .rfl
      (E.isOpen.mem_nhds hp)⟩

lemma inv (E : PEmb g U) : PEmb (cinv g U) (g '' U) :=
  ⟨E.toCEmb.inv, by rintro _ ⟨p, hp, rfl⟩; exact E.toCEmb.deg_inv_one hp (E.deg p hp)⟩

lemma congr (E : PEmb g U) (e : EqOn h g U) : PEmb h U :=
  ⟨⟨E.isOpen, E.cont.congr e, E.inj.congr e.symm⟩, fun p hp =>
    E.toCEmb.move (E.deg p hp) (e.eventuallyEq_of_mem (E.isOpen.mem_nhds hp))
      (E.isOpen.mem_nhds hp)⟩

lemma affine (hU : IsOpen U) {c : ℂ} (d : ℂ) (hc : c ≠ 0) : PEmb (fun z => c * z + d) U :=
  have E : CEmb (fun z => c * z + d) U := ⟨hU, by fun_prop, fun z _ w _ e =>
    mul_left_cancel₀ hc (add_right_cancel e)⟩
  ⟨E, fun p hp => E.deg_of_affine hp hc (.of_forall fun v => by ring)⟩

end PEmb

/-- Vertical scaling. -/
def vsc (k : ℝ) (z : ℂ) : ℂ := ⟨z.re, k * z.im⟩

lemma continuous_vsc (k : ℝ) : Continuous (vsc k) :=
  continuous_cplx.comp (f := fun z : ℂ => (z.re, k * z.im)) (by fun_prop)

@[simp] lemma vsc_re (k : ℝ) (z : ℂ) : (vsc k z).re = z.re := rfl
@[simp] lemma vsc_im (k : ℝ) (z : ℂ) : (vsc k z).im = k * z.im := rfl
lemma vsc_real (k t : ℝ) : vsc k t = t := by apply Complex.ext <;> simp

lemma pemb_vsc {k : ℝ} (hk : 0 < k) {U : Set ℂ} (hU : IsOpen U) : PEmb (vsc k) U := by
  have E : CEmb (vsc k) U := ⟨hU, (continuous_vsc k).continuousOn, fun z _ w _ e =>
    Complex.ext (congrArg Complex.re e :) (mul_left_cancel₀ hk.ne' (congrArg Complex.im e))⟩
  refine ⟨E, fun p hp => E.deg_of_close (c := ((1 + k) / 2 : ℝ)) hp
    (by exact_mod_cast (by positivity : (0 : ℝ) < (1 + k) / 2).ne') (.of_forall fun v hv => ?_)⟩
  rw [show vsc k (p + v) - vsc k p - ((1 + k) / 2 : ℝ) * v = (((1 - k) / 2 : ℝ) : ℂ) * conj v by
    apply Complex.ext <;> simp <;> ring, norm_mul, norm_mul, Complex.norm_conj,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < (1 + k) / 2)]
  exact mul_lt_mul_of_pos_right (abs_lt.2 ⟨by linarith, by linarith⟩) (norm_pos_iff.2 hv)

lemma map_vsc {k : ℝ} (hk : 0 < k) (t : ℝ) : map (vsc k) (upAt t) = upAt t := by
  have key : ∀ {k : ℝ}, 0 < k → Tendsto (vsc k) (upAt t) (upAt t) := fun {k} hk =>
    tendsto_nhdsWithin_iff.2 ⟨by
      have := (continuous_vsc k).tendsto t
      rw [vsc_real] at this; exact this.mono_left nhdsWithin_le_nhds,
      mem_of_superset self_mem_nhdsWithin fun z hz => mul_pos hk hz⟩
  refine le_antisymm (key hk) ?_
  have h2 : map (vsc k) (map (vsc k⁻¹) (upAt t)) ≤ map (vsc k) (upAt t) :=
    map_mono (key (inv_pos.2 hk))
  rwa [Filter.map_map, show vsc k ∘ vsc k⁻¹ = id from funext fun z =>
    Complex.ext rfl (by simp [← mul_assoc, hk.ne']), Filter.map_id] at h2

lemma map_add_upAt (x t : ℝ) : map (fun z : ℂ => z + t) (upAt x) = upAt (x + t) := by
  refine le_antisymm (tendsto_upAt_add x t) ?_
  have := map_mono (m := fun z : ℂ => z + t) (tendsto_upAt_sub x t)
  rwa [Filter.map_map, show (fun z : ℂ => z + t) ∘ (fun z : ℂ => z - t) = id from
    funext fun z => sub_add_cancel _ _, Filter.map_id] at this

lemma map_mul_upAt {k : ℝ} (hk : 0 < k) (t : ℝ) :
    map (fun z : ℂ => (k : ℂ) * z) (upAt t) = upAt (k * t) := by
  have key : ∀ {k : ℝ} (t : ℝ), 0 < k → Tendsto (fun z : ℂ => (k : ℂ) * z) (upAt t) (upAt (k * t)) :=
    fun {k} t hk => tendsto_nhdsWithin_iff.2 ⟨by
      have := (continuous_const_mul (k : ℂ)).tendsto t
      rw [← Complex.ofReal_mul] at this; exact this.mono_left nhdsWithin_le_nhds,
      mem_of_superset self_mem_nhdsWithin fun z hz => by
        change 0 < ((k : ℂ) * z).im; simpa using mul_pos hk hz⟩
  refine le_antisymm (key t hk) ?_
  have h1 := key (k * t) (inv_pos.2 hk)
  rw [inv_mul_cancel_left₀ hk.ne'] at h1
  have h2 := map_mono (m := fun z : ℂ => (k : ℂ) * z) h1
  rwa [Filter.map_map, show (fun z : ℂ => (k : ℂ) * z) ∘ (fun z : ℂ => ((k⁻¹ : ℝ) : ℂ) * z) = id
    from funext fun z => by
      simp only [comp, id]; rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hk.ne']; simp,
    Filter.map_id] at h2

/-- A reflection does not preserve orientation. -/
lemma not_cdeg_conj {U : Set ℂ} {p : ℂ} (E : CEmb conj U) (hd : CDeg conj U p 1) : False := by
  obtain ⟨a, -, -, hd⟩ := E.shrink hd univ_mem
  have h : Wind (fun t => conj (p + Thurston.circ a 1 t) - conj p) (-1) := by
    refine ⟨fun t => (a : ℂ) + (t : ℂ) * (((-1 : ℤ) : ℂ) * tau),
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const), fun t _ => ?_,
      by simp⟩
    dsimp only
    rw [← map_sub, add_sub_cancel_left, Thurston.circ, ← Complex.exp_conj]
    congr 1
    apply Complex.ext <;> simp [tau]
  exact absurd (Wind.unique hd h) (by decide)

/-! ### Flanks -/

/-- A one-sided parametrization of a neighborhood along the arc `γ` on `[a, b]`. -/
structure Flank {X : Type} [TopologicalSpace X] (γ : ℝ → X) (a b : ℝ) (f : ℂ → X) : Prop where
  lt : a < b
  cont : ContinuousOn f (crect a b 0 1)
  inj : InjOn f (crect a b 0 1)
  base : ∀ t ∈ Icc a b, f t = γ t

/-- A positively oriented flank in the plane. -/
structure PFlank (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ) : Prop extends Flank γ a b f where
  pos : PEmb f (rect a b 0 1)

lemma Flank.pemb {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} (F : Flank γ a b f) {p : ℂ}
    (hp : p ∈ rect a b 0 1) (hd : CDeg f (rect a b 0 1) p 1) : PFlank γ a b f :=
  ⟨F, PEmb.of_one ⟨isOpen_rect _ _ _ _, F.cont.mono (rect_sub_crect _ _ _ _),
    F.inj.mono (rect_sub_crect _ _ _ _)⟩ (isPreconnected_rect _ _ _ _) hp hd⟩

namespace Flank
variable {X : Type} [TopologicalSpace X] {γ : ℝ → X} {a b : ℝ} {f : ℂ → X}

lemma tendsto (F : Flank γ a b f) {t : ℝ} (ht : t ∈ Ioo a b) : Tendsto f (upAt t) (𝓝 (γ t)) := by
  rw [← F.base t (Ioo_subset_Icc_self ht)]
  exact (F.cont _ (real_mem_crect (Ioo_subset_Icc_self ht))).mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.2
      (mem_of_superset (rect_mem_upAt ht one_pos) (rect_sub_crect _ _ _ _))))

lemma restrict (F : Flank γ a b f) {a' b' : ℝ} (h1 : a ≤ a') (h2 : a' < b') (h3 : b' ≤ b) :
    Flank γ a' b' f :=
  have hs : crect a' b' 0 1 ⊆ crect a b 0 1 := fun z hz => ⟨h1.trans hz.1, hz.2.1.trans h3, hz.2.2⟩
  ⟨h2, F.cont.mono hs, F.inj.mono hs, fun t ht => F.base t ⟨h1.trans ht.1, ht.2.trans h3⟩⟩

lemma exists_height (F : Flank γ a b f) {W : Set X} (hW : IsOpen W)
    (h : ∀ t ∈ Icc a b, γ t ∈ W) : ∃ k > 0, k ≤ 1 ∧ MapsTo (fun z => f (vsc k z)) (crect a b 0 1) W := by
  -- tube lemma
  obtain ⟨u, v, hu, hv, hIu, h0v, huv⟩ := generalized_tube_lemma (s := Icc a b) (t := {(0 : ℝ)})
    (n := {q : ℝ × ℝ | f (cplx (max a (min b q.1), Growth.cl q.2)) ∈ W})
    isCompact_Icc isCompact_singleton (hW.preimage (F.cont.comp_continuous (f := fun q : ℝ × ℝ =>
      cplx (max a (min b q.1), Growth.cl q.2)) (continuous_cplx.comp (by fun_prop)) fun q =>
        ⟨le_max_left _ _, max_le F.lt.le (min_le_left _ _), Growth.cl_mem _⟩)) (by
      rintro ⟨x, y⟩ ⟨hx, rfl⟩
      change f (cplx (max a (min b x), Growth.cl 0)) ∈ W
      rw [min_eq_right hx.2, max_eq_right hx.1, Growth.cl_eq Growth.mem01]
      exact (F.base x hx).symm ▸ h x hx)
  obtain ⟨ε, hε, hεv⟩ := Metric.mem_nhds_iff.1 (hv.mem_nhds (h0v rfl))
  refine ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _, fun z hz => ?_⟩
  set k := min (ε / 2) 1
  have hk : 0 < k := lt_min (half_pos hε) one_pos
  have hy0 : 0 ≤ k * z.im := mul_nonneg hk.le hz.2.2.1
  have hy1 : k * z.im ≤ k := mul_le_of_le_one_right hk.le hz.2.2.2
  have := huv (show (z.re, k * z.im) ∈ u ×ˢ v from ⟨hIu ⟨hz.1, hz.2.1⟩, hεv (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hy0]
    linarith [min_le_left (ε / 2) 1])⟩)
  change f (cplx (max a (min b z.re), Growth.cl (k * z.im))) ∈ W at this
  rwa [min_eq_right hz.2.1, max_eq_right hz.1,
    Growth.cl_eq ⟨hy0, hy1.trans (min_le_right _ _)⟩] at this

end Flank

lemma vsc_mapsTo {a b k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) :
    MapsTo (vsc k) (crect a b 0 1) (crect a b 0 1) := fun z hz =>
  ⟨hz.1, hz.2.1, mul_nonneg hk.le hz.2.2.1,
    (mul_le_of_le_one_right hk.le hz.2.2.2).trans hk1⟩

lemma vsc_mapsTo' {a b k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) :
    MapsTo (vsc k) (rect a b 0 1) (rect a b 0 1) := fun z hz =>
  ⟨hz.1, hz.2.1, mul_pos hk hz.2.2.1,
    (mul_lt_mul_of_pos_left hz.2.2.2 hk).trans_le (by linarith)⟩

lemma Flank.scale {X : Type} [TopologicalSpace X] {γ : ℝ → X} {a b : ℝ} {f : ℂ → X}
    (F : Flank γ a b f) {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) :
    Flank γ a b fun z => f (vsc k z) :=
  ⟨F.lt, F.cont.comp (continuous_vsc k).continuousOn (vsc_mapsTo hk hk1),
    F.inj.comp ((pemb_vsc hk isOpen_univ).inj.mono (subset_univ _)) (vsc_mapsTo hk hk1),
    fun t ht => by simp only [vsc_real]; exact F.base t ht⟩

lemma map_scale {X : Type} (f : ℂ → X) {k : ℝ} (hk : 0 < k) (t : ℝ) :
    map (fun z => f (vsc k z)) (upAt t) = map f (upAt t) := by
  conv_rhs => rw [← map_vsc hk t, Filter.map_map]
  rfl

lemma PFlank.restrict {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} (F : PFlank γ a b f) {a' b' : ℝ}
    (h1 : a ≤ a') (h2 : a' < b') (h3 : b' ≤ b) : PFlank γ a' b' f :=
  ⟨F.toFlank.restrict h1 h2 h3, F.pos.mono (isOpen_rect _ _ _ _) fun z hz =>
    ⟨h1.trans_lt hz.1, hz.2.1.trans_le h3, hz.2.2⟩⟩

lemma PFlank.scale {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} (F : PFlank γ a b f) {k : ℝ}
    (hk : 0 < k) (hk1 : k ≤ 1) : PFlank γ a b fun z => f (vsc k z) :=
  ⟨F.toFlank.scale hk hk1, (pemb_vsc hk (isOpen_rect _ _ _ _)).comp F.pos (vsc_mapsTo' hk hk1)⟩

/-- Shrink a flank into an open neighborhood of its base. -/
lemma PFlank.shrink {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} (F : PFlank γ a b f) {a' b' : ℝ}
    (h1 : a ≤ a') (h2 : a' < b') (h3 : b' ≤ b) {W : Set ℂ} (hW : IsOpen W)
    (h : ∀ t ∈ Icc a' b', γ t ∈ W) : ∃ f', PFlank γ a' b' f' ∧
      MapsTo f' (crect a' b' 0 1) W ∧ f' '' rect a' b' 0 1 ⊆ f '' rect a b 0 1 ∧
      ∀ t, map f' (upAt t) = map f (upAt t) := by
  have G := F.restrict h1 h2 h3
  obtain ⟨k, hk, hk1, hm⟩ := G.exists_height hW h
  refine ⟨_, G.scale hk hk1, hm, ?_, map_scale f hk⟩
  rintro _ ⟨z, hz, rfl⟩
  have := vsc_mapsTo' hk hk1 hz
  exact ⟨_, ⟨h1.trans_lt this.1, this.2.1.trans_le h3, this.2.2⟩, rfl⟩

/-! ### Comparing a flank with a two-sided chart -/

lemma isPreconnected_halfball (r : ℝ) : IsPreconnected (ball (0 : ℂ) r ∩ upper) :=
  ((convex_ball _ _).inter (convex_halfSpace_gt (f := Complex.im)
    ⟨fun _ _ => rfl, fun _ _ => by simp⟩ 0)).isPreconnected

/-- A map of a half disc into the plane fixing the diameter, sending the interior off the axis
and preserving orientation, induces the filter of the upper half plane. -/
lemma map_eq_of_half {φ : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn φ {z | ‖z‖ ≤ r ∧ 0 ≤ z.im}) (hi : InjOn φ {z | ‖z‖ ≤ r ∧ 0 ≤ z.im})
    (hfix : ∀ z : ℂ, ‖z‖ ≤ r → z.im = 0 → φ z = z)
    (hoff : ∀ z : ℂ, ‖z‖ ≤ r → 0 < z.im → (φ z).im ≠ 0)
    (hpos : PEmb φ (ball 0 r ∩ upper)) : map φ (𝓝[upper] 0) = 𝓝[upper] 0 := by
  set D := ball (0 : ℂ) r ∩ upper
  have hDs : D ⊆ {z | ‖z‖ ≤ r ∧ 0 ≤ z.im} :=
    fun w hw => ⟨(mem_ball_zero_iff.1 hw.1).le, le_of_lt hw.2⟩
  have hDo : IsOpen D := isOpen_ball.inter isOpen_upper
  -- restrict to a smaller radius so that the closed half disc lies in `D`
  obtain ⟨r', hr', hrr⟩ : ∃ r', 0 < r' ∧ r' < r := ⟨r / 2, half_pos hr, half_lt_self hr⟩
  have hsub : {z : ℂ | ‖z‖ ≤ r' ∧ 0 ≤ z.im} ⊆ {z | ‖z‖ ≤ r ∧ 0 ≤ z.im} :=
    fun z hz => ⟨hz.1.trans hrr.le, hz.2⟩
  have hin : ∀ z : ℂ, ‖z‖ ≤ r' → 0 < z.im → z ∈ D := fun z hz h =>
    ⟨mem_ball_zero_iff.2 (hz.trans_lt hrr), h⟩
  have hcov : φ '' D ⊆ upper ∪ {z | z.im < 0} := by
    rintro _ ⟨z, hz, rfl⟩
    exact (lt_or_gt_of_ne (hoff z (hDs hz).1 hz.2)).symm
  have hsplit := ((isPreconnected_halfball r).image _ hpos.cont).subset_or_subset isOpen_upper
    (isOpen_lt Complex.continuous_im continuous_const)
    (disjoint_left.2 fun z (h1 : 0 < z.im) (h2 : z.im < 0) => lt_asymm h1 h2) hcov
  rcases hsplit with hup | hlo
  · have H : HalfEmb φ r' := ⟨hr', hc.mono hsub, hi.mono hsub, fun z hz => hfix z (hz.trans hrr.le),
      fun z hz h => hup ⟨z, hin z hz h, rfl⟩⟩
    refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) fun W hW => ?_
    rotate_left 2
    · obtain ⟨W', hW', hsubW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (mem_map.1 hW)
      exact mem_of_superset (H.image_mem hW') (image_subset_iff.2 hsubW)
    · have h0 : (0 : ℂ) ∈ {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im} := ⟨by simpa using hr.le, le_rfl⟩
      have := (hc 0 h0).tendsto
      rw [hfix 0 h0.1 rfl] at this
      refine this.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr), self_mem_nhdsWithin]
        with z hz hu using hDs ⟨hz, hu⟩
    · filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr), self_mem_nhdsWithin]
        with z hz hu using hup ⟨z, ⟨hz, hu⟩, rfl⟩
  · exfalso
    have H : HalfEmb (fun z => conj (φ z)) r' := ⟨hr',
      Complex.continuous_conj.comp_continuousOn (hc.mono hsub),
      (star_injective.injOn).comp (hi.mono hsub) (mapsTo_univ _ _),
      fun z hz h => by
        rw [hfix z (hz.trans hrr.le) h]; apply Complex.ext <;> simp [h],
      fun z hz h => by
        have : (φ z).im < 0 := hlo ⟨z, hin z hz h, rfl⟩
        simpa using this⟩
    obtain ⟨p, hp, hd⟩ := H.cdeg
    have hpD : p ∈ D := hin p (mem_ball_zero_iff.1 hp.1).le hp.2
    have Cj : CEmb conj univ := ⟨isOpen_univ, Complex.continuous_conj.continuousOn,
      star_injective.injOn⟩
    have K : CEmb (fun z => conj (φ z)) (ball 0 r' ∩ upper) :=
      (hpos.toCEmb.mono (isOpen_ball.inter isOpen_upper) fun z hz =>
        hin z (mem_ball_zero_iff.1 hz.1).le hz.2).comp Cj (mapsTo_univ _ _)
    exact not_cdeg_conj Cj (hpos.toCEmb.deg_of_comp Cj hpD trivial (hpos.deg p hpD) K hd .rfl)

/-- A positive flank along the axis of a positive two-sided chart induces the upper filter. -/
lemma PFlank.map_eq {γ : ℝ → ℂ} {a b a' b' : ℝ} {σ f : ℂ → ℂ}
    (E : PEmb σ (rect a' b' (-1) 1)) (hσ : ∀ t ∈ Ioo a' b', σ t = γ t)
    (F : PFlank γ a b f) {t : ℝ} (ht : t ∈ Ioo a b) (ht' : t ∈ Ioo a' b')
    (hoff : ∀ᶠ z in upAt t, ∀ s ∈ Ioo a' b', f z ≠ γ s) :
    map f (upAt t) = map σ (upAt t) := by
  set U := rect a' b' (-1) 1
  have hU : ∀ s ∈ Ioo a' b', (s : ℂ) ∈ U := fun s hs => ⟨hs.1, hs.2, by simp, by simp⟩
  have himg : σ '' U ∈ 𝓝 (γ t) := hσ t ht' ▸ E.isOpen_image.mem_nhds ⟨_, hU t ht', rfl⟩
  obtain ⟨ε, hε, hsub⟩ := exists_rect_of_mem_upAt (inter_mem hoff
    (inter_mem ((F.tendsto ht).eventually_mem himg) (rect_mem_upAt ht one_pos)))
  obtain ⟨r, hr, r1, r2, r3, r4⟩ : ∃ r, 0 < r ∧ r < ε ∧ r < 1 ∧ r < t - a' ∧ r < b' - t := by
    obtain ⟨m, hm, e1, e2, e3, e4⟩ : ∃ m, 0 < m ∧ m ≤ ε ∧ m ≤ 1 ∧ m ≤ t - a' ∧ m ≤ b' - t :=
      ⟨_, lt_min (lt_min hε one_pos) (lt_min (sub_pos.2 ht'.1) (sub_pos.2 ht'.2)),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    exact ⟨m / 2, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have box : ∀ z : ℂ, ‖z‖ ≤ r → 0 < z.im → (∀ s ∈ Ioo a' b', f (z + t) ≠ γ s) ∧
      f (z + t) ∈ σ '' U ∧ z + t ∈ rect a b 0 1 := fun z hz h => by
    have a1 := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
    have a2 := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
    exact hsub ⟨by simp; linarith, by simp; linarith, by simpa using h, by simp; linarith⟩
  have ax : ∀ z : ℂ, ‖z‖ ≤ r → z.im = 0 → ∃ s ∈ Ioo a' b', z + t = s := fun z hz h => by
    have a1 := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
    exact ⟨z.re + t, ⟨by linarith, by linarith⟩, by apply Complex.ext <;> simp [h]⟩
  -- the closed half disc maps into the closed rectangle
  have hcl : ∀ z : ℂ, ‖z‖ ≤ r → 0 ≤ z.im → z + t ∈ crect a b 0 1 := fun z hz h => by
    have a1 := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
    have a2 := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
    have q1 := (hsub (show (⟨z.re + t, ε / 2⟩ : ℂ) ∈ _ from
      ⟨by simp; linarith, by simp; linarith, half_pos hε, half_lt_self hε⟩)).2.2
    exact ⟨q1.1.le, q1.2.1.le, by simpa using h, by simp; linarith⟩
  have hax : ∀ z : ℂ, ‖z‖ ≤ r → z.im = 0 → f (z + t) = σ (z + t) ∧ z + t ∈ U := fun z hz h => by
    obtain ⟨s, hs, e⟩ := ax z hz h
    have := hcl z hz h.ge
    rw [e] at this ⊢
    exact ⟨(F.base s ⟨this.1, this.2.1⟩).trans (hσ s hs).symm, hU s hs⟩
  have hin : ∀ z : ℂ, ‖z‖ ≤ r → 0 ≤ z.im → f (z + t) ∈ σ '' U := fun z hz h => by
    rcases h.eq_or_lt with h | h
    · exact ⟨_, (hax z hz h.symm).2, (hax z hz h.symm).1.symm⟩
    · exact (box z hz h).2.1
  let φ : ℂ → ℂ := fun z => cinv σ U (f (z + t)) - t
  have hfix : ∀ z : ℂ, ‖z‖ ≤ r → z.im = 0 → φ z = z := fun z hz h => by
    simp only [φ]; rw [(hax z hz h).1, E.cinv_apply (hax z hz h).2, add_sub_cancel_right]
  have hDs : ball (0 : ℂ) r ∩ upper ⊆ {z | ‖z‖ ≤ r ∧ 0 ≤ z.im} :=
    fun w hw => ⟨(mem_ball_zero_iff.1 hw.1).le, le_of_lt hw.2⟩
  have A : PEmb (fun z : ℂ => z + t) (ball 0 r ∩ upper) :=
    (PEmb.affine (isOpen_ball.inter isOpen_upper) t one_ne_zero).congr fun z _ => by simp
  have B : PEmb (fun z : ℂ => z - t) univ :=
    (PEmb.affine isOpen_univ (-t) one_ne_zero).congr fun z _ => by simp [sub_eq_add_neg]
  have P : PEmb φ (ball 0 r ∩ upper) :=
    ((A.comp F.pos fun z hz => (box z (hDs hz).1 hz.2).2.2).comp E.inv
      fun z hz => (box z (hDs hz).1 hz.2).2.1).comp B (mapsTo_univ _ _)
  have hcφ : ContinuousOn φ {z | ‖z‖ ≤ r ∧ 0 ≤ z.im} :=
    have h1 : ContinuousOn (fun z => f (z + t)) {z | ‖z‖ ≤ r ∧ 0 ≤ z.im} :=
      F.cont.comp (continuous_add_const (t : ℂ)).continuousOn fun z hz => hcl z hz.1 hz.2
    have h2 : ContinuousOn (fun z => cinv σ U (f (z + t))) {z | ‖z‖ ≤ r ∧ 0 ≤ z.im} :=
      E.toCEmb.inv.cont.comp h1 fun z hz => hin z hz.1 hz.2
    h2.sub continuousOn_const
  have key := map_eq_of_half (φ := φ) hr hcφ
    (fun z hz w hw e => add_right_cancel (F.inj (hcl z hz.1 hz.2) (hcl w hw.1 hw.2)
      (E.toCEmb.inv.inj (hin z hz.1 hz.2) (hin w hw.1 hw.2) (sub_left_injective e))))
    hfix (fun z hz h e => by
      have hm := CEmb.cinv_mem (box z hz h).2.1
      have e' : (cinv σ U (f (z + t))).im = 0 := by simpa [φ] using e
      refine (box z hz h).1 _ ⟨hm.1, hm.2.1⟩ ?_
      rw [← hσ _ ⟨hm.1, hm.2.1⟩, show ((cinv σ U (f (z + t))).re : ℂ) = cinv σ U (f (z + t)) from
        Complex.ext rfl e'.symm, CEmb.apply_cinv (box z hz h).2.1]) P
  have h0 : upAt 0 = 𝓝[upper] (0 : ℂ) := by simp [upAt]
  have e1 := map_add_upAt 0 t
  rw [zero_add, h0] at e1
  rw [← e1]
  conv_rhs => rw [Filter.map_map, ← key, Filter.map_map]
  rw [Filter.map_map]
  refine Filter.map_congr ?_
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr), self_mem_nhdsWithin] with z hz hu
  simp [φ, CEmb.apply_cinv (box z (hDs ⟨hz, hu⟩).1 hu).2.1]

/-! ### Two-sided charts from two flanks -/

/-- Glue a flank above the arc with a flank along the reversed arc. -/
def glue2 (f f' : ℂ → ℂ) (z : ℂ) : ℂ := if 0 ≤ z.im then f z else f' (-z)

lemma neg_mem_crect {a b : ℝ} {z : ℂ} (hz : z ∈ crect a b (-1) 0) : -z ∈ crect (-b) (-a) 0 1 :=
  ⟨by simpa using hz.2.1, by simpa using hz.1, by simpa using hz.2.2.2, by simp; linarith [hz.2.2.1]⟩

lemma neg_mem_rect {a b : ℝ} {z : ℂ} (hz : z ∈ rect a b (-1) 0) : -z ∈ rect (-b) (-a) 0 1 :=
  ⟨by simpa using hz.2.1, by simpa using hz.1, by simpa using hz.2.2.2, by simp; linarith [hz.2.2.1]⟩

lemma glue2_hi {f f' : ℂ → ℂ} {z : ℂ} (h : 0 ≤ z.im) : glue2 f f' z = f z := if_pos h

lemma PFlank.glue {γ : ℝ → ℂ} {a b : ℝ} {f f' : ℂ → ℂ} (F : PFlank γ a b f)
    (G : PFlank (fun t => γ (-t)) (-b) (-a) f')
    (hd : Disjoint (f '' (crect a b 0 1 \ {z | z.im = 0})) (f' '' (crect (-b) (-a) 0 1 \ {z | z.im = 0}))) :
    PEmb (glue2 f f') (rect a b (-1) 1) := by
  have lo : ∀ z ∈ crect a b (-1) 0, glue2 f f' z = f' (-z) := fun z hz => by
    unfold glue2; split_ifs with h
    · obtain ⟨x, y⟩ := z
      obtain rfl : y = 0 := le_antisymm hz.2.2.2 h
      have := G.base (-x) ⟨by simpa using hz.2.1, by simpa using hz.1⟩
      rw [show -(⟨x, 0⟩ : ℂ) = ((-x : ℝ) : ℂ) by apply Complex.ext <;> simp, this, neg_neg]
      exact F.base x ⟨hz.1, hz.2.1⟩
    · rfl
  have cls : ∀ z ∈ crect a b (-1) 1, z ∈ crect a b 0 1 ∨ z ∈ crect a b (-1) 0 := fun z hz =>
    (le_total 0 z.im).imp (fun h => ⟨hz.1, hz.2.1, h, hz.2.2.2⟩) fun h => ⟨hz.1, hz.2.1, hz.2.2.1, h⟩
  have hc : ContinuousOn (glue2 f f') (crect a b (-1) 1) := by
    rw [show crect a b (-1) 1 = crect a b 0 1 ∪ crect a b (-1) 0 from ext fun z =>
      ⟨cls z, fun h => h.elim (fun h => ⟨h.1, h.2.1, by linarith [h.2.2.1], h.2.2.2⟩)
        fun h => ⟨h.1, h.2.1, h.2.2.1, by linarith [h.2.2.2]⟩⟩]
    exact ContinuousOn.union_of_isClosed (F.cont.congr fun z hz => glue2_hi hz.2.2.1)
      ((G.cont.comp continuousOn_neg fun z hz => neg_mem_crect hz).congr lo)
      (isCompact_crect _ _ _ _).isClosed (isCompact_crect _ _ _ _).isClosed
  have mix : ∀ z ∈ crect a b 0 1, ∀ w ∈ crect a b (-1) 0, glue2 f f' z = glue2 f f' w → z = w := by
    intro z hz w hw e
    rcases hw.2.2.2.eq_or_lt with hw0 | hw0
    · rw [glue2_hi hz.2.2.1, glue2_hi hw0.ge] at e
      exact F.inj hz ⟨hw.1, hw.2.1, hw0.ge, by linarith⟩ e
    rcases hz.2.2.1.eq_or_lt with hz0 | hz0
    · rw [lo w hw, lo z ⟨hz.1, hz.2.1, by linarith, hz0.ge⟩] at e
      exact neg_injective (G.inj (neg_mem_crect ⟨hz.1, hz.2.1, by linarith, hz0.ge⟩)
        (neg_mem_crect hw) e)
    · rw [glue2_hi hz0.le, lo w hw] at e
      exact absurd (show f' (-w) ∈ f' '' (crect (-b) (-a) 0 1 \ {z | z.im = 0}) from
        ⟨-w, ⟨neg_mem_crect hw, show (-w).im ≠ 0 by simpa using hw0.ne⟩, rfl⟩)
        (disjoint_left.1 hd ⟨z, ⟨hz, hz0.ne'⟩, e⟩)
  have hi : InjOn (glue2 f f') (crect a b (-1) 1) := fun z hz w hw e => by
    rcases cls z hz with h1 | h1 <;> rcases cls w hw with h2 | h2
    · rw [glue2_hi h1.2.2.1, glue2_hi h2.2.2.1] at e; exact F.inj h1 h2 e
    · exact mix z h1 w h2 e
    · exact (mix w h2 z h1 e.symm).symm
    · rw [lo z h1, lo w h2] at e
      exact neg_injective (G.inj (neg_mem_crect h1) (neg_mem_crect h2) e)
  have hs := rect_sub_crect a b (-1) 1
  have hp : (⟨(a + b) / 2, 1 / 2⟩ : ℂ) ∈ rect a b 0 1 :=
    ⟨by simp; linarith [F.lt], by simp; linarith [F.lt], by norm_num, by norm_num⟩
  have hp' : (⟨(a + b) / 2, 1 / 2⟩ : ℂ) ∈ rect a b (-1) 1 := ⟨hp.1, hp.2.1, by norm_num, hp.2.2.2⟩
  exact PEmb.of_one ⟨isOpen_rect _ _ _ _, hc.mono hs, hi.mono hs⟩ (isPreconnected_rect _ _ _ _) hp'
    (F.pos.toCEmb.move (F.pos.deg _ hp) (mem_of_superset ((isOpen_rect _ _ _ _).mem_nhds hp)
      fun z hz => glue2_hi hz.2.2.1.le) ((isOpen_rect _ _ _ _).mem_nhds hp'))

lemma map_glue2 (f f' : ℂ → ℂ) (t : ℝ) : map (glue2 f f') (upAt t) = map f (upAt t) :=
  Filter.map_congr (mem_of_superset self_mem_nhdsWithin fun _ h => glue2_hi (le_of_lt h))

end
end Fried.Invariance
