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

public import Fried.Invariance.Disc

/-! Local degrees of embeddings of plane domains read in `ℂ`, and embeddings of a half disc
fixing its diameter. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Metric Function
open Fried.Surface (polar continuous_polar norm_polar)
open Fried.Thurston (cplx cx LocEmb LocDeg continuous_cplx continuous_ofC Wind LoopHom Emb Deg
  IsLoop tau)
open TauCeti (filledHull IsJordanCurve)

noncomputable section

/-! ### Embeddings of open plane domains -/

/-- `g` is continuous and injective on the open set `U`. -/
structure CEmb (g : ℂ → ℂ) (U : Set ℂ) : Prop where
  isOpen : IsOpen U
  cont : ContinuousOn g U
  inj : InjOn g U

/-- A map of `ℂ` read in plane coordinates. -/
def pl (g : ℂ → ℂ) (q : Plane) : Plane := ofC (g (cplx q))

lemma cx_pl (g : ℂ → ℂ) : cx (pl g) = g := rfl

/-- The local degree of `g` at `p`. -/
def CDeg (g : ℂ → ℂ) (U : Set ℂ) (p : ℂ) (d : ℤ) : Prop := LocDeg (pl g) (cplx ⁻¹' U) (ofC p) d

/-- The inverse of `g` on `U`. -/
def cinv (g : ℂ → ℂ) (U : Set ℂ) : ℂ → ℂ := invFunOn g U

lemma circ_zero (t : ℝ) : Thurston.circ 0 1 t = polar 1 (1, t) := by
  simp only [Thurston.circ, polar, tau]; push_cast; ring_nf

lemma wind_polar : Wind (fun t => polar 1 (1, t)) 1 :=
  (Thurston.wind_circ 0 1).congr fun t _ => (circ_zero t).symm

/-- A straight-line homotopy avoiding `0` keeps the winding number. -/
lemma wind_of_seg {γ γ' : ℝ → ℂ} {n : ℤ} (hw : Wind γ n) (h : IsLoop γ) (h' : IsLoop γ')
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, γ t + s * (γ' t - γ t) ≠ 0) : Wind γ' n := by
  refine LoopHom.wind ⟨fun st => γ st.2 + (st.1 : ℂ) * (γ' st.2 - γ st.2), ?_,
    fun s h1 t h2 => hs t h2 s h1, fun s _ => by simp only [h.closed, h'.closed],
    fun t _ => by simp, fun t _ => by simp⟩ hw
  have m : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) := fun _ h => h.2
  exact (h.cont.comp continuousOn_snd m).add ((Complex.continuous_ofReal.comp
    continuous_fst).continuousOn.mul ((h'.cont.comp continuousOn_snd m).sub
      (h.cont.comp continuousOn_snd m)))

/-- The winding number of a loop about a point is constant on a preconnected set it misses. -/
lemma wind_move {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1) {W : Set ℂ}
    (hW : IsPreconnected W) (hne : ∀ w ∈ W, ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ w) {n : ℤ} {w : ℂ}
    (hw : w ∈ W) (h : Wind (fun t => γ t - w) n) : ∀ w' ∈ W, Wind (fun t => γ t - w') n := by
  have hK : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hc
  have near : ∀ w ∈ W, ∀ m, Wind (fun t => γ t - w) m →
      ∀ᶠ w' in 𝓝 w, Wind (fun t => γ t - w') m := by
    intro w hw m hm
    have : w ∉ γ '' Icc 0 1 := by rintro ⟨t, ht, e⟩; exact hne w hw t ht e
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl w this
    filter_upwards [ball_mem_nhds w hr] with w' hw'
    refine LoopHom.wind ⟨fun st => γ st.2 - (w + st.1 * (w' - w)), ?_, fun s hs t ht e => ?_,
      fun s _ => by simp only [hcl], fun t _ => by simp, fun t _ => by simp⟩ hm
    · exact (hc.comp continuousOn_snd fun (st : ℝ × ℝ) (h : st ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) =>
        h.2).sub (by fun_prop)
    · refine hsub ?_ ⟨t, ht, sub_eq_zero.1 e⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt (mem_ball_iff_norm.1 hw')
  refine (hW.subset_left_of_subset_union (u := interior {w | Wind (fun t => γ t - w) n})
    (v := interior {w | ∃ m, m ≠ n ∧ Wind (fun t => γ t - w) m}) isOpen_interior isOpen_interior
    (disjoint_left.2 fun w h1 h2 => ?_) (fun w hw => ?_)
    ⟨w, hw, mem_interior_iff_mem_nhds.2 (near w hw n h)⟩).trans interior_subset
  · obtain ⟨m, hm, h2⟩ := interior_subset h2
    exact hm (h2.unique (interior_subset h1))
  · obtain ⟨m, hm⟩ := IsLoop.exists_wind (γ := fun t => γ t - w)
      ⟨hc.sub continuousOn_const, fun t ht => sub_ne_zero.2 (hne w hw t ht), by rw [hcl]⟩
    by_cases e : m = n
    · exact .inl (mem_interior_iff_mem_nhds.2 (near w hw n (e ▸ hm)))
    · exact .inr (mem_interior_iff_mem_nhds.2 ((near w hw m hm).mono fun _ h => ⟨m, e, h⟩))

namespace CEmb
variable {g h : ℂ → ℂ} {U V : Set ℂ} {p : ℂ} {d d' : ℤ}

lemma mono (E : CEmb g U) (hV : IsOpen V) (hs : V ⊆ U) : CEmb g V :=
  ⟨hV, E.cont.mono hs, E.inj.mono hs⟩

lemma isOpen_image (E : CEmb g U) : IsOpen (g '' U) := isOpen_image_cc E.isOpen E.cont E.inj

lemma image_mem (E : CEmb g U) (hp : p ∈ U) {W : Set ℂ} (hW : W ∈ 𝓝 p) : g '' W ∈ 𝓝 (g p) := by
  obtain ⟨O, hO, hOo, hpO⟩ := _root_.mem_nhds_iff.1 (inter_mem hW (E.isOpen.mem_nhds hp))
  exact mem_of_superset (((E.mono hOo (hO.trans inter_subset_right)).isOpen_image).mem_nhds
    (mem_image_of_mem g hpO)) (image_mono (hO.trans inter_subset_left))

lemma cinv_apply (E : CEmb g U) (hp : p ∈ U) : cinv g U (g p) = p := E.inj.leftInvOn_invFunOn hp
lemma cinv_mem {q : ℂ} (hq : q ∈ g '' U) : cinv g U q ∈ U := invFunOn_mem hq
lemma apply_cinv {q : ℂ} (hq : q ∈ g '' U) : g (cinv g U q) = q := invFunOn_eq hq

lemma inv (E : CEmb g U) : CEmb (cinv g U) (g '' U) := by
  refine ⟨E.isOpen_image, ?_, fun x hx y hy e => by rw [← apply_cinv hx, e, apply_cinv hy]⟩
  rintro _ ⟨p, hp, rfl⟩
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, E.cinv_apply hp]
  intro W hW
  rw [mem_map]
  refine mem_of_superset (E.image_mem hp (inter_mem hW (E.isOpen.mem_nhds hp))) ?_
  rintro _ ⟨q, hq, rfl⟩
  change cinv g U (g q) ∈ W
  rw [E.cinv_apply hq.2]; exact hq.1

lemma comp (E : CEmb g U) (F : CEmb h V) (hm : MapsTo g U V) : CEmb (fun z => h (g z)) U :=
  ⟨E.isOpen, F.cont.comp E.cont hm, F.inj.comp E.inj hm⟩

lemma locEmb (E : CEmb g U) : LocEmb (pl g) (cplx ⁻¹' U) :=
  ⟨continuous_ofC.comp_continuousOn (E.cont.comp continuous_cplx.continuousOn fun _ h => h),
    fun _ hx _ hy e => congrArg ofC (E.inj hx hy (congrArg cplx e))⟩

lemma nhds (E : CEmb g U) (hp : p ∈ U) : cplx ⁻¹' U ∈ 𝓝 (ofC p) :=
  (E.isOpen.preimage continuous_cplx).mem_nhds hp

lemma exists_disc (E : CEmb g U) (hp : p ∈ U) {W : Set ℂ} (hW : W ∈ 𝓝 p) :
    ∃ a, closedBall p (Real.exp a) ⊆ U ∩ W ∧ Emb g p a := by
  obtain ⟨a, ha⟩ := Thurston.exists_log_disc (inter_mem (E.isOpen.mem_nhds hp) hW)
  exact ⟨a, ha, E.cont.mono (ha.trans inter_subset_left), E.inj.mono (ha.trans inter_subset_left)⟩

lemma of_deg {a : ℝ} (ha : closedBall p (Real.exp a) ⊆ U) (hd : Deg g p a d) : CDeg g U p d :=
  ⟨a, fun _ hz => ha hz, hd⟩

lemma exists_deg (E : CEmb g U) (hp : p ∈ U) : ∃ d, CDeg g U p d := E.locEmb.exists_deg (E.nhds hp)

lemma shrink (E : CEmb g U) (hd : CDeg g U p d) {W : Set ℂ} (hW : W ∈ 𝓝 p) :
    ∃ a, closedBall p (Real.exp a) ⊆ U ∩ W ∧ Emb g p a ∧ Deg g p a d := by
  obtain ⟨a, ha, hd⟩ := LocDeg.shrink E.locEmb hd (W := cplx ⁻¹' W)
    (continuous_cplx.continuousAt.preimage_mem_nhds hW)
  exact ⟨a, fun z hz => ha z hz, E.locEmb.emb fun z hz => (ha z hz).1, hd⟩

lemma mem_of (E : CEmb g U) (hd : CDeg g U p d) : p ∈ U := by
  obtain ⟨a, ha, -⟩ := E.shrink hd univ_mem
  exact (ha (Thurston.center_mem p a)).1

lemma unique (E : CEmb g U) (hd : CDeg g U p d) (hd' : CDeg g U p d') : d = d' :=
  LocDeg.unique E.locEmb hd hd'

lemma move (E : CEmb g U) (hd : CDeg g U p d) (e : h =ᶠ[𝓝 p] g) (hV : V ∈ 𝓝 p) : CDeg h V p d :=
  NormalForm.deg_move E.locEmb hd ((continuous_cplx.continuousAt (x := ofC p)).eventually e
    |>.mono fun _ h => congrArg ofC h) (continuous_cplx.continuousAt.preimage_mem_nhds hV)

lemma deg_comp (E : CEmb g U) (F : CEmb h V) (hd : CDeg g U p d) (hd' : CDeg h V (g p) d')
    (hp : p ∈ U) {k : ℂ → ℂ} {W : Set ℂ} (e : k =ᶠ[𝓝 p] fun z => h (g z)) (hW : W ∈ 𝓝 p) :
    CDeg k W p (d * d') :=
  NormalForm.deg_comp_move E.locEmb F.locEmb hd hd' (E.nhds hp)
    (((continuous_cplx.continuousAt (x := ofC p)).eventually e).mono fun _ h => congrArg ofC h)
    (continuous_cplx.continuousAt.preimage_mem_nhds hW)

lemma propagate (E : CEmb g U) (hU : IsPreconnected U) (hp : p ∈ U) (hd : CDeg g U p d) :
    ∀ q ∈ U, CDeg g U q d := fun q hq => by
  have : IsPreconnected (cplx ⁻¹' U) := by
    have := hU.image ofC continuous_ofC.continuousOn
    convert this using 1
    ext x; exact ⟨fun h => ⟨_, h, rfl⟩, by rintro ⟨z, hz, rfl⟩; exact hz⟩
  exact LocDeg.propagate E.locEmb (E.isOpen.preimage continuous_cplx) this subset_rfl hp hd _ hq

lemma ident (hU : IsOpen U) : CEmb id U := ⟨hU, continuousOn_id, injOn_id _⟩

lemma deg_id (E : CEmb g U) (hp : p ∈ U) (e : g =ᶠ[𝓝 p] id) : CDeg g U p 1 :=
  (ident E.isOpen).move (Thurston.locDeg_id (E.nhds hp)) e (E.isOpen.mem_nhds hp)

/-- The degree of an inverse multiplies to one. -/
lemma deg_inv (E : CEmb g U) (hp : p ∈ U) (hd : CDeg g U p d) :
    ∃ d', CDeg (cinv g U) (g '' U) (g p) d' ∧ d * d' = 1 := by
  obtain ⟨d', hd'⟩ := E.inv.exists_deg (mem_image_of_mem g hp)
  have hU := E.isOpen.mem_nhds hp
  have e : id =ᶠ[𝓝 p] fun z => cinv g U (g z) :=
    mem_of_superset hU fun z hz => (E.cinv_apply hz).symm
  have I := ident E.isOpen
  exact ⟨d', hd', I.unique (E.deg_comp E.inv hd hd' hp e hU) (I.deg_id hp .rfl)⟩

lemma deg_unit (E : CEmb g U) (hp : p ∈ U) (hd : CDeg g U p d) : d = 1 ∨ d = -1 :=
  let ⟨_, _, h⟩ := E.deg_inv hp hd
  Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h)

lemma deg_inv_one (E : CEmb g U) (hp : p ∈ U) (hd : CDeg g U p 1) :
    CDeg (cinv g U) (g '' U) (g p) 1 := by
  obtain ⟨d', h, e⟩ := E.deg_inv hp hd
  rw [one_mul] at e; exact e ▸ h

/-- If `h ∘ g = k` and `g` has degree one then `h` has the degree of `k`. -/
lemma deg_of_comp (E : CEmb g U) (F : CEmb h V) (hp : p ∈ U) (hq : g p ∈ V) (hd : CDeg g U p 1)
    {k : ℂ → ℂ} {W : Set ℂ} (K : CEmb k W) (hk : CDeg k W p d)
    (e : k =ᶠ[𝓝 p] fun z => h (g z)) : CDeg h V (g p) d := by
  obtain ⟨d', hd'⟩ := F.exists_deg hq
  have := K.unique hk (E.deg_comp F hd hd' hp e (K.isOpen.mem_nhds (K.mem_of hk)))
  rw [one_mul] at this; exact this ▸ hd'

/-- If `h ∘ g = k` and `h` has degree one then `g` has the degree of `k`. -/
lemma deg_of_comp' (E : CEmb g U) (F : CEmb h V) (hp : p ∈ U) (hd' : CDeg h V (g p) 1)
    {k : ℂ → ℂ} {W : Set ℂ} (K : CEmb k W) (hk : CDeg k W p d)
    (e : k =ᶠ[𝓝 p] fun z => h (g z)) : CDeg g U p d := by
  obtain ⟨d', hd⟩ := E.exists_deg hp
  have := K.unique hk (E.deg_comp F hd hd' hp e (K.isOpen.mem_nhds (K.mem_of hk)))
  rw [mul_one] at this; exact this ▸ hd

/-- Degree one from a loop of winding one sent to a loop of winding one. -/
lemma deg_of_wind (E : CEmb g U) {a : ℝ} (ha : closedBall p (Real.exp a) ⊆ U) {γ : ℝ → ℂ}
    (hw : Wind γ 1) (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ Real.exp a)
    (hw' : Wind (fun t => g (p + γ t) - g p) 1) : CDeg g U p 1 :=
  of_deg ha (deg_one_of_wind ⟨E.cont.mono ha, E.inj.mono ha⟩ hw hb hw')

end CEmb

/-! ### Degree of a filled disc -/

lemma emb_disc {g : ℂ → ℂ} (hc : ContinuousOn g (closedBall 0 1)) (hi : InjOn g (closedBall 0 1)) :
    Emb g 0 0 := ⟨by rwa [Real.exp_zero], by rwa [Real.exp_zero]⟩

lemma deg_disc_iff {g : ℂ → ℂ} {γ : ℝ → ℂ} (hb : ∀ t, g (polar 1 (1, t)) = γ t) {d : ℤ} :
    Deg g 0 0 d ↔ Wind (fun t => γ t - g 0) d := by
  simp only [Deg, zero_add, circ_zero, hb]

/-- The degree of an embedded disc at any interior point is the winding of its boundary. -/
lemma cdeg_disc {g : ℂ → ℂ} (hc : ContinuousOn g (closedBall 0 1)) (hi : InjOn g (closedBall 0 1))
    {d : ℤ} (hd : Deg g 0 0 d) {q : ℂ} (hq : ‖q‖ < 1) : CDeg g (ball 0 1) q d := by
  have hq' : 0 < (1 - ‖q‖) / 2 := by linarith
  have hle : ‖q - 0‖ + Real.exp (Real.log ((1 - ‖q‖) / 2)) ≤ Real.exp 0 := by
    rw [Real.exp_log hq', Real.exp_zero, sub_zero]; linarith
  refine CEmb.of_deg (fun z hz => ?_) ((emb_disc hc hi).deg_shift hd hle).2
  rw [Real.exp_log hq', mem_closedBall, dist_eq_norm] at hz
  rw [mem_ball_zero_iff]
  linarith [norm_le_norm_sub_add z q]

lemma wind_disc_base {g : ℂ → ℂ} (hc : ContinuousOn g (closedBall 0 1))
    (hi : InjOn g (closedBall 0 1)) {d : ℤ} (hd : Deg g 0 0 d) {q : ℂ} (hq : ‖q‖ < 1) :
    Wind (fun t => g (polar 1 (1, t)) - g q) d :=
  Wind.congr ((emb_disc hc hi).wind_base hd (by simpa using hq)) fun t _ => by
    rw [zero_add, circ_zero]

/-! ### Half discs -/

/-- The upper half plane. -/
def upper : Set ℂ := {z | 0 < z.im}

lemma isOpen_upper : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im

lemma norm_mk_zero (y : ℝ) : ‖(⟨0, y⟩ : ℂ)‖ = |y| := by
  rw [show (⟨0, y⟩ : ℂ) = (y : ℂ) * Complex.I by apply Complex.ext <;> simp]; simp

/-- An embedding of the closed upper half disc of radius `r` into the closed upper half plane
fixing the diameter. -/
structure HalfEmb (φ : ℂ → ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  cont : ContinuousOn φ {z | ‖z‖ ≤ r ∧ 0 ≤ z.im}
  inj : InjOn φ {z | ‖z‖ ≤ r ∧ 0 ≤ z.im}
  fix : ∀ z : ℂ, ‖z‖ ≤ r → z.im = 0 → φ z = z
  up : ∀ z : ℂ, ‖z‖ ≤ r → 0 < z.im → 0 < (φ z).im

/-- Extension by the identity below the axis. -/
def extLow (φ : ℂ → ℂ) (z : ℂ) : ℂ := if 0 ≤ z.im then φ z else z

lemma ext_hi {φ : ℂ → ℂ} {z : ℂ} (h : 0 ≤ z.im) : extLow φ z = φ z := if_pos h

namespace HalfEmb
variable {φ : ℂ → ℂ} {r : ℝ} (H : HalfEmb φ r)
include H

lemma ext_lo {z : ℂ} (hz : ‖z‖ ≤ r) (h : z.im ≤ 0) : extLow φ z = z := by
  unfold extLow; split_ifs with h'
  · exact H.fix z hz (le_antisymm h h')
  · rfl

lemma ext_cont : ContinuousOn (extLow φ) (closedBall 0 r) := by
  have : closedBall (0 : ℂ) r = {z | ‖z‖ ≤ r ∧ 0 ≤ z.im} ∪ {z | ‖z‖ ≤ r ∧ z.im ≤ 0} := by
    ext z; simp only [mem_closedBall_zero_iff, mem_union, mem_setOf_eq]
    exact ⟨fun h => (le_total 0 z.im).imp (⟨h, ·⟩) (⟨h, ·⟩), fun h => h.elim And.left And.left⟩
  rw [this]
  refine ContinuousOn.union_of_isClosed (H.cont.congr fun z hz => ext_hi hz.2)
    (continuousOn_id.congr fun z hz => H.ext_lo hz.1 hz.2) ?_ ?_
  · exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im)
  · exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le Complex.continuous_im continuous_const)

lemma ext_inj : InjOn (extLow φ) (closedBall 0 r) := by
  intro z hz w hw e
  rw [mem_closedBall_zero_iff] at hz hw
  rcases le_or_gt z.im 0 with h1 | h1 <;> rcases le_or_gt w.im 0 with h2 | h2
  · rwa [H.ext_lo hz h1, H.ext_lo hw h2] at e
  · rw [H.ext_lo hz h1, ext_hi h2.le] at e
    have := H.up w hw h2; rw [← e] at this; linarith
  · rw [H.ext_lo hw h2, ext_hi h1.le] at e
    have := H.up z hz h1; rw [e] at this; linarith
  · rw [ext_hi h1.le, ext_hi h2.le] at e
    exact H.inj ⟨hz, h1.le⟩ ⟨hw, h2.le⟩ e

lemma cemb : CEmb (extLow φ) (ball 0 r) :=
  ⟨isOpen_ball, H.ext_cont.mono ball_subset_closedBall, H.ext_inj.mono ball_subset_closedBall⟩

lemma emb : Emb (extLow φ) 0 (Real.log r) :=
  ⟨by rw [Real.exp_log H.pos]; exact H.ext_cont, by rw [Real.exp_log H.pos]; exact H.ext_inj⟩

/-- The image of the half disc is a relative neighborhood of `0` in the upper half plane. -/
lemma image_mem {W : Set ℂ} (hW : W ∈ 𝓝 (0 : ℂ)) : φ '' (W ∩ upper) ∈ 𝓝[upper] (0 : ℂ) := by
  have h0 : extLow φ 0 = 0 := H.ext_lo (by simpa using H.pos.le) (by simp)
  have := H.cemb.image_mem (mem_ball_self H.pos)
    (inter_mem hW (ball_mem_nhds 0 H.pos))
  rw [h0] at this
  filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with w hw hu
  obtain ⟨z, ⟨hz, hzb⟩, rfl⟩ := hw
  have hzb := (mem_ball_zero_iff.1 hzb).le
  rcases le_or_gt z.im 0 with h | h
  · rw [H.ext_lo hzb h] at hu; exact absurd hu (not_lt.2 h)
  · exact ⟨z, ⟨hz, h⟩, (ext_hi h.le).symm⟩

lemma deg : Deg (extLow φ) 0 (Real.log r) 1 := by
  have hr := H.pos
  set a := Real.log r
  have ha : Real.exp a = r := Real.exp_log hr
  have E := H.emb
  obtain ⟨d, hd⟩ := E.exists_deg
  set q : ℂ := ⟨0, -(r / 2)⟩
  have hqn : ‖q - 0‖ < Real.exp a := by
    rw [ha, sub_zero, norm_mk_zero, abs_neg, abs_of_pos (by linarith)]; linarith
  have hq : q.im < 0 := by change -(r / 2) < 0; linarith
  have hq0 : extLow φ q = q := H.ext_lo (by rw [sub_zero, ha] at hqn; exact hqn.le) hq.le
  have w1 := E.wind_base hd hqn
  rw [hq0] at w1
  have I : Emb id 0 a := ⟨continuousOn_id, injOn_id _⟩
  have w0 := I.wind_base (Thurston.deg_id 0 a) hqn
  have hne : ∀ t, ¬ ‖0 + Thurston.circ a 1 t - 0‖ < Real.exp a := fun t => by
    simp [Thurston.norm_circ]
  have L0 : IsLoop fun t => id (0 + Thurston.circ a 1 t) - id q :=
    ⟨((continuous_const.add (Thurston.continuous_circ a 1)).sub continuous_const).continuousOn,
      fun t _ e => hne t ((sub_eq_zero.1 e : (0 : ℂ) + _ = q) ▸ hqn),
      by simp [Thurston.circ_closed]⟩
  have L1 : IsLoop fun t => extLow φ (0 + Thurston.circ a 1 t) - q :=
    ⟨(E.cont.comp (continuous_const.add (Thurston.continuous_circ a 1)).continuousOn
      fun t _ => Thurston.circ_mem 0 a 1 t).sub continuousOn_const,
     fun t ht e => hne t (E.inj (Thurston.circ_mem 0 a 1 t) (mem_closedBall.2 (by
        rw [dist_eq_norm]; exact hqn.le)) ((sub_eq_zero.1 e).trans hq0.symm) ▸ hqn),
     by simp [Thurston.circ_closed]⟩
  have w2 := wind_of_seg w0 L0 L1 fun t ht s hs e => by
    have hn : ‖Thurston.circ a 1 t‖ ≤ r := ha ▸ (Thurston.norm_circ a 1 t).le
    simp only [id, zero_add] at e
    rcases le_or_gt (Thurston.circ a 1 t).im 0 with h | h
    · rw [H.ext_lo hn h] at e
      exact L0.ne t ht (by simpa using e)
    · rw [ext_hi h.le] at e
      have hu := H.up _ hn h
      have := congrArg Complex.im e
      simp only [Complex.add_im, Complex.sub_im, Complex.im_ofReal_mul, Complex.zero_im] at this
      nlinarith [mul_nonneg hs.1 hu.le, mul_nonneg (sub_nonneg.2 hs.2) h.le]
  exact Wind.unique w1 w2 ▸ hd

/-- An embedding of a half disc fixing its diameter preserves orientation. -/
lemma cdeg : ∃ p ∈ ball (0 : ℂ) r ∩ upper, CDeg φ (ball 0 r ∩ upper) p 1 := by
  have hr := H.pos
  set p : ℂ := ⟨0, r / 2⟩
  have hpn : ‖p‖ = r / 2 := by rw [norm_mk_zero, abs_of_pos (by linarith)]
  have h4 : 0 < r / 4 := by linarith
  have hle : ‖p - 0‖ + Real.exp (Real.log (r / 4)) ≤ Real.exp (Real.log r) := by
    rw [Real.exp_log h4, Real.exp_log hr, sub_zero, hpn]; linarith
  have hd := (H.emb.deg_shift H.deg hle).2
  have hsub : closedBall p (Real.exp (Real.log (r / 4))) ⊆ ball 0 r ∩ upper := by
    intro z hz
    rw [Real.exp_log h4, mem_closedBall, dist_eq_norm] at hz
    have h1 := Complex.abs_im_le_norm (z - p)
    have h2 : (z - p).im = z.im - r / 2 := rfl
    rw [h2, abs_le] at h1
    refine ⟨?_, show 0 < z.im by linarith⟩
    rw [mem_ball_zero_iff]; linarith [norm_le_norm_sub_add z p]
  exact ⟨p, hsub (Thurston.center_mem _ _),
    CEmb.of_deg hsub (hd.congr fun z hz => (ext_hi (le_of_lt (hsub hz).2)).symm)⟩

end HalfEmb
end
end Fried.Invariance
