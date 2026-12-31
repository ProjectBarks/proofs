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

public import Fried.NormalForm.Orient
public import Fried.Final.Powers

/-! More criteria for local degree one, and propagation of positivity past the finitely many
points the atlas misses. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Metric Complex
open Fried.Thurston Fried.NormalForm

noncomputable section

variable {g : Plane → Plane} {U : Set Plane} {p : Plane}

lemma cplx_smul' (r : ℝ) (w : Plane) : cplx (r • w) = r * cplx w := by
  apply Complex.ext <;> simp [cplx]

/-- If the displacements of `g` near `p` are never nonpositive multiples of those of a linear
map of positive determinant, `g` has degree one. -/
lemma locDeg_of_near {M : Mat2} (hM : 0 < M.det) (E : LocEmb g U) (hU : U ∈ 𝓝 p)
    (h : ∀ᶠ v in 𝓝 (0 : Plane), v ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • act M v + s • (g (p + v) - g p) ≠ 0) : LocDeg g U p 1 := by
  obtain ⟨a, ha, hd⟩ := (locDeg_act hM hU).shrink (locEmb_act hM.ne' U)
    (W := {q | q - p ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • act M (q - p) + s • (g q - g p) ≠ 0})
    (by
      have : Tendsto (fun q => q - p) (𝓝 p) (𝓝 0) := by
        simpa using (continuous_sub_right p).tendsto p
      filter_upwards [this.eventually h] with q hq
      simpa using hq)
  refine ⟨a, fun z hz => (ha z hz).1, ?_⟩
  have hc : ContinuousOn (fun t => cx g (cplx p + circ a 1 t) - cx g (cplx p)) (Icc 0 1) :=
    ((E.emb fun z hz => (ha z hz).1).isLoop (isLoop_circ a 1)
      fun t _ => (norm_circ a 1 t).le).cont
  have hL : Continuous fun t => cx (act M) (circ a 1 t) :=
    continuous_cplx.comp ((continuous_act M).comp (continuous_ofC.comp (continuous_circ a 1)))
  refine LoopHom.wind ⟨fun st => ((1 - st.1 : ℝ) : ℂ) * cx (act M) (circ a 1 st.2) +
    (st.1 : ℂ) * (cx g (cplx p + circ a 1 st.2) - cx g (cplx p)), ?_, ?_, ?_, ?_, ?_⟩ hd
  · exact ((by fun_prop : Continuous fun st : ℝ × ℝ => ((1 - st.1 : ℝ) : ℂ)).mul
      (hL.comp continuous_snd)).continuousOn.add
      ((continuous_ofReal.comp continuous_fst).continuousOn.mul
        (hc.comp continuousOn_snd fun (st : ℝ × ℝ) (hst : st ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) => hst.2))
  · intro s hs t _
    have h1 : (p + ofC (circ a 1 t)) - p ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1,
        (1 - s) • act M ((p + ofC (circ a 1 t)) - p) + s • (g (p + ofC (circ a 1 t)) - g p) ≠ 0 :=
      (ha _ (circ_mem (cplx p) a 1 t)).2
    rw [add_sub_cancel_left] at h1
    have := cplx_eq_zero.not.2 (h1 (ofC_eq_zero.not.2 (circ_ne a 1 t)) s hs)
    convert this using 1
    simp only [cx, cplx_add, cplx_smul', cplx_sub, ofC_add, ofC_cplx]
  · intro s _; simp only [circ_closed]
  · intro t _
    simp [cx, act_add]
  · intro t _; simp

/-- A triangular map increasing in each coordinate has degree one. -/
lemma locDeg_tri {f : ℝ → ℝ} {h : ℝ → ℝ → ℝ} (E : LocEmb (fun q => (f q.1, h q.1 q.2)) U)
    (hU : U ∈ 𝓝 p)
    (hf : ∀ᶠ x in 𝓝 p.1, x ≠ p.1 → 0 < (x - p.1) * (f x - f p.1))
    (hh : ∀ᶠ y in 𝓝 p.2, y ≠ p.2 → 0 < (y - p.2) * (h p.1 y - h p.1 p.2)) :
    LocDeg (fun q => (f q.1, h q.1 q.2)) U p 1 := by
  refine locDeg_of_near (M := 1) (by simp) E hU ?_
  have key : ∀ u w s : ℝ, 0 < u * w → s ∈ Icc (0 : ℝ) 1 → (1 - s) * u + s * w ≠ 0 := by
    intro u w s huw hs e
    have : 0 < u * ((1 - s) * u + s * w) := by
      rcases hs.1.eq_or_lt with h0 | h0
      · subst h0
        have : u ≠ 0 := by rintro rfl; simp at huw
        nlinarith [mul_self_pos.2 this]
      · nlinarith [mul_pos h0 huw, mul_nonneg (sub_nonneg.2 hs.2) (mul_self_nonneg u)]
    rw [e, mul_zero] at this; exact lt_irrefl _ this
  have t1 : Tendsto (fun v : Plane => p.1 + v.1) (𝓝 0) (𝓝 p.1) := by
    simpa using (show Continuous fun v : Plane => p.1 + v.1 by fun_prop).tendsto 0
  have t2 : Tendsto (fun v : Plane => p.2 + v.2) (𝓝 0) (𝓝 p.2) := by
    simpa using (show Continuous fun v : Plane => p.2 + v.2 by fun_prop).tendsto 0
  filter_upwards [t1.eventually hf, t2.eventually hh] with v h1 h2 hv s hs e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp [act] at e1 e2
  by_cases hx : v.1 = 0
  · have hy : v.2 ≠ 0 := fun hy => hv (Prod.ext hx hy)
    rw [hx, add_zero] at e2
    exact key _ _ s (by simpa using h2 (by simpa using hy)) hs e2
  · exact key _ _ s (by simpa using h1 (by simpa using hx)) hs e1

lemma pos_mul_of_strictMonoOn {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ} (hI : I ∈ 𝓝 x)
    (hf : StrictMonoOn f I) : ∀ᶠ y in 𝓝 x, y ≠ x → 0 < (y - x) * (f y - f x) := by
  filter_upwards [hI] with y hy hne
  rcases hne.lt_or_gt with h | h
  · exact mul_pos_of_neg_of_neg (sub_neg.2 h) (sub_neg.2 (hf hy (mem_of_mem_nhds hI) h))
  · exact mul_pos (sub_pos.2 h) (sub_pos.2 (hf (mem_of_mem_nhds hI) hy h))

/-- The exponential has degree one. -/
lemma locDeg_exp (E : LocEmb (fun q => ofC (cexp (cplx q))) U) (hU : U ∈ 𝓝 p) :
    LocDeg (fun q => ofC (cexp (cplx q))) U p 1 := by
  set c := cexp (cplx p)
  have hc : 0 < normSq c := normSq_pos.2 (exp_ne_zero _)
  rw [normSq_apply] at hc
  refine locDeg_of_near (M := !![c.re, -c.im; c.im, c.re])
    (by rw [Matrix.det_fin_two_of]; linarith) E hU ?_
  have hn : ∀ᶠ v : Plane in 𝓝 0, ‖cplx v‖ < 1 :=
    (continuous_cplx.norm.tendsto 0).eventually (gt_mem_nhds (by simp))
  filter_upwards [hn] with v hv hv0 s hs e
  have hM : cplx (act !![c.re, -c.im; c.im, c.re] v) = c * cplx v := by
    apply Complex.ext <;> simp [act, cplx] <;> ring
  have e' := congrArg cplx e
  simp only [cplx_add, cplx_smul', hM, cplx_sub, cplx_ofC, Complex.exp_add, cplx_zero] at e'
  set w := cplx v
  have hw : 0 < ‖w‖ := norm_pos_iff.2 (cplx_eq_zero.not.2 hv0)
  have e2 : w = -((s : ℂ) * (cexp w - 1 - w)) := by
    apply mul_left_cancel₀ (exp_ne_zero (cplx p))
    push_cast at e'
    linear_combination e'
  have b := norm_exp_sub_one_sub_id_le hv.le
  have : ‖w‖ ≤ ‖w‖ ^ 2 := by
    conv_lhs => rw [e2]
    rw [norm_neg, norm_mul, norm_real, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans b
  nlinarith

/-- An embedding sending some loop of winding one to a loop of winding one has degree one. -/
lemma deg_one_of_wind {f : ℂ → ℂ} {c : ℂ} {a : ℝ} (E : Emb f c a) {γ : ℝ → ℂ} (hw : Wind γ 1)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ Real.exp a)
    (hw' : Wind (fun t => f (c + γ t) - f c) 1) : Deg f c a 1 := by
  obtain ⟨d, hd⟩ := E.exists_deg
  have := (E.wind_map hd hw hb).unique hw'
  rw [one_mul] at this
  exact this ▸ hd

/-! ### Propagation past uncovered points -/

variable {S : Surface} {f : Plane → S}

/-- `x` is covered by the atlas. -/
def Covered (S : Surface) (x : S) : Prop := ∃ e ∈ S.atlas, x ∈ e.source

lemma covered_of_pos (h : S.PositiveAt f U p) : Covered S (f p) := by
  obtain ⟨e, he, hs, -⟩ := h; exact ⟨e, he, hs⟩

lemma finite_uncovered : {x : S | ¬ Covered S x}.Finite :=
  S.atlas_finite_compl.subset fun x hx e he hs => hx ⟨e, he, hs⟩

/-- Around each point there is a punctured ball of covered points. -/
lemma exists_covered_ball (G : Param f U) (hp : p ∈ U) :
    ∃ r > 0, ball p r ⊆ U ∧ ∀ q ∈ ball p r \ {p}, Covered S (f q) := by
  have hfin : (U ∩ f ⁻¹' {x | ¬ Covered S x}).Finite :=
    Finite.of_finite_image (finite_uncovered.subset (by rintro _ ⟨q, hq, rfl⟩; exact hq.2))
      (G.inj.mono inter_subset_left)
  have hN : U ∩ ((U ∩ f ⁻¹' {x | ¬ Covered S x}) \ {p})ᶜ ∈ 𝓝 p :=
    inter_mem (G.isOpen.mem_nhds hp) (hfin.sdiff.isClosed.isOpen_compl.mem_nhds (by simp))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨r, hr, fun q hq => (hsub hq).1, fun q hq => ?_⟩
  by_contra hc
  exact (hsub hq.1).2 ⟨⟨(hsub hq.1).1, hc⟩, hq.2⟩

lemma exists_mem_punctured (p : Plane) {r : ℝ} (hr : 0 < r) : ∃ q ∈ ball p r \ {p}, True := by
  refine ⟨p + (r / 2, 0), ⟨?_, fun e => ?_⟩, trivial⟩
  · have : 0 < r / 2 := by positivity
    rw [mem_ball, dist_eq_norm]; simp [Prod.norm_def, abs_of_pos hr]; linarith
  · have : r / 2 = 0 := by simpa using e
    linarith

/-- Positivity is constant on a punctured ball of covered points. -/
lemma pos_const_ball (G : Param f U) {r : ℝ} (hsub : ball p r ⊆ U)
    (hcov : ∀ q ∈ ball p r \ {p}, Covered S (f q)) {q q' : Plane}
    (hq : q ∈ ball p r \ {p}) (hq' : q' ∈ ball p r \ {p}) (h : S.PositiveAt f U q) :
    S.PositiveAt f U q' :=
  G.propagate (isPreconnected_ball_diff p r) (sdiff_subset.trans hsub) hcov hq h q' hq'

/-- Positivity at a covered point is positivity nearby. -/
lemma pos_iff_near (G : Param f U) (hp : p ∈ U) (hc : Covered S (f p)) :
    ∀ᶠ q in 𝓝 p, S.PositiveAt f U q ↔ S.PositiveAt f U p := by
  by_cases h : S.PositiveAt f U p
  · exact (G.eventually_pos h).mono fun q hq => iff_of_true hq h
  · obtain ⟨e, he, hs⟩ := hc
    exact (G.eventually_not_pos hp he hs h).mono fun q hq => iff_of_false hq h

/-- Positivity propagates over an open preconnected set, past uncovered points. -/
lemma propagate_all (G : Param f U) (hU : IsPreconnected U) (hpos : S.PositiveAt f U p)
    {q : Plane} (hq : q ∈ U) (hc : Covered S (f q)) : S.PositiveAt f U q := by
  let A : Plane → Prop := fun x => ∀ᶠ y in 𝓝[≠] x, S.PositiveAt f U y
  let B : Plane → Prop := fun x => ∀ᶠ y in 𝓝[≠] x, ¬ S.PositiveAt f U y
  have near : ∀ (P : Plane → Prop) (x : Plane) (r : ℝ), 0 < r → (∀ y ∈ ball x r \ {x}, P y) →
      ∀ y ∈ ball x r, ∀ᶠ z in 𝓝[≠] y, P z := by
    intro P x r _ hP y hy
    by_cases e : y = x
    · subst e
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds y ‹0 < r›), self_mem_nhdsWithin]
        with z hz hne using hP z ⟨hz, hne⟩
    · have : ball x r \ {x} ∈ 𝓝 y := (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hy, e⟩
      exact nhdsWithin_le_nhds (mem_of_superset this hP)
  have dich : ∀ x ∈ U, ∃ r > 0, (∀ y ∈ ball x r, A y) ∨ ∀ y ∈ ball x r, B y := by
    intro x hx
    obtain ⟨r, hr, hsub, hcov⟩ := exists_covered_ball G hx
    obtain ⟨y, hy, -⟩ := exists_mem_punctured x hr
    refine ⟨r, hr, ?_⟩
    by_cases h : S.PositiveAt f U y
    · exact .inl (near _ x r hr fun z hz => pos_const_ball G hsub hcov hy hz h)
    · exact .inr (near _ x r hr fun z hz h' => h (pos_const_ball G hsub hcov hz hy h'))
  have oA : IsOpen {x | x ∈ U ∧ A x} := isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨r, hr, h | h⟩ := dich x hx.1
    · exact mem_of_superset (inter_mem (G.isOpen.mem_nhds hx.1) (ball_mem_nhds x hr))
        fun y hy => ⟨hy.1, h y hy.2⟩
    · obtain ⟨y, h1, h2⟩ := (Eventually.and (p := fun y => S.PositiveAt f U y) hx.2 (h x (mem_ball_self hr))).exists
      exact (h2 h1).elim
  have oB : IsOpen {x | x ∈ U ∧ B x} := isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨r, hr, h | h⟩ := dich x hx.1
    · obtain ⟨y, h1, h2⟩ := (Eventually.and (p := fun y => S.PositiveAt f U y) (h x (mem_ball_self hr)) hx.2).exists
      exact (h2 h1).elim
    · exact mem_of_superset (inter_mem (G.isOpen.mem_nhds hx.1) (ball_mem_nhds x hr))
        fun y hy => ⟨hy.1, h y hy.2⟩
  have hp := mem_of_positive hpos
  have hpA : A p := nhdsWithin_le_nhds (G.eventually_pos hpos)
  have hall := hU.subset_left_of_subset_union oA oB
    (disjoint_left.2 fun x h1 h2 => by
      obtain ⟨y, a, b⟩ := (Eventually.and (p := fun y => S.PositiveAt f U y) h1.2 h2.2).exists; exact b a)
    (fun x hx => by
      obtain ⟨r, hr, h | h⟩ := dich x hx
      exacts [.inl ⟨hx, h x (mem_ball_self hr)⟩, .inr ⟨hx, h x (mem_ball_self hr)⟩]) ⟨p, hp, hp, hpA⟩
  obtain ⟨y, h1, h2⟩ := (Eventually.and (p := fun y => S.PositiveAt f U y) (hall hq).2 (nhdsWithin_le_nhds (pos_iff_near G hq hc))).exists
  exact h2.1 h1

/-- Some point of a nonempty open set is covered. -/
lemma exists_covered (G : Param f U) (hp : p ∈ U) : ∃ q ∈ U, Covered S (f q) := by
  obtain ⟨r, hr, hsub, hcov⟩ := exists_covered_ball G hp
  obtain ⟨y, hy, -⟩ := exists_mem_punctured p hr
  exact ⟨y, hsub hy.1, hcov y hy⟩

end
end Fried.Invariance
