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

public import Fried.Invariance.Glue
public import Fried.Invariance.Metric
public import Fried.Fields.Holonomy

/-! The developing map of a translation structure on the universal cover. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Invariance

open Set Filter Topology Metric
open Fried.Fields (trans_near const_of_locConst)

noncomputable section

variable {S : Surface} {F : FlatStructure S}

/-! ### Local developments -/

section Local
variable {X : Type} [TopologicalSpace X]

/-- Near `z`, `d` differs from some chart, read through `γ`, by a constant. -/
def DevNear (F : FlatStructure S) (γ : X → S) (d : X → Plane) (z : X) : Prop :=
  ∃ c ∈ F.atlas, γ z ∈ c.source ∧ ∀ᶠ w in 𝓝 z, d w - c (γ w) = d z - c (γ z)

variable {γ : X → S} {d d' : X → Plane} {z : X}

lemma DevNear.of_eq {c : Chart S} (hc : c ∈ F.atlas) (hz : γ z ∈ c.source) (k : Plane)
    (h : ∀ᶠ w in 𝓝 z, d w = c (γ w) + k) : DevNear F γ d z :=
  ⟨c, hc, hz, h.mono fun w hw => by rw [hw, h.self_of_nhds]; simp⟩

lemma DevNear.in_chart (hF : F.IsTranslation) (h : DevNear F γ d z) (hγ : ContinuousAt γ z)
    {c : Chart S} (hc : c ∈ F.atlas) (hz : γ z ∈ c.source) :
    ∀ᶠ w in 𝓝 z, d w - c (γ w) = d z - c (γ z) := by
  obtain ⟨c', hc', hz', h⟩ := h
  filter_upwards [h, hγ.eventually (trans_near hF hc hc' hz hz')] with w h1 h2
  rw [h2] at h1
  exact Fields.ab1 h1

lemma DevNear.sub (hF : F.IsTranslation) (h : DevNear F γ d z) (h' : DevNear F γ d' z)
    (hγ : ContinuousAt γ z) : ∀ᶠ w in 𝓝 z, d w - d' w = d z - d' z := by
  obtain ⟨c, hc, hz, h⟩ := h
  filter_upwards [h, h'.in_chart hF hγ hc hz] with w a b
  rw [Fields.ab2 _ _ (c (γ w)), a, b, ← Fields.ab2]

lemma DevNear.congr (h : DevNear F γ d z) (h' : ∀ᶠ w in 𝓝 z, d' w - d w = d' z - d z) :
    DevNear F γ d' z := by
  obtain ⟨c, hc, hz, h⟩ := h
  refine ⟨c, hc, hz, ?_⟩
  filter_upwards [h, h'] with w a b
  rw [← sub_add_sub_cancel (d' w), a, b, sub_add_sub_cancel]

lemma DevNear.comp {Y : Type} [TopologicalSpace Y] {g : Y → X} {y : Y} (h : DevNear F γ d (g y))
    (hg : ContinuousAt g y) : DevNear F (fun y => γ (g y)) (fun y => d (g y)) y := by
  obtain ⟨c, hc, hz, h⟩ := h
  exact ⟨c, hc, hz, hg.eventually h⟩

lemma DevNear.notMem (h : DevNear F γ d z) : γ z ∉ F.sing := by
  obtain ⟨c, hc, hz, -⟩ := h
  exact F.atlas_sub c hc hz

end Local

/-! ### Cone points of translation structures -/

lemma act_inj' {L : Mat2} (hL : L.det ≠ 0) : Function.Injective (act L) := fun p q h => by
  have := congrArg (act L⁻¹) h
  rwa [← act_mul, ← act_mul, Matrix.nonsing_inv_mul _ (Ne.isUnit hL), act_one, act_one] at this

namespace Cone
variable {s : S} (K : Cone F s)

/-- The developed coordinate in the plane. -/
def g (z : ℂ) : Plane := act K.L (ofC (K.dv z))

lemma exists_g_ne {z : ℂ} {P : ℂ → Prop} (h : ∀ᶠ z' in 𝓝 z, P z') :
    ∃ z', P z' ∧ K.g z' ≠ K.g z := by
  have ht : Tendsto (fun t : ℝ => z + t) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun t : ℝ => z + t := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, h1, h2⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  refine ⟨_, h1, fun e => ?_⟩
  have e' : K.dv (z + t) = K.dv z := congrArg toC (act_inj' K.det.ne' e)
  have := congrArg norm e'
  rw [norm_dv, norm_dv, Real.exp_eq_exp, mul_right_inj' K.q_pos.ne'] at this
  have h2 : 0 < t := h2
  simp at this; linarith

/-- Near `z`, flat coordinates are `ε • g` up to translation. -/
def Sg (ε : ℝ) (z : ℂ) : Prop :=
  ∃ c ∈ F.atlas, K.at' z ∈ c.source ∧
    ∀ᶠ z' in 𝓝 z, c (K.at' z') - ε • K.g z' = c (K.at' z) - ε • K.g z

lemma exists_sg {z : ℂ} (hz : z.re < K.R) : ∃ ε, (ε = 1 ∨ ε = -1) ∧ K.Sg ε z := by
  obtain ⟨c, hc, h1, ε, t, hε, h2⟩ := K.loc' hz
  exact ⟨ε, hε, c, hc, h1, h2.mono fun w hw => by
    unfold g; rw [hw.2, h2.self_of_nhds.2]; simp⟩

lemma Sg.eventually {ε : ℝ} {z : ℂ} (hz : z.re < K.R) (h : K.Sg ε z) :
    ∀ᶠ z' in 𝓝 z, K.Sg ε z' := by
  obtain ⟨c, hc, h1, h2⟩ := h
  filter_upwards [(K.continuousAt_at' hz).eventually (c.open_source.mem_nhds h1),
    h2.eventually_nhds] with w a b
  exact ⟨c, hc, a, b.mono fun _ e => e.trans b.self_of_nhds.symm⟩

lemma Sg.not_neg (hF : F.IsTranslation) {ε : ℝ} (hε : ε ≠ 0) {z : ℂ} (hz : z.re < K.R)
    (h : K.Sg ε z) (h' : K.Sg (-ε) z) : False := by
  obtain ⟨c, hc, h1, h2⟩ := h
  obtain ⟨c', hc', h1', h2'⟩ := h'
  obtain ⟨w, ⟨a, b, e⟩, hne⟩ := K.exists_g_ne
    (h2.and (h2'.and ((K.continuousAt_at' hz).eventually (trans_near hF hc hc' h1 h1'))))
  rw [e] at b
  have : (2 * ε) • (K.g w - K.g z) = 0 := by
    have a' : c (K.at' w) - c (K.at' z) = ε • (K.g w - K.g z) := by
      rw [smul_sub]; exact Fields.ab4 a
    have b' : c (K.at' w) - c (K.at' z) = (-ε) • (K.g w - K.g z) := by
      rw [smul_sub, ← Fields.ab4 b]; abel
    rw [two_mul, add_smul]; nth_rw 1 [← a']; rw [b']; simp
  rcases smul_eq_zero.1 this with h | h
  · exact hε (by simpa using h)
  · exact hne (sub_eq_zero.1 h)

lemma isPreconnected_half : IsPreconnected {z : ℂ | z.re < K.R} :=
  (convex_halfSpace_re_lt K.R).isPreconnected

lemma exists_sg_all (hF : F.IsTranslation) :
    ∃ ε, (ε = 1 ∨ ε = -1) ∧ ∀ z : ℂ, z.re < K.R → K.Sg ε z := by
  let A : ℝ → Set ℂ := fun ε => {z | z.re < K.R ∧ K.Sg ε z}
  have hA : ∀ ε, IsOpen (A ε) := fun ε => isOpen_iff_mem_nhds.2 fun z hz =>
    (Complex.continuous_re.tendsto z |>.eventually (gt_mem_nhds hz.1)).and (Sg.eventually K hz.1 hz.2)
  have hcov : {z : ℂ | z.re < K.R} ⊆ A 1 ∪ A (-1) := fun z hz => by
    obtain ⟨ε, hε | hε, h⟩ := K.exists_sg hz <;> subst hε
    exacts [Or.inl ⟨hz, h⟩, Or.inr ⟨hz, h⟩]
  rcases isPreconnected_iff_subset_of_disjoint.1 K.isPreconnected_half _ _ (hA 1) (hA (-1)) hcov
    (eq_empty_of_forall_notMem fun z hz => Sg.not_neg K hF one_ne_zero hz.1 hz.2.1.2 hz.2.2.2)
    with h | h
  · exact ⟨1, Or.inl rfl, fun z hz => (h hz).2⟩
  · exact ⟨-1, Or.inr rfl, fun z hz => (h hz).2⟩

/-- Cone points of a translation structure have an even number of prongs. -/
lemma even_of_sg (hF : F.IsTranslation) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (h : ∀ z : ℂ, z.re < K.R → K.Sg ε z) : ∃ m : ℕ, m ≠ 0 ∧ K.k = 2 * m := by
  rcases Nat.even_or_odd' K.k with ⟨m, hm | hm⟩
  · exact ⟨m, by rintro rfl; have := K.two_le; omega, hm⟩
  exfalso
  let z : ℂ := (K.R - 1 : ℝ)
  have hz : z.re < K.R := by simp [z]
  let τ : ℂ := 2 * Real.pi * Complex.I
  have hat : ∀ w, K.at' (w + τ) = K.at' w := fun w => by
    simp only [at', τ, Complex.exp_periodic w]
  have hg : ∀ w, K.g (w + τ) = -K.g w := fun w => by
    have : K.dv (w + τ) = -K.dv w := by
      rw [dv_eq, dv_eq, mul_add, Complex.exp_add, hm]
      have : ((2 * m + 1 : ℕ) : ℂ) / 2 * τ = m * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
        simp only [τ]; push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I]; simp
    simp only [g, this]
    rw [show ofC (-K.dv w) = -ofC (K.dv w) from rfl, ← neg_one_smul ℝ, act_smul, neg_one_smul]
  have hz' : (z + τ).re < K.R := by simpa [τ] using hz
  obtain ⟨c, hc, h1, h2⟩ := h _ hz'
  rw [hat] at h1
  have ht : Tendsto (fun w => w + τ) (𝓝 z) (𝓝 (z + τ)) := (continuous_add_const τ).tendsto z
  refine Sg.not_neg K hF (ε := ε) (by rcases hε with rfl | rfl <;> norm_num) hz (h z hz)
    ⟨c, hc, h1, ?_⟩
  filter_upwards [ht.eventually h2] with w hw
  simpa [hat, hg] using hw

lemma dv_of_even {m : ℕ} (hm : K.k = 2 * m) (z : ℂ) : K.dv z = Complex.exp z ^ m := by
  rw [dv_eq, hm, ← Complex.exp_nat_mul]; congr 2; push_cast; ring

end Cone

/-- A local development on an open neighborhood of `x`, containing no other singularity. -/
def LocDev (F : FlatStructure S) (x : S) (U : Set S) (d : S → Plane) : Prop :=
  IsOpen U ∧ x ∈ U ∧ ContinuousOn d U ∧
    ∀ y ∈ U, (y ∈ F.sing → y = x) ∧ (y ∉ F.sing → DevNear F id d y)

lemma exists_locDev (hF : F.IsTranslation) (x : S) : ∃ U d, LocDev F x U d := by
  by_cases hx : x ∈ F.sing
  · obtain ⟨K⟩ := nonempty_cone hx
    obtain ⟨ε, hε, hsg⟩ := K.exists_sg_all hF
    obtain ⟨m, -, hm⟩ := K.even_of_sg hF hε hsg
    let U : Set S := (K.e.source ∩ K.e ⁻¹' {p | ‖toC p‖ < Real.exp K.R}) ∩ (F.sing \ {x})ᶜ
    have hU : IsOpen U := (K.e.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)).inter
      (F.sing_finite.sdiff).isClosed.isOpen_compl
    have hxU : x ∈ U := ⟨⟨K.mem, by simp [K.zero, Real.exp_pos]⟩, by simp⟩
    refine ⟨U, fun y => ε • act K.L (ofC (toC (K.e y) ^ m)), hU, hxU, ?_, fun y hy => ⟨?_, ?_⟩⟩
    · have : Continuous fun p : Plane => ε • act K.L (ofC (toC p ^ m)) :=
        ((continuous_act K.L).comp (continuous_ofC.comp (continuous_toC.pow m))).const_smul ε
      exact this.comp_continuousOn (K.e.continuousOn.mono fun y hy => hy.1.1)
    · exact fun h => by_contra fun hne => hy.2 ⟨h, hne⟩
    · intro hy'
      have h0 : toC (K.e y) ≠ 0 := fun h0 => hy' (by
        rwa [K.e.injOn hy.1.1 K.mem (by rw [K.zero]; exact congrArg ofC h0)])
      set z := Complex.log (toC (K.e y))
      have hz : Complex.exp z = toC (K.e y) := Complex.exp_log h0
      have hzR : z.re < K.R := by
        rw [← Real.exp_lt_exp, ← Complex.norm_exp, hz]; exact hy.1.2
      have hat : K.at' z = y := by rw [Cone.at', hz, ofC_toC, K.e.left_inv hy.1.1]
      obtain ⟨c, hc, h1, h2⟩ := hsg z hzR
      rw [hat] at h1
      refine ⟨c, hc, h1, ?_⟩
      have hT : Tendsto (fun w => toC (K.e w)) (𝓝 y) (𝓝 (Complex.exp z)) := by
        rw [hz]; exact continuous_toC.continuousAt.comp (K.e.continuousAt hy.1.1)
      have key : ∀ w ∈ K.e.source, toC (K.e w) ≠ 0 →
          c (K.at' (blog z (toC (K.e w)))) - ε • K.g (blog z (toC (K.e w))) =
            -(ε • act K.L (ofC (toC (K.e w) ^ m)) - c w) := fun w a b => by
        rw [Cone.g, K.dv_of_even hm, Cone.at', exp_blog z b, ofC_toC, K.e.left_inv a, neg_sub]
      filter_upwards [K.e.open_source.mem_nhds hy.1.1, hT.eventually (eventually_ne_nhds
        (Complex.exp_ne_zero z)), ((tendsto_blog z).comp hT).eventually h2] with w a b e
      simp only [Function.comp] at e
      rw [key w a b, ← blog_exp z, hz, key y hy.1.1 h0] at e
      exact neg_injective e
  · obtain ⟨c, hc, h1⟩ := F.atlas_cover x hx
    exact ⟨c.source, c, c.open_source, h1, c.continuousOn, fun y hy =>
      ⟨fun h => absurd h (F.atlas_sub c hc hy), fun _ => ⟨c, hc, hy, by simp⟩⟩⟩

/-! ### Isolated points -/

/-- Every point of the cover has arbitrarily small neighborhoods that stay preconnected when
the point is removed. -/
lemma exists_punctured (u : Cov S) {N : Set (Cov S)} (hN : N ∈ 𝓝 u) :
    ∃ V ∈ 𝓝 u, V ⊆ N ∧ IsPreconnected (V \ {u}) ∧ (V \ {u}).Nonempty := by
  obtain ⟨c, hc⟩ := S.locallyEuclidean (pr u)
  obtain ⟨E, hE, -⟩ := exists_isLiftOf hc
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (E.open_target.mem_nhds (E.map_source hE)) (chart_tendsto_symm E hE hN))
  have ht : ball (E u) r ⊆ E.target := fun p hp => (hsub hp).1
  have e : E.symm '' ball (E u) r \ {u} = E.symm '' (ball (E u) r \ {E u}) := by
    rw [InjOn.image_sdiff_subset (E.symm.injOn.mono ht) (singleton_subset_iff.2 (mem_ball_self hr)),
      image_singleton, E.left_inv hE]
  refine ⟨E.symm '' ball (E u) r, ?_, ?_, ?_⟩
  · have := E.symm.image_mem_nhds (x := E u) (E.map_source hE) (ball_mem_nhds _ hr)
    rwa [E.left_inv hE] at this
  · rintro _ ⟨p, hp, rfl⟩; exact (hsub hp).2
  rw [e]
  refine ⟨(isPreconnected_ball_diff _ _).image _ (E.continuousOn_symm.mono
    (sdiff_subset.trans ht)), ⟨_, ⟨E u + (r / 2, 0), ⟨?_, ?_⟩, rfl⟩⟩⟩
  · have : 0 < r / 2 := by positivity
    rw [mem_ball, dist_eq_norm]; simp [Prod.norm_def, abs_of_pos hr]; linarith
  · intro e; have : r / 2 = 0 := by simpa using e
    linarith

lemma eventually_notMem {K : Set S} (hK : K.Finite) (u : Cov S) :
    ∀ᶠ v in 𝓝 u, v ≠ u → pr v ∉ K := by
  obtain ⟨e, he, hp⟩ := exists_sheet u
  have : (K \ {pr u})ᶜ ∈ 𝓝 (pr u) := hK.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [(continuous_pr.tendsto u).eventually this, e.open_source.mem_nhds he]
    with v h1 h2 hne hv
  exact h1 ⟨hv, fun h => hne (e.injOn h2 he (by rw [← hp]; exact h))⟩

/-- A continuous function on the cover that is locally constant off the preimage of a finite
set is constant. -/
lemma const_of_cofinite {K : Set S} (hK : K.Finite) {k : Cov S → Plane} (hk : Continuous k)
    (h : ∀ u, pr u ∉ K → ∀ᶠ v in 𝓝 u, k v = k u) (x y : Cov S) : k x = k y := by
  refine forall_of_eventually (fun x y => k x = k y) (fun _ => rfl) (fun _ _ => Eq.symm)
    (fun _ _ _ => Eq.trans) (fun u => ?_) x y
  obtain ⟨V, hV, hsub, hpc, a, ha⟩ := exists_punctured u (eventually_notMem hK u)
  have hconst : ∀ v ∈ V \ {u}, k v = k a := fun v hv =>
    const_of_locConst hpc (fun w hw => nhdsWithin_le_nhds (h w (hsub hw.1 hw.2))) hv ha
  have hu : k u = k a := by
    by_contra hne
    obtain ⟨W, hW, hWsub, -, b, hb⟩ := exists_punctured u (inter_mem hV
      (hk.continuousAt.eventually_ne hne))
    exact (hWsub hb.1).2 (hconst b ⟨(hWsub hb.1).1, hb.2⟩)
  filter_upwards [hV] with v hv
  by_cases e : v = u
  · rw [e]
  · rw [hu, hconst v ⟨hv, e⟩]

/-- A locally constant choice between two options off the preimage of a finite set is
global. -/
lemma choice_of_cofinite {K : Set S} (hK : K.Finite) {P Q : Cov S → Prop}
    (hP : ∀ u, pr u ∉ K → P u → ∀ᶠ v in 𝓝 u, P v)
    (hQ : ∀ u, pr u ∉ K → Q u → ∀ᶠ v in 𝓝 u, Q v)
    (hcov : ∀ u, pr u ∉ K → P u ∨ Q u) (hdis : ∀ u, pr u ∉ K → P u → Q u → False) :
    (∀ u, pr u ∉ K → P u) ∨ ∀ u, pr u ∉ K → Q u := by
  have loc : ∀ u, ∃ V ∈ 𝓝 u, (∀ v ∈ V, pr v ∉ K → P v) ∨ ∀ v ∈ V, pr v ∉ K → Q v := fun u => by
    by_cases hu : pr u ∈ K
    · obtain ⟨V, hV, hsub, hpc, -⟩ := exists_punctured u (eventually_notMem hK u)
      have hr : ∀ v ∈ V \ {u}, pr v ∉ K := fun v hv => hsub hv.1 hv.2
      have hin : ∀ v ∈ V, pr v ∉ K → v ∈ V \ {u} := fun v hv h => ⟨hv, fun e => h (e ▸ hu)⟩
      let O : (Cov S → Prop) → Set (Cov S) := fun R => {v | pr v ∉ K ∧ ∀ᶠ w in 𝓝 v, R w}
      have hO : ∀ R, IsOpen (O R) := fun R => isOpen_iff_mem_nhds.2 fun v hv =>
        (eventually_eventually_nhds.2 hv.2).and
          ((hK.isClosed.isOpen_compl.preimage continuous_pr).mem_nhds hv.1) |>.mono
          fun _ h => ⟨h.2, h.1⟩
      refine ⟨V, hV, ?_⟩
      rcases isPreconnected_iff_subset_of_disjoint.1 hpc _ _ (hO P) (hO Q)
        (fun v hv => (hcov v (hr v hv)).imp (fun h => ⟨hr v hv, hP v (hr v hv) h⟩)
          fun h => ⟨hr v hv, hQ v (hr v hv) h⟩)
        (eq_empty_of_forall_notMem fun v hv =>
          hdis v hv.2.1.1 hv.2.1.2.self_of_nhds hv.2.2.2.self_of_nhds) with h | h
      · exact Or.inl fun v hv h' => (h (hin v hv h')).2.self_of_nhds
      · exact Or.inr fun v hv h' => (h (hin v hv h')).2.self_of_nhds
    · rcases hcov u hu with h | h
      · exact ⟨_, hP u hu h, Or.inl fun _ h _ => h⟩
      · exact ⟨_, hQ u hu h, Or.inr fun _ h _ => h⟩
  have hne : ∀ u, ∀ V ∈ 𝓝 u, ∃ v ∈ V, pr v ∉ K := fun u V hV => by
    obtain ⟨W, -, hsub, -, v, hv⟩ := exists_punctured u (inter_mem hV (eventually_notMem hK u))
    exact ⟨v, (hsub hv.1).1, (hsub hv.1).2 hv.2⟩
  let G : (Cov S → Prop) → Set (Cov S) := fun R => {u | ∀ᶠ v in 𝓝 u, pr v ∉ K → R v}
  have hG : ∀ R, IsOpen (G R) := fun R => isOpen_setOfPred_eventually_nhds
  rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_univ _ _ (hG P) (hG Q)
    (fun u _ => by obtain ⟨V, hV, h⟩ := loc u; exact h.imp (mem_of_superset hV) (mem_of_superset hV))
    (eq_empty_of_forall_notMem fun u hu => by
      obtain ⟨v, hv, h⟩ := hne u _ (hu.2.1.and hu.2.2)
      exact hdis v h (hv.1 h) (hv.2 h)) with h | h
  · exact Or.inl fun u => (h (mem_univ u)).self_of_nhds
  · exact Or.inr fun u => (h (mem_univ u)).self_of_nhds

/-! ### The global development -/

/-- A developing map of `F` on the universal cover. -/
structure IsDev (F : FlatStructure S) (D : Cov S → Plane) : Prop where
  cont : Continuous D
  near : ∀ u, pr u ∉ F.sing → DevNear F pr D u

/-- Local functions that differ by locally constant functions glue on the cover. -/
lemma exists_glue_add (U : Cov S → Set (Cov S)) (hU : ∀ x, IsOpen (U x)) (hm : ∀ x, x ∈ U x)
    (d : Cov S → Cov S → Plane)
    (h : ∀ x y, ∀ z ∈ U x, z ∈ U y → ∀ᶠ w in 𝓝 z, d x w - d y w = d x z - d y z) :
    ∃ D : Cov S → Plane, ∀ x, ∀ᶠ w in 𝓝 x, D w - d x w = D x - d x x := by
  let P : Patches (Cov S) Plane Plane :=
    { U := U, isOpen := hU, mem := hm, s := fun x i w => d x w + i
      idx := fun x z v => v - d x z
      s_idx := fun _ _ _ _ => add_sub_cancel _ _
      inj := fun _ _ _ _ _ => add_left_cancel
      compat := fun x i y j z hx hy e => (h x y z hx hy).mono fun w hw => by
        have : d x w = d x z - d y z + d y w := by rw [← hw]; abel
        have : i = d y z + j - d x z := by rw [← e]; abel
        rw [‹d x w = _›, this]; abel }
  obtain ⟨D, hD⟩ := P.exists_glue 0
  refine ⟨D, fun x => ?_⟩
  obtain ⟨i, hi⟩ := hD x x (hm x)
  exact hi.mono fun w hw => by rw [hw, hi.self_of_nhds]; simp [P]

theorem exists_isDev (hF : F.IsTranslation) : ∃ D, IsDev F D := by
  choose U d hU hx hc hd using exists_locDev hF
  obtain ⟨D, hD⟩ := exists_glue_add (S := S) (fun u => pr ⁻¹' U (pr u))
    (fun u => (hU _).preimage continuous_pr) (fun u => hx _) (fun u w => d (pr u) (pr w))
    fun x y z h1 h2 => by
      by_cases hz : pr z ∈ F.sing
      · rw [← (hd _ _ h1).1 hz, ← (hd _ _ h2).1 hz]; simp
      · exact ((hd _ _ h1).2 hz).sub hF ((hd _ _ h2).2 hz) continuousAt_id
          |> (continuous_pr.tendsto z).eventually
  have heq : ∀ x, ∀ᶠ w in 𝓝 x, D w = d (pr x) (pr w) + (D x - d (pr x) (pr x)) := fun x =>
    (hD x).mono fun w hw => by rw [← hw, add_sub_cancel]
  refine ⟨D, continuous_iff_continuousAt.2 fun x => ?_, fun x hx' =>
    (((hd _ _ (hx (pr x))).2 hx').comp continuous_pr.continuousAt).congr (hD x)⟩
  have : ContinuousAt (fun w => d (pr x) (pr w) + (D x - d (pr x) (pr x))) x :=
    (ContinuousAt.comp (f := pr) ((hc _).continuousAt ((hU _).mem_nhds (hx _)))
      continuous_pr.continuousAt).add continuousAt_const
  exact this.congr ((heq x).mono fun _ e => e.symm)

namespace IsDev
variable {D : Cov S → Plane} (hD : IsDev F D)
include hD

lemma smul (hF : F.IsTranslation) (δ : Deck S) (x y : Cov S) :
    D (δ • x) - D x = D (δ • y) - D y :=
  const_of_cofinite F.sing_finite (k := fun x => D (δ • x) - D x)
    ((hD.cont.comp (continuous_const_smul δ)).sub hD.cont)
    (fun u hu => ((hD.near (δ • u) hu).comp (g := fun w => δ • w)
      (continuous_const_smul δ).continuousAt).sub hF (hD.near u hu) continuous_pr.continuousAt) x y

lemma in_chart (hF : F.IsTranslation) {c : Chart S} (hc : c ∈ F.atlas) {u : Cov S}
    (hu : pr u ∈ c.source) : ∀ᶠ w in 𝓝 u, D w - c (pr w) = D u - c (pr u) :=
  (hD.near u (F.atlas_sub c hc hu)).in_chart hF continuous_pr.continuousAt hc hu

/-- The development is not constant in its first coordinate. -/
lemma exists_ne (hF : F.IsTranslation) : ∃ x y, (D x).1 ≠ (D y).1 := by
  obtain ⟨c, hc, p, hp, -⟩ := F.oriented
  set u := above (c.symm p)
  have hu : pr u ∈ c.source := by rw [pr_above]; exact c.map_target hp
  obtain ⟨E, hE, hL⟩ := exists_isLiftOf hu
  have ht : Tendsto (fun t : ℝ => E u + (t, 0)) (𝓝[>] 0) (𝓝 (E u)) := by
    have : Continuous fun t : ℝ => E u + ((t, 0) : Plane) := by fun_prop
    have h0 : E u + ((0, 0) : Plane) = E u := add_zero _
    simpa [h0] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 := hD.in_chart hF hc hu
  rw [← (hL u hE).2] at h1
  obtain ⟨t, ⟨b, a⟩, ht0⟩ := ((ht.eventually (((chart_tendsto_symm E hE).eventually h1).and
    (E.open_target.mem_nhds (E.map_source hE)))).and self_mem_nhdsWithin).exists
  rw [← (hL _ (E.map_target a)).2, E.right_inv a] at b
  refine ⟨u, E.symm (E u + (t, 0)), fun e => ?_⟩
  have := congrArg Prod.fst b
  simp at this
  have : 0 < t := ht0
  linarith

end IsDev

end
end Fried.Invariance
