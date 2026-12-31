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

public import Fried.Invariance.Lip
public import Fried.Invariance.Cover

/-! Functions on the universal cover that are Lipschitz for a weighted `ℓ¹` norm in the charts
of a flat structure. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Invariance

open Set Filter Topology Metric

noncomputable section

variable {S : Surface}

instance : T2Space (Cov S) := ⟨fun u v huv => by
  by_cases h : pr u = pr v
  · obtain ⟨N, hN, hdisj⟩ := TauCeti.UniversalCover.exists_nhds_smul_disjoint (x₀ := base S) u
    obtain ⟨U, hU, hUo, hu⟩ := mem_nhds_iff.1 hN
    obtain ⟨γ, rfl⟩ := exists_smul h
    refine ⟨U, (γ⁻¹ • ·) ⁻¹' U, hUo, hUo.preimage (by fun_prop), hu, by simpa using hu, ?_⟩
    refine disjoint_left.2 fun w hw hw' => huv ?_
    have : γ = 1 := hdisj γ ⟨w, ⟨γ⁻¹ • w, hU hw', by simp⟩, hU hw⟩
    rw [this, one_smul]
  · obtain ⟨U, V, hU, hV, hu, hv, hd⟩ := t2_separation h
    exact ⟨_, _, hU.preimage continuous_pr, hV.preimage continuous_pr, hu, hv, hd.preimage _⟩⟩

lemma mem01' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
lemma mem11' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

/-! ### Straight segments -/

/-- `γ` on `[0, 1]` is a lift of the straight segment from `a` to `b` in the chart `c`. -/
structure FSeg (F : FlatStructure S) (c : Chart S) (a b : Plane) (γ : ℝ → Cov S) : Prop where
  mem : c ∈ F.atlas
  cont : ContinuousOn γ (Icc 0 1)
  tgt : ∀ t ∈ Icc (0 : ℝ) 1, seg a b t ∈ c.target
  proj : ∀ t ∈ Icc (0 : ℝ) 1, pr (γ t) = c.symm (seg a b t)

namespace FSeg
variable {F : FlatStructure S} {c : Chart S} {a b : Plane} {γ : ℝ → Cov S}

lemma src (h : FSeg F c a b γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : pr (γ t) ∈ c.source := by
  rw [h.proj t ht]; exact c.map_target (h.tgt t ht)

lemma coord (h : FSeg F c a b γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : c (pr (γ t)) = seg a b t := by
  rw [h.proj t ht, c.right_inv (h.tgt t ht)]

lemma contAt (h : FSeg F c a b γ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ContinuousAt γ t :=
  h.cont.continuousAt (Icc_mem_nhds ht.1 ht.2)

lemma lerp_mem {s t r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) 1) : s + r * (t - s) ∈ Icc (0 : ℝ) 1 :=
  Growth.lerp_mem hr hs ht

/-- Restriction to a subinterval. -/
lemma sub (h : FSeg F c a b γ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    FSeg F c (seg a b s) (seg a b t) fun r => γ (s + r * (t - s)) where
  mem := h.mem
  cont := h.cont.comp (by fun_prop) fun r hr => lerp_mem hs ht hr
  tgt r hr := by rw [seg_seg]; exact h.tgt _ (lerp_mem hs ht hr)
  proj r hr := by rw [seg_seg]; exact h.proj _ (lerp_mem hs ht hr)

lemma injOn (h : FSeg F c a b γ) (hab : a ≠ b) :
    InjOn (fun t => pr (γ t)) (Icc 0 1) := fun s hs t ht e => by
  have := congrArg c e
  simp only [h.coord hs, h.coord ht] at this
  have h2 : (s - t) • (b - a) = 0 := by rw [← seg_sub, this, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 hab.symm))

end FSeg

/-- `φ` is continuous and `1`-Lipschitz for `l1 α β` along straight segments. -/
def FLip (F : FlatStructure S) (α β : ℝ) (φ : Cov S → ℝ) : Prop :=
  Continuous φ ∧ ∀ c a b γ, FSeg F c a b γ → |φ (γ 1) - φ (γ 0)| ≤ l1 α β (b - a)

variable {F : FlatStructure S} {α β : ℝ} {φ : Cov S → ℝ}

lemma FLip.sub (hφ : FLip F α β φ) {c : Chart S} {a b : Plane} {γ : ℝ → Cov S}
    (h : FSeg F c a b γ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |φ (γ t) - φ (γ s)| ≤ l1 α β (b - a) * |t - s| := by
  have := hφ.2 _ _ _ _ (h.sub hs ht)
  simpa [l1_seg] using this

lemma FLip.neg (hφ : FLip F α β φ) : FLip F α β fun u => -φ u :=
  ⟨hφ.1.neg, fun c a b γ h => by
    rw [show -φ (γ 1) - -φ (γ 0) = -(φ (γ 1) - φ (γ 0)) by ring, abs_neg]; exact hφ.2 c a b γ h⟩

lemma flip_const (r : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) : FLip F α β fun _ => r :=
  ⟨continuous_const, fun _ _ _ _ _ => by simpa using l1_nonneg hα hβ _⟩

lemma FLip.div (hφ : FLip F α β φ) {μ α' β' : ℝ} (hμ : 0 < μ)
    (h : ∀ v, l1 α β v ≤ μ * l1 α' β' v) : FLip F α' β' fun u => φ u / μ :=
  ⟨hφ.1.div_const _, fun c a b γ hs => by
    rw [← sub_div, abs_div, abs_of_pos hμ, div_le_iff₀' hμ]
    exact (hφ.2 c a b γ hs).trans (h _)⟩

/-- Local-to-global along segments, off a finite set of the surface. -/
lemma FLip.of_seg (hc : Continuous φ) {K : Set S} (hK : K.Finite)
    (h : ∀ c a b γ, FSeg F c a b γ → ∀ t ∈ Ioo (0 : ℝ) 1, pr (γ t) ∉ K →
      ∀ᶠ s in 𝓝 t, |φ (γ s) - φ (γ t)| ≤ l1 α β (b - a) * |s - t|) : FLip F α β φ := by
  refine ⟨hc, fun c a b γ hs => ?_⟩
  by_cases hab : a = b
  · subst hab
    have : γ 1 = γ 0 := isCov.constOn_of_comp isPreconnected_Icc hs.cont
      (fun s hs' t ht => by simp [hs.proj s hs', hs.proj t ht, seg]) mem11' mem01'
    simp [this]
  have hB : (Icc 0 1 ∩ (fun t => pr (γ t)) ⁻¹' K).Finite :=
    Set.Finite.of_finite_image (f := fun t => pr (γ t)) (hK.subset (by
        rintro _ ⟨t, ht, rfl⟩; exact ht.2)) ((hs.injOn hab).mono inter_subset_left)
  simpa using abs_sub_le_of_cofinite (g := fun t => φ (γ t)) zero_le_one
    (hc.comp_continuousOn hs.cont) hB fun t ht htB =>
      h c a b γ hs t ht fun hk => htB ⟨Ioo_subset_Icc_self ht, hk⟩

/-- Near `x`, the `ℓ¹` distances read in two charts agree. -/
lemma l1_compat {c c' : Chart S} (hc : c ∈ F.atlas) (hc' : c' ∈ F.atlas) {x : S}
    (hx : x ∈ c.source) (hx' : x ∈ c'.source) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ z ∈ V, l1 α β (c' z - c' y) = l1 α β (c z - c y) := by
  have lift : ∀ M : Mat2, (∀ v, l1 α β (act M v) = l1 α β v) →
      AffineNear (fun p => c' (c.symm p)) M (c x) →
      ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ z ∈ V, l1 α β (c' z - c' y) = l1 α β (c z - c y) := by
    rintro M hM ⟨d, hd⟩
    refine ⟨{y | y ∈ c.source ∧ c' y = act M (c y) + d}, ?_, fun y hy z hz => ?_⟩
    · filter_upwards [(c.continuousAt hx).eventually hd, c.open_source.mem_nhds hx] with y h1 h2
      exact ⟨h2, by simpa [c.left_inv h2] using h1⟩
    · rw [hy.2, hz.2, add_sub_add_right_eq_sub, ← act_sub, hM]
  rcases F.atlas_compat c hc c' hc' x ⟨hx, hx'⟩ with h | h
  · exact lift 1 (by simp) h
  · exact lift (-1) (by simp) h

/-- `φ` is locally `1`-Lipschitz at `u` in some chart. -/
def FLipAt (F : FlatStructure S) (α β : ℝ) (φ : Cov S → ℝ) (u : Cov S) : Prop :=
  ∃ c ∈ F.atlas, pr u ∈ c.source ∧ ∃ V ∈ 𝓝 u, ∀ v ∈ V, ∀ w ∈ V,
    |φ w - φ v| ≤ l1 α β (c (pr w) - c (pr v))

lemma FLipAt.in_chart {u : Cov S} (h : FLipAt F α β φ u) {c : Chart S} (hc : c ∈ F.atlas)
    (hu : pr u ∈ c.source) :
    ∃ V ∈ 𝓝 u, ∀ v ∈ V, ∀ w ∈ V, |φ w - φ v| ≤ l1 α β (c (pr w) - c (pr v)) := by
  obtain ⟨c', hc', hu', V, hV, h⟩ := h
  obtain ⟨W, hW, hW'⟩ := l1_compat (α := α) (β := β) hc hc' hu hu'
  exact ⟨V ∩ pr ⁻¹' W, inter_mem hV (continuous_pr.tendsto u hW), fun v hv w hw =>
    hW' _ hv.2 _ hw.2 ▸ h v hv.1 w hw.1⟩

lemma FLip.of_at (hc : Continuous φ) {K : Set S} (hK : K.Finite)
    (h : ∀ u, pr u ∉ K → FLipAt F α β φ u) : FLip F α β φ :=
  FLip.of_seg hc hK fun c a b γ hs t ht hK' => by
    have ht' := Ioo_subset_Icc_self ht
    obtain ⟨V, hV, hV'⟩ := (h _ hK').in_chart hs.mem (hs.src ht')
    filter_upwards [(hs.contAt ht).eventually hV, Icc_mem_nhds ht.1 ht.2] with s h1 h2
    have := hV' _ (mem_of_mem_nhds hV) _ h1
    rwa [hs.coord ht', hs.coord h2, l1_seg] at this

/-! ### Lifted charts -/

/-- `E` is a lift of the chart `c` to the cover. -/
def IsLiftOf (E : Chart (Cov S)) (c : Chart S) : Prop :=
  ∀ u ∈ E.source, pr u ∈ c.source ∧ E u = c (pr u)

lemma exists_isLiftOf {c : Chart S} {u : Cov S} (hu : pr u ∈ c.source) :
    ∃ E : Chart (Cov S), u ∈ E.source ∧ IsLiftOf E c := by
  obtain ⟨e, he, hp⟩ := exists_sheet u
  refine ⟨e.trans c, ?_, fun v hv => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, ← hp]; exact ⟨he, hu⟩
  · rw [OpenPartialHomeomorph.trans_source, ← hp] at hv
    exact ⟨hv.2, by rw [OpenPartialHomeomorph.trans_apply, hp]⟩

namespace IsLiftOf
variable {E : Chart (Cov S)} {c : Chart S}

lemma tgt (h : IsLiftOf E c) {p : Plane} (hp : p ∈ E.target) : p ∈ c.target := by
  have := h _ (E.map_target hp)
  rw [E.right_inv hp] at this
  rw [this.2]; exact c.map_source this.1

lemma pr_symm (h : IsLiftOf E c) {p : Plane} (hp : p ∈ E.target) : pr (E.symm p) = c.symm p := by
  have := h _ (E.map_target hp)
  rw [E.right_inv hp] at this
  conv_rhs => rw [this.2, c.left_inv this.1]

lemma fseg (h : IsLiftOf E c) (hc : c ∈ F.atlas) {a b : Plane}
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, seg a b t ∈ E.target) :
    FSeg F c a b fun t => E.symm (seg a b t) :=
  ⟨hc, E.continuousOn_symm.comp (continuous_seg a b).continuousOn hs,
    fun t ht => h.tgt (hs t ht), fun t ht => h.pr_symm (hs t ht)⟩

end IsLiftOf

/-- A ball in a lifted flat chart around a regular point. -/
lemma exists_fball {u : Cov S} (hu : pr u ∉ F.sing) :
    ∃ c ∈ F.atlas, ∃ E : Chart (Cov S), ∃ r > 0, u ∈ E.source ∧ IsLiftOf E c ∧
      closedBall (E u) r ⊆ E.target := by
  obtain ⟨c, hc, hcu⟩ := F.atlas_cover _ hu
  obtain ⟨E, hE, h⟩ := exists_isLiftOf hcu
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1
    (E.open_target.mem_nhds (E.map_source hE))
  exact ⟨c, hc, E, r, hr, hE, h, hsub⟩

lemma FLip.onBall (hφ : FLip F α β φ) {E : Chart (Cov S)} {c : Chart S} (h : IsLiftOf E c)
    (hc : c ∈ F.atlas) {o a b : Plane} {r : ℝ} (hr : ball o r ⊆ E.target) (ha : a ∈ ball o r)
    (hb : b ∈ ball o r) : |φ (E.symm b) - φ (E.symm a)| ≤ l1 α β (b - a) := by
  simpa using hφ.2 _ _ _ _ (h.fseg hc fun t ht => hr (seg_mem_ball ha hb ht))

/-! ### Pullback by affine maps -/

lemma l1_stretch {l : ℝ} (hl : 0 < l) (v : Plane) :
    l1 α β (act (stretch l) v) = l1 (l * α) (l⁻¹ * β) v := by
  simp only [l1, act_stretch, abs_mul, abs_of_pos hl, abs_inv]; ring

lemma seg_act (N : Mat2) (d a b : Plane) (q : ℝ) :
    seg (act N a + d) (act N b + d) q = act N (seg a b q) + d := by
  unfold seg
  rw [add_sub_add_right_eq_sub, ← act_sub, ← act_smul, act_add]; abel

/-- Pulling back by a lift of an affine map. -/
lemma FLip.pull {f : S ≃ₜ S} {M : Mat2} (hf : F.IsAffine f M) {T : C(Cov S, Cov S)}
    (hT : Lifts T f) {α' β' μ : ℝ} (hμ : 0 < μ) (hM : ∀ v, l1 α β (act M v) ≤ μ * l1 α' β' v)
    (hφ : FLip F α β φ) : FLip F α' β' fun u => φ (T u) / μ := by
  refine FLip.of_seg ((hφ.1.comp T.continuous).div_const _)
    (F.sing_finite.preimage f.injective.injOn) fun c a b γ hs t ht hK => ?_
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨c', hc', h2⟩ := F.atlas_cover _ hK
  have h1 := hs.src ht'
  have key : ∀ N : Mat2, (∀ v, l1 α β (act N v) = l1 α β (act M v)) →
      AffineNear (fun p => c' (f (c.symm p))) N (c (pr (γ t))) →
      ∀ᶠ s in 𝓝 t, |φ (T (γ s)) / μ - φ (T (γ t)) / μ| ≤ l1 α' β' (b - a) * |s - t| := by
    rintro N hN ⟨d, hd⟩
    rw [hs.coord ht'] at hd
    have hft : pr (T (γ t)) = f (pr (γ t)) := hT _
    obtain ⟨E, hE, hL⟩ := exists_isLiftOf (u := T (γ t)) (hft ▸ h2)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (E.open_target.mem_nhds (E.map_source hE))
    have hTc : ContinuousAt (fun s => T (γ s)) t := T.continuous.continuousAt.comp (hs.contAt ht)
    have hEc : ContinuousAt (fun s => E (T (γ s))) t := ContinuousAt.comp (f := fun s => T (γ s)) (E.continuousAt hE) hTc
    have hev : ∀ᶠ s in 𝓝 t, s ∈ Icc (0 : ℝ) 1 ∧ T (γ s) ∈ E.source ∧ E (T (γ s)) ∈ ball (E (T (γ t))) r ∧
        E (T (γ s)) = act N (seg a b s) + d := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2, hTc.eventually (E.open_source.mem_nhds hE),
        hEc.eventually (ball_mem_nhds _ hr), (continuous_seg a b).tendsto t |>.eventually hd]
        with s h3 h4 h5 h6
      exact ⟨h3, h4, h5, by rw [(hL _ h4).2, hT, hs.proj s h3, h6]⟩
    obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hev
    filter_upwards [ball_mem_nhds t hδ] with s hsδ
    have hsub : ∀ q ∈ Icc (0 : ℝ) 1, dist (t + q * (s - t)) t < δ := fun q hq => by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg hq.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hq.2).trans_lt hsδ
    have hA : ∀ q ∈ Icc (0 : ℝ) 1, seg (E (T (γ t))) (E (T (γ s))) q = E (T (γ (t + q * (s - t)))) :=
      fun q hq => by
        rw [(hδs (hsub q hq)).2.2.2, hev.self_of_nhds.2.2.2, (hδs hsδ).2.2.2,
          seg_act]
        rw [seg_seg]
    have hseg : FSeg F c' (E (T (γ t))) (E (T (γ s))) fun q => T (γ (t + q * (s - t))) := by
      have hmem : ∀ q ∈ Icc (0 : ℝ) 1, seg (E (T (γ t))) (E (T (γ s))) q ∈ E.target :=
        fun q hq => hball (seg_mem_ball (mem_ball_self hr) (hδs hsδ).2.2.1 hq)
      refine ⟨hc', T.continuous.comp_continuousOn (hs.cont.comp (by fun_prop)
        fun q hq => (hδs (hsub q hq)).1), fun q hq => hL.tgt (hmem q hq), fun q hq => ?_⟩
      rw [← hL.pr_symm (hmem q hq), hA q hq, E.left_inv (hδs (hsub q hq)).2.1]
    have := hφ.2 _ _ _ _ hseg
    simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at this
    rw [(hδs hsδ).2.2.2, hev.self_of_nhds.2.2.2, add_sub_add_right_eq_sub, ← act_sub, hN] at this
    rw [← sub_div, abs_div, abs_of_pos hμ, div_le_iff₀' hμ, ← l1_seg]
    exact this.trans (hM _)
  rcases hf.affineIn hs.mem hc' h1 h2 with h | h
  · exact key M (fun _ => rfl) h
  · exact key (-M) (by simp) h

end
end Fried.Invariance
