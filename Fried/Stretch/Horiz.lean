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

public import Fried.Final.Transverse

/-! Horizontal segments in the universal cover. A coarse linear lower bound for the flat
distance between the endpoints of horizontal segments avoiding a finite set gives
`FlatGrowth`. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Stretch

open Set Filter Topology Metric
open Fried.Invariance Fried.Final

noncomputable section

variable {S : Surface} {F : FlatStructure S}

/-- Near `t` within `I`, the path `γ` runs horizontally at unit speed in the chart `c`. -/
def HorizIn (c : Chart S) (I : Set ℝ) (γ : ℝ → Cov S) (t : ℝ) : Prop :=
  pr (γ t) ∈ c.source ∧ ∃ (ε : ℝ) (o : Plane), (ε = 1 ∨ ε = -1) ∧
    ∀ᶠ s in 𝓝[I] t, pr (γ s) ∈ c.source ∧ c (pr (γ s)) = o + (ε * s, 0)

/-- `γ` on `[0, L]` is a horizontal segment of length `L` in the universal cover, through
regular points, parametrized by arc length. -/
structure HSeg (F : FlatStructure S) (L : ℝ) (γ : ℝ → Cov S) : Prop where
  cont : ContinuousOn γ (Icc 0 L)
  loc : ∀ t ∈ Icc 0 L, ∃ c ∈ F.atlas, HorizIn c (Icc 0 L) γ t

lemma sign_mul {ε δ : ℝ} (h : ε = 1 ∨ ε = -1) (h' : δ = 1 ∨ δ = -1) :
    δ * ε = 1 ∨ δ * ε = -1 := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp

lemma signed_stretch {g : Plane → Plane} {l : ℝ} {p : Plane}
    (h : SignedAffineNear g (stretch l) p) :
    ∃ (δ : ℝ) (d : Plane), (δ = 1 ∨ δ = -1) ∧ ∀ᶠ q in 𝓝 p, g q = δ • act (stretch l) q + d := by
  rcases h with ⟨d, hd⟩ | ⟨d, hd⟩
  · exact ⟨1, d, Or.inl rfl, hd.mono fun q hq => by rw [hq, one_smul]⟩
  · exact ⟨-1, d, Or.inr rfl, hd.mono fun q hq => by rw [hq, act_neg, neg_one_smul]⟩

lemma signed_one {g : Plane → Plane} {p : Plane} (h : SignedAffineNear g 1 p) :
    ∃ (δ : ℝ) (d : Plane), (δ = 1 ∨ δ = -1) ∧ ∀ᶠ q in 𝓝 p, g q = δ • q + d := by
  rcases h with ⟨d, hd⟩ | ⟨d, hd⟩
  · exact ⟨1, d, Or.inl rfl, hd.mono fun q hq => by rw [hq, one_smul, act_one]⟩
  · exact ⟨-1, d, Or.inr rfl, hd.mono fun q hq => by rw [hq, act_neg, act_one, neg_one_smul]⟩

/-- Horizontal motion can be read in any flat chart. -/
lemma HorizIn.change {c c' : Chart S} {I : Set ℝ} {γ : ℝ → Cov S} {t : ℝ}
    (h : HorizIn c I γ t) (hγ : ContinuousWithinAt γ I t)
    (hc : c ∈ F.atlas) (hc' : c' ∈ F.atlas) (hs : pr (γ t) ∈ c'.source) : HorizIn c' I γ t := by
  obtain ⟨h0, ε, o, hε, hev⟩ := h
  obtain ⟨δ, d, hδ, hd⟩ := signed_one (FlatStructure.compat hc hc' h0 hs)
  have hct : ContinuousWithinAt (fun s => pr (γ s)) I t :=
    continuous_pr.continuousAt.comp_continuousWithinAt hγ
  refine ⟨hs, δ * ε, δ • o + d, sign_mul hε hδ, ?_⟩
  have hcc : Tendsto (fun s => c (pr (γ s))) (𝓝[I] t) (𝓝 (c (pr (γ t)))) :=
    (c.continuousAt h0).tendsto.comp hct
  filter_upwards [hev, hcc.eventually hd,
    hct.eventually (c'.open_source.mem_nhds hs)] with s ⟨h1, h2⟩ h3 h4
  rw [c.left_inv h1, h2] at h3
  refine ⟨h4, ?_⟩
  rw [h3]; ext <;> simp; ring

lemma HSeg.horizIn {L : ℝ} {γ : ℝ → Cov S} (h : HSeg F L γ) {t : ℝ} (ht : t ∈ Icc 0 L)
    {c : Chart S} (hc : c ∈ F.atlas) (hs : pr (γ t) ∈ c.source) : HorizIn c (Icc 0 L) γ t := by
  obtain ⟨c', hc', h'⟩ := h.loc t ht
  exact h'.change (h.cont t ht) hc' hc hs

lemma HSeg.reg {L : ℝ} {γ : ℝ → Cov S} (h : HSeg F L γ) {t : ℝ} (ht : t ∈ Icc 0 L) :
    pr (γ t) ∉ F.sing := by
  obtain ⟨c, hc, h'⟩ := h.loc t ht
  exact F.atlas_sub c hc h'.1

/-- The image of a horizontal segment under a lift of a stretching map. -/
lemma HSeg.map {L l : ℝ} {γ : ℝ → Cov S} (h : HSeg F L γ) (hl : 0 < l) {f : S ≃ₜ S}
    (hf : F.IsAffine f (stretch l)) {T : Cov S → Cov S} (hT : Continuous T)
    (hTf : ∀ u, pr (T u) = f (pr u)) (hreg : ∀ t ∈ Icc 0 L, f (pr (γ t)) ∉ F.sing) :
    HSeg F (l * L) fun s => T (γ (s / l)) := by
  have hmaps : MapsTo (fun s => s / l) (Icc 0 (l * L)) (Icc 0 L) := fun s hs =>
    ⟨div_nonneg hs.1 hl.le, (div_le_iff₀' hl).2 hs.2⟩
  have hdiv : Continuous fun s : ℝ => s / l := continuous_id.div_const l
  refine ⟨hT.comp_continuousOn (h.cont.comp hdiv.continuousOn hmaps), fun s hs => ?_⟩
  have ht := hmaps hs
  obtain ⟨c, hc, h0, ε, o, hε, hev⟩ := h.loc _ ht
  obtain ⟨c', hc', h1⟩ := F.atlas_cover _ (hreg _ ht)
  obtain ⟨δ, d, hδ, hd⟩ := signed_stretch (hf.affineIn hc hc' h0 h1)
  have htend : Tendsto (fun s => s / l) (𝓝[Icc 0 (l * L)] s) (𝓝[Icc 0 L] (s / l)) :=
    hdiv.continuousWithinAt.tendsto_nhdsWithin hmaps
  have hct : ContinuousWithinAt (fun s => pr (γ s)) (Icc 0 L) (s / l) :=
    continuous_pr.continuousAt.comp_continuousWithinAt (h.cont _ ht)
  refine ⟨c', hc', by simpa [hTf] using h1, δ * ε, δ • act (stretch l) o + d, sign_mul hε hδ, ?_⟩
  have hcc : Tendsto (fun s => c (pr (γ s))) (𝓝[Icc 0 L] (s / l)) (𝓝 (c (pr (γ (s / l))))) :=
    (c.continuousAt h0).tendsto.comp hct
  have hcf : Tendsto (fun s => f (pr (γ s))) (𝓝[Icc 0 L] (s / l)) (𝓝 (f (pr (γ (s / l))))) :=
    f.continuous.continuousAt.tendsto.comp hct
  filter_upwards [htend.eventually hev, htend.eventually (hcc.eventually hd),
    htend.eventually (hcf.eventually (c'.open_source.mem_nhds h1))] with r ⟨a, b⟩ e g
  rw [c.left_inv a, b] at e
  rw [hTf]
  refine ⟨g, ?_⟩
  rw [e]; ext <;> simp; field_simp; ring

/-- A horizontal segment inside a lifted chart. -/
lemma hseg_of_chart {E : Chart (Cov S)} {c : Chart S} (hc : c ∈ F.atlas) (hE : IsLiftOf E c)
    {x y L : ℝ} (hsub : ∀ t ∈ Icc 0 L, (x + t, y) ∈ E.target) :
    HSeg F L fun t => E.symm (x + t, y) := by
  have hcont : ContinuousOn (fun t => E.symm (x + t, y)) (Icc 0 L) :=
    E.continuousOn_symm.comp (by fun_prop) hsub
  refine ⟨hcont, fun t ht => ⟨c, hc, E.map_target (hsub t ht) |> fun h => (hE _ h).1, 1, (x, y),
    Or.inl rfl, ?_⟩⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  have := hE _ (E.map_target (hsub s hs))
  rw [E.right_inv (hsub s hs)] at this
  exact ⟨this.1, by rw [← this.2]; ext <;> simp⟩

lemma exists_reg_pt (F : FlatStructure S) : ∃ x, x ∉ F.sing := by
  obtain ⟨c, hc, p, hp, -⟩ := F.oriented
  exact ⟨_, F.atlas_sub c hc (c.map_target hp)⟩

/-- A horizontal segment all of whose iterates avoid a given finite set and the cone points. -/
lemma exists_good_hseg {f : S ≃ₜ S} {l : ℝ} (hl : 0 < l) (hf : F.IsAffine f (stretch l))
    {T : C(Cov S, Cov S)} (hT : Lifts T f) {K : Set S} (hK : K.Finite) :
    ∃ (L : ℝ) (x y : Cov S), 0 < L ∧ ∀ n : ℕ, ∃ γ, HSeg F (l ^ n * L) γ ∧
      γ 0 = (T : Cov S → Cov S)^[n] x ∧ γ (l ^ n * L) = (T : Cov S → Cov S)^[n] y ∧
      ∀ t ∈ Icc 0 (l ^ n * L), pr (γ t) ∉ K := by
  obtain ⟨x0, hx0⟩ := exists_reg_pt F
  obtain ⟨c, hc, E, r, hr, -, hE, hball⟩ := exists_fball (F := F) (u := above x0) (by
    rwa [show pr (above x0) = x0 from (pr_surj x0).choose_spec])
  set o := E (above x0)
  let B : Set Plane := closedBall o r
  have hpr : ∀ n u, pr ((T : Cov S → Cov S)^[n] u) = hpow f n (pr u) := by
    intro n u
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hT, ih, hpow_succ]
  -- bad heights
  let bad : ℕ → Set ℝ := fun n => Prod.snd '' (B ∩ (fun p => hpow f n (c.symm p)) ⁻¹' (K ∪ F.sing))
  have hbad : ∀ n, (bad n).Finite := fun n => by
    refine Set.Finite.image _ (Set.Finite.of_finite_image (f := fun p => hpow f n (c.symm p))
      ((hK.union F.sing_finite).subset (image_subset_iff.2 fun p hp => hp.2)) ?_)
    exact ((hpow f n).injective.comp_injOn (c.symm.injOn.mono fun p hp => hE.tgt (hball hp.1)))
  have hcount : (⋃ n, bad n).Countable := countable_iUnion fun n => (hbad n).countable
  obtain ⟨y, hy, hyb⟩ := (hcount.dense_compl ℝ).inter_open_nonempty (Ioo (o.2 - r) (o.2 + r))
    isOpen_Ioo (nonempty_Ioo.2 (by linarith))
  have hin : ∀ t ∈ Icc 0 r, (o.1 + t, y) ∈ B := fun t ht => by
    simp only [B, mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le]
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith [hy.1], by linarith [hy.2]⟩
  have hgood : ∀ n, ∀ t ∈ Icc 0 r, hpow f n (pr (E.symm (o.1 + t, y))) ∉ K ∪ F.sing :=
    fun n t ht h => hyb (mem_iUnion.2 ⟨n, _, ⟨hin t ht, by
      rwa [hE.pr_symm (hball (hin t ht))] at h⟩, rfl⟩)
  have hseg := hseg_of_chart hc hE fun t ht => hball (hin t ht)
  refine ⟨r, E.symm (o.1 + 0, y), E.symm (o.1 + r, y), hr, fun n => ?_⟩
  have hln : 0 < l ^ n := pow_pos hl n
  refine ⟨_, hseg.map hln (hf.pow hl.ne' n) (T.continuous.iterate n) (hpr n)
    fun t ht h => hgood n t ht (Or.inr h), by simp, by simp [hln.ne'], fun s hs h => ?_⟩
  have hs' : s / l ^ n ∈ Icc 0 r := ⟨div_nonneg hs.1 hln.le, (div_le_iff₀' hln).2 hs.2⟩
  simp only [hpr] at h
  exact hgood n _ hs' (Or.inl h)

/-- A coarse linear lower bound for horizontal segments avoiding a finite set. -/
def HSegLower (F : FlatStructure S) : Prop :=
  ∃ K : Set S, K.Finite ∧ ∃ (c C : ℝ), 0 < c ∧ ∀ L γ, 0 < L → HSeg F L γ →
    (∀ t ∈ Icc 0 L, pr (γ t) ∉ K) → c * L - C ≤ fd1 F (γ 0) (γ L)

theorem flatGrowth_of_hseg (h : ∀ (S : Surface) (F : FlatStructure S) (f : S ≃ₜ S) (lam : ℝ),
    1 < lam → F.IsAffine f (stretch lam) → HSegLower F) : FlatGrowth := by
  intro S F f lam hl hf T hT
  obtain ⟨K, hK, c, C, hc, hlow⟩ := h S F f lam hl hf
  have hl0 : 0 < lam := by linarith
  obtain ⟨L, x, y, hL, hseg⟩ := exists_good_hseg hl0 hf hT hK
  refine ⟨x, y, c * L, C, mul_pos hc hL, fun n => ?_⟩
  obtain ⟨γ, hγ, h0, h1, hav⟩ := hseg n
  have := hlow _ γ (by positivity) hγ hav
  rw [h0, h1] at this
  linarith

end
end Fried.Stretch
