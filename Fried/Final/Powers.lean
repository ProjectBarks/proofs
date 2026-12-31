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

public import Fried.Final.Basic

/-! Composites and powers of affine automorphisms. -/

@[expose] public section

namespace Fried

open Set Filter Topology Metric

theorem AffineNear.comp {g h : Plane → Plane} {M N : Mat2} {p : Plane}
    (hg : AffineNear g M (h p)) (hh : AffineNear h N p) :
    AffineNear (fun q => g (h q)) (M * N) p := by
  obtain ⟨c, hc⟩ := hg
  obtain ⟨d, hd⟩ := hh
  have ht : Tendsto h (𝓝 p) (𝓝 (h p)) := by
    have : Tendsto (fun q => act N q + d) (𝓝 p) (𝓝 (act N p + d)) :=
      ((continuous_act N).add continuous_const).tendsto p
    rw [hd.self_of_nhds]
    exact this.congr' (hd.mono fun _ e => e.symm)
  refine ⟨act M d + c, ?_⟩
  filter_upwards [hd, ht.eventually hc] with q h1 h2
  rw [h2, h1, act_add, act_mul, add_assoc]

theorem AffineNear.congr {g h : Plane → Plane} {M : Mat2} {p : Plane} (hg : AffineNear g M p)
    (e : ∀ᶠ q in 𝓝 p, h q = g q) : AffineNear h M p := by
  obtain ⟨c, hc⟩ := hg
  exact ⟨c, (e.and hc).mono fun _ h => h.1.trans h.2⟩

/-- Near `p`, `g` is `±M + c`. -/
def SignedAffineNear (g : Plane → Plane) (M : Mat2) (p : Plane) : Prop :=
  AffineNear g M p ∨ AffineNear g (-M) p

theorem SignedAffineNear.comp {g h : Plane → Plane} {M N : Mat2} {p : Plane}
    (hg : SignedAffineNear g M (h p)) (hh : SignedAffineNear h N p) :
    SignedAffineNear (fun q => g (h q)) (M * N) p := by
  rcases hg with hg | hg <;> rcases hh with hh | hh
  · exact Or.inl (hg.comp hh)
  · exact Or.inr (by simpa using hg.comp hh)
  · exact Or.inr (by simpa using hg.comp hh)
  · exact Or.inl (by simpa using hg.comp hh)

theorem SignedAffineNear.congr {g h : Plane → Plane} {M : Mat2} {p : Plane}
    (hg : SignedAffineNear g M p) (e : ∀ᶠ q in 𝓝 p, h q = g q) : SignedAffineNear h M p :=
  hg.imp (·.congr e) (·.congr e)

theorem AffineNear.eventually {g : Plane → Plane} {M : Mat2} {p : Plane} (h : AffineNear g M p) :
    ∀ᶠ q in 𝓝 p, AffineNear g M q := by
  obtain ⟨c, hc⟩ := h
  exact hc.eventually_nhds.mono fun _ h => ⟨c, h⟩

theorem AffineNear.unique {g : Plane → Plane} {M N : Mat2} {p : Plane} (h : AffineNear g M p)
    (h' : AffineNear g N p) (v : Plane) : act M v = act N v := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := h'
  have e0 : act M p + c = act N p + d := hc.self_of_nhds.symm.trans hd.self_of_nhds
  have ht : Tendsto (fun t : ℝ => p + t • v) (𝓝[>] 0) (𝓝 p) := by
    have : Continuous fun t : ℝ => p + t • v := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨h1, h2⟩, ht0⟩ := ((ht.eventually (hc.and hd)).and self_mem_nhdsWithin).exists
  have e1 := h1.symm.trans h2
  rw [act_add, act_add, act_smul, act_smul, add_right_comm, e0, add_right_comm (act N p)] at e1
  exact smul_right_injective Plane (ne_of_gt ht0) (add_left_cancel (add_right_cancel e1))

theorem not_affineNear_both {g : Plane → Plane} {M : Mat2} {p : Plane} (hM : act M (1, 0) ≠ 0)
    (h : AffineNear g M p) (h' : AffineNear g (-M) p) : False := by
  have := h.unique h' (1, 0)
  rw [act_neg] at this
  apply hM
  have h2 : (2 : ℝ) • act M (1, 0) = 0 := by rw [two_smul]; nth_rw 2 [this]; simp
  simpa using h2

/-- A locally constant function on a preconnected set is constant. -/
theorem eq_of_locally_const {U : Set Plane} (hU : IsPreconnected U) {k : Plane → Plane}
    (hk : ∀ q ∈ U, ∀ᶠ r in 𝓝 q, k r = k q) {a b : Plane} (ha : a ∈ U) (hb : b ∈ U) :
    k a = k b := by
  have := isPreconnected_iff_preconnectedSpace.1 hU
  have hl : IsLocallyConstant fun q : U => k q := fun s => isOpen_iff_mem_nhds.2 fun q hq => by
    have := (continuous_subtype_val.tendsto q).eventually (hk q q.2)
    exact this.mono fun r hr => by
      change k r ∈ s; rw [hr]; exact hq
  exact hl.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩

theorem isPreconnected_ball_diff (p : Plane) (r : ℝ) : IsPreconnected (ball p r \ {p}) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr, empty_sdiff]; exact isPreconnected_empty
  have hrank : 1 < Module.rank ℝ Plane := by
    rw [← Module.finrank_eq_rank, Module.finrank_prod]; simp
  have hS := (isConnected_sphere hrank (0 : Plane) zero_le_one).isPreconnected
  have := (hS.prod (isPreconnected_Ioo (a := (0 : ℝ)) (b := r))).image
    (fun z : Plane × ℝ => p + z.2 • z.1) (by fun_prop)
  convert this using 1
  ext q
  constructor
  · rintro ⟨hq, hne⟩
    have hpos : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    refine ⟨(‖q - p‖⁻¹ • (q - p), ‖q - p‖), ⟨?_, hpos, by simpa [dist_eq_norm] using hq⟩, ?_⟩
    · simp [norm_smul, hpos.ne']
    · simp [smul_smul, hpos.ne']
  · rintro ⟨⟨v, t⟩, ⟨hv, ht0, ht1⟩, rfl⟩
    have hv : ‖v‖ = 1 := by simpa using hv
    have : ‖t • v‖ = t := by rw [norm_smul, hv, mul_one, Real.norm_of_nonneg ht0.le]
    refine ⟨by simpa [dist_eq_norm, this] using ht1, fun e => ?_⟩
    have e : t • v = 0 := by simpa using e
    rw [e, norm_zero] at this
    exact ht0.ne this

theorem affineNear_of_punctured {g : Plane → Plane} {M : Mat2} {p : Plane} {r : ℝ} (hr : 0 < r)
    (hg : ContinuousAt g p) (h : ∀ q ∈ ball p r \ {p}, AffineNear g M q) : AffineNear g M p := by
  let k : Plane → Plane := fun q => g q - act M q
  have hk : ∀ q ∈ ball p r \ {p}, ∀ᶠ s in 𝓝 q, k s = k q := fun q hq => by
    obtain ⟨c, hc⟩ := h q hq
    have := hc.self_of_nhds
    exact hc.mono fun s hs => by simp [k, hs, this]
  let a : Plane := p + (r / 2, 0)
  have ha : a ∈ ball p r \ {p} := by
    have : 0 < r / 2 := by positivity
    refine ⟨?_, fun e => ?_⟩
    · rw [mem_ball, dist_eq_norm]; simp [a, Prod.norm_def, abs_of_pos hr]; linarith
    · have : r / 2 = 0 := by simpa [a] using e
      linarith
  have hconst : ∀ q ∈ ball p r \ {p}, k q = k a := fun q hq =>
    eq_of_locally_const (isPreconnected_ball_diff p r) hk hq ha
  have hkp : k p = k a := by
    have hc : ContinuousAt k p := hg.sub (continuous_act M).continuousAt
    have : (𝓝[≠] p).NeBot := by infer_instance
    refine tendsto_nhds_unique (l := 𝓝[≠] p) (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds p hr), self_mem_nhdsWithin] with q h1 h2
    exact (hconst q ⟨h1, h2⟩).symm
  refine ⟨k a, ?_⟩
  filter_upwards [ball_mem_nhds p hr] with q hq
  have : k q = k a := by
    by_cases e : q = p
    · rw [e, hkp]
    · exact hconst q ⟨hq, e⟩
  rw [← this]; simp [k]

/-- An isolated singularity of a map that is locally `±M` is removable. -/
theorem signedAffineNear_of_punctured {g : Plane → Plane} {M : Mat2} {p : Plane}
    (hM : act M (1, 0) ≠ 0) (hg : ContinuousAt g p)
    (h : ∀ᶠ q in 𝓝[≠] p, SignedAffineNear g M q) : SignedAffineNear g M p := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h
  have hsub : ∀ q ∈ ball p r \ {p}, SignedAffineNear g M q := fun q hq => hsub hq
  have o1 : IsOpen {q | AffineNear g M q} := isOpen_iff_mem_nhds.2 fun _ h => AffineNear.eventually h
  have o2 : IsOpen {q | AffineNear g (-M) q} :=
    isOpen_iff_mem_nhds.2 fun _ h => AffineNear.eventually h
  rcases (isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_ball_diff p r)) _ _ o1 o2 hsub
    (eq_empty_of_forall_notMem fun q hq => not_affineNear_both hM hq.2.1 hq.2.2) with h1 | h1
  · exact Or.inl (affineNear_of_punctured hr hg h1)
  · exact Or.inr (affineNear_of_punctured hr hg h1)

section Charts
variable {X : Type} [TopologicalSpace X]

theorem chart_tendsto_symm (c : Chart X) {x : X} (hx : x ∈ c.source) :
    Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
  have := c.continuousAt_symm (c.map_source hx)
  rwa [ContinuousAt, c.left_inv hx] at this

end Charts

namespace FlatStructure
variable {S : Surface} (F : FlatStructure S)

/-- `f` is `±M` near `x` in the charts `c`, `c'`. -/
def AffineIn (f : S → S) (M : Mat2) (c c' : Chart S) (x : S) : Prop :=
  SignedAffineNear (fun p => c' (f (c.symm p))) M (c x)

variable {F}

theorem compat {c c' : Chart S} (hc : c ∈ F.atlas) (hc' : c' ∈ F.atlas) {x : S}
    (hx : x ∈ c.source) (hx' : x ∈ c'.source) :
    SignedAffineNear (fun p => c' (c.symm p)) 1 (c x) := F.atlas_compat c hc c' hc' x ⟨hx, hx'⟩

/-- Change of charts. -/
theorem AffineIn.change {f : S → S} (hf : Continuous f) {M : Mat2} {c c' d d' : Chart S} {x : S}
    (hc : c ∈ F.atlas) (hc' : c' ∈ F.atlas) (hd : d ∈ F.atlas) (hd' : d' ∈ F.atlas)
    (h1 : x ∈ c.source) (h2 : f x ∈ c'.source) (h3 : x ∈ d.source) (h4 : f x ∈ d'.source)
    (h : AffineIn f M c c' x) : AffineIn f M d d' x := by
  have a := compat hd hc h3 h1
  have b := compat hc' hd' h2 h4
  have h' : SignedAffineNear (fun p => c' (f (c.symm p))) M (c (d.symm (d x))) := by
    rwa [d.left_inv h3]
  have ab := SignedAffineNear.comp (g := fun p => c' (f (c.symm p))) h' a
  have b' : SignedAffineNear (fun p => d' (c'.symm p)) 1 (c' (f (c.symm (c (d.symm (d x)))))) := by
    rwa [d.left_inv h3, c.left_inv h1]
  have abc := SignedAffineNear.comp (g := fun p => d' (c'.symm p))
    (h := fun p => c' (f (c.symm (c (d.symm p))))) b' ab
  rw [one_mul, mul_one] at abc
  refine abc.congr ?_
  have t := chart_tendsto_symm d h3
  filter_upwards [t.eventually (c.open_source.mem_nhds h1),
    ((hf.tendsto x).comp t).eventually (c'.open_source.mem_nhds h2)] with q e1 e2
  simp only [Function.comp] at e2
  rw [c.left_inv e1, c'.left_inv e2]

theorem IsAffine.affineIn {f : S ≃ₜ S} {M : Mat2} (h : F.IsAffine f M) {d d' : Chart S} {x : S}
    (hd : d ∈ F.atlas) (hd' : d' ∈ F.atlas) (h3 : x ∈ d.source) (h4 : f x ∈ d'.source) :
    AffineIn f M d d' x := by
  obtain ⟨c, hc, c', hc', h1, h2, h⟩ := h x (F.atlas_sub d hd h3) (F.atlas_sub d' hd' h4)
  exact AffineIn.change f.continuous hc hc' hd hd' h1 h2 h3 h4 h

theorem isAffine_of_cofinite {f : S ≃ₜ S} {M : Mat2} (hM : act M (1, 0) ≠ 0) {K : Set S}
    (hK : K.Finite)
    (h : ∀ x ∉ K, ∀ c ∈ F.atlas, ∀ c' ∈ F.atlas, x ∈ c.source → f x ∈ c'.source →
      AffineIn f M c c' x) : F.IsAffine f M := by
  intro x hx hfx
  obtain ⟨c, hc, h1⟩ := F.atlas_cover x hx
  obtain ⟨c', hc', h2⟩ := F.atlas_cover _ hfx
  refine ⟨c, hc, c', hc', h1, h2, ?_⟩
  have t := chart_tendsto_symm c h1
  have t' := (f.continuous.tendsto x).comp t
  have hcont : ContinuousAt (fun p => c' (f (c.symm p))) (c x) := by
    unfold ContinuousAt; dsimp only; rw [c.left_inv h1]; exact (c'.continuousAt h2).tendsto.comp t'
  refine signedAffineNear_of_punctured hM hcont ?_
  have hfin : (K \ {x})ᶜ ∈ 𝓝 x := (hK.sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds (t.eventually hfin),
    nhdsWithin_le_nhds (c.open_target.mem_nhds (c.map_source h1)),
    nhdsWithin_le_nhds (t'.eventually (c'.open_source.mem_nhds h2)), self_mem_nhdsWithin]
    with q hq hqt hq2 hne
  have hqK : c.symm q ∉ K := fun hk => hq ⟨hk, fun e => hne (by
    rw [mem_singleton_iff] at e ⊢; rw [← e, c.right_inv hqt])⟩
  have := h _ hqK c hc c' hc' (c.map_target hqt) hq2
  rwa [AffineIn, c.right_inv hqt] at this

/-- The composite of affine automorphisms is affine. -/
theorem IsAffine.trans {f g : S ≃ₜ S} {M N : Mat2} (hf : F.IsAffine f M) (hg : F.IsAffine g N)
    (hNM : act (N * M) (1, 0) ≠ 0) : F.IsAffine (f.trans g) (N * M) := by
  refine isAffine_of_cofinite hNM (F.sing_finite.preimage f.injective.injOn) ?_
  intro x hx c hc c' hc' h1 h2
  obtain ⟨d, hd, h3⟩ := F.atlas_cover _ hx
  have a := hf.affineIn hc hd h1 h3
  have b : SignedAffineNear (fun p => c' (g (d.symm p))) N (d (f (c.symm (c x)))) := by
    rw [c.left_inv h1]; exact hg.affineIn hd hc' h3 h2
  refine (SignedAffineNear.comp (g := fun p => c' (g (d.symm p)))
    (h := fun p => d (f (c.symm p))) b a).congr ?_
  filter_upwards [((f.continuous.tendsto x).comp (chart_tendsto_symm c h1)).eventually
    (d.open_source.mem_nhds h3)] with q hq
  simp only [Function.comp] at hq
  simp [d.left_inv hq]

theorem isAffine_refl : F.IsAffine (Homeomorph.refl S) 1 := fun x hx _ => by
  obtain ⟨c, hc, h⟩ := F.atlas_cover x hx
  exact ⟨c, hc, c, hc, h, h, F.atlas_compat c hc c hc x ⟨h, h⟩⟩

end FlatStructure

theorem stretch_pow (l : ℝ) (n : ℕ) : stretch l ^ n = stretch (l ^ n) := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [stretch]
  | succ n ih =>
    rw [pow_succ', ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [stretch, Matrix.mul_apply, Fin.sum_univ_two, pow_succ', mul_comm]

theorem FlatStructure.IsAffine.pow {S : Surface} {F : FlatStructure S} {f : S ≃ₜ S} {l : ℝ}
    (hl : l ≠ 0) (h : F.IsAffine f (stretch l)) (n : ℕ) :
    F.IsAffine (hpow f n) (stretch (l ^ n)) := by
  induction n with
  | zero => rw [← stretch_pow, pow_zero]; exact FlatStructure.isAffine_refl
  | succ n ih =>
    have e : stretch (l ^ (n + 1)) = stretch l * stretch (l ^ n) := by
      rw [← stretch_pow, pow_succ', stretch_pow]
    rw [e]
    refine ih.trans h ?_
    rw [← e, act_stretch]
    simp [hl]

theorem IsPseudoAnosov.pow {S : Surface} {f : S ≃ₜ S} {l : ℝ} (h : IsPseudoAnosov f l) {n : ℕ}
    (hn : 1 ≤ n) : IsPseudoAnosov (hpow f n) (l ^ n) := by
  obtain ⟨hl, F, hF⟩ := h
  exact ⟨one_lt_pow₀ hl (by omega), F, hF.pow (by positivity) n⟩

theorem IsPseudoAnosovOrientable.isPseudoAnosov {S : Surface} {f : S ≃ₜ S} {l : ℝ}
    (h : IsPseudoAnosovOrientable f l) : IsPseudoAnosov f l :=
  ⟨h.1, h.2.imp fun _ h => h.2⟩

end Fried
