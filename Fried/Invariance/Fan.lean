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

public import Fried.Invariance.Orient

/-! The sectors around a point of a graph drawn on a surface. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Metric Function

noncomputable section

variable {S : Surface}

/-! ### Horizontal rescaling -/

/-- The map rescaling the real axis by `z.re ↦ k z.re + c`. -/
def hsc (k c : ℝ) (z : ℂ) : ℂ := ⟨k * z.re + c, z.im⟩

@[simp] lemma hsc_re (k c : ℝ) (z : ℂ) : (hsc k c z).re = k * z.re + c := rfl
@[simp] lemma hsc_im (k c : ℝ) (z : ℂ) : (hsc k c z).im = z.im := rfl
lemma hsc_real (k c t : ℝ) : hsc k c t = ((k * t + c : ℝ) : ℂ) := rfl
lemma continuous_hsc (k c : ℝ) : Continuous (hsc k c) :=
  Thurston.continuous_cplx.comp (f := fun z : ℂ => (k * z.re + c, z.im)) (by fun_prop)

lemma pemb_hsc {k : ℝ} (hk : 0 < k) (c : ℝ) {U : Set ℂ} (hU : IsOpen U) : PEmb (hsc k c) U := by
  have E : CEmb (hsc k c) U := ⟨hU, (continuous_hsc k c).continuousOn, fun z _ w _ e =>
    Complex.ext (mul_left_cancel₀ hk.ne' (add_right_cancel (congrArg Complex.re e)))
      (congrArg Complex.im e :)⟩
  refine ⟨E, fun p hp => E.deg_of_close (c := ((1 + k) / 2 : ℝ)) hp
    (by exact_mod_cast (by positivity : (0 : ℝ) < (1 + k) / 2).ne') (.of_forall fun v hv => ?_)⟩
  rw [show hsc k c (p + v) - hsc k c p - ((1 + k) / 2 : ℝ) * v =
      (((k - 1) / 2 : ℝ) : ℂ) * (starRingEnd ℂ) v by
    apply Complex.ext <;> simp <;> ring, norm_mul, norm_mul, Complex.norm_conj,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < (1 + k) / 2)]
  exact mul_lt_mul_of_pos_right (abs_lt.2 ⟨by linarith, by linarith⟩) (norm_pos_iff.2 hv)

lemma map_hsc {k : ℝ} (hk : 0 < k) (c t : ℝ) : map (hsc k c) (upAt t) = upAt (k * t + c) := by
  have key : ∀ {k : ℝ} (c t : ℝ), 0 < k → Tendsto (hsc k c) (upAt t) (upAt (k * t + c)) :=
    fun {k} c t hk => tendsto_nhdsWithin_iff.2 ⟨((continuous_hsc k c).tendsto t).mono_left
      nhdsWithin_le_nhds, self_mem_nhdsWithin⟩
  refine le_antisymm (key c t hk) ?_
  have h1 := key (-(c / k)) (k * t + c) (inv_pos.2 hk)
  rw [show k⁻¹ * (k * t + c) + -(c / k) = t by field_simp; ring] at h1
  have h2 := map_mono (m := hsc k c) h1
  rwa [Filter.map_map, show hsc k c ∘ hsc k⁻¹ (-(c / k)) = id from funext fun z =>
    Complex.ext (by simp; field_simp; ring) rfl, Filter.map_id] at h2

lemma map_comp_hsc {X : Type} (f : ℂ → X) {k : ℝ} (hk : 0 < k) (c t : ℝ) :
    map (fun z => f (hsc k c z)) (upAt t) = map f (upAt (k * t + c)) := by
  rw [← map_hsc hk, Filter.map_map]; rfl

lemma hsc_mapsTo {k c a b a' b' : ℝ} (hk : 0 < k) (h1 : a' ≤ k * a + c) (h2 : k * b + c ≤ b') :
    MapsTo (hsc k c) (crect a b 0 1) (crect a' b' 0 1) := fun z hz =>
  ⟨by simp only [hsc_re]; nlinarith [hz.1], by simp only [hsc_re]; nlinarith [hz.2.1], hz.2.2⟩

lemma hsc_mapsTo' {k c a b a' b' : ℝ} (hk : 0 < k) (h1 : a' ≤ k * a + c) (h2 : k * b + c ≤ b') :
    MapsTo (hsc k c) (rect a b 0 1) (rect a' b' 0 1) := fun z hz =>
  ⟨by simp only [hsc_re]; nlinarith [hz.1], by simp only [hsc_re]; nlinarith [hz.2.1], hz.2.2⟩

lemma SFlank.hsc {γ γ' : ℝ → S} {a b a' b' k c : ℝ} {f : ℂ → S} (F : SFlank γ a' b' f)
    (hab : a < b) (hk : 0 < k) (h1 : a' ≤ k * a + c) (h2 : k * b + c ≤ b')
    (hγ : ∀ t ∈ Icc a b, γ (k * t + c) = γ' t) : SFlank γ' a b fun z => f (hsc k c z) :=
  ⟨⟨hab, F.cont.comp (continuous_hsc k c).continuousOn (hsc_mapsTo hk h1 h2),
    F.inj.comp ((pemb_hsc hk c isOpen_univ).inj.mono (subset_univ _)) (hsc_mapsTo hk h1 h2),
    fun t ht => by
      rw [hsc_real, ← hγ t ht]
      exact F.base _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩⟩,
    F.pos.comp (pemb_hsc hk c (isOpen_rect _ _ _ _)) (hsc_mapsTo' hk h1 h2)⟩

/-! ### Spokes and fans -/

/-- Arcs leaving `x` on `[0, T]`, meeting only at `x`, which exhaust `K` near `x`. -/
structure Spokes (K : Set S) (x : S) (ι : Type) (γ : ι → ℝ → S) (T : ℝ) : Prop where
  pos : 0 < T
  cont : ∀ i, Continuous (γ i)
  zero : ∀ i, γ i 0 = x
  mem : ∀ i, ∀ t ∈ Icc 0 T, γ i t ∈ K
  inj : ∀ i j, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, γ i s = γ j t → s = t ∧ (s ≠ 0 → i = j)
  near : ∀ᶠ y in 𝓝 x, y ∈ K → ∃ i, ∃ t ∈ Icc 0 T, γ i t = y

/-- The sectors cut by the spokes `γ` in a positively oriented disc around `x`. -/
structure Fan (K : Set S) (x : S) {ι : Type} (γ : ι → ℝ → S) (T : ℝ) where
  g : ℂ → S
  pos : SPos g (ball 0 2)
  center : g 0 = x
  R : Rays ι
  le : ∀ i, R.τ i ≤ T
  ray : ∀ i, ∀ t ∈ Icc 0 (R.τ i), g (R.r i t) = γ i t
  mem : ∀ i, ∀ t ∈ Icc 0 (R.τ i), γ i t ∈ K
  ρ : ℝ
  ρpos : 0 < ρ
  ρle : ρ ≤ 1
  near : ∀ z : ℂ, ‖z‖ < ρ → g z ∈ K → z ∈ R.spokes
  ε : ℝ
  εpos : 0 < ε
  εlt : ∀ i, ε < R.τ i
  inner : ∀ i, ∀ t ∈ Icc 0 ε, ‖R.r i t‖ < ρ

lemma ball_sub_two {z : ℂ} (hz : ‖z‖ ≤ 1) : z ∈ ball (0 : ℂ) 2 :=
  mem_ball_zero_iff.2 (by linarith)

lemma Rays.norm_le {ι : Type} (R : Rays ι) (i : ι) {t : ℝ} (ht : t ∈ Icc 0 (R.τ i)) :
    ‖R.r i t‖ ≤ 1 :=
  ht.2.eq_or_lt.elim (fun e => by rw [e, R.exit]) fun h => (R.inner i t ⟨ht.1, h⟩).le

lemma exists_fan {K : Set S} {x : S} {ι : Type} [Finite ι] {γ : ι → ℝ → S} {T : ℝ}
    (H : Spokes K x ι γ T) : Nonempty (Fan K x γ T) := by
  obtain ⟨g0, G0, h0, hW⟩ := exists_spos_disc x H.near
  have hx : x ∈ g0 '' ball 0 2 := ⟨0, mem_ball_self two_pos, h0⟩
  -- an initial piece of every spoke inside the chart
  obtain ⟨T', hT', hTT, hin⟩ : ∃ T' > 0, T' ≤ T ∧ ∀ i, ∀ t ∈ Icc 0 T', γ i t ∈ g0 '' ball 0 2 := by
    have : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, γ i t ∈ g0 '' ball 0 2 := eventually_all.2 fun i =>
      (H.cont i).continuousAt.preimage_mem_nhds (by
        rw [H.zero]; exact G0.isOpen_image.mem_nhds hx)
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 this
    refine ⟨min T (ε / 2), lt_min H.pos (half_pos hε), min_le_left _ _, fun i t ht => h ?_ i⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2.trans (min_le_right T (ε / 2))]
  have sub : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc_right hTT
  let r0 : ι → ℝ → ℂ := fun i t => sinv g0 (ball 0 2) (γ i t)
  have r0e : ∀ i, ∀ t ∈ Icc 0 T', g0 (r0 i t) = γ i t := fun i t ht => SEmb.apply_sinv (hin i t ht)
  have r0m : ∀ i, ∀ t ∈ Icc 0 T', r0 i t ∈ ball (0 : ℂ) 2 := fun i t ht => SEmb.sinv_mem (hin i t ht)
  have r0z : ∀ i, r0 i 0 = 0 := fun i => by
    simp only [r0]; rw [H.zero, ← h0, G0.sinv_apply (mem_ball_self two_pos)]
  have r0c : ∀ i, ContinuousOn (r0 i) (Icc 0 T') := fun i =>
    G0.continuousOn_sinv.comp (H.cont i).continuousOn (hin i)
  obtain ⟨ρ, hρ, hρ1, hρT⟩ : ∃ ρ > 0, ρ ≤ 1 ∧ ∀ i, ρ ≤ ‖r0 i T'‖ := by
    have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 ∧ ∀ i, ε ≤ ‖r0 i T'‖ := by
      refine Eventually.and (nhdsWithin_le_nhds (ge_mem_nhds one_pos)) (eventually_all.2 fun i => ?_)
      refine nhdsWithin_le_nhds (ge_mem_nhds (norm_pos_iff.2 fun e => ?_))
      have := r0e i T' ⟨hT'.le, le_rfl⟩
      rw [e, h0, ← H.zero i] at this
      exact hT'.ne' (H.inj i i T' (sub ⟨hT'.le, le_rfl⟩) 0 ⟨le_rfl, H.pos.le⟩ this.symm).1
    obtain ⟨ε, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ε, h2, h1⟩
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have nm : ∀ z : ℂ, ‖(ρ : ℂ) * z + 0‖ = ρ * ‖z‖ := fun z => by
    rw [add_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have A : PEmb (fun z => (ρ : ℂ) * z + 0) (ball 0 2) := PEmb.affine isOpen_ball 0 hρc
  have G : SPos (fun z => g0 ((ρ : ℂ) * z + 0)) (ball 0 2) := G0.comp A fun z hz => by
    rw [mem_ball_zero_iff, nm]; nlinarith [mem_ball_zero_iff.1 hz]
  let r : ι → ℝ → ℂ := fun i t => r0 i t / ρ
  have re : ∀ i t, (ρ : ℂ) * r i t + 0 = r0 i t := fun i t => by
    simp only [r]; rw [add_zero, mul_div_cancel₀ _ hρc]
  have rn : ∀ i t, ‖r i t‖ = ‖r0 i t‖ / ρ := fun i t => by
    simp only [r]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have rc : ∀ i, ContinuousOn (r i) (Icc 0 T') := fun i => (r0c i).div_const _
  have rz : ∀ i, r i 0 = 0 := fun i => by simp [r, r0z]
  choose τ hτ hτ1 hτi using fun i => exists_exit hT'.le (rc i) (by rw [rz]; simp)
    (by rw [rn, le_div_iff₀ hρ, one_mul]; exact hρT i)
  have sub' : ∀ i, Icc 0 (τ i) ⊆ Icc 0 T' := fun i => Icc_subset_Icc_right (hτ i).2
  have rg : ∀ i, ∀ t ∈ Icc 0 (τ i), g0 ((ρ : ℂ) * r i t + 0) = γ i t := fun i t ht => by
    rw [re, r0e i t (sub' i ht)]
  let R : Rays ι := ⟨r, τ, fun i => (hτ i).1, fun i => (rc i).mono (sub' i), rz, hτi, hτ1,
    fun i j s hs t ht e => H.inj i j s (sub (sub' i hs)) t (sub (sub' j ht)) (by
      rw [← rg i s hs, ← rg j t ht, e])⟩
  let rest : Set S := ⋃ i, γ i '' Icc (τ i) T
  have hrest : IsClosed rest := isClosed_iUnion_of_finite fun i =>
    (isCompact_Icc.image (H.cont i)).isClosed
  have hxr : x ∉ rest := fun h => by
    obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 h
    have := (H.inj i i t (Icc_subset_Icc_left (hτ i).1.le ht) 0 ⟨le_rfl, H.pos.le⟩
      (e.trans (H.zero i).symm)).1
    linarith [ht.1, (hτ i).1]
  have hc0 : g0 ((ρ : ℂ) * 0 + 0) = x := by simpa using h0
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), g0 ((ρ : ℂ) * z + 0) ∉ rest :=
    (G.cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self two_pos))).eventually
      (hrest.isOpen_compl.mem_nhds (show g0 ((ρ : ℂ) * 0 + 0) ∈ restᶜ by rw [hc0]; exact hxr))
  obtain ⟨ε, hε, hεr⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hρ' : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨δ, hδ, hδτ, hδr⟩ : ∃ δ > 0, (∀ i, δ < τ i) ∧ ∀ i, ∀ t ∈ Icc 0 δ, ‖r i t‖ < min ε 1 := by
    have : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ i, t < τ i ∧ ‖r i t‖ < min ε 1 := eventually_all.2 fun i => by
      have h1 : ∀ᶠ t in 𝓝[≥] (0 : ℝ), t < τ i := nhdsWithin_le_nhds (gt_mem_nhds (hτ i).1)
      have h2 : ∀ᶠ t in 𝓝[Icc 0 (τ i)] (0 : ℝ), ‖r i t‖ < min ε 1 :=
        (R.cont i 0 ⟨le_rfl, (hτ i).1.le⟩).norm.eventually (gt_mem_nhds (by
          change ‖r i 0‖ < _; rw [rz, norm_zero]; exact hρ'))
      rw [nhdsWithin_Icc_eq_nhdsGE (hτ i).1] at h2
      exact h1.and h2
    obtain ⟨u, hu, h⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 this
    exact ⟨u, hu, fun i => (h ⟨hu.le, le_rfl⟩ i).1, fun i t ht => (h ht i).2⟩
  refine ⟨⟨_, G, hc0, R, fun i => (hτ i).2.trans hTT, rg,
    fun i t ht => H.mem i t (sub (sub' i ht)), min ε 1, hρ', min_le_right _ _,
    fun z hz hK => ?_, δ, hδ, hδτ, hδr⟩⟩
  have hz1 : ‖z‖ < 1 := hz.trans_le (min_le_right _ _)
  have hzb : (ρ : ℂ) * z + 0 ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.2 (by rw [nm]; nlinarith)
  obtain ⟨i, t, ht, e⟩ := hW hzb hK
  have htτ : t ∈ Icc 0 (τ i) := (⟨ht.1, (not_le.1 fun h =>
    hεr z (mem_ball_zero_iff.2 (hz.trans_le (min_le_left _ _))) (mem_iUnion.2 ⟨i, t, ⟨h, ht.2⟩, e⟩)).le⟩)
  refine mem_iUnion.2 ⟨i, t, htτ, G.inj (ball_sub_two (R.norm_le i htτ))
    (ball_sub_two hz1.le) ?_⟩
  change g0 _ = g0 _
  rw [rg i t htτ, e]

/-! ### Left flanks -/

/-- A positive flank along `γ` whose interior misses `K`. -/
structure LFlank (K : Set S) (γ : ℝ → S) (a b : ℝ) (f : ℂ → S) : Prop extends SFlank γ a b f where
  off : MapsTo f (rect a b 0 1) Kᶜ

/-- `L` is the filter induced at `t` by some left flank along `γ`. -/
def IsLft (K : Set S) (γ : ℝ → S) (t : ℝ) (L : Filter S) : Prop :=
  ∃ a b f, LFlank K γ a b f ∧ t ∈ Ioo a b ∧ L = map f (upAt t)

/-- The filter of the left side of `γ` at `t`. -/
def lft (K : Set S) (γ : ℝ → S) (t : ℝ) : Filter S := Classical.epsilon (IsLft K γ t)

/-- All left flanks along `γ` induce the same filter at `t`. -/
def Uniq (K : Set S) (γ : ℝ → S) (t : ℝ) : Prop := ∀ L M, IsLft K γ t L → IsLft K γ t M → L = M

lemma lft_eq {K : Set S} {γ : ℝ → S} {t : ℝ} {L : Filter S} (U : Uniq K γ t)
    (h : IsLft K γ t L) : lft K γ t = L := U _ _ (Classical.epsilon_spec ⟨L, h⟩) h

lemma exists_sub {a b t : ℝ} (ht : t ∈ Ioo a b) {P : ℝ → Prop} (hP : ∀ᶠ s in 𝓝 t, P s) :
    ∃ a' b', a ≤ a' ∧ t ∈ Ioo a' b' ∧ b' ≤ b ∧ ∀ s ∈ Icc a' b', P s := by
  have : ∀ᶠ s in 𝓝 t, P s ∧ s ∈ Ioo a b := hP.and (Ioo_mem_nhds ht.1 ht.2)
  obtain ⟨l, u, hlu, h⟩ := mem_nhds_iff_exists_Ioo_subset.1 this
  have h1 : l < (l + t) / 2 := by linarith [hlu.1]
  have h2 : (t + u) / 2 < u := by linarith [hlu.2]
  exact ⟨(l + t) / 2, (t + u) / 2, (h ⟨h1, by linarith [hlu.1, hlu.2]⟩).2.1.le,
    ⟨by linarith [hlu.1], by linarith [hlu.2]⟩, (h ⟨by linarith [hlu.1, hlu.2], h2⟩).2.2.le,
    fun s hs => (h ⟨h1.trans_le hs.1, hs.2.trans_lt h2⟩).1⟩

namespace LFlank
variable {K : Set S} {γ γ' : ℝ → S} {a b a' b' t : ℝ} {f : ℂ → S}

lemma isLft (F : LFlank K γ a b f) (ht : t ∈ Ioo a b) : IsLft K γ t (map f (upAt t)) :=
  ⟨a, b, f, F, ht, rfl⟩

lemma lft_eq (F : LFlank K γ a b f) (ht : t ∈ Ioo a b) (U : Uniq K γ t) :
    lft K γ t = map f (upAt t) := Fried.Invariance.lft_eq U (F.isLft ht)

lemma ev_off (F : LFlank K γ a b f) (ht : t ∈ Ioo a b) : ∀ᶠ z in upAt t, f z ∉ K :=
  mem_of_superset (rect_mem_upAt ht one_pos) fun _ hz => F.off hz

lemma restrict (F : LFlank K γ a b f) (h1 : a ≤ a') (h2 : a' < b') (h3 : b' ≤ b) :
    LFlank K γ a' b' f :=
  ⟨F.toSFlank.restrict h1 h2 h3, fun z hz => F.off ⟨h1.trans_lt hz.1, hz.2.1.trans_le h3, hz.2.2⟩⟩

lemma congr (F : LFlank K γ a b f) (h : ∀ t ∈ Icc a b, γ t = γ' t) : LFlank K γ' a b f :=
  ⟨F.toSFlank.congr h, F.off⟩

lemma hsc (F : LFlank K γ a' b' f) {k c : ℝ} (hab : a < b) (hk : 0 < k) (h1 : a' ≤ k * a + c)
    (h2 : k * b + c ≤ b') (hγ : ∀ t ∈ Icc a b, γ (k * t + c) = γ' t) :
    LFlank K γ' a b fun z => f (Fried.Invariance.hsc k c z) :=
  ⟨F.toSFlank.hsc hab hk h1 h2 hγ, F.off.comp (hsc_mapsTo' hk h1 h2)⟩

lemma shrink (F : LFlank K γ a b f) (h1 : a ≤ a') (h2 : a' < b') (h3 : b' ≤ b) {W : Set S}
    (hW : IsOpen W) (h : ∀ t ∈ Icc a' b', γ t ∈ W) : ∃ f', LFlank K γ a' b' f' ∧
      MapsTo f' (crect a' b' 0 1) W ∧ ∀ t, map f' (upAt t) = map f (upAt t) := by
  obtain ⟨f', G, hm, hs, e⟩ := F.toSFlank.shrink h1 h2 h3 hW h
  exact ⟨f', ⟨G, fun z hz => F.off.image_subset (hs (mem_image_of_mem f' hz))⟩, hm, e⟩

lemma sub_comp (F : LFlank K γ a b f) {z : ℂ} (hz : z ∈ rect a b 0 1) :
    MapsTo f (rect a b 0 1) (connectedComponentIn Kᶜ (f z)) := fun _ hw =>
  ((isPreconnected_rect a b 0 1).image f F.pos.cont).subset_connectedComponentIn
    (mem_image_of_mem f hz) F.off.image_subset (mem_image_of_mem f hw)

lemma comp_mem (F : LFlank K γ a b f) (ht : t ∈ Ioo a b) {z : ℂ} (hz : z ∈ rect a b 0 1) :
    connectedComponentIn Kᶜ (f z) ∈ map f (upAt t) :=
  mem_map.2 (mem_of_superset (rect_mem_upAt ht one_pos) fun _ hw => F.sub_comp hz hw)

end LFlank

lemma IsLft.hsc {K : Set S} {γ γ' : ℝ → S} {k c t : ℝ} {L : Filter S} (hk : 0 < k)
    (hγ : ∀ᶠ s in 𝓝 t, γ (k * s + c) = γ' s) (h : IsLft K γ (k * t + c) L) : IsLft K γ' t L := by
  obtain ⟨a, b, f, F, ht, rfl⟩ := h
  obtain ⟨a', b', h1, ht', h2, h3⟩ := exists_sub (a := (a - c) / k) (b := (b - c) / k)
    ⟨(div_lt_iff₀ hk).2 (by linarith [ht.1]), (lt_div_iff₀ hk).2 (by linarith [ht.2])⟩ hγ
  rw [div_le_iff₀ hk] at h1
  rw [le_div_iff₀ hk] at h2
  exact ⟨a', b', _, F.hsc (ht'.1.trans ht'.2) hk (by linarith) (by linarith) h3, ht',
    (map_comp_hsc f hk c t).symm⟩

lemma isLft_hsc {K : Set S} {γ γ' : ℝ → S} {k c t : ℝ} {L : Filter S} (hk : 0 < k)
    (hγ : ∀ᶠ s in 𝓝 t, γ (k * s + c) = γ' s) : IsLft K γ' t L ↔ IsLft K γ (k * t + c) L := by
  refine ⟨fun h => ?_, IsLft.hsc hk hγ⟩
  have e : ∀ s, k * (k⁻¹ * s + -(c / k)) + c = s := fun s => by field_simp; ring
  have e' : k⁻¹ * (k * t + c) + -(c / k) = t := by field_simp; ring
  refine IsLft.hsc (inv_pos.2 hk) (c := -(c / k)) ?_ (by rwa [e'])
  have : Tendsto (fun s => k⁻¹ * s + -(c / k)) (𝓝 (k * t + c)) (𝓝 t) := by
    have := (show Continuous fun s => k⁻¹ * s + -(c / k) by fun_prop).tendsto (k * t + c)
    rwa [e'] at this
  filter_upwards [this.eventually hγ] with s hs
  rw [← hs, e]

lemma isLft_congr {K : Set S} {γ γ' : ℝ → S} {t : ℝ} {L : Filter S} (hγ : γ =ᶠ[𝓝 t] γ') :
    IsLft K γ t L ↔ IsLft K γ' t L := by
  have := isLft_hsc (K := K) (γ := γ) (γ' := γ') (c := 0) (t := t) (L := L) one_pos
    (by simp only [one_mul, add_zero]; exact hγ)
  simpa using this.symm

lemma lft_congr {K : Set S} {γ γ' : ℝ → S} {s t : ℝ}
    (h : ∀ L, IsLft K γ s L ↔ IsLft K γ' t L) : lft K γ s = lft K γ' t := by
  unfold lft; rw [show IsLft K γ s = IsLft K γ' t from funext fun L => propext (h L)]

lemma Uniq.congr {K : Set S} {γ γ' : ℝ → S} {s t : ℝ} (U : Uniq K γ s)
    (h : ∀ L, IsLft K γ s L ↔ IsLft K γ' t L) : Uniq K γ' t :=
  fun L M hL hM => U L M ((h L).2 hL) ((h M).2 hM)

lemma IsLft.le {K : Set S} {γ : ℝ → S} {t : ℝ} {L : Filter S} (h : IsLft K γ t L) :
    L ≤ 𝓝[Kᶜ] (γ t) := by
  obtain ⟨a, b, f, F, ht, rfl⟩ := h
  exact tendsto_nhdsWithin_iff.2 ⟨F.tendsto ht, F.ev_off ht⟩

lemma IsLft.neBot {K : Set S} {γ : ℝ → S} {t : ℝ} {L : Filter S} (h : IsLft K γ t L) :
    L.NeBot := by
  obtain ⟨a, b, f, F, ht, rfl⟩ := h
  have := neBot_upAt t; infer_instance

lemma IsLft.exists_comp {K : Set S} {γ : ℝ → S} {t : ℝ} {L : Filter S} (h : IsLft K γ t L) :
    ∃ x ∉ K, connectedComponentIn Kᶜ x ∈ L := by
  obtain ⟨a, b, f, F, ht, rfl⟩ := h
  have hz : (⟨t, 1 / 2⟩ : ℂ) ∈ rect a b 0 1 := ⟨ht.1, ht.2, by norm_num, by norm_num⟩
  exact ⟨_, F.off hz, F.comp_mem ht hz⟩

/-! ### The fan on the surface -/

namespace Fan
variable {K : Set S} {x : S} {ι : Type} {γ : ι → ℝ → S} {T : ℝ} (F : Fan K x γ T)

lemma ball_sub : ball (0 : ℂ) F.ρ ⊆ ball 0 2 := ball_subset_ball (by linarith [F.ρle])

lemma sub_τ {i : ι} {t : ℝ} (ht : t ∈ Icc 0 F.ε) : t ∈ Icc 0 (F.R.τ i) :=
  ⟨ht.1, ht.2.trans (F.εlt i).le⟩

/-- The neighborhood in which `K` consists of the spokes. -/
def nb : Set S := F.g '' ball 0 F.ρ

lemma isOpen_nb : IsOpen F.nb := (F.pos.toSEmb.mono isOpen_ball F.ball_sub).isOpen_image

lemma center_mem : x ∈ F.nb := ⟨0, mem_ball_self F.ρpos, F.center⟩

lemma ray_mem {i : ι} {t : ℝ} (ht : t ∈ Icc 0 F.ε) : γ i t ∈ F.nb :=
  ⟨_, mem_ball_zero_iff.2 (F.inner i t ht), F.ray i t (F.sub_τ ht)⟩

lemma mem_nb {y : S} (hy : y ∈ F.nb) (hK : y ∈ K) : ∃ i, ∃ t ∈ Icc 0 (F.R.τ i), γ i t = y := by
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 (F.near z (mem_ball_zero_iff.1 hz) hK)
  exact ⟨i, t, ht, (F.ray i t ht).symm⟩

variable [Finite ι]

/-- The boundary of the sector after spoke `i`. -/
def cut (i : ι) (t : ℝ) : S := if t ≤ 0 then γ (F.R.nxt i) (-t) else γ i t

lemma cut_nonpos (i : ι) {t : ℝ} (h : t ≤ 0) : F.cut i t = γ (F.R.nxt i) (-t) := if_pos h

lemma cut_nonneg (i : ι) {t : ℝ} (h : 0 ≤ t) : F.cut i t = γ i t := by
  rcases h.eq_or_lt with rfl | h
  · rw [F.cut_nonpos i le_rfl, neg_zero, ← F.ray _ 0 (F.sub_τ ⟨le_rfl, F.εpos.le⟩),
      ← F.ray i 0 (F.sub_τ ⟨le_rfl, F.εpos.le⟩), F.R.zero, F.R.zero]
  · exact if_neg (not_le.2 h)

lemma cut_sub (i : ι) {t : ℝ} (ht : t ∈ Icc (-F.ε) F.ε) :
    t ∈ Ioo (-F.R.τ (F.R.nxt i)) (F.R.τ i) :=
  ⟨by linarith [ht.1, F.εlt (F.R.nxt i)], ht.2.trans_lt (F.εlt i)⟩

lemma cut_inner (i : ι) {t : ℝ} (ht : t ∈ Icc (-F.ε) F.ε) :
    ‖F.R.cut i t‖ < F.ρ ∧ F.g (F.R.cut i t) = F.cut i t := by
  rcases F.R.cut_cases i (Ioo_subset_Icc_self (F.cut_sub i ht)) with ⟨h, h', e⟩ | ⟨h, h', e⟩
  · rw [e, F.cut_nonpos i h]
    exact ⟨F.inner _ _ ⟨h'.1, by linarith [ht.1]⟩, F.ray _ _ h'⟩
  · rw [e, F.cut_nonneg i h.le]
    exact ⟨F.inner _ _ ⟨h'.1, ht.2⟩, F.ray _ _ h'⟩

lemma cut_mem_nb (i : ι) {t : ℝ} (ht : t ∈ Icc (-F.ε) F.ε) : F.cut i t ∈ F.nb :=
  ⟨_, mem_ball_zero_iff.2 (F.cut_inner i ht).1, (F.cut_inner i ht).2⟩

/-- The sector after spoke `i`. -/
def sec (i : ι) : Set S := F.g '' (F.R.sec i ∩ ball 0 F.ρ)

/-- The filter of the sector after spoke `i` at `t`. -/
def side (i : ι) (t : ℝ) : Filter S := 𝓝[F.sec i] (F.cut i t)

lemma sec_sub_nb (i : ι) : F.sec i ⊆ F.nb := image_mono inter_subset_right

lemma side_mem (i : ι) (t : ℝ) : F.sec i ∈ F.side i t := self_mem_nhdsWithin

variable [Nontrivial ι]

lemma sec_off {i : ι} {y : S} (hy : y ∈ F.sec i) : y ∉ K := by
  obtain ⟨z, hz, rfl⟩ := hy
  exact fun h => disjoint_left.1 (F.R.disjoint_spokes i) hz.1 (F.near z (mem_ball_zero_iff.1 hz.2) h)

lemma disjoint_sec {i j : ι} (h : i ≠ j) : Disjoint (F.sec i) (F.sec j) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
  obtain rfl := F.pos.inj (F.ball_sub hw.2) (F.ball_sub hz.2) e
  exact disjoint_left.1 (F.R.disjoint_sec h) hw.1 hz.1

lemma exists_sec {y : S} (hy : y ∈ F.nb) (hK : y ∉ K) : ∃ i, y ∈ F.sec i := by
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨i, hi⟩ := F.R.exists_sec ((mem_ball_zero_iff.1 hz).trans_le F.ρle) fun h => by
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 h
    exact hK (F.ray i t ht ▸ F.mem i t ht)
  exact ⟨i, z, ⟨hi, hz⟩, rfl⟩

lemma map_side (i : ι) {t : ℝ} (ht : t ∈ Icc (-F.ε) F.ε) :
    map F.g (𝓝[F.R.sec i] (F.R.cut i t)) = F.side i t := by
  have hb : ball (0 : ℂ) F.ρ ∈ 𝓝 (F.R.cut i t) :=
    isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (F.cut_inner i ht).1)
  rw [← nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hb),
    F.pos.toSEmb.map_nhdsWithin (F.ball_sub (mem_of_mem_nhds hb))
      (inter_subset_right.trans F.ball_sub), (F.cut_inner i ht).2]
  rfl

/-- A left flank around the corner of the sector after spoke `i`. -/
lemma exists_flank (i : ι) : ∃ f, LFlank K (F.cut i) (-F.ε) F.ε f ∧
    MapsTo f (rect (-F.ε) F.ε 0 1) (F.sec i) ∧
    ∀ t ∈ Ioo (-F.ε) F.ε, map f (upAt t) = F.side i t := by
  obtain ⟨f, G, hm, hs, e⟩ := (F.R.sideChart i).flank.shrink
    (F.cut_sub i (left_mem_Icc.2 (by linarith [F.εpos]))).1.le (by linarith [F.εpos])
    (F.εlt i).le isOpen_ball fun t ht => mem_ball_zero_iff.2 (F.cut_inner i ht).1
  have hin : MapsTo f (rect (-F.ε) F.ε 0 1) (F.R.sec i ∩ ball 0 F.ρ) := fun z hz => by
    obtain ⟨w, hw, ew⟩ := hs (mem_image_of_mem f hz)
    exact ⟨ew ▸ (F.R.sideChart i).upper w (rect_sub_crect _ _ _ _ hw) hw.2.2.1,
      hm (rect_sub_crect _ _ _ _ hz)⟩
  have hsec : MapsTo (fun z => F.g (f z)) (rect (-F.ε) F.ε 0 1) (F.sec i) := fun z hz =>
    mem_image_of_mem _ (hin hz)
  refine ⟨_, ⟨(G.push F.pos (hm.mono_right F.ball_sub)).congr fun t ht => (F.cut_inner i ht).2,
    fun z hz => F.sec_off (hsec hz)⟩, hsec, fun t ht => ?_⟩
  have ht' := Ioo_subset_Icc_self ht
  rw [← F.map_side i ht', ← F.R.side i (F.cut_sub i ht'), ← e, Filter.map_map]; rfl

lemma isLft (i : ι) {t : ℝ} (ht : t ∈ Ioo (-F.ε) F.ε) : IsLft K (F.cut i) t (F.side i t) := by
  obtain ⟨f, G, -, e⟩ := F.exists_flank i
  exact ⟨_, _, f, G, ht, (e t ht).symm⟩

/-- Every left flank along the boundary of a sector induces the filter of the sector. -/
lemma eq_side (i : ι) {t : ℝ} (ht : t ∈ Ioo (-F.ε) F.ε) {L : Filter S}
    (h : IsLft K (F.cut i) t L) : L = F.side i t := by
  obtain ⟨a, b, f, G, ht', rfl⟩ := h
  obtain ⟨a', b', h1, ht'', h2, h3⟩ := exists_sub ht' (Ioo_mem_nhds ht.1 ht.2)
  have h3' : ∀ s ∈ Icc a' b', s ∈ Icc (-F.ε) F.ε := fun s hs => Ioo_subset_Icc_self (h3 s hs)
  obtain ⟨f', G', hm, e⟩ := G.shrink h1 (ht''.1.trans ht''.2) h2 F.isOpen_nb
    fun s hs => F.cut_mem_nb i (h3' s hs)
  have hm' : MapsTo f' (crect a' b' 0 1) (F.g '' ball 0 2) := hm.mono_right (image_mono F.ball_sub)
  have P := G'.read F.pos hm'
  have hb : ∀ s ∈ Icc a' b', F.R.cut i s ∈ ball (0 : ℂ) 2 := fun s hs =>
    F.ball_sub (mem_ball_zero_iff.2 (F.cut_inner i (h3' s hs)).1)
  have key := F.R.map_eq i P ht'' (F.cut_sub i (Ioo_subset_Icc_self ht))
    (fun s hs => by rw [← (F.cut_inner i (h3' s hs)).2, F.pos.sinv_apply (hb s hs)]) (by
      filter_upwards [rect_mem_upAt ht'' one_pos] with z hz hsp
      obtain ⟨j, s, hs, es⟩ := mem_iUnion.1 hsp
      refine G'.off hz ?_
      rw [← SEmb.apply_sinv (hm' (rect_sub_crect _ _ _ _ hz)), ← es, F.ray j s hs]
      exact F.mem j s hs)
  rw [← e, ← F.map_side i (Ioo_subset_Icc_self ht), ← key, Filter.map_map]
  exact map_congr (mem_of_superset (rect_mem_upAt ht'' one_pos) fun z hz =>
    (SEmb.apply_sinv (hm' (rect_sub_crect _ _ _ _ hz))).symm)

lemma uniq (i : ι) {t : ℝ} (ht : t ∈ Ioo (-F.ε) F.ε) : Uniq K (F.cut i) t :=
  fun _ _ h h' => (F.eq_side i ht h).trans (F.eq_side i ht h').symm

lemma lft_eq (i : ι) {t : ℝ} (ht : t ∈ Ioo (-F.ε) F.ε) : lft K (F.cut i) t = F.side i t :=
  Fried.Invariance.lft_eq (F.uniq i ht) (F.isLft i ht)

/-- The two sides of the boundary of a sector and the boundary fill a neighborhood. -/
lemma mem_nhds' (i j : ι) {t : ℝ} (ht : t ∈ Ioo (-F.ε) F.ε) (ht' : -t ∈ Ioo (-F.ε) F.ε)
    (hij : i ≠ j) (hγ : ∀ s ∈ Icc (-F.ε) F.ε, F.R.cut j s = F.R.cut i (-s)) {M : Set S}
    (h1 : M ∈ F.side i t) (h2 : M ∈ F.side j (-t)) (h3 : ∀ᶠ s in 𝓝 t, F.cut i s ∈ M) :
    M ∈ 𝓝 (F.cut i t) := by
  have ht1 := Ioo_subset_Icc_self ht
  have ht2 := Ioo_subset_Icc_self ht'
  rw [← F.map_side _ ht1, ← F.R.side i (F.cut_sub i ht1)] at h1
  rw [← F.map_side _ ht2, ← F.R.side j (F.cut_sub j ht2)] at h2
  have G := (F.R.sideChart j).flank.restrict (F.cut_sub j (left_mem_Icc.2 (ht1.1.trans ht1.2))).1.le (by linarith [F.εpos]) (F.εlt j).le
  have hrev := (F.R.sideChart i).map_eq_rev G ht' (F.cut_sub i ht1) hγ (by
    filter_upwards [(F.R.sideChart j).mem_wedge (F.cut_sub j ht2)] with z hz
    exact ⟨disjoint_left.1 (F.R.disjoint_sec hij) hz, fun s hs e =>
      disjoint_left.1 (F.R.disjoint_spokes j) hz (e ▸ F.R.cut_mem i (Ioo_subset_Icc_self hs))⟩)
  rw [hrev] at h2
  obtain ⟨a', b', ha, htb, hb, h4⟩ := exists_sub ht h3
  have hb2 : F.R.cut i t ∈ ball (0 : ℂ) 2 :=
    F.ball_sub (mem_ball_zero_iff.2 (F.cut_inner i ht1).1)
  rw [← (F.cut_inner i ht1).2, ← F.pos.toSEmb.map_nhds hb2, mem_map]
  have C := F.R.sideChart i
  have hti := F.cut_sub i ht1
  obtain ⟨N, hN, hNs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (mem_map.1 h1)
  obtain ⟨N', hN', hNs'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (mem_map.1 h2)
  have hN'' : (fun z : ℂ => -z) ⁻¹' N' ∈ 𝓝 (t : ℂ) :=
    continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hN')
  have hr : (t : ℂ) ∈ rect a' b' (-1) 1 := ⟨htb.1, htb.2, by simp, by simp⟩
  rw [← C.base t (Ioo_subset_Icc_self hti)]
  refine mem_of_superset (C.pos.toCEmb.image_mem (C.mem_rect hti)
    (inter_mem hN (inter_mem hN'' ((isOpen_rect _ _ _ _).mem_nhds hr)))) ?_
  rintro _ ⟨z, ⟨hzN, hzM, hz⟩, rfl⟩
  rcases lt_trichotomy z.im 0 with h | h | h
  · have : F.g (F.R.chart i (- -z)) ∈ M := hNs' ⟨hzM, show 0 < (-z).im by simpa using h⟩
    rwa [neg_neg] at this
  · have hz2 : z.re ∈ Icc a' b' := ⟨hz.1.le, hz.2.1.le⟩
    have hz3 := Icc_subset_Icc ha hb hz2
    rw [eq_real h, C.base _ (Ioo_subset_Icc_self (F.cut_sub i hz3))]
    change F.g _ ∈ M
    rw [(F.cut_inner i hz3).2]; exact h4 _ hz2
  · exact hNs ⟨hzN, h⟩

end Fan

end
end Fried.Invariance
