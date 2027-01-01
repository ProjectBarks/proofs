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

public import WidomContinuum.Koebe
public import WidomContinuum.Setting

/-!
# Distortion and packing

Koebe's one-quarter theorem, the estimate (2.3), Lemma 5, the bound on the diameter of the
lemniscate, and the packing Lemma 7.
-/

@[expose] public section

section

/-! # Koebe's one-quarter theorem and distortion on an arbitrary disc -/

open Set Filter Topology Metric Complex

namespace WidomContinuum.Proof.Geom.Koebe

/-- **Koebe one-quarter theorem**: an omitted value is at distance at least `|f'(0)|/4`. -/
theorem quarter {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0 1))
    {w : ℂ} (hw : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ w) : ‖deriv f 0‖ ≤ 4 * ‖w - f 0‖ := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h01 : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds 0 one_pos
  set c := w - f 0 with hc
  have hc0 : c ≠ 0 := sub_ne_zero.2 (hw 0 h00).symm
  have hden : ∀ z ∈ ball (0 : ℂ) 1, w - f z ≠ 0 := fun z hz => sub_ne_zero.2 (hw z hz).symm
  have hfd : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt f (deriv f z) z := fun z hz =>
    (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  let g : ℂ → ℂ := fun z => c ^ 2 / (w - f z)
  have hgd : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt g (c ^ 2 * deriv f z / (w - f z) ^ 2) z := by
    intro z hz
    have := (hasDerivAt_const z (c ^ 2)).fun_div ((hfd z hz).const_sub w) (hden z hz)
    convert this using 1; ring
  have hgi : InjOn g (ball 0 1) := by
    intro z hz v hv h
    simp only [g] at h
    rw [div_eq_div_iff (hden z hz) (hden v hv)] at h
    have := mul_left_cancel₀ (pow_ne_zero 2 hc0) h
    exact hinj hz hv (sub_right_injective this).symm
  have hB := second_coeff (f := g) (fun z hz => (hgd z hz).differentiableAt.differentiableWithinAt) hgi
  have hg' : deriv g =ᶠ[𝓝 0] fun z => c ^ 2 * deriv f z / (w - f z) ^ 2 := by
    filter_upwards [h01] with z hz using (hgd z hz).deriv
  have hg1 : deriv g 0 = deriv f 0 := by
    rw [(hgd 0 h00).deriv, ← hc]; field_simp
  have hg2 : deriv (deriv g) 0 = deriv (deriv f) 0 + 2 * deriv f 0 ^ 2 / c := by
    rw [hg'.deriv_eq]
    have h1 := (((hf.deriv isOpen_ball).differentiableAt h01).hasDerivAt).const_mul (c ^ 2)
    have h2 := ((hfd 0 h00).const_sub w).fun_pow 2
    rw [(h1.fun_div h2 (pow_ne_zero 2 (hden 0 h00))).deriv, ← hc]
    field_simp; push_cast; ring
  rw [hg1, hg2] at hB
  have hA := second_coeff hf hinj
  have h3 : ‖2 * deriv f 0 ^ 2 / c‖ ≤ 8 * ‖deriv f 0‖ := by
    have := norm_sub_le (deriv (deriv f) 0 + 2 * deriv f 0 ^ 2 / c) (deriv (deriv f) 0)
    rw [add_sub_cancel_left] at this; linarith
  have hcp : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hfp : 0 < ‖deriv f 0‖ := norm_pos_iff.2 (deriv_ne_zero_of_injOn isOpen_ball hf hinj h00)
  rw [norm_div, norm_mul, norm_pow, div_le_iff₀ hcp] at h3
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2] at h3
  refine le_of_mul_le_mul_left ?_ hfp
  nlinarith

/-- Rescaling a disc of radius `r` about `a` to the unit disc. -/
lemma rescale {f : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball a r))
    (hinj : InjOn f (ball a r)) :
    DifferentiableOn ℂ (fun z => f (a + r * z)) (ball 0 1) ∧
      InjOn (fun z => f (a + r * z)) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, a + r * z ∈ ball a r) ∧
      ∀ z ∈ ball (0 : ℂ) 1, deriv (fun z => f (a + r * z)) z = r * deriv f (a + r * z) := by
  have hm : ∀ z ∈ ball (0 : ℂ) 1, a + r * z ∈ ball a r := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    nlinarith
  have hd : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (fun z => f (a + r * z)) (r * deriv f (a + r * z)) z := by
    intro z hz
    have h1 := ((hasDerivAt_id' z).const_mul (r : ℂ)).const_add a
    have h2 := ((hf.differentiableAt (isOpen_ball.mem_nhds (hm z hz))).hasDerivAt).comp z h1
    convert h2 using 1
    · rfl
    · ring
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨fun z hz => (hd z hz).differentiableAt.differentiableWithinAt, fun z hz v hv h => ?_, hm,
    fun z hz => (hd z hz).deriv⟩
  exact mul_left_cancel₀ hr0 (add_left_cancel (hinj (hm z hz) (hm v hv) h))

/-- One-quarter theorem on the disc of radius `r` about `a`. -/
theorem quarter_ball {f : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball a r)) (hinj : InjOn f (ball a r))
    {w : ℂ} (hw : ∀ z ∈ ball a r, f z ≠ w) : r * ‖deriv f a‖ ≤ 4 * ‖w - f a‖ := by
  obtain ⟨hd, hi, hm, he⟩ := rescale hr hf hinj
  have := quarter hd hi (fun z hz => hw _ (hm z hz))
  rw [he 0 (mem_ball_self one_pos)] at this
  simpa [abs_of_pos hr] using this

/-- The image of `ball a r` covers the disc of radius `r |f'(a)| / 4` about `f a`. -/
theorem ball_subset_image {f : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball a r)) (hinj : InjOn f (ball a r)) :
    ball (f a) (r * ‖deriv f a‖ / 4) ⊆ f '' ball a r := by
  intro w hw
  by_contra hn
  have := quarter_ball hr hf hinj (w := w) (fun z hz h => hn ⟨z, hz, h⟩)
  rw [mem_ball, dist_eq_norm] at hw
  linarith

lemma unscale {a z : ℂ} {r : ℝ} (hr : 0 < r) (hz : ‖z - a‖ < r) :
    a + r * ((z - a) / r) = z ∧ ‖(z - a) / r‖ = ‖z - a‖ / r ∧ ‖(z - a) / r‖ < 1 := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have : ‖(z - a) / r‖ = ‖z - a‖ / r := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
  exact ⟨by field_simp; ring, this, by rw [this, div_lt_one hr]; exact hz⟩

/-- Distortion on the disc of radius `r` about `a`. -/
theorem distortion_ball {f : ℂ → ℂ} {a z : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball a r)) (hinj : InjOn f (ball a r)) (hz : ‖z - a‖ < r) :
    ‖deriv f z‖ ≤ ‖deriv f a‖ * (1 + ‖z - a‖ / r) / (1 - ‖z - a‖ / r) ^ 3 ∧
      ‖deriv f a‖ * (1 - ‖z - a‖ / r) / (1 + ‖z - a‖ / r) ^ 3 ≤ ‖deriv f z‖ := by
  obtain ⟨hd, hi, hm, he⟩ := rescale hr hf hinj
  obtain ⟨e, hn, hlt⟩ := unscale hr hz
  have h := distortion hd hi hlt
  rw [he 0 (mem_ball_self one_pos), he _ (mem_ball_zero_iff.2 hlt), e, hn] at h
  simp only [mul_zero, add_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at h
  constructor
  · refine le_of_mul_le_mul_left ?_ hr
    calc _ ≤ _ := h.1
      _ = _ := by ring
  · refine le_of_mul_le_mul_left ?_ hr
    calc _ = _ := by ring
      _ ≤ _ := h.2

/-- Growth on the disc of radius `r` about `a`. -/
theorem growth_ball {f : ℂ → ℂ} {a z : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball a r)) (hinj : InjOn f (ball a r)) (hz : ‖z - a‖ < r) :
    ‖f z - f a‖ ≤ ‖deriv f a‖ * ‖z - a‖ / (1 - ‖z - a‖ / r) ^ 2 := by
  obtain ⟨hd, hi, hm, he⟩ := rescale hr hf hinj
  obtain ⟨e, hn, hlt⟩ := unscale hr hz
  have h := growth hd hi hlt
  rw [he 0 (mem_ball_self one_pos), e, hn] at h
  simp only [mul_zero, add_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at h
  have : r * ‖deriv f a‖ * (‖z - a‖ / r) = ‖deriv f a‖ * ‖z - a‖ := by field_simp
  rwa [this] at h

/-- Local comparison inside the half disc. -/
theorem half_ball {f : ℂ → ℂ} {a z : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball a r)) (hinj : InjOn f (ball a r)) (hz : ‖z - a‖ ≤ r / 2) :
    ‖deriv f z‖ ≤ 12 * ‖deriv f a‖ ∧ ‖deriv f a‖ ≤ 7 * ‖deriv f z‖ ∧
      ‖f z - f a‖ ≤ 2 * (r * ‖deriv f a‖) := by
  have hz' : ‖z - a‖ < r := by linarith
  obtain ⟨h1, h2⟩ := distortion_ball hr hf hinj hz'
  have h3 := growth_ball hr hf hinj hz'
  set t := ‖z - a‖ / r with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 2 := by rw [ht, div_le_iff₀ hr]; linarith
  have hs : 0 < 1 - t := by linarith
  have hA := norm_nonneg (deriv f a)
  have hB := norm_nonneg (deriv f z)
  refine ⟨h1.trans ?_, ?_, h3.trans ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have : 1 + t ≤ 12 * (1 - t) ^ 3 := by
      have : (1 / 2 : ℝ) ^ 3 ≤ (1 - t) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      linarith
    nlinarith
  · rw [div_le_iff₀ (by positivity)] at h2
    have : (1 + t) ^ 3 ≤ 7 * (1 - t) := by
      have : (1 + t) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      linarith
    refine le_of_mul_le_mul_right ?_ hs
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have : (1 / 2 : ℝ) ^ 2 ≤ (1 - t) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have h4 : ‖z - a‖ ≤ 2 * r * (1 - t) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 hA]

end WidomContinuum.Proof.Geom.Koebe

end

section

/-! # Distortion of an exterior conformal map

For a conformal bijection `f` of `{|w| > 1}` onto the complement of a closed nonempty set `K`:
comparison of `dist (f w) K` with `(|w| - 1) |f'(w)|`, local comparison, and polynomial distortion
along a level line. -/

open Set Filter Topology Metric Complex

namespace WidomContinuum.Proof.Geom

/-- The exterior of the closed unit disc. -/
def ext : Set ℂ := {w | 1 < ‖w‖}

lemma isOpen_ext : IsOpen ext := isOpen_lt continuous_const continuous_norm

/-- `f` is a conformal bijection of the exterior of the unit disc onto `Kᶜ`. -/
structure ExtMap (f : ℂ → ℂ) (K : Set ℂ) : Prop where
  diff : DifferentiableOn ℂ f ext
  inj : InjOn f ext
  image : f '' ext = Kᶜ
  closed : IsClosed K
  nonempty : K.Nonempty

lemma ball_subset_ext (w : ℂ) : ball w (‖w‖ - 1) ⊆ ext := by
  intro v hv
  rw [mem_ball, dist_eq_norm] at hv
  have := norm_sub_norm_le w v
  rw [norm_sub_rev] at this
  change 1 < ‖v‖
  linarith

namespace ExtMap
variable {f : ℂ → ℂ} {K : Set ℂ} (h : ExtMap f K)
include h

lemma notMem {w : ℂ} (hw : w ∈ ext) : f w ∉ K := by
  have : f w ∈ Kᶜ := h.image ▸ mem_image_of_mem f hw
  exact this

lemma dist_pos {w : ℂ} (hw : w ∈ ext) : 0 < infDist (f w) K :=
  (h.closed.notMem_iff_infDist_pos h.nonempty).1 (h.notMem hw)

lemma norm_deriv_pos {w : ℂ} (hw : w ∈ ext) : 0 < ‖deriv f w‖ :=
  norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn isOpen_ext h.diff h.inj hw)

/-- Lower half of (2.3). -/
theorem le_dist {w : ℂ} (hw : w ∈ ext) : (‖w‖ - 1) * ‖deriv f w‖ ≤ 4 * infDist (f w) K := by
  obtain ⟨y, hy, hd⟩ := h.closed.exists_infDist_eq_dist h.nonempty (f w)
  rw [hd, dist_comm, dist_eq_norm]
  exact Koebe.quarter_ball (sub_pos.2 hw) (h.diff.mono (ball_subset_ext w))
    (h.inj.mono (ball_subset_ext w)) fun v hv e => h.notMem (ball_subset_ext w hv) (e ▸ hy)

/-- Upper half of (2.3). -/
theorem dist_le {w : ℂ} (hw : w ∈ ext) : infDist (f w) K ≤ 4 * ((‖w‖ - 1) * ‖deriv f w‖) := by
  set g := Function.invFunOn f ext with hg
  have hleft : ∀ v ∈ ext, g (f v) = v := fun v hv => h.inj.leftInvOn_invFunOn hv
  have hgd : DifferentiableOn ℂ g Kᶜ := by
    rw [← h.image]
    rintro _ ⟨v, hv, rfl⟩
    have hfa : AnalyticAt ℂ f v := h.diff.analyticAt (isOpen_ext.mem_nhds hv)
    have hl : (g ∘ f) =ᶠ[𝓝 v] id := by
      filter_upwards [isOpen_ext.mem_nhds hv] with u hu using hleft u hu
    have hc : AnalyticAt ℂ (g ∘ f) v := analyticAt_id.congr hl.symm
    exact ((analyticAt_comp_iff_of_deriv_ne_zero hfa
      (Koebe.deriv_ne_zero_of_injOn isOpen_ext h.diff h.inj hv)).1 hc).differentiableAt.differentiableWithinAt
  have hsub : ball (f w) (infDist (f w) K) ⊆ Kᶜ := ball_infDist_subset_compl
  have hgi : InjOn g Kᶜ := by
    rw [← h.image]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    rw [hleft a ha, hleft b hb] at e; rw [e]
  have hder : deriv g (f w) * deriv f w = 1 := by
    have h1 := ((hgd.differentiableAt (h.closed.isOpen_compl.mem_nhds (h.notMem hw))).hasDerivAt).comp w
      (h.diff.differentiableAt (isOpen_ext.mem_nhds hw)).hasDerivAt
    have hl : (g ∘ f) =ᶠ[𝓝 w] id := by
      filter_upwards [isOpen_ext.mem_nhds hw] with u hu using hleft u hu
    exact (h1.congr_of_eventuallyEq hl.symm).unique (hasDerivAt_id w)
  have hw1 : 1 < ‖w‖ := hw
  have hw0 : 0 < ‖w‖ := by linarith
  have hp : ‖w / (‖w‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw0.le, div_self hw0.ne']
  have hq := Koebe.quarter_ball (h.dist_pos hw) (hgd.mono hsub) (hgi.mono hsub) (w := w / (‖w‖ : ℂ))
    (fun z hz e => by
      have hz' : z ∈ f '' ext := by rw [h.image]; exact hsub hz
      have : g z ∈ ext := Function.invFunOn_mem hz'
      rw [e] at this
      have this : 1 < ‖w / (‖w‖ : ℂ)‖ := this
      linarith)
  have hpw : ‖w / (‖w‖ : ℂ) - w‖ = ‖w‖ - 1 := by
    have : w / (‖w‖ : ℂ) - w = ((1 / ‖w‖ - 1 : ℝ) : ℂ) * w := by push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by
      rw [sub_nonpos, div_le_one hw0]; exact hw1.le)]
    field_simp; ring
  rw [hleft w hw, hpw] at hq
  have hn : ‖deriv g (f w)‖ * ‖deriv f w‖ = 1 := by rw [← norm_mul, hder, norm_one]
  have := mul_le_mul_of_nonneg_right hq (norm_nonneg (deriv f w))
  rw [mul_assoc, hn, mul_one] at this
  linarith

/-- Local comparison in the half disc. -/
theorem near {w v : ℂ} (hw : w ∈ ext) (hv : ‖v - w‖ ≤ (‖w‖ - 1) / 2) :
    v ∈ ext ∧ ‖deriv f v‖ ≤ 12 * ‖deriv f w‖ ∧ ‖deriv f w‖ ≤ 7 * ‖deriv f v‖ ∧
      ‖f v - f w‖ ≤ 8 * infDist (f w) K := by
  have hr : 0 < ‖w‖ - 1 := sub_pos.2 hw
  obtain ⟨h1, h2, h3⟩ := Koebe.half_ball hr (h.diff.mono (ball_subset_ext w))
    (h.inj.mono (ball_subset_ext w)) hv
  exact ⟨ball_subset_ext w (by rw [mem_ball, dist_eq_norm]; linarith), h1, h2,
    by linarith [h.le_dist hw]⟩

end ExtMap

/-- The point `exp (u + i θ)`. -/
noncomputable def pt (u θ : ℝ) : ℂ := Complex.exp ⟨u, θ⟩

lemma norm_pt (u θ : ℝ) : ‖pt u θ‖ = Real.exp u := Complex.norm_exp _

lemma pt_mem {u : ℝ} (hu : 0 < u) (θ : ℝ) : pt u θ ∈ ext := by
  change 1 < ‖pt u θ‖
  rw [norm_pt]; exact Real.one_lt_exp_iff.2 hu

lemma pt_add_two_pi (u θ : ℝ) : pt u (θ + 2 * Real.pi) = pt u θ := by
  have : (⟨u, θ + 2 * Real.pi⟩ : ℂ) = ⟨u, θ⟩ + 2 * Real.pi * I := by apply Complex.ext <;> simp
  rw [pt, pt, this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma continuous_pt (u : ℝ) : Continuous (pt u) := by
  have : pt u = fun θ : ℝ => Complex.exp (u + θ * I) := by
    ext θ; rw [pt]; congr 1; apply Complex.ext <;> simp
  rw [this]; fun_prop

/-- `min u 1 / 2 ≤ 1 - exp (-u)`. -/
lemma min_le_gap {u : ℝ} (hu : 0 < u) : min u 1 * Real.exp u ≤ 2 * (Real.exp u - 1) := by
  have h2 : min u 1 + 1 ≤ Real.exp u := by
    have := Real.add_one_le_exp u
    linarith [min_le_left u 1]
  have h3 : min u 1 ≤ 1 := min_le_right _ _
  have h4 : 0 ≤ min u 1 := le_min hu.le zero_le_one
  nlinarith

lemma norm_pt_sub_le {u θ u' θ' : ℝ} (hu : 0 < u)
    (hd : |u' - u| + |θ' - θ| ≤ min u 1 / 8) :
    ‖pt u' θ' - pt u θ‖ ≤ (‖pt u θ‖ - 1) / 2 := by
  have hm : min u 1 ≤ 1 := min_le_right _ _
  have e : pt u' θ' - pt u θ = pt u θ * (Complex.exp ⟨u' - u, θ' - θ⟩ - 1) := by
    rw [mul_sub, mul_one, pt, pt, ← Complex.exp_add]; congr 2; apply Complex.ext <;> simp
  have hn : ‖(⟨u' - u, θ' - θ⟩ : ℂ)‖ ≤ min u 1 / 8 := (Complex.norm_le_abs_re_add_abs_im _).trans hd
  have := Complex.norm_exp_sub_one_le (hn.trans (by linarith))
  rw [e, norm_mul, norm_pt]
  have h1 := min_le_gap hu
  have h2 := Real.exp_pos u
  nlinarith [mul_le_mul_of_nonneg_left this h2.le, mul_le_mul_of_nonneg_left hn h2.le]

/-- Comparison of two points in logarithmic coordinates, with factor `c`. -/
def Cmp (f : ℂ → ℂ) (K : Set ℂ) (c : ℝ) (p q : ℝ × ℝ) : Prop :=
  ‖f (pt q.1 q.2) - f (pt p.1 p.2)‖ + infDist (f (pt q.1 q.2)) K ≤ c * infDist (f (pt p.1 p.2)) K ∧
    infDist (f (pt p.1 p.2)) K ≤ c * infDist (f (pt q.1 q.2)) K

namespace Cmp
variable {f : ℂ → ℂ} {K : Set ℂ} {c c' : ℝ} {p q r : ℝ × ℝ}

lemma refl (p : ℝ × ℝ) : Cmp f K 1 p p := by simp [Cmp]

lemma trans (h1 : Cmp f K c p q) (h2 : Cmp f K c' q r) (hc : 1 ≤ c) (hc' : 1 ≤ c') :
    Cmp f K (c * c') p r := by
  obtain ⟨a1, b1⟩ := h1
  obtain ⟨a2, b2⟩ := h2
  have t := norm_sub_le_norm_sub_add_norm_sub (f (pt r.1 r.2)) (f (pt q.1 q.2)) (f (pt p.1 p.2))
  have n := norm_nonneg (f (pt q.1 q.2) - f (pt p.1 p.2))
  constructor
  · nlinarith
  · nlinarith

lemma mono (h : Cmp f K c p q) (hc : c ≤ c') : Cmp f K c' p q :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hc infDist_nonneg),
    h.2.trans (mul_le_mul_of_nonneg_right hc infDist_nonneg)⟩

end Cmp

namespace ExtMap
variable {f : ℂ → ℂ} {K : Set ℂ} (h : ExtMap f K)
include h

/-- One step in logarithmic coordinates. -/
lemma step {p q : ℝ × ℝ} (hp : 0 < p.1) (hd : |q.1 - p.1| + |q.2 - p.2| ≤ min p.1 1 / 8) :
    Cmp f K 128 p q := by
  have hw := pt_mem hp p.2
  have hv := norm_pt_sub_le hp hd
  obtain ⟨hv', -, h2, h3⟩ := h.near hw hv
  obtain ⟨-, -, h4⟩ := Koebe.half_ball (sub_pos.2 hw) (h.diff.mono (ball_subset_ext _))
    (h.inj.mono (ball_subset_ext _)) hv
  have h5 := h.le_dist hv'
  have h6 : ‖pt p.1 p.2‖ - 1 ≤ 2 * (‖pt q.1 q.2‖ - 1) := by
    have := norm_sub_norm_le (pt p.1 p.2) (pt q.1 q.2)
    rw [norm_sub_rev] at this; linarith
  have h7 : (‖pt p.1 p.2‖ - 1) * ‖deriv f (pt p.1 p.2)‖ ≤
      (2 * (‖pt q.1 q.2‖ - 1)) * (7 * ‖deriv f (pt q.1 q.2)‖) :=
    mul_le_mul h6 h2 (norm_nonneg _) (by linarith [show 1 < ‖pt q.1 q.2‖ from hv'])
  have d1 := infDist_le_infDist_add_dist (x := f (pt q.1 q.2)) (y := f (pt p.1 p.2)) (s := K)
  have d2 := infDist_le_infDist_add_dist (x := f (pt p.1 p.2)) (y := f (pt q.1 q.2)) (s := K)
  rw [dist_eq_norm] at d1
  rw [dist_comm, dist_eq_norm] at d2
  have := infDist_nonneg (x := f (pt p.1 p.2)) (s := K)
  have := infDist_nonneg (x := f (pt q.1 q.2)) (s := K)
  constructor <;> nlinarith

/-- Chain of `n` steps. -/
lemma chain (P : ℕ → ℝ × ℝ) (n : ℕ) (hP : ∀ k < n, 0 < (P k).1 ∧
    |(P (k + 1)).1 - (P k).1| + |(P (k + 1)).2 - (P k).2| ≤ min (P k).1 1 / 8) :
    Cmp f K (128 ^ n) (P 0) (P n) := by
  induction n with
  | zero => simpa using Cmp.refl (f := f) (K := K) (P 0)
  | succ n ih =>
    rw [pow_succ]
    exact (ih fun k hk => hP k (by omega)).trans (h.step (hP n (by omega)).1 (hP n (by omega)).2)
      (one_le_pow₀ (by norm_num)) (by norm_num)

/-- Horizontal move at height `u`. -/
lemma horiz {u : ℝ} (hu : 0 < u) (θ t : ℝ) (n : ℕ) (hn : 0 < n)
    (ht : |t| ≤ n * (min u 1 / 8)) : Cmp f K (128 ^ n) (u, θ) (u, θ + t) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := h.chain (fun k => (u, θ + k * (t / n))) n fun k _ => ⟨hu, by
    simp only [sub_self, abs_zero, zero_add]
    push_cast
    rw [show θ + (k + 1) * (t / n) - (θ + k * (t / n)) = t / n by ring, abs_div, abs_of_pos hn',
      div_le_iff₀ hn']
    linarith⟩
  simpa [mul_div_cancel₀ _ hn'.ne'] using this

/-- Outward radial move by the factor `(9/8)^n`. -/
lemma outward {u : ℝ} (hu : 0 < u) (θ : ℝ) (n : ℕ) (hn : u * (9 / 8) ^ n ≤ 9 / 8) :
    Cmp f K (128 ^ n) (u, θ) (u * (9 / 8) ^ n, θ) := by
  have := h.chain (fun k => (u * (9 / 8) ^ k, θ)) n fun k hk => by
    have hk0 : 0 < u * (9 / 8) ^ k := by positivity
    have hk1 : u * (9 / 8) ^ (k + 1) ≤ 9 / 8 :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) hu.le) hn
    refine ⟨hk0, ?_⟩
    simp only [sub_self, abs_zero, add_zero]
    rw [pow_succ] at hk1 ⊢
    rw [show u * ((9 / 8) ^ k * (9 / 8)) - u * (9 / 8) ^ k = u * (9 / 8) ^ k / 8 by ring,
      abs_of_pos (by positivity), min_eq_left (by linarith)]
  simpa using this

/-- Inward radial move by the factor `(9/8)^n`. -/
lemma inward {u : ℝ} (hu : 0 < u) (θ : ℝ) (n : ℕ) (hn : u * (9 / 8) ^ n ≤ 9 / 8) :
    Cmp f K (128 ^ (2 * n)) (u * (9 / 8) ^ n, θ) (u, θ) := by
  induction n with
  | zero => simpa using Cmp.refl (f := f) (K := K) (u, θ)
  | succ n ih =>
    have hle : u * (9 / 8) ^ n ≤ 9 / 8 :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) n.le_succ) hu.le) hn
    set a := u * (9 / 8) ^ n with ha
    have ha0 : 0 < a := by positivity
    have e : u * (9 / 8) ^ (n + 1) = a * (9 / 8) := by rw [ha]; ring
    rw [e] at hn ⊢
    have s1 : Cmp f K 128 (a * (9 / 8), θ) (a * (17 / 16), θ) := h.step (by simp; positivity) (by
      simp only [sub_self, abs_zero, add_zero]
      rw [show a * (17 / 16) - a * (9 / 8) = -(a / 16) by ring, abs_neg, abs_of_pos (by positivity)]
      rw [le_div_iff₀ (by norm_num)]
      exact le_min (by linarith) (by linarith))
    have s2 : Cmp f K 128 (a * (17 / 16), θ) (a, θ) := h.step (by simp; positivity) (by
      simp only [sub_self, abs_zero, add_zero]
      rw [show a - a * (17 / 16) = -(a / 16) by ring, abs_neg, abs_of_pos (by positivity)]
      rw [le_div_iff₀ (by norm_num)]
      exact le_min (by linarith) (by linarith))
    have := (s1.trans s2 (by norm_num) (by norm_num)).trans (ih hle) (by norm_num)
      (one_le_pow₀ (by norm_num))
    convert this using 1
    ring

end ExtMap

/-- Number of radial steps. -/
lemma exists_steps {s t : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ht : |t| ≤ 4) :
    ∃ n : ℕ, |t| ≤ 4 * min (s * (9 / 8) ^ n) 1 ∧ s * (9 / 8) ^ n ≤ 9 / 8 ∧
      (9 / 8 : ℝ) ^ n ≤ 1 + |t| / s := by
  classical
  have hex : ∃ n : ℕ, |t| ≤ 4 * min (s * (9 / 8) ^ n) 1 := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / s) (by norm_num : (1 : ℝ) < 9 / 8)
    refine ⟨n, ?_⟩
    rw [min_eq_right (by rw [div_lt_iff₀ hs] at hn; linarith)]; linarith
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  have hτ : 0 ≤ |t| / s := by positivity
  rcases hn : Nat.find hex with _ | n
  · simp; constructor <;> linarith
  · have hlt := not_le.1 (Nat.find_min hex (m := n) (by omega))
    rw [mul_min_of_nonneg _ _ (by norm_num), min_lt_iff] at hlt
    have h2 : 4 * (s * (9 / 8) ^ n) < |t| := by
      rcases hlt with hlt | hlt
      · exact hlt
      · linarith
    have h1 : s * (9 / 8) ^ n < 1 := by linarith
    have h3 : 4 * (9 / 8 : ℝ) ^ n ≤ |t| / s := by rw [le_div_iff₀ hs]; linarith
    have h4 : (0 : ℝ) < (9 / 8) ^ n := by positivity
    rw [pow_succ]
    constructor <;> nlinarith

/-- **Lemma 5.** Polynomial distortion along the level line of height `s`. -/
theorem ExtMap.level_distortion {f : ℂ → ℂ} {K : Set ℂ} (h : ExtMap f K) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1 / 2) (θ t : ℝ) (ht : |t| ≤ 4) :
    ‖f (pt s (θ + t)) - f (pt s θ)‖ ≤ 128 ^ 32 * (1 + |t| / s) ^ 126 * infDist (f (pt s θ)) K ∧
      infDist (f (pt s θ)) K ≤ 128 ^ 32 * (1 + |t| / s) ^ 126 * infDist (f (pt s (θ + t))) K := by
  obtain ⟨n, h1, h2, h3⟩ := exists_steps hs (by linarith) ht
  have hpos : 0 < s * (9 / 8) ^ n := by positivity
  have c1 := h.outward hs θ n h2
  have c2 := h.horiz hpos θ t 32 (by norm_num) (by push_cast; linarith)
  have c3 := h.inward hs (θ + t) n h2
  have o1 : (1 : ℝ) ≤ 128 ^ n := one_le_pow₀ (by norm_num)
  have o2 : (1 : ℝ) ≤ 128 ^ 32 := one_le_pow₀ (by norm_num)
  have o3 : (1 : ℝ) ≤ 128 ^ (2 * n) := one_le_pow₀ (by norm_num)
  have c := (c1.trans c2 o1 o2).trans c3 (one_le_mul_of_one_le_of_one_le o1 o2) o3
  have hb : (128 : ℝ) ^ n * 128 ^ 32 * 128 ^ (2 * n) ≤ 128 ^ 32 * (1 + |t| / s) ^ 126 := by
    have e1 : (128 : ℝ) ^ n * 128 ^ 32 * 128 ^ (2 * n) = 128 ^ 32 * 128 ^ (3 * n) := by ring
    have e2 : (128 : ℝ) ^ (3 * n) ≤ ((9 / 8 : ℝ) ^ n) ^ 126 := by
      rw [← pow_mul, mul_comm n, pow_mul, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
    rw [e1]
    gcongr
    exact e2.trans (pow_le_pow_left₀ (by positivity) h3 _)
  obtain ⟨a, b⟩ := c.mono hb
  exact ⟨by simp only at a; linarith [infDist_nonneg (x := f (pt s (θ + t))) (s := K)], b⟩

end WidomContinuum.Proof.Geom

end

section

/-! # Basic facts about the lemniscate setting -/

open Set Metric Filter Complex
open scoped Real

namespace WidomContinuum.Proof.Ker

open WidomContinuum.Proof.Core

lemma isOpen_ext : IsOpen ext := isOpen_lt continuous_const continuous_norm

lemma norm_wpt (s θ : ℝ) : ‖wpt s θ‖ = Real.exp s := by simp [wpt, Complex.norm_exp]

lemma wpt_mem {s : ℝ} (hs : 0 < s) (θ : ℝ) : wpt s θ ∈ ext := by
  change 1 < ‖wpt s θ‖
  rw [norm_wpt]; exact Real.one_lt_exp_iff.2 hs

lemma continuous_wpt (s : ℝ) : Continuous (wpt s) := by unfold wpt; fun_prop

lemma continuous_pt (E : Setting) {s : ℝ} (hs : 0 < s) : Continuous (E.pt s) :=
  E.holo.continuousOn.comp_continuous (continuous_wpt s) (wpt_mem hs)

lemma continuous_dist (E : Setting) {s : ℝ} (hs : 0 < s) : Continuous (E.dist s) :=
  (continuous_infDist_pt _).comp (continuous_pt E hs)

lemma psi_notMem (E : Setting) {w : ℂ} (hw : w ∈ ext) : E.ψ w ∉ E.L := by
  have : E.ψ w ∈ (lemniscate E.x)ᶜ := E.image ▸ mem_image_of_mem E.ψ hw
  exact this

lemma dist_pos (E : Setting) {s : ℝ} (hs : 0 < s) (θ : ℝ) : 0 < E.dist s θ :=
  (E.compact.isClosed.notMem_iff_infDist_pos E.connected.nonempty).1 (psi_notMem E (wpt_mem hs θ))

lemma dist_le_norm (E : Setting) (s θ : ℝ) {z : ℂ} (hz : z ∈ E.L) :
    E.dist s θ ≤ ‖E.pt s θ - z‖ := by
  rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hz

lemma root_mem (E : Setting) (i : Fin E.N) : E.x i ∈ E.L := by
  change ∏ j, ‖E.x i - E.x j‖ ≤ 1
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp)]
  exact zero_le_one

lemma inv_mem_ball {w : ℂ} (hw : w ∈ ext) : w⁻¹ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_inv]
  exact inv_lt_one_of_one_lt₀ hw

lemma inv_mem_ext {u : ℂ} (hu : u ≠ 0) (h : u ∈ ball (0 : ℂ) 1) : u⁻¹ ∈ ext := by
  rw [mem_ball_zero_iff] at h
  change 1 < ‖u⁻¹‖
  rw [norm_inv]
  exact (one_lt_inv₀ (norm_pos_iff.2 hu)).2 h

lemma h_sub_eq (E : Setting) {u : ℂ} (hu : u ≠ 0) (h : u ∈ ball (0 : ℂ) 1) (z : ℂ) :
    E.h u - z * u = u * (E.ψ u⁻¹ - z) := by
  rw [E.h_eq _ (inv_mem_ext hu h), inv_inv]
  field_simp

lemma h_sub_ne (E : Setting) {u z : ℂ} (h : u ∈ ball (0 : ℂ) 1) (hz : z ∈ E.L) :
    E.h u - z * u ≠ 0 := by
  by_cases hu : u = 0
  · simp [hu, E.h_zero]
  rw [h_sub_eq E hu h]
  exact mul_ne_zero hu (sub_ne_zero.2 fun e => psi_notMem E (inv_mem_ext hu h) (e ▸ hz))

lemma hasDerivAt_h_sub (E : Setting) {u : ℂ} (h : u ∈ ball (0 : ℂ) 1) (z : ℂ) :
    HasDerivAt (fun u => E.h u - z * u) (deriv E.h u - z) u := by
  have h1 := (E.h_holo.differentiableAt (isOpen_ball.mem_nhds h)).hasDerivAt
  simpa using h1.fun_sub ((hasDerivAt_id' u).const_mul z)

/-- `1 / (ψ w - z)` in the inverted coordinate. -/
lemma inv_psi_sub (E : Setting) {w : ℂ} (hw : w ∈ ext) (z : ℂ) :
    (E.ψ w - z)⁻¹ = w⁻¹ / (E.h w⁻¹ - z * w⁻¹) := by
  have hw0 : w ≠ 0 := by
    rintro rfl; have : 1 < ‖(0 : ℂ)‖ := hw; norm_num at this
  rw [h_sub_eq E (inv_ne_zero hw0) (inv_mem_ball hw), inv_inv, div_mul_eq_div_div,
    div_self (inv_ne_zero hw0), one_div]

end WidomContinuum.Proof.Ker

end

section

/-! # Distortion, diameter and packing -/

open Set Metric Filter Complex MeasureTheory
open scoped Real

namespace WidomContinuum.Proof.Ker

open WidomContinuum.Proof.Core

lemma extMap (E : Setting) : Geom.ExtMap E.ψ E.L :=
  ⟨E.holo, E.inj, E.image, E.compact.isClosed, E.connected.nonempty⟩

lemma wpt_eq_pt (s θ : ℝ) : wpt s θ = Geom.pt s θ := by
  rw [wpt, Geom.pt, mk_eq_add_mul_I]

/-! ### Diameter -/

lemma diam_le (E : Setting) {a c : ℂ} (ha : a ∈ E.L) (hc : c ∈ E.L) : ‖c - a‖ ≤ 4 := by
  by_cases hca : c = a
  · simp [hca]
  have hca' : c - a ≠ 0 := sub_ne_zero.2 hca
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd := fun u (hu : u ∈ ball (0 : ℂ) 1) =>
    (hasDerivAt_id' u).fun_div (hasDerivAt_h_sub E hu a) (h_sub_ne E hu ha)
  have hval : ∀ u ∈ ball (0 : ℂ) 1, u ≠ 0 → u / (E.h u - a * u) = (E.ψ u⁻¹ - a)⁻¹ := by
    intro u hu hu0
    rw [inv_psi_sub E (inv_mem_ext hu0 hu), inv_inv]
  have hq := Geom.Koebe.quarter (f := fun u => u / (E.h u - a * u))
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt) ?_ (w := (c - a)⁻¹) ?_
  · rw [(hd 0 h0).deriv] at hq
    simp only [E.h_zero, mul_zero, sub_zero, one_mul, zero_mul, one_pow, div_one,
      norm_one, norm_inv] at hq
    rwa [← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.2 hca'), one_mul] at hq
  · intro u hu v hv huv
    simp only at huv
    have key : ∀ u ∈ ball (0 : ℂ) 1, u / (E.h u - a * u) = 0 → u = 0 := fun u hu e =>
      (div_eq_zero_iff.1 e).resolve_right (h_sub_ne E hu ha)
    by_cases hu0 : u = 0
    · subst hu0; exact (key v hv (by simpa using huv.symm)).symm
    by_cases hv0 : v = 0
    · subst hv0; exact key u hu (by simpa using huv)
    rw [hval u hu hu0, hval v hv hv0] at huv
    exact inv_injective (E.inj (inv_mem_ext hu0 hu) (inv_mem_ext hv0 hv)
      (sub_left_injective (inv_injective huv)))
  · intro u hu e
    by_cases hu0 : u = 0
    · subst hu0; exact inv_ne_zero hca' (by simpa using e.symm)
    rw [hval u hu hu0] at e
    have : E.ψ u⁻¹ = c := sub_left_injective (inv_injective e)
    exact psi_notMem E (inv_mem_ext hu0 hu) (this ▸ hc)

lemma exp_le_two {s : ℝ} (hs : s ≤ 1 / 2) : Real.exp s ≤ 2 := by
  have := Real.add_one_le_exp (-s)
  rw [Real.exp_neg] at this
  have h1 : (1 / 2 : ℝ) ≤ (Real.exp s)⁻¹ := by linarith
  rw [inv_eq_one_div, le_div_iff₀ (Real.exp_pos s)] at h1
  linarith

lemma dist_le_exp (E : Setting) {s : ℝ} (hs : 0 < s) (θ : ℝ) : E.dist s θ ≤ Real.exp s := by
  have hN : E.N ≠ 0 := by have := E.N_pos; omega
  have e : ∏ i, ‖E.pt s θ - E.x i‖ = Real.exp s ^ E.N := by
    rw [← norm_prod, Setting.pt, E.eval _ (wpt_mem hs θ), norm_pow, norm_wpt]
  refine le_of_pow_le_pow_left₀ hN (Real.exp_pos s).le ?_
  rw [← e]
  calc E.dist s θ ^ E.N = ∏ _i : Fin E.N, E.dist s θ := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => infDist_nonneg)
      fun i _ => dist_le_norm E s θ (root_mem E i)

lemma pt_sub_le (E : Setting) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1 / 2) (θ : ℝ) {z : ℂ}
    (hz : z ∈ E.L) : ‖E.pt s θ - z‖ ≤ 6 := by
  obtain ⟨y, hy, hd⟩ := E.compact.isClosed.exists_infDist_eq_dist E.connected.nonempty (E.pt s θ)
  have h1 : ‖E.pt s θ - y‖ ≤ 2 := by
    rw [← dist_eq_norm, ← hd]; exact (dist_le_exp E hs θ).trans (exp_le_two hs1)
  linarith [norm_sub_le_norm_sub_add_norm_sub (E.pt s θ) y z, diam_le E hz hy]

/-! ### Packing -/

lemma eq_of_exp_eq {x y : ℂ} (hx : x.im ∈ Ioo 0 (2 * π)) (hy : y.im ∈ Ioo 0 (2 * π))
    (h : exp x = exp y) : x = y := by
  obtain ⟨n, rfl⟩ := exp_eq_exp_iff_exists_int.1 h
  have him : (y + n * (2 * π * I)).im = y.im + n * (2 * π) := by simp
  rw [him] at hx
  have hp := Real.pi_pos
  have hn : n = 0 := by
    rcases lt_trichotomy n 0 with h | h | h
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      nlinarith [hx.1, hy.2]
    · exact h
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith [hx.2, hy.1]
  simp [hn]

/-- Local control in the strip above the level line. -/
lemma strip_control (E : Setting) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1 / 2) {w : ℂ}
    (hw : w.re ∈ Ioo s (s + s / 8)) :
    exp w ∈ ext ∧ E.dist s w.im ≤ 56 * s * ‖deriv E.ψ (exp w) * exp w‖ ∧
      ‖E.ψ (exp w) - E.pt s w.im‖ ≤ 8 * E.dist s w.im := by
  have hE := extMap E
  have hmem := Geom.pt_mem hs w.im
  have hnear : ‖exp w - Geom.pt s w.im‖ ≤ (‖Geom.pt s w.im‖ - 1) / 2 := by
    refine Geom.norm_pt_sub_le (u' := w.re) (θ' := w.im) hs ?_
    rw [sub_self, abs_zero, add_zero, abs_of_pos (sub_pos.2 hw.1), min_eq_left (by linarith)]
    linarith [hw.2]
  obtain ⟨h1, -, h3, h4⟩ := hE.near hmem hnear
  have h5 := hE.dist_le hmem
  rw [Geom.norm_pt] at h5
  have hgap : Real.exp s - 1 ≤ 2 * s := by
    have := Real.add_one_le_exp (-s)
    rw [Real.exp_neg] at this
    have h6 := mul_le_mul_of_nonneg_right this (Real.exp_pos s).le
    rw [inv_mul_cancel₀ (Real.exp_pos s).ne'] at h6
    nlinarith [exp_le_two hs1]
  have h7 : 1 ≤ ‖exp w‖ := le_of_lt h1
  have e1 : E.pt s w.im = E.ψ (Geom.pt s w.im) := by rw [Setting.pt, wpt_eq_pt]
  rw [Setting.dist, e1]
  refine ⟨h1, ?_, h4⟩
  have h8 : ‖deriv E.ψ (exp w)‖ ≤ ‖deriv E.ψ (exp w) * exp w‖ := by
    rw [norm_mul]; exact le_mul_of_one_le_right (norm_nonneg _) h7
  have h9 := mul_le_mul hgap (h3.trans (mul_le_mul_of_nonneg_left h8 (by norm_num)))
    (norm_nonneg _) (by positivity)
  linarith

lemma lintegral_rect_lower {g : ℝ → ENNReal} (hg : Measurable g) {a b : ℝ} :
    ENNReal.ofReal (b - a) * ∫⁻ θ in Ioo 0 (2 * π), g θ ≤
      ∫⁻ w in Ioo a b ×ℂ Ioo 0 (2 * π), g w.im := by
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' (Ioo a b ×ℂ Ioo 0 (2 * π)) =
      Ioo a b ×ˢ Ioo 0 (2 * π) := rfl
  rw [← hmp.setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding, hpre, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  have := lintegral_prod_mul (μ := volume.restrict (Ioo a b))
    (ν := volume.restrict (Ioo 0 (2 * π))) (f := fun _ => 1) aemeasurable_const hg.aemeasurable
  simp only [one_mul, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo] at this
  exact this.ge

/-- **Lemma 7** (packing). -/
lemma packing (E : Setting) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1 / 2) :
    Packing (10 ^ 8) s (E.pt s) (E.dist s) := by
  classical
  intro c R hR
  set A : Set ℝ := {θ | ‖E.pt s θ - c‖ ≤ R ∧ E.dist s θ ≤ R} with hA
  have hAm : MeasurableSet A :=
    (measurableSet_le ((continuous_pt E hs).sub continuous_const).norm.measurable
      measurable_const).inter (measurableSet_le (continuous_dist E hs).measurable measurable_const)
  set g : ℝ → ℝ := A.indicator fun θ => E.dist s θ ^ 2 with hg
  have hgm : Measurable g := ((continuous_dist E hs).measurable.pow_const 2).indicator hAm
  have hg0 : ∀ θ, 0 ≤ g θ := fun θ => indicator_nonneg (fun _ _ => by positivity) θ
  have hgeq : (fun θ => if ‖E.pt s θ - c‖ ≤ R ∧ E.dist s θ ≤ R then E.dist s θ ^ 2 else 0) = g := by
    funext θ; simp [hg, hA, indicator_apply]
  have hgi : IntegrableOn g (Ioo 0 (2 * π)) := by
    refine Integrable.indicator ?_ hAm
    exact (((continuous_dist E hs).pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  set D : Set ℂ := {w | w.re ∈ Ioo s (s + s / 8) ∧ w.im ∈ Ioo 0 (2 * π) ∧ w.im ∈ A} with hD
  have hDm : MeasurableSet D :=
    (measurableSet_Ioo.preimage measurable_re).inter
      ((measurableSet_Ioo.inter hAm).preimage measurable_im)
  have hder : ∀ w ∈ D, HasDerivAt (fun w => E.ψ (exp w)) (deriv E.ψ (exp w) * exp w) w :=
    fun w hw => ((E.holo.differentiableAt (isOpen_ext.mem_nhds
      (strip_control E hs hs1 hw.1).1)).hasDerivAt).comp w (hasDerivAt_exp w)
  have harea := lintegral_abs_det_fderiv_le_addHaar_image volume hDm
    (f' := fun w => (ContinuousLinearMap.toSpanSingleton ℂ
      (deriv E.ψ (exp w) * exp w)).restrictScalars ℝ)
    (fun w hw => ((hder w hw).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
    fun x hx y hy e => eq_of_exp_eq hx.2.1 hy.2.1
      (E.inj (strip_control E hs hs1 hx.1).1 (strip_control E hs hs1 hy.1).1 e)
  simp only [Geom.Koebe.Cyl.abs_det_smulRight] at harea
  have hup : volume ((fun w => E.ψ (exp w)) '' D) ≤ ENNReal.ofReal (400 * R ^ 2) := by
    have hsub : (fun w => E.ψ (exp w)) '' D ⊆ closedBall c (9 * R) := by
      rintro _ ⟨w, hw, rfl⟩
      rw [mem_closedBall, dist_eq_norm]
      obtain ⟨a1, a2⟩ := hw.2.2
      linarith [(strip_control E hs hs1 hw.1).2.2,
        norm_sub_le_norm_sub_add_norm_sub (E.ψ (exp w)) (E.pt s w.im) c]
    refine (measure_mono hsub).trans ?_
    rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity), NNReal.coe_real_pi]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_lt_four, sq_nonneg R])
  have hrect : MeasurableSet (Ioo s (s + s / 8) ×ℂ Ioo 0 (2 * π)) :=
    (measurableSet_Ioo.preimage measurable_re).inter (measurableSet_Ioo.preimage measurable_im)
  have hlow : ∫⁻ w in Ioo s (s + s / 8) ×ℂ Ioo 0 (2 * π),
      ENNReal.ofReal (g w.im / (56 * s) ^ 2) ≤ ENNReal.ofReal (400 * R ^ 2) := by
    refine le_trans ?_ (harea.trans hup)
    rw [← lintegral_indicator hDm, ← lintegral_indicator hrect]
    refine lintegral_mono fun w => ?_
    by_cases hw : w ∈ Ioo s (s + s / 8) ×ℂ Ioo 0 (2 * π)
    · rw [indicator_of_mem hw]
      by_cases hwA : w.im ∈ A
      · rw [indicator_of_mem (show w ∈ D from ⟨hw.1, hw.2, hwA⟩), hg, indicator_of_mem hwA,
          ← div_pow]
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity [dist_pos E hs w.im]) ?_ 2)
        rw [div_le_iff₀' (by positivity)]
        exact (strip_control E hs hs1 hw.1).2.1
      · simp [hg, indicator_of_notMem hwA]
    · rw [indicator_of_notMem hw]; exact zero_le
  have hfin := (lintegral_rect_lower (g := fun θ => ENNReal.ofReal (g θ / (56 * s) ^ 2))
    (hgm.div_const _).ennreal_ofReal).trans hlow
  rw [← ofReal_integral_eq_lintegral_ofReal (hgi.div_const _)
      (Eventually.of_forall fun θ => div_nonneg (hg0 θ) (by positivity)),
    ← ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_le_ofReal_iff (by positivity),
    integral_div] at hfin
  rw [hgeq, circ, intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
  have e : (s + s / 8 - s) * ((∫ θ in Ioo 0 (2 * π), g θ) / (56 * s) ^ 2) =
      (∫ θ in Ioo 0 (2 * π), g θ) / (25088 * s) := by field_simp; ring
  rw [e, div_le_iff₀ (by positivity)] at hfin
  nlinarith [mul_pos hs (pow_pos hR 2)]

/-- The distortion part `DistortionC` holds. -/
theorem distortion : DistortionC := by
  have hC : (10 : ℝ) ^ 8 ≤ 128 ^ 32 := by norm_num
  refine ⟨128 ^ 32, 6, 126, by positivity, by norm_num, fun E =>
    ⟨fun a ha c hc => (diam_le E hc ha).trans (by norm_num), fun s hs hs1 =>
      ⟨fun θ z hz => pt_sub_le E hs hs1 θ hz, fun θ => ?_, fun θ t ht => ?_, fun c R hR => ?_⟩⟩⟩
  · have h := (extMap E).le_dist (w := wpt s θ) (wpt_mem hs θ)
    rw [norm_wpt] at h
    have h1 : s * ‖deriv E.ψ (wpt s θ)‖ ≤ (Real.exp s - 1) * ‖deriv E.ψ (wpt s θ)‖ :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp s]) (norm_nonneg _)
    have h2 : 4 * E.dist s θ ≤ 128 ^ 32 * E.dist s θ :=
      mul_le_mul_of_nonneg_right (le_trans (by norm_num) hC) infDist_nonneg
    exact h1.trans (h.trans h2)
  · simp only [Setting.dist, Setting.pt, wpt_eq_pt]
    exact (extMap E).level_distortion hs hs1 θ t (ht.trans Real.pi_le_four)
  · exact (packing E hs hs1 c R hR).trans (by gcongr)

end WidomContinuum.Proof.Ker

end
