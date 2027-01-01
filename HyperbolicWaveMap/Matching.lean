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

public import HyperbolicWaveMap.Spiral

/-!
# Matching of the two families

The Poincaré–Miranda theorem and the matching of the forward and backward families.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

@[expose] public section

section
/-!
## Poincaré–Miranda and the closing step of the matching (Section 7)
-/

open Set Filter Topology Real

namespace WaveMapProof.Fwd

noncomputable section

/-- Clamp `x` to `[l, u]`. -/
def clamp (l u x : ℝ) : ℝ := max l (min u x)

theorem clamp_mem {l u : ℝ} (h : l ≤ u) (x : ℝ) : clamp l u x ∈ Icc l u :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem eq_zero_of_clamp {l u x f : ℝ} (hx : x ∈ Icc l u) (h : clamp l u (x - f) = x)
    (hl : x = l → f ≤ 0) (hu : x = u → 0 ≤ f) : f = 0 := by
  unfold clamp at h
  rcases lt_trichotomy f 0 with hf | hf | hf
  · exfalso
    rcases le_total u (x - f) with h1 | h1
    · rw [min_eq_left h1, max_eq_right (hx.1.trans hx.2)] at h
      linarith [hu h.symm]
    · rw [min_eq_right h1, max_eq_right (by linarith [hx.1])] at h
      linarith
  · exact hf
  · exfalso
    rw [min_eq_right (by linarith [hx.2])] at h
    rcases le_total l (x - f) with h1 | h1
    · rw [max_eq_right h1] at h; linarith
    · rw [max_eq_left h1] at h; linarith [hl h.symm]

/-- **Poincaré–Miranda theorem** on a box in `ι → ℝ`. -/
theorem miranda {ι : Type*} [Fintype ι] {l u : ι → ℝ} (hlu : l ≤ u) {F : (ι → ℝ) → ι → ℝ}
    (hF : ContinuousOn F (Icc l u))
    (hl : ∀ x ∈ Icc l u, ∀ i, x i = l i → F x i ≤ 0)
    (hu : ∀ x ∈ Icc l u, ∀ i, x i = u i → 0 ≤ F x i) :
    ∃ x ∈ Icc l u, F x = 0 := by
  obtain ⟨x, hx, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (C := Icc l u) (f := fun x i => clamp (l i) (u i) (x i - F x i)) isCompact_Icc
    (convex_Icc l u) ⟨l, left_mem_Icc.2 hlu⟩
    (continuousOn_pi.2 fun i => by
      unfold clamp
      have h1 : ContinuousOn (fun x : ι → ℝ => x i) (Icc l u) := (continuous_apply i).continuousOn
      have h2 : ContinuousOn (fun x : ι → ℝ => F x i) (Icc l u) :=
        (continuous_apply i).comp_continuousOn hF
      exact (continuous_const.max continuous_id).comp_continuousOn
        ((continuous_const.min continuous_id).comp_continuousOn (h1.fun_sub h2)))
    (fun x _ => ⟨fun i => (clamp_mem (hlu i) _).1, fun i => (clamp_mem (hlu i) _).2⟩)
  exact ⟨x, hx, funext fun i => eq_zero_of_clamp ⟨hx.1 i, hx.2 i⟩ (congrFun hfix i)
    (hl x hx i) (hu x hx i)⟩

theorem om_bounds : 1.3 < om ∧ om < 1.35 := by
  have := om_sq; have := om_pos
  constructor <;> nlinarith

theorem lam_mul_re (a : ℝ) : (lam * a).re = -a / 2 := by simp [lam]; ring
theorem lam_mul_im (a : ℝ) : (lam * a).im = om * a := by simp [lam]

theorem exp_lam_re (a : ℝ) : (Complex.exp (lam * a)).re = exp (-a / 2) * cos (om * a) := by
  rw [Complex.exp_re, lam_mul_re, lam_mul_im]

theorem exp_lam_im (a : ℝ) : (Complex.exp (lam * a)).im = exp (-a / 2) * sin (om * a) := by
  rw [Complex.exp_im, lam_mul_re, lam_mul_im]

theorem norm_exp_lam (a : ℝ) : ‖Complex.exp (lam * a)‖ = exp (-a / 2) := by
  rw [Complex.norm_exp]; congr 1; simp [lam]; ring

/-- Real part of `e^{λa}` on `|a| ≤ 1/5`. -/
theorem re_exp_lam_bounds {a : ℝ} (ha : |a| ≤ 1 / 5) :
    0.85 ≤ (Complex.exp (lam * a)).re ∧ (Complex.exp (lam * a)).re ≤ 1.15 := by
  rw [exp_lam_re]
  obtain ⟨w1, w2⟩ := om_bounds
  rw [abs_le] at ha
  have e1 : 0.9 ≤ exp (-a / 2) := by linarith [add_one_le_exp (-a / 2)]
  have e2 : exp (-a / 2) ≤ 1.15 := by
    have h := add_one_le_exp (a / 2)
    have h' : exp (-a / 2) * exp (a / 2) = 1 := by rw [← exp_add]; ring_nf; simp
    nlinarith [exp_pos (-a / 2)]
  have hx : (om * a) ^ 2 ≤ 0.08 := by
    have : a ^ 2 ≤ 1 / 25 := by nlinarith
    rw [mul_pow, om_sq]; nlinarith
  have c1 : 0.96 ≤ cos (om * a) := by linarith [one_sub_sq_div_two_le_cos (x := om * a)]
  have c2 := cos_le_one (om * a)
  constructor <;> nlinarith

theorem im_exp_lam_pos : 0.12 ≤ (Complex.exp (lam * (1 / 5 : ℝ))).im := by
  rw [exp_lam_im]
  obtain ⟨w1, w2⟩ := om_bounds
  have e1 : 0.9 ≤ exp (-(1 / 5) / 2) := by linarith [add_one_le_exp (-(1 / 5) / 2)]
  have s1 := sin_ge_sub_cube (x := om * (1 / 5)) (by positivity)
  have s2 : (om * (1 / 5)) ^ 3 ≤ 0.03 := by
    have : om * (1 / 5) ≤ 0.3 := by linarith
    have := pow_le_pow_left₀ (by positivity) this 3
    linarith
  have s3 : 0.2 ≤ sin (om * (1 / 5)) := by linarith
  nlinarith

theorem im_exp_lam_neg : (Complex.exp (lam * (-(1 / 5) : ℝ))).im ≤ -0.12 := by
  rw [exp_lam_im]
  obtain ⟨w1, w2⟩ := om_bounds
  have e1 : 1 ≤ exp (-(-(1 / 5)) / 2) := by linarith [add_one_le_exp (-(-(1 / 5)) / 2)]
  have s1 := sin_ge_sub_cube (x := om * (1 / 5)) (by positivity)
  have s2 : (om * (1 / 5)) ^ 3 ≤ 0.03 := by
    have : om * (1 / 5) ≤ 0.3 := by linarith
    have := pow_le_pow_left₀ (by positivity) this 3
    linarith
  have s3 : 0.2 ≤ sin (om * (1 / 5)) := by linarith
  rw [show om * -(1 / 5) = -(om * (1 / 5)) by ring, sin_neg]
  nlinarith

/-- The matching box `|a| ≤ 1/5`, `|b| ≤ 1/2`, `|θ| ≤ 3/2 |κ| + 1`. -/
def boxLo (κ : ℝ) : Fin 3 → ℝ := ![-(1 / 5), -(1 / 2), -(3 / 2 * |κ| + 1)]
def boxHi (κ : ℝ) : Fin 3 → ℝ := ![1 / 5, 1 / 2, 3 / 2 * |κ| + 1]

theorem mem_box {κ : ℝ} {x : Fin 3 → ℝ} :
    x ∈ Icc (boxLo κ) (boxHi κ) ↔ |x 0| ≤ 1 / 5 ∧ |x 1| ≤ 1 / 2 ∧ |x 2| ≤ 3 / 2 * |κ| + 1 := by
  simp only [mem_Icc, Pi.le_def, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1 0, h2 0⟩, ⟨h1 1, h2 1⟩, ⟨h1 2, h2 2⟩⟩
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩
    constructor <;> intro i <;> fin_cases i <;> assumption

/-- Closing step: a continuous perturbation of the leading matching map has a zero in the box. -/
theorem exists_match_zero (κ : ℝ) {D : (Fin 3 → ℝ) → ℂ} {Gm : (Fin 3 → ℝ) → ℝ}
    (hD : ContinuousOn D (Icc (boxLo κ) (boxHi κ)))
    (hG : ContinuousOn Gm (Icc (boxLo κ) (boxHi κ)))
    (hD' : ∀ x ∈ Icc (boxLo κ) (boxHi κ),
      ‖D x - (((1 + x 1 : ℝ) : ℂ) - Complex.exp (lam * x 0))‖ ≤ 1 / 10)
    (hG' : ∀ x ∈ Icc (boxLo κ) (boxHi κ), |Gm x - (x 2 + κ * (1 + x 1))| ≤ 1 / 2) :
    ∃ x ∈ Icc (boxLo κ) (boxHi κ), D x = 0 ∧ Gm x = 0 := by
  have hlu : boxLo κ ≤ boxHi κ := by
    have : (0 : Fin 3 → ℝ) ∈ Icc (boxLo κ) (boxHi κ) := by
      rw [mem_box]; simp; positivity
    exact this.1.trans this.2
  have parts : ∀ x ∈ Icc (boxLo κ) (boxHi κ),
      |(D x).re - (1 + x 1 - (Complex.exp (lam * x 0)).re)| ≤ 1 / 10 ∧
      |(D x).im + (Complex.exp (lam * x 0)).im| ≤ 1 / 10 := by
    intro x hx
    have h := hD' x hx
    have h1 := (Complex.abs_re_le_norm _).trans h
    have h2 := (Complex.abs_im_le_norm _).trans h
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_sub, sub_neg_eq_add] at h1 h2
    exact ⟨h1, h2⟩
  have kb : ∀ x ∈ Icc (boxLo κ) (boxHi κ), |κ * (1 + x 1)| ≤ 3 / 2 * |κ| := by
    intro x hx
    have := abs_le.1 (mem_box.1 hx).2.1
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + x 1), mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  obtain ⟨x, hx, h0⟩ := miranda hlu (F := fun x => ![-(D x).im, (D x).re, Gm x])
    (continuousOn_pi.2 fun i => by
      fin_cases i
      · show ContinuousOn (fun x => -(D x).im) _
        exact (Complex.continuous_im.comp_continuousOn hD).fun_neg
      · show ContinuousOn (fun x => (D x).re) _
        exact Complex.continuous_re.comp_continuousOn hD
      · show ContinuousOn Gm _
        exact hG)
    (fun x hx i hi => by
      obtain ⟨p1, p2⟩ := parts x hx
      rw [abs_le] at p1 p2
      have r := re_exp_lam_bounds (mem_box.1 hx).1
      have g := abs_le.1 (hG' x hx)
      have k := abs_le.1 (kb x hx)
      fin_cases i <;> simp [boxLo] at hi ⊢
      · rw [hi] at p2; linarith [im_exp_lam_neg]
      · linarith
      · linarith)
    (fun x hx i hi => by
      obtain ⟨p1, p2⟩ := parts x hx
      rw [abs_le] at p1 p2
      have r := re_exp_lam_bounds (mem_box.1 hx).1
      have g := abs_le.1 (hG' x hx)
      have k := abs_le.1 (kb x hx)
      fin_cases i <;> simp [boxHi] at hi ⊢
      · rw [hi] at p2; linarith [im_exp_lam_pos]
      · linarith
      · linarith)
  refine ⟨x, hx, Complex.ext ?_ ?_, ?_⟩
  · simpa using congrFun h0 1
  · simpa using congrFun h0 0
  · simpa using congrFun h0 2

/-- Arbitrarily large `τ` at which `C e^{λτ}` is a positive multiple of `K`. -/
theorem exists_phase {C K : ℂ} (hC : C ≠ 0) (hK : K ≠ 0) (T : ℝ) :
    ∃ τ, T ≤ τ ∧ C * Complex.exp (lam * τ) = ((‖C‖ / ‖K‖ * exp (-τ / 2) : ℝ) : ℂ) * K := by
  set φ := Complex.arg (C / K)
  have w := om_pos
  obtain ⟨n, hn⟩ := exists_nat_ge ((om * T + φ) / (2 * π))
  set τ := (2 * π * n - φ) / om with hτ
  have hωτ : om * τ = 2 * π * n - φ := by rw [hτ]; field_simp
  refine ⟨τ, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)] at hn
    rw [hτ, le_div_iff₀ w]; linarith
  · have hne : C / K ≠ 0 := div_ne_zero hC hK
    have h1 : Complex.exp (lam * τ) = (exp (-τ / 2) : ℂ) * Complex.exp (-(φ * Complex.I)) := by
      have : lam * τ = ((-τ / 2 : ℝ) : ℂ) + ((-(φ * Complex.I)) + n * (2 * π * Complex.I)) := by
        apply Complex.ext
        · simp [lam]; ring
        · simp [lam]; rw [hωτ]; ring
      rw [this, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one,
        Complex.ofReal_exp]
    have h2 : C / K = ((‖C‖ / ‖K‖ : ℝ) : ℂ) * Complex.exp (φ * Complex.I) := by
      rw [← norm_div]; exact (Complex.norm_mul_exp_arg_mul_I _).symm
    have h3 : Complex.exp (φ * Complex.I) * Complex.exp (-(φ * Complex.I)) = 1 := by
      rw [← Complex.exp_add]; simp
    have h4 : C = ((‖C‖ / ‖K‖ : ℝ) : ℂ) * Complex.exp (φ * Complex.I) * K := by
      rw [← h2, div_mul_cancel₀ _ hK]
    rw [h1, Complex.ofReal_mul]
    generalize ((‖C‖ / ‖K‖ : ℝ) : ℂ) = m at h4 ⊢
    rw [h4]
    linear_combination (m * (exp (-τ / 2) : ℂ) * K) * h3

end

end WaveMapProof.Fwd
end

section
/-! ## Matching of the forward and backward families (Section 7) -/

open Set Filter Topology Real
open WaveMapProof.Frame (Forward Backward Matched IsSol RegCenter RegCone fwdBox bwdBox ContAt sc)

namespace WaveMapProof.Fwd

noncomputable section

/-- Equality of amplitudes and of `p` gives equality of the states. -/
theorem eq_of_amp_eq {G q p G' q' p' : ℝ → ℝ} {t : ℝ}
    (h : WaveMapProof.Frame.amp G q p t = WaveMapProof.Frame.amp G' q' p' t) (hp : p t = p' t) :
    G t = G' t ∧ q t = q' t := by
  have h' : amp (G t - exp t * p t - 1) (q t - 1) = amp (G' t - exp t * p' t - 1) (q' t - 1) :=
    mul_left_cancel₀ (Complex.exp_ne_zero _) h
  have h1 := congrArg xiOf h'
  have h2 := congrArg hOf h'
  rw [xiOf_amp, xiOf_amp, hp] at h1
  rw [hOf_amp, hOf_amp] at h2
  constructor <;> linarith

/-- Left piece up to `m`, right piece after. -/
def glue (m : ℝ) (f g : ℝ → ℝ) (s : ℝ) : ℝ := if s ≤ m then f s else g s

theorem glue_left {m s : ℝ} {f g : ℝ → ℝ} (h : s ≤ m) : glue m f g s = f s := ite_eq_left h

theorem glue_right {m s : ℝ} {f g : ℝ → ℝ} (hm : f m = g m) (h : m ≤ s) : glue m f g s = g s := by
  unfold glue
  split_ifs with h'
  · rw [le_antisymm h' h, hm]
  · rfl

theorem glue_hasDerivAt {f g : ℝ → ℝ} {m t d : ℝ} (hm : f m = g m)
    (hf : t ≤ m → HasDerivAt f d t) (hg : m ≤ t → HasDerivAt g d t) :
    HasDerivAt (glue m f g) d t := by
  have L : ∀ s, s ≤ m → glue m f g s = f s := fun s hs => glue_left hs
  have R : ∀ s, m ≤ s → glue m f g s = g s := fun s hs => glue_right hm hs
  rcases lt_trichotomy t m with ht | rfl | ht
  · exact (hf ht.le).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs => L s (le_of_lt hs))
  · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := t)]
    exact ((hf le_rfl).hasDerivWithinAt.congr L (L t le_rfl)).union
      ((hg le_rfl).hasDerivWithinAt.congr R (R t le_rfl))
  · exact (hg ht.le).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => R s (le_of_lt hs))

theorem glue_tendsto {m : ℝ} {f g : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {l : Filter ℝ}
    (h : Tendsto (fun t => k (f t) t) atBot l) : Tendsto (fun t => k (glue m f g t) t) atBot l :=
  h.congr' (Filter.eventually_of_mem (Iic_mem_atBot m) fun s hs => by simp only [glue_left hs])

theorem matched_of_glue {w m : ℝ} {G q p G' q' p' : ℝ → ℝ} (hw : 0 < w) (hm : m ≤ -1)
    (h1 : IsSol w G q p (Iic m)) (h2 : IsSol w G' q' p' (Ico m 0))
    (hc : RegCenter G q p) (hk : RegCone w G' q' p')
    (eG : G m = G' m) (eq : q m = q' m) (ep : p m = p' m) : Matched := by
  refine ⟨w, glue m G G', glue m q q', glue m p p', hw, ?_, ?_, ?_⟩
  · intro t ht
    have key : ∀ F : ℝ → ℝ → ℝ → ℝ,
        (t ≤ m → F (glue m G G' t) (glue m q q' t) (glue m p p' t) = F (G t) (q t) (p t)) ∧
        (m ≤ t → F (glue m G G' t) (glue m q q' t) (glue m p p' t) = F (G' t) (q' t) (p' t)) :=
      fun F => ⟨fun h => by rw [glue_left h, glue_left h, glue_left h],
        fun h => by rw [glue_right eG h, glue_right eq h, glue_right ep h]⟩
    refine ⟨glue_hasDerivAt eG ?_ ?_, glue_hasDerivAt eq ?_ ?_, glue_hasDerivAt ep ?_ ?_⟩
    · intro h; rw [(key (WaveMapProof.Frame.rhsG w t)).1 h]; exact (h1 t h).1
    · intro h; rw [(key (WaveMapProof.Frame.rhsG w t)).2 h]; exact (h2 t ⟨h, ht⟩).1
    · intro h; rw [(key (WaveMapProof.Frame.rhsQ w t)).1 h]; exact (h1 t h).2.1
    · intro h; rw [(key (WaveMapProof.Frame.rhsQ w t)).2 h]; exact (h2 t ⟨h, ht⟩).2.1
    · intro h; rw [(key (WaveMapProof.Frame.rhsP w t)).1 h]; exact (h1 t h).2.2
    · intro h; rw [(key (WaveMapProof.Frame.rhsP w t)).2 h]; exact (h2 t ⟨h, ht⟩).2.2
  · obtain ⟨a, b, c, ha, hb, hc⟩ := hc
    exact ⟨a, b, c, glue_tendsto (k := fun x t => x / exp t) ha,
      glue_tendsto (k := fun x t => x / exp t ^ 2) hb,
      glue_tendsto (k := fun x t => x / exp t ^ 2) hc⟩
  · obtain ⟨G1, c1, M, hG1, hM⟩ := hk
    refine ⟨G1, c1, M, hG1, fun t ht => ?_⟩
    have := hm.trans ht.1
    rw [glue_right eG this, glue_right eq this, glue_right ep this]
    exact hM t ht

theorem continuous_amp (t : ℝ) : Continuous fun v : ℝ × ℝ × ℝ =>
    Complex.exp (-WaveMapProof.Frame.lam * (t : ℂ)) *
      WaveMapProof.Frame.beta (v.1 - exp t * v.2.2 - 1) (v.2.1 - 1) := by
  unfold WaveMapProof.Frame.beta; fun_prop

theorem contAt_comp {D : Set (ℝ × ℝ)} {τ0 : ℝ} {G q p : ℝ × ℝ → ℝ → ℝ} (h : ContAt D τ0 G q p)
    {S : Set (Fin 3 → ℝ)} {φ : (Fin 3 → ℝ) → ℝ × ℝ} (hφ : Continuous φ) (hS : MapsTo φ S D) :
    ContinuousOn (fun x => WaveMapProof.Frame.amp (G (φ x)) (q (φ x)) (p (φ x)) (-τ0 / 2)) S ∧
    ContinuousOn (fun x => p (φ x) (-τ0 / 2)) S := by
  unfold ContAt at h
  have h' : ContinuousOn (fun x => (G (φ x) (-τ0 / 2), q (φ x) (-τ0 / 2), p (φ x) (-τ0 / 2))) S :=
    ContinuousOn.comp (g := fun d => (G d (-τ0 / 2), q d (-τ0 / 2), p d (-τ0 / 2))) h
      hφ.continuousOn hS
  have h2 := (continuous_amp (-τ0 / 2)).comp_continuousOn h'
  exact ⟨h2, h'.snd.snd⟩

/-- Normalized mismatch of amplitudes. -/
theorem mismatch_le {Cin K α β : ℂ} {τ0 a b r η : ℝ} (hC : Cin ≠ 0)
    (hη : η ≤ ‖Cin‖ / 20)
    (hph : Cin * Complex.exp (lam * τ0) = ((r * exp (-τ0 / 2) : ℝ) : ℂ) * K)
    (hα : ‖α - Cin * Complex.exp (lam * ((τ0 + a : ℝ) : ℂ))‖ ≤ η * sc τ0)
    (hβ : ‖β - K * ((r * sc τ0 * (1 + b) : ℝ) : ℂ)‖ ≤ η * sc τ0) :
    ‖(β - α) / (Cin * Complex.exp (lam * τ0)) - (((1 + b : ℝ) : ℂ) - Complex.exp (lam * a))‖
      ≤ 1 / 10 := by
  set A := Cin * Complex.exp (lam * τ0) with hA
  have hA0 : A ≠ 0 := mul_ne_zero hC (Complex.exp_ne_zero _)
  have hsc : 0 < sc τ0 := exp_pos _
  have hCn : 0 < ‖Cin‖ := norm_pos_iff.2 hC
  have hnA : ‖A‖ = ‖Cin‖ * sc τ0 := by rw [hA, norm_mul, norm_exp_lam]; rfl
  have e1 : Cin * Complex.exp (lam * ((τ0 + a : ℝ) : ℂ)) = A * Complex.exp (lam * a) := by
    rw [hA, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have e2 : K * ((r * sc τ0 * (1 + b) : ℝ) : ℂ) = A * ((1 + b : ℝ) : ℂ) := by
    rw [hph, sc]; push_cast; ring
  rw [e1] at hα; rw [e2] at hβ
  have e3 : (β - α) / A - (((1 + b : ℝ) : ℂ) - Complex.exp (lam * a)) =
      ((β - A * ((1 + b : ℝ) : ℂ)) - (α - A * Complex.exp (lam * a))) / A := by
    field_simp; ring
  rw [e3, norm_div, div_le_iff₀ (norm_pos_iff.2 hA0), hnA]
  have := norm_sub_le (β - A * ((1 + b : ℝ) : ℂ)) (α - A * Complex.exp (lam * a))
  have := mul_le_mul_of_nonneg_right hη hsc.le
  linarith

/-- **Matching.** -/
theorem matching : WaveMapProof.Frame.Match := by
  rintro ⟨Cin, hC, hF⟩ ⟨K, κ, hK, hB⟩
  have hCn : 0 < ‖Cin‖ := norm_pos_iff.2 hC
  have hKn : 0 < ‖K‖ := norm_pos_iff.2 hK
  set r := ‖Cin‖ / ‖K‖ with hrdef
  have hr : 0 < r := by positivity
  set C0 := r * (3 / 2 * |κ| + 2) with hC0def
  have hC0 : 0 < C0 := by positivity
  set η := min (‖Cin‖ / 20) (r / 4) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨T1, hT1⟩ := hF C0 η hC0 hη
  obtain ⟨T2, hT2⟩ := hB C0 η hC0 hη
  obtain ⟨τ0, hτ0, hph⟩ := exists_phase hC hK (max (max T1 T2) (max 2 (2 * C0)))
  simp only [max_le_iff] at hτ0
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hτ0
  obtain ⟨G, q, p, hcF, hsolF⟩ := hT1 τ0 h1
  obtain ⟨G', q', p', hcB, hsolB⟩ := hT2 τ0 h2
  have hsc : 0 < sc τ0 := exp_pos _
  set u := r * sc τ0 with hu
  have hu0 : 0 < u := by positivity
  let dF : (Fin 3 → ℝ) → ℝ × ℝ := fun x => (τ0 + x 0, u * (1 + x 1))
  let dB : (Fin 3 → ℝ) → ℝ × ℝ := fun x => (u * (1 + x 1), u * x 2)
  have hCu : C0 * sc τ0 = u * (3 / 2 * |κ| + 2) := by rw [hC0def, hu]; ring
  have inb : ∀ y, |y| ≤ 3 / 2 * |κ| + 2 → u * y ∈ Icc (-(C0 * sc τ0)) (C0 * sc τ0) := by
    intro y hy
    rw [hCu, ← mul_neg]
    exact ⟨mul_le_mul_of_nonneg_left (abs_le.1 hy).1 hu0.le,
      mul_le_mul_of_nonneg_left (abs_le.1 hy).2 hu0.le⟩
  have hκ := abs_nonneg κ
  have inb1 : ∀ x ∈ Icc (boxLo κ) (boxHi κ), |1 + x 1| ≤ 3 / 2 * |κ| + 2 := by
    intro x hx
    have := abs_le.1 (mem_box.1 hx).2.1
    rw [abs_le]; constructor <;> linarith
  have mF : MapsTo dF (Icc (boxLo κ) (boxHi κ)) (fwdBox C0 τ0) := by
    intro x hx
    have := abs_le.1 (mem_box.1 hx).1
    exact ⟨⟨by simp only [dF]; linarith, by simp only [dF]; linarith⟩, inb _ (inb1 x hx)⟩
  have mB : MapsTo dB (Icc (boxLo κ) (boxHi κ)) (bwdBox C0 τ0) := by
    intro x hx
    exact ⟨inb _ (inb1 x hx), inb _ ((mem_box.1 hx).2.2.trans (by linarith))⟩
  obtain ⟨aF, pF⟩ := contAt_comp hcF (φ := dF) (by fun_prop) mF
  obtain ⟨aB, pB⟩ := contAt_comp hcB (φ := dB) (by fun_prop) mB
  set A := Cin * Complex.exp (lam * τ0) with hA
  have hA0 : A ≠ 0 := mul_ne_zero hC (Complex.exp_ne_zero _)
  obtain ⟨x, hx, hD, hGm⟩ := exists_match_zero κ
    (D := fun x => (WaveMapProof.Frame.amp (G' (dB x)) (q' (dB x)) (p' (dB x)) (-τ0 / 2) -
      WaveMapProof.Frame.amp (G (dF x)) (q (dF x)) (p (dF x)) (-τ0 / 2)) / A)
    (Gm := fun x => (p' (dB x) (-τ0 / 2) - p (dF x) (-τ0 / 2)) / u)
    ((aB.fun_sub aF).div_const A) ((pB.fun_sub pF).div_const u)
    (fun x hx => mismatch_le hC (min_le_left _ _) hph
      (hsolF _ (mF hx)).2.2.1 (hsolB _ (mB hx)).2.2.1)
    (fun x hx => by
      have f1 := abs_le.1 (hsolF _ (mF hx)).2.2.2
      have f2 := abs_le.1 (hsolB _ (mB hx)).2.2.2
      simp only [dB, dF] at f1 f2 ⊢
      have f3 : η * sc τ0 ≤ u / 4 := by
        have := mul_le_mul_of_nonneg_right (min_le_right (‖Cin‖ / 20) (r / 4)) hsc.le
        rw [hu]; linarith
      rw [show ∀ y : ℝ, y / u - (x 2 + κ * (1 + x 1)) = (y - u * (x 2 + κ * (1 + x 1))) / u from
        fun y => by field_simp, abs_div, abs_of_pos hu0, div_le_iff₀ hu0, abs_le]
      constructor <;> linarith)
  rw [div_eq_zero_iff, sub_eq_zero] at hD hGm
  have hpe := hGm.resolve_right hu0.ne'
  obtain ⟨eG, eq⟩ := eq_of_amp_eq (hD.resolve_right hA0).symm hpe.symm
  obtain ⟨sF, cF, -⟩ := hsolF _ (mF hx)
  obtain ⟨sB, cB, -⟩ := hsolB _ (mB hx)
  have hw : 0 < 1 + u * (1 + x 1) := by
    have := (inb _ (inb1 x hx)).1
    have h5 : sc τ0 * (τ0 / 2 + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (add_one_le_exp (τ0 / 2)) hsc.le
      rwa [sc, ← exp_add, show -τ0 / 2 + τ0 / 2 = 0 by ring, exp_zero] at this
    have h6 : C0 * sc τ0 < 1 := by nlinarith
    linarith
  exact matched_of_glue hw (by linarith) sF sB cF cB eG eq hpe.symm

end

end WaveMapProof.Fwd
end

end
