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

public import HyperbolicWaveMap.Calculus

/-!
# The covariant system and the reference field

Directional derivatives, the passage from the covariant system to the radial wave map
equation, cutoffs and the reference field.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

@[expose] public section

section
/-! ## Directional derivatives of smooth fields on the plane -/

open Set Filter Topology Complex
open scoped ContDiff

namespace WaveMapProof.Frame

noncomputable section

/-- Directional derivative. -/
def D {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ℝ × ℝ) (f : ℝ × ℝ → E)
    (p : ℝ × ℝ) : E := fderiv ℝ f p v

/-- Left-moving direction. -/
def vl : ℝ × ℝ := (1, -1)
/-- Right-moving direction. -/
def vr : ℝ × ℝ := (1, 1)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ × ℝ → E}

theorem D_smooth (hf : ContDiff ℝ ∞ f) (v : ℝ × ℝ) : ContDiff ℝ ∞ (D v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem hasFDerivAt_sm (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) : HasFDerivAt f (fderiv ℝ f p) p :=
  (hf.differentiable (by simp) p).hasFDerivAt

theorem hasDerivAt_line (p v : ℝ × ℝ) (s : ℝ) : HasDerivAt (fun s : ℝ => p + s • v) v s := by
  simpa using ((hasDerivAt_id' s).smul_const v).const_add p

theorem D_line (hf : ContDiff ℝ ∞ f) (v p : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => f (p + s • v)) (D v f (p + s • v)) s :=
  (hasFDerivAt_sm hf _).comp_hasDerivAt s (hasDerivAt_line p v s)

theorem D_line0 (hf : ContDiff ℝ ∞ f) (v p : ℝ × ℝ) :
    HasDerivAt (fun s : ℝ => f (p + s • v)) (D v f p) 0 := by
  simpa using D_line hf v p 0

theorem D_eq (hf : ContDiff ℝ ∞ f) {v p : ℝ × ℝ} {d : E}
    (h : HasDerivAt (fun s : ℝ => f (p + s • v)) d 0) : D v f p = d :=
  (D_line0 hf v p).unique h

theorem D_comm (hf : ContDiff ℝ ∞ f) (v w p : ℝ × ℝ) : D v (D w f) p = D w (D v f) p := by
  have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p :=
    hasFDerivAt_sm (hf.fderiv_right (m := ∞) (by simp)) p
  have e : ∀ v w, D v (D w f) p = fderiv ℝ (fderiv ℝ f) p v w := by
    intro v w
    have := (h2.clm_apply (hasFDerivAt_const w p)).fderiv
    change fderiv ℝ (fun p => fderiv ℝ f p w) p v = _
    simp [this]
  rw [e, e]
  exact second_derivative_symmetric (hasFDerivAt_sm hf) h2 v w

theorem D_congr {v p : ℝ × ℝ} (h : f =ᶠ[𝓝 p] g) : D v f p = D v g p := by
  unfold D; rw [h.fderiv_eq]

theorem D_add_dir (f : ℝ × ℝ → E) (v w p : ℝ × ℝ) : D (v + w) f p = D v f p + D w f p :=
  map_add _ _ _

theorem D_sub_dir (f : ℝ × ℝ → E) (v w p : ℝ × ℝ) : D (v - w) f p = D v f p - D w f p :=
  map_sub _ _ _

theorem D_clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    (hf : ContDiff ℝ ∞ f) (v p : ℝ × ℝ) : D v (fun q => L (f q)) p = L (D v f p) := by
  have := (L.hasFDerivAt.comp p (hasFDerivAt_sm hf p)).fderiv
  exact congrArg (fun M : ℝ × ℝ →L[ℝ] F => M v) this

end

end

end WaveMapProof.Frame
end

section
/-! ## From the covariant system to the radial wave map equation -/

open Set Filter Topology Complex
open scoped ContDiff

namespace WaveMapProof.Frame


noncomputable section

/-- `(D₋ a) / c`. -/
def Na (a b : ℂ) : ℂ := -b - I * (b.re : ℂ) * a
/-- `(D₊ b) / c`. -/
def Nb (a b : ℂ) : ℂ := a - I * (a.re : ℂ) * b

theorem hd_im {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => (f y).im) f'.im x :=
  imCLM.hasFDerivAt.comp_hasDerivAt x hf

theorem alg1 (a b : ℂ) : (b.im : ℂ) * a + Na a b = -b - I * a * b := by
  apply Complex.ext <;> simp [Na] <;> ring

theorem alg2 (a b : ℂ) : (a.im : ℂ) * b + Nb a b = a - I * a * b := by
  apply Complex.ext <;> simp [Nb] <;> ring

theorem im_ofReal_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).im = r * z.im := by simp

/-- The constraint defect `D₋ Z - κ (Im Z) b`. -/
def defect (κ : ℝ × ℝ → ℝ) (b Z : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  D vl Z p - ((κ p * (Z p).im : ℝ) : ℂ) * b p

/-- The covariant equations with coefficient `κ` hold at `p`, and `κ` behaves like `1/x`. -/
structure CovTrue (κ : ℝ × ℝ → ℝ) (a b Z : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : Prop where
  ha : D vl a p = (κ p : ℂ) * Na (a p) (b p)
  hb : D vr b p = (κ p : ℂ) * Nb (a p) (b p)
  hZ : D vr Z p = ((κ p * (Z p).im : ℝ) : ℂ) * a p
  kl : D vl κ p = κ p ^ 2
  kr : D vr κ p = -κ p ^ 2

theorem sm_im {Z : ℝ × ℝ → ℂ} (hZ : ContDiff ℝ ∞ Z) : ContDiff ℝ ∞ fun q => (Z q).im :=
  imCLM.contDiff.comp hZ

theorem sm_ofReal {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun q => (f q : ℂ) :=
  ofRealCLM.contDiff.comp hf

section
variable {κ : ℝ × ℝ → ℝ} {a b Z : ℝ × ℝ → ℂ}

theorem sm_prod {f : ℝ × ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ) (hf : ContDiff ℝ ∞ f)
    (hZ : ContDiff ℝ ∞ Z) : ContDiff ℝ ∞ fun q => ((κ q * (Z q).im : ℝ) : ℂ) * f q :=
  (sm_ofReal (hκ.mul (sm_im hZ))).mul hf

theorem sm_defect (hκ : ContDiff ℝ ∞ κ) (hb : ContDiff ℝ ∞ b) (hZ : ContDiff ℝ ∞ Z) :
    ContDiff ℝ ∞ (defect κ b Z) := (D_smooth hZ vl).sub (sm_prod hκ hb hZ)

theorem D_prod {f : ℝ × ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ) (hf : ContDiff ℝ ∞ f)
    (hZ : ContDiff ℝ ∞ Z) (p v : ℝ × ℝ) :
    D v (fun q => ((κ q * (Z q).im : ℝ) : ℂ) * f q) p =
      ((D v κ p * (Z p).im + κ p * (D v Z p).im : ℝ) : ℂ) * f p +
        ((κ p * (Z p).im : ℝ) : ℂ) * D v f p := by
  have h := hd_mul (hd_ofReal ((D_line0 hκ v p).mul (hd_im (D_line0 hZ v p)))) (D_line0 hf v p)
  simp only [zero_smul, add_zero, Pi.mul_apply] at h
  exact D_eq (sm_prod hκ hf hZ) h

variable (hκ : ContDiff ℝ ∞ κ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
  (hZ : ContDiff ℝ ∞ Z)
include hκ ha hZ

/-- `D₋ D₊ Z`. -/
theorem D_mixed {O : Set (ℝ × ℝ)} (hO : IsOpen O) (H : ∀ q ∈ O, CovTrue κ a b Z q)
    {p : ℝ × ℝ} (hp : p ∈ O) :
    D vl (D vr Z) p = ((κ p ^ 2 * (Z p).im + κ p * (D vl Z p).im : ℝ) : ℂ) * a p +
        ((κ p * (Z p).im : ℝ) : ℂ) * ((κ p : ℂ) * Na (a p) (b p)) := by
  rw [D_congr (g := fun q => ((κ q * (Z q).im : ℝ) : ℂ) * a q)
    (eventually_of_mem (hO.mem_nhds hp) fun q hq => (H q hq).hZ), D_prod hκ ha hZ,
    (H p hp).kl, (H p hp).ha]

include hb

theorem D_defect {O : Set (ℝ × ℝ)} (hO : IsOpen O) (H : ∀ q ∈ O, CovTrue κ a b Z q)
    {p : ℝ × ℝ} (hp : p ∈ O) :
    D vr (defect κ b Z) p = ((κ p * (defect κ b Z p).im : ℝ) : ℂ) * a p := by
  have h := hd_sub (D_line0 (D_smooth hZ vl) vr p) (D_line0 (sm_prod hκ hb hZ) vr p)
  rw [D_eq (sm_defect hκ hb hZ) h, D_comm hZ vr vl, D_mixed hκ ha hZ hO H hp, D_prod hκ hb hZ,
    (H p hp).kr, (H p hp).hb, (H p hp).hZ]
  have e : D vl Z p = defect κ b Z p + ((κ p * (Z p).im : ℝ) : ℂ) * b p := by
    unfold defect; ring
  rw [e]
  generalize defect κ b Z p = d
  simp only [add_im, im_ofReal_mul]
  push_cast
  linear_combination ((κ p : ℂ) ^ 2 * (Z p).im) * (alg1 (a p) (b p) - alg2 (a p) (b p))

omit hκ ha hb hZ in
theorem along_vr (p : ℝ × ℝ) (s : ℝ) : p + s • vr = (p.1 + s, p.2 + s) := by
  ext <;> simp [vr]

omit hκ ha hb hZ in
/-- A function with `‖f'‖ ≤ K ‖f‖` on `[s0, 0]` vanishing at `s0` vanishes at `0`. -/
theorem zero_along {f f' : ℝ → ℂ} {s0 K : ℝ} (hs : s0 ≤ 0)
    (hd : ∀ s, HasDerivAt f (f' s) s) (h0 : f s0 = 0)
    (hK : ∀ s ∈ Ico s0 0, ‖f' s‖ ≤ K * ‖f s‖) : f 0 = 0 :=
  eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K)
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).hasDerivWithinAt)
    h0 hK 0 ⟨hs, le_rfl⟩

omit hκ ha hb hZ in
theorem bound_along {f : ℝ × ℝ → ℝ} (hf : Continuous f) (p : ℝ × ℝ) (s0 : ℝ) :
    ∃ K, ∀ s ∈ Icc s0 0, |f (p + s • vr)| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := s0) (b := 0)).exists_bound_of_continuousOn
    (f := fun s => f (p + s • vr)) (by fun_prop)
  exact ⟨K, hK⟩

/-- Propagation of the constraint and of positivity along a right-moving characteristic. -/
theorem propagate {O : Set (ℝ × ℝ)} (hO : IsOpen O) (H : ∀ q ∈ O, CovTrue κ a b Z q)
    {p : ℝ × ℝ} {s0 : ℝ} (hs : s0 ≤ 0) (hseg : ∀ s ∈ Icc s0 0, p + s • vr ∈ O)
    (hd0 : defect κ b Z (p + s0 • vr) = 0) (hy0 : 0 < (Z (p + s0 • vr)).im) :
    defect κ b Z p = 0 ∧ 0 < (Z p).im := by
  obtain ⟨K, hK⟩ := bound_along (f := fun q => κ q * ‖a q‖)
    (hκ.continuous.mul ha.continuous.norm) p s0
  have hsm := sm_defect hκ hb hZ
  constructor
  · have := zero_along (K := K) hs (D_line hsm vr p) hd0 fun s hs' => by
      rw [D_defect hκ ha hb hZ hO H (hseg s ⟨hs'.1, hs'.2.le⟩), norm_mul, norm_real,
        Real.norm_eq_abs, abs_mul]
      have h2 := abs_im_le_norm (defect κ b Z (p + s • vr))
      calc |κ (p + s • vr)| * |(defect κ b Z (p + s • vr)).im| * ‖a (p + s • vr)‖
          = |κ (p + s • vr) * ‖a (p + s • vr)‖| * |(defect κ b Z (p + s • vr)).im| := by
            rw [abs_mul, abs_norm]; ring
        _ ≤ K * ‖defect κ b Z (p + s • vr)‖ :=
            mul_le_mul (hK s ⟨hs'.1, hs'.2.le⟩) h2 (abs_nonneg _) ((abs_nonneg _).trans (hK s ⟨hs'.1, hs'.2.le⟩))
    simpa using this
  · by_contra hneg
    rw [not_lt] at hneg
    let y : ℝ → ℝ := fun s => (Z (p + s • vr)).im
    have hy : ∀ s, HasDerivAt y (D vr Z (p + s • vr)).im s := fun s => hd_im (D_line hZ vr p s)
    have hcy : Continuous y := continuous_iff_continuousAt.2 fun s => (hy s).continuousAt
    obtain ⟨s2, hs2, hy2⟩ := intermediate_value_Icc' hs hcy.continuousOn
      (show (0:ℝ) ∈ Icc (y 0) (y s0) from ⟨by simpa [y] using hneg, hy0.le⟩)
    -- run backward from `s2`
    have hback : ∀ u, HasDerivAt (fun u => y (s2 - u)) (-(D vr Z (p + (s2 - u) • vr)).im) u :=
      fun u => by
        simpa [Function.comp_def] using (hy (s2 - u)).scomp u ((hasDerivAt_id' u).const_sub s2)
    have := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K) (a := 0)
      (b := s2 - s0) (fun u _ => (hback u).continuousAt.continuousWithinAt)
      (fun u _ => (hback u).hasDerivWithinAt) (by simpa using hy2) (fun u hu => by
        have hmem : s2 - u ∈ Icc s0 0 := ⟨by linarith [hu.2], by linarith [hu.1, hs2.2]⟩
        rw [norm_neg, (H _ (hseg _ hmem)).hZ, im_ofReal_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hKs := hK _ hmem
        rw [abs_mul, abs_norm] at hKs
        have : |κ (p + (s2 - u) • vr)| * |(a (p + (s2 - u) • vr)).im| ≤ K :=
          (mul_le_mul_of_nonneg_left (abs_im_le_norm _) (abs_nonneg _)).trans hKs
        rw [abs_mul, abs_mul, mul_right_comm]
        exact mul_le_mul_of_nonneg_right this (abs_nonneg _)) (s2 - s0)
      ⟨by linarith [hs2.1], le_rfl⟩
    simp only [sub_sub_cancel] at this
    exact hy0.ne' this

omit hκ ha hb in
theorem dT_eq_D : dT Z = D (1, 0) Z :=
  funext fun q => (hd_dT (hZ.differentiable (by simp) q)).deriv

omit hκ ha hb in
theorem dR_eq_D : dR Z = D (0, 1) Z :=
  funext fun q => (hd_dR (hZ.differentiable (by simp) q)).deriv

omit hκ ha hb hZ in
theorem D_vr (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : D vr f p = D (1, 0) f p + D (0, 1) f p := by
  rw [← D_add_dir]; simp [vr]

omit hκ ha hb hZ in
theorem D_vl (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : D vl f p = D (1, 0) f p - D (0, 1) f p := by
  rw [← D_sub_dir]; simp [vl]

omit hκ ha hb in
theorem D_fun_add {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v p : ℝ × ℝ) :
    D v (fun q => f q + g q) p = D v f p + D v g p :=
  D_eq (hf.add hg) (hd_add (D_line0 hf v p) (D_line0 hg v p))

omit hκ ha hb in
/-- `D₋ D₊ Z = Z_tt - Z_rr`. -/
theorem D_wave (p : ℝ × ℝ) :
    D vl (D vr Z) p = D (1, 0) (D (1, 0) Z) p - D (0, 1) (D (0, 1) Z) p := by
  have e : D vr Z = fun q => D (1, 0) Z q + D (0, 1) Z q := funext (D_vr Z)
  rw [e, D_fun_add hZ (D_smooth hZ _) (D_smooth hZ _), D_vl, D_vl, D_comm hZ (0, 1) (1, 0)]
  ring

omit hκ ha hb in
theorem radialEq_iff (p : ℝ × ℝ) : RadialEq Z p ↔
    -D vl (D vr Z) p + ((1 / p.2 : ℝ) : ℂ) * (D vr Z p - D vl Z p) =
      I * (D vr Z p * D vl Z p) / ((Z p).im : ℂ) := by
  unfold RadialEq
  rw [dT_eq_D hZ, dR_eq_D hZ, dT_eq_D (D_smooth hZ _), dR_eq_D (D_smooth hZ _), D_wave hZ, D_vr,
    D_vl]
  have e1 : -D (1, 0) (D (1, 0) Z) p + D (0, 1) (D (0, 1) Z) p + ((2 / p.2 : ℝ) : ℂ) * D (0, 1) Z p
      = -(D (1, 0) (D (1, 0) Z) p - D (0, 1) (D (0, 1) Z) p) + ((1 / p.2 : ℝ) : ℂ) *
        (D (1, 0) Z p + D (0, 1) Z p - (D (1, 0) Z p - D (0, 1) Z p)) := by push_cast; ring
  have e2 : -I * (-D (1, 0) Z p ^ 2 + D (0, 1) Z p ^ 2) =
      I * ((D (1, 0) Z p + D (0, 1) Z p) * (D (1, 0) Z p - D (0, 1) Z p)) := by ring
  rw [e1, e2]

omit hb in
theorem radialEq_of_cov {O : Set (ℝ × ℝ)} (hO : IsOpen O) (H : ∀ q ∈ O, CovTrue κ a b Z q)
    {p : ℝ × ℝ} (hp : p ∈ O) (hk : κ p = 1 / p.2) (hd : defect κ b Z p = 0)
    (hy : 0 < (Z p).im) : RadialEq Z p := by
  have e : D vl Z p = ((κ p * (Z p).im : ℝ) : ℂ) * b p := sub_eq_zero.1 hd
  have hy' : ((Z p).im : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [radialEq_iff hZ, D_mixed hκ ha hZ hO H hp, ← hk, e, (H p hp).hZ, im_ofReal_mul]
  push_cast
  rw [eq_div_iff hy']
  linear_combination (-(κ p : ℂ) ^ 2 * (Z p).im ^ 2) * alg1 (a p) (b p)

/-- Converse: if `a`, `b` are the covariant derivatives of a wave map `Z` near `p`, they solve
the covariant system at `p`. -/
theorem cov_of_radialEq {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hA : ∀ q ∈ O, D vr Z q = ((κ q * (Z q).im : ℝ) : ℂ) * a q)
    (hB : ∀ q ∈ O, D vl Z q = ((κ q * (Z q).im : ℝ) : ℂ) * b q)
    {p : ℝ × ℝ} (hp : p ∈ O) (hk : κ p = 1 / p.2) (kl : D vl κ p = κ p ^ 2)
    (kr : D vr κ p = -κ p ^ 2) (hne : κ p ≠ 0) (hy : 0 < (Z p).im) (he : RadialEq Z p) :
    CovTrue κ a b Z p := by
  have hy' : ((Z p).im : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hne' : ((κ p * (Z p).im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero hne hy.ne'
  rw [radialEq_iff hZ, ← hk, hA p hp, hB p hp, eq_div_iff hy'] at he
  have m1 := D_prod hκ ha hZ p vl
  have m2 := D_prod hκ hb hZ p vr
  rw [← D_congr (eventually_of_mem (hO.mem_nhds hp) hA), kl, hB p hp, im_ofReal_mul] at m1
  rw [← D_congr (eventually_of_mem (hO.mem_nhds hp) hB), kr, hA p hp, im_ofReal_mul,
    D_comm hZ vr vl] at m2
  have m0 : D vl (D vr Z) p = (κ p : ℂ) ^ 2 * (Z p).im * (a p - b p - I * a p * b p) := by
    apply mul_right_cancel₀ hy'
    push_cast at he
    linear_combination -he
  rw [m0] at m1 m2
  refine ⟨mul_left_cancel₀ hne' ?_, mul_left_cancel₀ hne' ?_, hA p hp, kl, kr⟩
  · push_cast at m1 ⊢
    linear_combination -m1 - ((κ p : ℂ) ^ 2 * (Z p).im) * alg1 (a p) (b p)
  · push_cast at m2 ⊢
    linear_combination -m2 - ((κ p : ℂ) ^ 2 * (Z p).im) * alg2 (a p) (b p)

end

end

end WaveMapProof.Frame
end

section
/-! ## Cutoffs and the reference field -/

open Set Filter Topology Complex
open scoped ContDiff

namespace WaveMapProof.Frame


noncomputable section

/-! ### Cutoffs -/

/-- Smooth step from `0` (for `x ≤ lo`) to `1` (for `x ≥ hi`). -/
def step (lo hi x : ℝ) : ℝ := Real.smoothTransition ((x - lo) / (hi - lo))

theorem step_zero {lo hi x : ℝ} (h : lo < hi) (hx : x ≤ lo) : step lo hi x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem step_one {lo hi x : ℝ} (h : lo < hi) (hx : hi ≤ x) : step lo hi x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

theorem step_nonneg (lo hi x : ℝ) : 0 ≤ step lo hi x := Real.smoothTransition.nonneg _

theorem step_le_one (lo hi x : ℝ) : step lo hi x ≤ 1 := Real.smoothTransition.le_one _

theorem sm_step {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (lo hi : ℝ) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x => step lo hi (f x) :=
  Real.smoothTransition.contDiff.comp ((hf.sub contDiff_const).div_const _)

/-- Blend: `u` when `σ = 0`, `v` when `σ = 1`. -/
def blend (σ : ℝ) (u v : ℂ) : ℂ := ((1 - σ : ℝ) : ℂ) * u + (σ : ℂ) * v

@[simp] theorem blend_zero (u v : ℂ) : blend 0 u v = u := by simp [blend]
@[simp] theorem blend_one (u v : ℂ) : blend 1 u v = v := by simp [blend]

theorem blend_im_pos {σ : ℝ} {u v : ℂ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (hu : σ < 1 → 0 < u.im)
    (hv : 0 < v.im) : 0 < (blend σ u v).im := by
  rcases h1.lt_or_eq with h | h
  · have := hu h
    simp only [blend, add_im, im_ofReal_mul]
    have : 0 < (1 - σ) * u.im := mul_pos (by linarith) this
    nlinarith [mul_nonneg h0 hv.le]
  · simpa [h] using hv

theorem sm_blend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : E → ℝ} {u v : E → ℂ}
    (hσ : ContDiff ℝ ∞ σ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ fun x => blend (σ x) (u x) (v x) :=
  ((ofRealCLM.contDiff.comp (contDiff_const.sub hσ)).mul hu).add
    ((ofRealCLM.contDiff.comp hσ).mul hv)

/-! ### Components of the state -/

def pa : St →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)
def pb : St →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))
def pz : St →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))

@[simp] theorem pa_apply (u : St) : pa u = u.1 := rfl
@[simp] theorem pb_apply (u : St) : pb u = u.2.1 := rfl
@[simp] theorem pz_apply (u : St) : pz u = u.2.2 := rfl

theorem covD_eq {X : ℝ × ℝ → St} (hX : ContDiff ℝ ∞ X) (p : ℝ × ℝ) :
    covD X p = (D vl (fun q => (X q).1) p, D vr (fun q => (X q).2.1) p,
      D vr (fun q => (X q).2.2) p) := by
  have h1 := D_clm pa hX vl p
  have h2 := D_clm pb hX vr p
  have h3 := D_clm pz hX vr p
  simp only [pa_apply, pb_apply, pz_apply] at h1 h2 h3
  rw [h1, h2, h3]; rfl

theorem sm_covD {X : ℝ × ℝ → St} (hX : ContDiff ℝ ∞ X) : ContDiff ℝ ∞ (covD X) := by
  rw [show covD X = _ from funext (covD_eq hX)]
  exact (D_smooth hX.fst vl).prodMk ((D_smooth hX.snd.fst vr).prodMk (D_smooth hX.snd.snd vr))

theorem sm_re {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun q => ((f q).re : ℂ) :=
  ofRealCLM.contDiff.comp (reCLM.contDiff.comp hf)

theorem sm_covN {c : ℝ × ℝ → ℝ} (y0 : ℝ) {X : ℝ × ℝ → St} (hc : ContDiff ℝ ∞ c)
    (hX : ContDiff ℝ ∞ X) : ContDiff ℝ ∞ fun p => covN (c p) y0 (X p) := by
  have hc' := sm_ofReal hc
  have a := hX.fst
  have b := hX.snd.fst
  have z := hX.snd.snd
  exact (hc'.mul (b.neg.sub ((contDiff_const.mul (sm_re b)).mul a))).prodMk
    ((hc'.mul (a.sub ((contDiff_const.mul (sm_re a)).mul b))).prodMk
      ((sm_ofReal (hc.mul ((sm_im z).add contDiff_const))).mul a))

theorem covN_zero (c y0 : ℝ) : covN c y0 0 = 0 := by simp [covN]

theorem covD_zero (p : ℝ × ℝ) : covD (fun _ => 0) p = 0 := by simp [covD]

/-! ### The self-similar field in the plane -/

/-- `(-t)^w G(r²/t²)`. -/
def ssf (w : ℝ) (G : ℝ → ℂ) (p : ℝ × ℝ) : ℂ := iV w G p.1 (p.2 ^ 2)

theorem smAt_ssf {w : ℝ} {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) {p : ℝ × ℝ} (hp : p.1 < 0) :
    ContDiffAt ℝ ∞ (ssf w G) p := by
  have ht : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.1) p := contDiffAt_fst
  have hs : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.2 ^ 2) p := contDiffAt_snd.pow 2
  have hm : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => mm w q.1) p :=
    ofRealCLM.contDiff.contDiffAt.comp p (ht.neg.rpow_const_of_ne (p := w) (by linarith))
  exact hm.mul (hG.contDiffAt.comp p (hs.div (ht.pow 2) (pow_ne_zero 2 hp.ne)))

theorem radialEq_ssf {w : ℝ} {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) {p : ℝ × ℝ} (ht : p.1 < 0)
    (hr : p.2 ≠ 0) (hy : 0 < (G (p.2 ^ 2 / p.1 ^ 2)).im)
    (ho : profileODE w (p.2 ^ 2 / p.1 ^ 2) (G (p.2 ^ 2 / p.1 ^ 2))
      (deriv G (p.2 ^ 2 / p.1 ^ 2)) (deriv (deriv G) (p.2 ^ 2 / p.1 ^ 2)) = 0) :
    RadialEq (ssf w G) p := by
  obtain ⟨t, r⟩ := p
  dsimp only at *
  obtain ⟨d1, hG1⟩ := contDiff_infty_iff_deriv.1 hG
  have d2 := (contDiff_infty_iff_deriv.1 hG1).1
  have J := inner_jet (w := w) (U := {q | q.1 < 0}) (fun q hq => hq)
    (fun φ => (d1 φ).hasDerivAt) (fun φ => (d2 φ).hasDerivAt)
  set G1 := deriv G
  set G2 := deriv G1
  have eT : ∀ t' < 0, dT (ssf w G) (t', r) = iVt w G G1 t' (r ^ 2) := fun t' h =>
    (J.ht (t', r ^ 2) h).deriv
  have sq : ∀ r' : ℝ, HasDerivAt (fun r : ℝ => r ^ 2) (2 * r') r' := fun r' => by
    simpa using hasDerivAt_pow 2 r'
  have eR : ∀ r', dR (ssf w G) (t, r') = ((2 * r' : ℝ) : ℂ) * iVs w G1 t (r' ^ 2) := fun r' =>
    (hd_comp (f := fun s => iV w G t s) (h := fun r : ℝ => r ^ 2) (J.hs (t, r' ^ 2) ht)
      (sq r')).deriv
  have eTT : dT (dT (ssf w G)) (t, r) = iVtt w G G1 G2 t (r ^ 2) := by
    refine ((J.htt (t, r ^ 2) ht).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Iio_mem_nhds ht] with t' h using eT t' h
  have eRR : dR (dR (ssf w G)) (t, r) = 2 * iVs w G1 t (r ^ 2) +
      ((2 * r : ℝ) : ℂ) * (((2 * r : ℝ) : ℂ) * iVss w G2 t (r ^ 2)) := by
    have := hd_mul (hd_ofReal ((hasDerivAt_id' r).const_mul 2))
      (hd_comp (f := fun s => iVs w G1 t s) (h := fun r : ℝ => r ^ 2) (J.hss (t, r ^ 2) ht) (sq r))
    rw [show dR (dR (ssf w G)) (t, r) = deriv (fun r' => dR (ssf w G) (t, r')) r from rfl]
    simp only [eR]
    rw [this.deriv]; push_cast; ring
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have := inner_eqn ht hy ho
  unfold RadialEq
  rw [eTT, eRR, eT t ht, eR r]
  simp only [ssf]
  have e1 : ((2 / r : ℝ) : ℂ) * (((2 * r : ℝ) : ℂ) * iVs w G1 t (r ^ 2)) =
      4 * iVs w G1 t (r ^ 2) := by push_cast; field_simp; ring
  rw [e1]
  push_cast at this ⊢
  linear_combination this

theorem radialEq_congr {W W' : ℝ × ℝ → ℂ} {O : Set (ℝ × ℝ)} (hO : IsOpen O) (h : EqOn W W' O)
    {p : ℝ × ℝ} (hp : p ∈ O) : RadialEq W p ↔ RadialEq W' p := by
  have cT : ∀ (F F' : ℝ × ℝ → ℂ), EqOn F F' O → EqOn (dT F) (dT F') O := fun F F' hF q hq => by
    refine Filter.EventuallyEq.deriv_eq ?_
    have : Continuous fun t : ℝ => ((t, q.2) : ℝ × ℝ) := by fun_prop
    filter_upwards [this.continuousAt.eventually_mem (hO.mem_nhds hq)] with t ht using hF ht
  have cR : ∀ (F F' : ℝ × ℝ → ℂ), EqOn F F' O → EqOn (dR F) (dR F') O := fun F F' hF q hq => by
    refine Filter.EventuallyEq.deriv_eq ?_
    have : Continuous fun r : ℝ => ((q.1, r) : ℝ × ℝ) := by fun_prop
    filter_upwards [this.continuousAt.eventually_mem (hO.mem_nhds hq)] with t ht using hF ht
  unfold RadialEq
  rw [cT _ _ (cT _ _ h) hp, cR _ _ (cR _ _ h) hp, cT _ _ h hp, cR _ _ h hp, h hp]

end

end WaveMapProof.Frame
end

end
