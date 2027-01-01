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

public import WaveKinetic.ProfileLimit

/-!
# Equivalence of weak and ramp solutions

Continuity of the drift under convergence of ramp transforms, equivalence of weak solutions
and solutions in ramp form, and dominated variation of the drift.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.style.haveILetI false

@[expose] public section

section
/-! ## Piecewise linear interpolation built from ramps, and convergence of integrals. -/

namespace WaveKinetic.Ramp

open MeasureTheory Set Filter Topology Real _root_.WaveKinetic.Frame Finset

noncomputable section

/-- Cutoff equal to `1` below `j h` and to `0` above `(j+1) h`. -/
def cut (h : ℝ) (j : ℕ) (x : ℝ) : ℝ := (max (((j : ℝ) + 1) * h - x) 0 - max ((j : ℝ) * h - x) 0) / h

/-- Hat function at the node `j h`. -/
def hat (h : ℝ) : ℕ → ℝ → ℝ
  | 0 => cut h 0
  | j + 1 => fun x => cut h (j + 1) x - cut h j x

def cutI (h : ℝ) (j : ℕ) (g : Measure ℝ) : ℝ := (W g (((j : ℝ) + 1) * h) - W g ((j : ℝ) * h)) / h

def hatI (h : ℝ) : ℕ → Measure ℝ → ℝ
  | 0 => cutI h 0
  | j + 1 => fun g => cutI h (j + 1) g - cutI h j g

section
variable {h : ℝ} (hh : 0 < h)
include hh

theorem cut_eq (j : ℕ) (x : ℝ) : cut h j x = max (min (((j : ℝ) + 1) - x / h) 1) 0 := by
  unfold cut
  have e : ∀ t : ℝ, max (t * h - x) 0 = h * max (t - x / h) 0 := fun t => by
    rw [mul_max_of_nonneg _ _ hh.le, mul_zero]; congr 1; field_simp
  rw [e, e, ← mul_sub, mul_div_cancel_left₀ _ hh.ne']
  simp only [max_def, min_def]; split_ifs <;> linarith

theorem cut_nonneg (j : ℕ) (x : ℝ) : 0 ≤ cut h j x := by rw [cut_eq hh]; exact le_max_right _ _
theorem cut_le_one (j : ℕ) (x : ℝ) : cut h j x ≤ 1 := by
  rw [cut_eq hh]; exact max_le (min_le_right _ _) zero_le_one

theorem cut_one {j : ℕ} {x : ℝ} (hx : x ≤ j * h) : cut h j x = 1 := by
  rw [cut_eq hh]
  have : x / h ≤ j := (div_le_iff₀ hh).2 hx
  rw [min_eq_right (by linarith), max_eq_left zero_le_one]

theorem cut_zero {j : ℕ} {x : ℝ} (hx : ((j : ℝ) + 1) * h ≤ x) : cut h j x = 0 := by
  rw [cut_eq hh]
  have : (j : ℝ) + 1 ≤ x / h := (le_div_iff₀ hh).2 hx
  exact max_eq_right ((min_le_left _ _).trans (by linarith))

theorem hat_nonneg (j : ℕ) (x : ℝ) : 0 ≤ hat h j x := by
  cases j with
  | zero => exact cut_nonneg hh 0 x
  | succ j =>
    simp only [hat, sub_nonneg, cut_eq hh]
    push_cast
    gcongr; linarith

theorem hat_supp {j : ℕ} {x : ℝ} (hx : 0 ≤ x) (hne : hat h j x ≠ 0) : |x - j * h| ≤ h := by
  rw [abs_le]
  cases j with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    refine ⟨by linarith, not_lt.1 fun hlt => hne (cut_zero hh ?_)⟩
    simpa using hlt.le
  | succ j =>
    simp only [hat, sub_ne_zero] at hne
    push_cast
    constructor
    · by_contra hc
      exact hne (by rw [cut_one hh (j := j) (by linarith), cut_one hh (j := j+1) (by push_cast; linarith)])
    · by_contra hc
      exact hne (by rw [cut_zero hh (j := j) (by linarith), cut_zero hh (j := j+1) (by push_cast; linarith)])

end

theorem sum_hat (h : ℝ) (n : ℕ) (x : ℝ) : ∑ j ∈ range (n + 1), hat h j x = cut h n x := by
  induction n with
  | zero => simp [hat]
  | succ n ih => rw [sum_range_succ, ih]; simp only [hat]; ring

theorem integrable_cut {g : Measure ℝ} (hg : IsRadon g) (h : ℝ) (j : ℕ) :
    Integrable (cut h j) g :=
  ((integrable_ramp hg _).sub (integrable_ramp hg _)).div_const _

theorem integrable_hat {g : Measure ℝ} (hg : IsRadon g) (h : ℝ) (j : ℕ) :
    Integrable (hat h j) g := by
  cases j with
  | zero => exact integrable_cut hg h 0
  | succ j => exact (integrable_cut hg h _).sub (integrable_cut hg h _)

theorem integral_cut {g : Measure ℝ} (hg : IsRadon g) (h : ℝ) (j : ℕ) :
    ∫ x, cut h j x ∂g = cutI h j g := by
  unfold cut cutI W
  rw [integral_div, integral_sub (integrable_ramp hg _) (integrable_ramp hg _)]

theorem integral_hat {g : Measure ℝ} (hg : IsRadon g) (h : ℝ) (j : ℕ) :
    ∫ x, hat h j x ∂g = hatI h j g := by
  cases j with
  | zero => exact integral_cut hg h 0
  | succ j =>
    simp only [hat, hatI]
    rw [integral_sub (integrable_cut hg _ _) (integrable_cut hg _ _), integral_cut hg,
      integral_cut hg]

theorem W_zero {g : Measure ℝ} (hg : IsRadon g) : W g 0 = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_nonneg hg] with x hx
  exact max_eq_right (by linarith)

section conv
variable {ι : Type} {l : Filter ι} {gs : ι → Measure ℝ} {g : Measure ℝ}

theorem tendsto_W (hg : IsRadon g) (hgs : ∀ᶠ i in l, IsRadon (gs i)) (hW : WTendsto gs l g)
    {r : ℝ} (hr : 0 ≤ r) : Tendsto (fun i => W (gs i) r) l (𝓝 (W g r)) := by
  rcases hr.eq_or_lt with h | h
  · subst h
    rw [W_zero hg]
    exact tendsto_const_nhds.congr' (hgs.mono fun i hi => (W_zero hi).symm)
  · exact hW r h

theorem tendsto_cutI (hg : IsRadon g) (hgs : ∀ᶠ i in l, IsRadon (gs i)) (hW : WTendsto gs l g)
    {h : ℝ} (hh : 0 < h) (j : ℕ) : Tendsto (fun i => cutI h j (gs i)) l (𝓝 (cutI h j g)) :=
  ((tendsto_W hg hgs hW (by positivity)).sub (tendsto_W hg hgs hW (by positivity))).div_const _

theorem tendsto_hatI (hg : IsRadon g) (hgs : ∀ᶠ i in l, IsRadon (gs i)) (hW : WTendsto gs l g)
    {h : ℝ} (hh : 0 < h) (j : ℕ) : Tendsto (fun i => hatI h j (gs i)) l (𝓝 (hatI h j g)) := by
  cases j with
  | zero => exact tendsto_cutI hg hgs hW hh 0
  | succ j => exact (tendsto_cutI hg hgs hW hh _).sub (tendsto_cutI hg hgs hW hh _)

/-- Convergence passes to uniform limits. -/
theorem tendsto_of_approx {F : Measure ℝ → ℝ}
    (H : ∀ ε > 0, ∃ G : Measure ℝ → ℝ, Tendsto (fun i => G (gs i)) l (𝓝 (G g)) ∧
      |F g - G g| ≤ ε ∧ ∀ᶠ i in l, |F (gs i) - G (gs i)| ≤ ε) :
    Tendsto (fun i => F (gs i)) l (𝓝 (F g)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨G, hG, h1, h2⟩ := H (ε / 3) (by positivity)
  filter_upwards [h2, Metric.tendsto_nhds.1 hG (ε / 3) (by positivity)] with i hi hi'
  rw [Real.dist_eq] at *
  rw [abs_le] at h1 hi
  rw [abs_lt] at *
  constructor <;> linarith

end conv

/-- Error of a convex combination. -/
theorem abs_comb_sub_le {κ : Type*} (s : Finset κ) (w v : κ → ℝ) (f ε : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ i ∈ s, w i ≠ 0 → |v i - f| ≤ ε) :
    |(∑ i ∈ s, w i) * f - ∑ i ∈ s, w i * v i| ≤ ε * ∑ i ∈ s, w i := by
  rw [sum_mul, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw i hi), mul_comm ε]
  by_cases h0 : w i = 0
  · simp [h0]
  · rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left (hv i hi h0) (hw i hi)

/-- Choose a grid fine enough and long enough. -/
theorem exists_grid {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ (h : ℝ) (n : ℕ), 0 < h ∧ h < δ ∧ R ≤ n * h ∧ ((n : ℝ) + 1) * h ≤ 2 * R + δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (R / δ)
  have hn0 : (0 : ℝ) < n := (div_pos hR hδ).trans hn
  refine ⟨R / n, n, by positivity, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hn0]; rw [div_lt_iff₀ hδ] at hn; linarith
  · rw [mul_div_cancel₀ _ hn0.ne']
  · rw [add_mul, mul_div_cancel₀ _ hn0.ne', one_mul]
    have : R / n < δ := by rw [div_lt_iff₀ hn0]; rw [div_lt_iff₀ hδ] at hn; linarith
    linarith

end
end WaveKinetic.Ramp
end

section
/-! ## Continuity of `D` under convergence of ramp transforms. -/

namespace WaveKinetic.Ramp

open MeasureTheory Set Filter Topology Real _root_.WaveKinetic.Frame Finset

noncomputable section

theorem cutI_le {g : Measure ℝ} (hg : IsRadon g) {h R : ℝ} (hh : 0 < h) {n : ℕ}
    (hR : ((n : ℝ) + 1) * h ≤ R) : cutI h n g ≤ W g (R + 1) := by
  rw [← integral_cut hg]
  refine integral_mono (integrable_cut hg h n) (integrable_ramp hg _) fun x => ?_
  rcases le_total (((n : ℝ) + 1) * h) x with hx | hx
  · rw [cut_zero hh hx]; exact le_max_right _ _
  · exact (cut_le_one hh n x).trans (le_max_of_le_left (by linarith))

theorem cutI_nonneg {g : Measure ℝ} (hg : IsRadon g) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    0 ≤ cutI h n g := by
  rw [← integral_cut hg]; exact integral_nonneg (cut_nonneg hh n)

/-- Grid indices. -/
def grid (n : ℕ) : Finset (ℕ × ℕ × ℕ) := range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)

def node (h : ℝ) (i : ℕ × ℕ × ℕ) : ℝ × ℝ × ℝ := (i.1 * h, i.2.1 * h, i.2.2 * h)

def hat3 (h : ℝ) (i : ℕ × ℕ × ℕ) (p : ℝ × ℝ × ℝ) : ℝ :=
  hat h i.1 p.1 * (hat h i.2.1 p.2.1 * hat h i.2.2 p.2.2)

def cut3 (h : ℝ) (n : ℕ) (p : ℝ × ℝ × ℝ) : ℝ := cut h n p.1 * (cut h n p.2.1 * cut h n p.2.2)

theorem sum_hat3 (h : ℝ) (n : ℕ) (p : ℝ × ℝ × ℝ) : ∑ i ∈ grid n, hat3 h i p = cut3 h n p := by
  simp only [grid, hat3, cut3, sum_product, ← mul_sum, ← sum_mul, sum_hat]

theorem hat3_nonneg {h : ℝ} (hh : 0 < h) (i : ℕ × ℕ × ℕ) (p : ℝ × ℝ × ℝ) : 0 ≤ hat3 h i p :=
  mul_nonneg (hat_nonneg hh _ _) (mul_nonneg (hat_nonneg hh _ _) (hat_nonneg hh _ _))

theorem cut3_mem {h : ℝ} (hh : 0 < h) (n : ℕ) (p : ℝ × ℝ × ℝ) : 0 ≤ cut3 h n p ∧ cut3 h n p ≤ 1 := by
  have a := cut_nonneg hh n p.1; have b := cut_nonneg hh n p.2.1; have c := cut_nonneg hh n p.2.2
  have a' := cut_le_one hh n p.1; have b' := cut_le_one hh n p.2.1; have c' := cut_le_one hh n p.2.2
  refine ⟨by unfold cut3; positivity, ?_⟩
  calc cut3 h n p ≤ 1 * (1 * 1) := by unfold cut3; gcongr
    _ = 1 := by norm_num

/-- The interpolant. -/
def interp (F : ℝ × ℝ × ℝ → ℝ) (h : ℝ) (n : ℕ) (p : ℝ × ℝ × ℝ) : ℝ :=
  ∑ i ∈ grid n, hat3 h i p * F (node h i)

def interpI (F : ℝ × ℝ × ℝ → ℝ) (h : ℝ) (n : ℕ) (g : Measure ℝ) : ℝ :=
  ∑ i ∈ grid n, hatI h i.1 g * (hatI h i.2.1 g * hatI h i.2.2 g) * F (node h i)

theorem integrable_hat3 {g : Measure ℝ} (hg : IsRadon g) (h : ℝ) (i : ℕ × ℕ × ℕ) :
    Integrable (hat3 h i) (cube g) :=
  have := sfinite hg
  integrable_cube (integrable_hat hg h _) (integrable_hat hg h _) (integrable_hat hg h _)

theorem integrable_interp {g : Measure ℝ} (hg : IsRadon g) (F : ℝ × ℝ × ℝ → ℝ) (h : ℝ) (n : ℕ) :
    Integrable (interp F h n) (cube g) :=
  integrable_finsetSum _ fun i _ => (integrable_hat3 hg h i).mul_const _

theorem integral_interp {g : Measure ℝ} (hg : IsRadon g) (F : ℝ × ℝ × ℝ → ℝ) (h : ℝ) (n : ℕ) :
    ∫ p, interp F h n p ∂(cube g) = interpI F h n g := by
  have := sfinite hg
  unfold interp interpI
  rw [integral_finsetSum _ fun i _ => (integrable_hat3 hg h i).mul_const _]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_mul_const]
  unfold hat3
  rw [integral_cube, integral_hat hg, integral_hat hg, integral_hat hg]

theorem tendsto_interpI {ι : Type} {l : Filter ι} {gs : ι → Measure ℝ} {g : Measure ℝ}
    (hg : IsRadon g) (hgs : ∀ᶠ i in l, IsRadon (gs i)) (hW : WTendsto gs l g)
    (F : ℝ × ℝ × ℝ → ℝ) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    Tendsto (fun i => interpI F h n (gs i)) l (𝓝 (interpI F h n g)) :=
  tendsto_finsetSum _ fun i _ => ((tendsto_hatI hg hgs hW hh _).mul
    ((tendsto_hatI hg hgs hW hh _).mul (tendsto_hatI hg hgs hW hh _))).mul_const _

/-- The cube `[0, R]³`. -/
def boxR (R : ℝ) : Set (ℝ × ℝ × ℝ) := Icc 0 R ×ˢ Icc 0 R ×ˢ Icc 0 R

theorem exists_modulus {F : ℝ × ℝ × ℝ → ℝ} (hF : ContinuousOn F oct) (R : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ p ∈ boxR R, ∀ q ∈ boxR R,
      |p.1 - q.1| < δ → |p.2.1 - q.2.1| < δ → |p.2.2 - q.2.2| < δ → |F q - F p| ≤ ε := by
  have hc : IsCompact (boxR R) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1 (hc.uniformContinuousOn_of_continuous
    (hF.mono fun p hp => ⟨hp.1.1, hp.2.1.1, hp.2.2.1⟩)) ε hε
  refine ⟨δ, hδ, fun p hp q hq h1 h2 h3 => (H q hq p hp ?_).le⟩
  rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, dist_comm, dist_comm q.2.1,
    dist_comm q.2.2]
  exact ⟨h1, h2, h3⟩

theorem interp_err {F : ℝ × ℝ × ℝ → ℝ} {h R δ ε : ℝ} {n : ℕ} (hh : 0 < h) (hδ : h < δ)
    (hR : ((n : ℝ) + 1) * h ≤ R)
    (H : ∀ p ∈ boxR R, ∀ q ∈ boxR R,
      |p.1 - q.1| < δ → |p.2.1 - q.2.1| < δ → |p.2.2 - q.2.2| < δ → |F q - F p| ≤ ε)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ oct) : |cut3 h n p * F p - interp F h n p| ≤ ε * cut3 h n p := by
  rw [← sum_hat3]
  refine abs_comb_sub_le _ _ _ _ _ (fun i _ => hat3_nonneg hh i p) fun i hi hne => ?_
  simp only [grid, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hi
  simp only [hat3, ne_eq, mul_eq_zero, not_or] at hne
  have d1 := hat_supp hh hp.1 hne.1
  have d2 := hat_supp hh hp.2.1 hne.2.1
  have d3 := hat_supp hh hp.2.2 hne.2.2
  have key : ∀ (j : ℕ) (x : ℝ), j ≤ n → 0 ≤ x → |x - j * h| ≤ h →
      x ∈ Icc 0 R ∧ (j : ℝ) * h ∈ Icc 0 R := by
    intro j x hj hx hd
    have : (j : ℝ) ≤ n := by exact_mod_cast hj
    have := mul_le_mul_of_nonneg_right this hh.le
    rw [abs_le] at hd
    exact ⟨⟨hx, by linarith⟩, by positivity, by linarith⟩
  obtain ⟨a1, b1⟩ := key _ _ hi.1 hp.1 d1
  obtain ⟨a2, b2⟩ := key _ _ hi.2.1 hp.2.1 d2
  obtain ⟨a3, b3⟩ := key _ _ hi.2.2 hp.2.2 d3
  exact H p ⟨a1, a2, a3⟩ (node h i) ⟨b1, b2, b3⟩ (d1.trans_lt hδ) (d2.trans_lt hδ) (d3.trans_lt hδ)

/-- A globally defined version of `k_r`. -/
abbrev kc (r : ℝ) (p : ℝ × ℝ × ℝ) : ℝ := k r p.1 p.2.1 p.2.2

theorem D_approx {ρ A r T h R δ ε η : ℝ} {n : ℕ} {g : Measure ℝ} (hρ : Adm ρ) (hg : IsRadon g)
    (hA : NormLE ρ g A) (hr : 0 < r) (hT : 1 ≤ T) (hrT : r ≤ T)
    (hη : 3 * bθ ρ A r * btw ρ A r T ^ 2 ≤ η) (hh : 0 < h) (hδ : h < δ) (hn : 2 * T ≤ n * h)
    (hR : ((n : ℝ) + 1) * h ≤ R) (hε : 0 ≤ ε)
    (H : ∀ p ∈ boxR R, ∀ q ∈ boxR R,
      |p.1 - q.1| < δ → |p.2.1 - q.2.1| < δ → |p.2.2 - q.2.2| < δ → |kc r q - kc r p| ≤ ε) :
    |D g r - interpI (kc r) h n g| ≤ ε * W g (R + 1) ^ 3 + η := by
  have := sfinite hg
  have ik := (D_le hρ hg hA hr).1
  have ii := integrable_interp hg (kc r) h n
  have ic : Integrable (cut3 h n) (cube g) :=
    integrable_cube (integrable_cut hg h n) (integrable_cut hg h n) (integrable_cut hg h n)
  have it := ik.indicator (measurableSet_far (2 * T))
  rw [← integral_interp hg, D, ← integral_sub ik ii]
  refine abs_integral_le_integral_abs.trans ?_
  have hle : ∫ p, |kr3 r p - interp (kc r) h n p| ∂(cube g) ≤
      ∫ p, ε * cut3 h n p + (far (2 * T)).indicator (kr3 r) p ∂(cube g) := by
    refine integral_mono_ae (ik.sub ii).abs ((ic.const_mul ε).add it) ?_
    filter_upwards [ae_cube hg] with p hp
    have e := interp_err (F := kc r) hh hδ hR H hp
    rw [kr3_eq r hp.1 hp.2.1 hp.2.2]
    change |kc r p - _| ≤ _
    have k0 : 0 ≤ kc r p := k_nonneg _ _ _ _
    obtain ⟨c0, c1⟩ := cut3_mem hh n p
    rw [abs_le] at e ⊢
    by_cases hf : p ∈ far (2 * T)
    · rw [indicator_of_mem hf, kr3_eq r hp.1 hp.2.1 hp.2.2]
      have : cut3 h n p * kc r p ≤ kc r p := mul_le_of_le_one_left k0 c1
      have : 0 ≤ cut3 h n p * kc r p := mul_nonneg c0 k0
      constructor <;> linarith
    · rw [indicator_of_notMem hf]
      have hf : max (max p.1 p.2.1) p.2.2 < 2 * T := not_le.1 hf
      simp only [max_lt_iff] at hf
      have : cut3 h n p = 1 := by
        rw [cut3, cut_one hh (by linarith), cut_one hh (by linarith), cut_one hh (by linarith)]
        norm_num
      rw [this] at e ⊢
      constructor <;> linarith
  refine hle.trans ?_
  rw [integral_add (ic.const_mul ε) it, integral_const_mul,
    integral_indicator (measurableSet_far _)]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hε) ((tail_le hρ hg hA hr hT hrT).trans hη)
  unfold cut3
  rw [integral_cube, integral_cut hg]
  have := cutI_nonneg hg hh n
  have := cutI_le hg hh hR
  calc _ = cutI h n g ^ 3 := by ring
    _ ≤ _ := by gcongr

theorem dcontC : DContC := by
  intro ρ hρ ι l gs g A _ hg hgs hW r hr
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hgA : NormLE ρ g A := fun q hq =>
    le_of_tendsto (hW q (by linarith)) (hgs.mono fun _ hi => hi.2 q hq)
  have hA0 := normLE_nonneg hgA
  have hrad : ∀ᶠ i in l, IsRadon (gs i) := hgs.mono fun _ hi => hi.1
  refine tendsto_of_approx (F := fun g => D g r) fun ε hε => ?_
  obtain ⟨T, hT, hrT, hη⟩ := exists_tail_small hρ A hr (half_pos hε)
  set R := 2 * (2 * T) + 1 with hRdef
  have hR0 : 0 ≤ R + 1 := by positivity
  set M := A * (R + 1) ^ (2 - ρ) with hM
  have hM0 : 0 ≤ M := by positivity
  set ε' := ε / 2 / (M ^ 3 + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨δ, hδ, H⟩ := exists_modulus (F := kc r) (continuousOn_k hr) R hε'0
  obtain ⟨h, n, hh, hδ', hn, hnR⟩ := exists_grid (lt_min hδ one_pos) (by positivity : 0 < 2 * T)
  have hδ' : h < δ := hδ'.trans_le (min_le_left _ _)
  have hnR : ((n : ℝ) + 1) * h ≤ R := hnR.trans (by linarith [min_le_right δ 1])
  have key : ∀ g', IsRadon g' → NormLE ρ g' A → |D g' r - interpI (kc r) h n g'| ≤ ε := by
    intro g' h1 h2
    refine (D_approx hρ h1 h2 hr hT hrT hη hh hδ' hn hnR hε'0.le H).trans ?_
    have := W_nonneg g' (R + 1)
    have hW' : W g' (R + 1) ≤ M := h2 _ (by rw [hRdef]; linarith)
    calc ε' * W g' (R + 1) ^ 3 + ε / 2 ≤ ε' * (M ^ 3 + 1) + ε / 2 := by
          gcongr; exact (pow_le_pow_left₀ this hW' 3).trans (by linarith)
      _ = ε := by rw [hε']; field_simp; ring
  exact ⟨interpI (kc r) h n, tendsto_interpI hg.1 hrad hW _ hh n, key g hg.1 hgA,
    hgs.mono fun i hi => key _ hi.1 hi.2⟩

end
end WaveKinetic.Ramp
end

section
/-! ## Solutions on compact time windows. -/

namespace WaveKinetic.Ramp

open MeasureTheory Set Filter Topology Real _root_.WaveKinetic.Frame

noncomputable section

theorem icc_subset_dom {I : Set ℝ} (hI : TimeDom I) {s t : ℝ} (hs : s ∈ I) : Icc s t ⊆ I := by
  rcases hI with rfl | rfl
  · exact fun x hx => le_trans (mem_Ici.1 hs) hx.1
  · exact fun x hx => lt_of_lt_of_le (mem_Ioi.1 hs) hx.1

theorem exists_window {I : Set ℝ} (hI : TimeDom I) {τ : ℝ} (hτ : τ ∈ I) :
    ∃ s ∈ I, ∃ t ∈ I, s ≤ t ∧ Icc s t ∈ 𝓝[I] τ := by
  rcases hI with rfl | rfl
  · have hτ : 0 ≤ τ := hτ
    refine ⟨0, mem_Ici.2 le_rfl, τ + 1, mem_Ici.2 (by linarith), by linarith, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (lt_add_one τ))]
      with x h1 h2 using ⟨h1, h2⟩
  · have hτ : 0 < τ := hτ
    exact ⟨τ / 2, mem_Ioi.2 (by linarith), τ + 1, mem_Ioi.2 (by linarith), by linarith,
      nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith))⟩

/-- A family of measures on `[s, t]` with bounded norm and continuous `D`. -/
structure Window (ρ : ℝ) (g : ℝ → Measure ℝ) (s t A : ℝ) : Prop where
  adm : Adm ρ
  le : s ≤ t
  radon : ∀ τ ∈ Icc s t, IsRadon (g τ)
  norm : ∀ τ ∈ Icc s t, NormLE ρ (g τ) A
  cont : ∀ r : ℝ, 0 < r → ContinuousOn (fun τ => D (g τ) r) (Icc s t)

/-- Clamping to `[s, t]`. -/
def clamp (s t τ : ℝ) : ℝ := max s (min τ t)

namespace Window
variable {ρ s t A : ℝ} {g : ℝ → Measure ℝ} (hw : Window ρ g s t A)
include hw

theorem clamp_mem (τ : ℝ) : clamp s t τ ∈ Icc s t :=
  ⟨le_max_left _ _, max_le hw.le (min_le_right _ _)⟩

omit hw in
theorem clamp_eq {τ : ℝ} (hτ : τ ∈ Icc s t) : clamp s t τ = τ := by
  rw [clamp, min_eq_left hτ.2, max_eq_right hτ.1]

theorem continuous_clamp {r : ℝ} (hr : 0 < r) : Continuous fun τ => D (g (clamp s t τ)) r :=
  (hw.cont r hr).comp_continuous (by unfold clamp; fun_prop) hw.clamp_mem

theorem measurable_joint {η : ℝ → ℝ} (hη : Continuous η) :
    Measurable fun q : ℝ × ℝ => if 0 < q.2 then D (g (clamp s t q.1)) q.2 * η q.2 else 0 := by
  refine measurable_uncurry_of_continuous_of_measurable
    (u := fun τ u => if 0 < u then D (g (clamp s t τ)) u * η u else 0) (fun u => ?_) fun τ => ?_
  · by_cases hu : 0 < u
    · simp only [hu, ↓reduceIte]; exact (hw.continuous_clamp hu).mul continuous_const
    · simp only [hu, ↓reduceIte]; exact continuous_const
  · exact Measurable.ite measurableSet_Ioi
      ((measurable_D (hw.radon _ (hw.clamp_mem τ))).mul hη.measurable) measurable_const

theorem integrable_joint {η : ℝ → ℝ} (hη : Continuous η) (R : ℝ) :
    Integrable (Function.uncurry fun τ u => D (g τ) u * η u)
      ((volume.restrict (Ioc s t)).prod (volume.restrict (Ioc 0 R))) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_Ioc hη R
  have h1 : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume.restrict (Ioc (0 : ℝ) R))),
      q.1 ∈ Ioc s t := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have h2 : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume.restrict (Ioc (0 : ℝ) R))),
      q.2 ∈ Ioc 0 R := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  refine Integrable.mono' (integrable_const (bθ ρ A (2 * R) ^ 3 * M))
    ((hw.measurable_joint hη).aestronglyMeasurable.congr ?_) ?_
  · filter_upwards [h1, h2] with q a b
    simp [b.1, clamp_eq (Ioc_subset_Icc_self a), Function.uncurry]
  · filter_upwards [h1, h2] with q a b
    have a' := Ioc_subset_Icc_self a
    simp only [Function.uncurry]
    rw [norm_mul, Real.norm_of_nonneg (D_nonneg (hw.radon _ a') _)]
    have := D_le' hw.adm (hw.radon _ a') (hw.norm _ a') b.1 b.2
    exact mul_le_mul this (hM _ b) (norm_nonneg _) ((D_nonneg (hw.radon _ a') _).trans this)

/-- Fubini in time and radius. -/
theorem swap {η : ℝ → ℝ} (hη : Continuous η) (R : ℝ) :
    ∫ τ in s..t, ∫ u in Ioc 0 R, D (g τ) u * η u =
      ∫ u in Ioc 0 R, (∫ τ in s..t, D (g τ) u) * η u := by
  simp_rw [intervalIntegral.integral_of_le hw.le, ← integral_mul_const]
  exact integral_integral_swap (hw.integrable_joint hη R)

theorem integrable_time {η : ℝ → ℝ} (hη : Continuous η) (R : ℝ) :
    IntervalIntegrable (fun τ => ∫ u in Ioc 0 R, D (g τ) u * η u) volume s t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hw.le).2 (hw.integrable_joint hη R).integral_prod_left

theorem integrable_radius {η : ℝ → ℝ} (hη : Continuous η) (R : ℝ) :
    IntegrableOn (fun u => (∫ τ in s..t, D (g τ) u) * η u) (Ioc 0 R) := by
  simp_rw [intervalIntegral.integral_of_le hw.le, ← integral_mul_const]
  exact (hw.integrable_joint hη R).integral_prod_right

/-- The time integral of `D` is continuous in the radius. -/
theorem continuousAt_J {r : ℝ} (hr : 0 < r) :
    ContinuousAt (fun u => ∫ τ in s..t, D (g τ) u) r := by
  simp_rw [intervalIntegral.integral_of_le hw.le]
  have hnb : ∀ᶠ u in 𝓝 r, 0 < u ∧ u ≤ 2 * r := by
    filter_upwards [Ioo_mem_nhds hr (show r < 2 * r by linarith)] with u hu using ⟨hu.1, hu.2.le⟩
  have hmem : ∀ᵐ τ ∂(volume.restrict (Ioc s t)), τ ∈ Icc s t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h
  refine continuousAt_of_dominated (bound := fun _ => bθ ρ A (2 * (2 * r)) ^ 3) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [hnb] with u hu
    exact ((hw.cont u hu.1).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hnb] with u hu
    filter_upwards [hmem] with τ hτ
    rw [Real.norm_of_nonneg (D_nonneg (hw.radon _ hτ) _)]
    exact D_le' hw.adm (hw.radon _ hτ) (hw.norm _ hτ) hu.1 hu.2
  · filter_upwards [hmem] with τ hτ
    exact (continuousOn_D hw.adm ⟨hw.radon _ hτ, A, hw.norm _ hτ⟩).continuousAt
      (Ioi_mem_nhds hr)

end Window

theorem W_sub_le {g : Measure ℝ} (hg : IsRadon g) {u v : ℝ} (huv : u ≤ v) :
    W g v - W g u ≤ (v - u) * W g (v + 1) := by
  unfold W
  rw [← integral_sub (integrable_ramp hg v) (integrable_ramp hg u), ← integral_const_mul]
  refine integral_mono ((integrable_ramp hg v).sub (integrable_ramp hg u))
    ((integrable_ramp hg _).const_mul _) fun x => ?_
  rcases le_total v x with hx | hx
  · simp only [max_eq_right (sub_nonpos.2 hx), max_eq_right (sub_nonpos.2 (huv.trans hx)), sub_self]
    exact mul_nonneg (by linarith) (le_max_right _ _)
  · have : 1 ≤ max (v + 1 - x) 0 := le_max_of_le_left (by linarith)
    refine le_trans ?_ (le_mul_of_one_le_right (by linarith) this)
    rw [max_eq_left (sub_nonneg.2 hx)]
    linarith [le_max_left (u - x) 0]

theorem continuous_W {g : Measure ℝ} (hg : IsRadon g) : Continuous (W g) := by
  rw [continuous_iff_continuousAt]
  intro r
  have key : ∀ u ∈ Icc (r - 1) (r + 1), |W g u - W g r| ≤ |u - r| * W g (r + 2) := by
    intro u hu
    rcases le_total r u with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 (W_mono hg h)), abs_of_nonneg (sub_nonneg.2 h)]
      exact (W_sub_le hg h).trans (mul_le_mul_of_nonneg_left (W_mono hg (by linarith [hu.2]))
        (by linarith))
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (W_mono hg h)), abs_sub_comm u,
        abs_of_nonneg (sub_nonneg.2 h)]
      exact (W_sub_le hg h).trans (mul_le_mul_of_nonneg_left (W_mono hg (by linarith))
        (by linarith))
  have hc : Tendsto (fun u => |u - r| * W g (r + 2)) (𝓝 r) (𝓝 0) := by
    have : Continuous fun u => |u - r| * W g (r + 2) := by fun_prop
    simpa using this.tendsto r
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hc
  filter_upwards [Icc_mem_nhds (show r - 1 < r by linarith) (show r < r + 1 by linarith)]
    with u hu using key u hu

end
end WaveKinetic.Ramp
end

section
/-! ## Weak solutions are ramp solutions. -/

namespace WaveKinetic.Ramp

open MeasureTheory Set Filter Topology Real _root_.WaveKinetic.Frame

noncomputable section

theorem isCc_ramp (r : ℝ) : IsCc fun x => max (r - x) 0 :=
  ⟨by fun_prop, r, fun x hx => max_eq_right (by linarith)⟩

/-- Two functions continuous at `r` whose bump averages agree coincide at `r`. -/
theorem eq_of_bump {F G : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hF : ContinuousAt F r)
    (hG : ContinuousAt G r)
    (H : ∀ ε, 0 < ε → IntegrableOn (fun u => F u * bump r ε u) (Ioc 0 (r + ε)) ∧
      IntegrableOn (fun u => G u * bump r ε u) (Ioc 0 (r + ε)) ∧
      ∫ u in Ioc 0 (r + ε), F u * bump r ε u = ∫ u in Ioc 0 (r + ε), G u * bump r ε u) :
    F r = G r := by
  refine eq_of_abs_sub_le_all fun δ hδ => ?_
  obtain ⟨e1, he1, H1⟩ := Metric.continuousAt_iff.1 hF (δ / 2) (half_pos hδ)
  obtain ⟨e2, he2, H2⟩ := Metric.continuousAt_iff.1 hG (δ / 2) (half_pos hδ)
  set ε := min e1 e2 / 2 with hεdef
  have hε : 0 < ε := half_pos (lt_min he1 he2)
  have hd : ∀ u, r ≤ u → u ≤ r + ε → dist u r ≤ ε := fun u h1 h2 => by
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
  obtain ⟨i1, i2, heq⟩ := H ε hε
  have a1 := abs_bump_sub_le hr hε i1 fun u h1 h2 =>
    (H1 ((hd u h1 h2).trans_lt (by linarith [min_le_left e1 e2]))).le
  have a2 := abs_bump_sub_le hr hε i2 fun u h1 h2 =>
    (H2 ((hd u h1 h2).trans_lt (by linarith [min_le_right e1 e2]))).le
  rw [heq] at a1
  rw [abs_le] at *
  constructor <;> linarith

theorem rampSol_of_weak {ρ : ℝ} {I : Set ℝ} {g : ℝ → Measure ℝ} (hρ : Adm ρ) (hI : TimeDom I)
    (h : IsWeakSolution ρ I g) : RampSol ρ I g := by
  have dc : ∀ r : ℝ, 0 < r → ContinuousOn (fun τ => D (g τ) r) I := by
    intro r hr τ hτ
    obtain ⟨s, hs, t, ht, hst, hnb⟩ := exists_window hI hτ
    obtain ⟨A, hA⟩ := h.bdd s hs t ht hst
    exact dcontC ρ hρ ℝ (𝓝[I] τ) g (g τ) A inferInstance (h.mem τ hτ)
      (mem_of_superset hnb fun x hx => ⟨(h.mem x (icc_subset_dom hI hs hx)).1, hA x hx⟩)
      (fun q _ => h.cont _ (isCc_ramp q) τ hτ) r hr
  refine ⟨h.mem, h.bdd, dc, fun s hs t ht hst r hr => ?_⟩
  obtain ⟨A, hA⟩ := h.bdd s hs t ht hst.le
  have sub := icc_subset_dom (t := t) hI hs
  have hw : Window ρ g s t A := ⟨hρ, hst.le, fun τ hτ => (h.mem τ (sub hτ)).1, hA,
    fun q hq => (dc q hq).mono sub⟩
  have rs := (h.mem s hs).1
  have rt := (h.mem t ht).1
  refine eq_of_bump (F := fun u => W (g t) u - W (g s) u) hr
    ((continuous_W rt).sub (continuous_W rs)).continuousAt (hw.continuousAt_J hr)
    fun ε hε => ?_
  have hc := continuous_bump r ε
  have hz : ∀ u, r + ε ≤ u → bump r ε u = 0 := fun u hu => bump_eq_zero (Or.inr hu)
  have hm := isMix_test (by positivity) hc hz
  have i1 := integrableOn_mul_cont (R := r + ε) (continuous_W rt) hc
  have i2 := integrableOn_mul_cont (R := r + ε) (continuous_W rs) hc
  simp_rw [sub_mul]
  refine ⟨i1.sub i2, hw.integrable_radius hc _, ?_⟩
  rw [integral_sub i1 i2, ← integral_mix hm rt, ← integral_mix hm rs, ← hw.swap hc,
    h.weak s hs t ht hst _ (isTest_test hc hz)]
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le hst.le] at hτ
  exact collision_mix hρ hm (h.mem τ (sub hτ))

end
end WaveKinetic.Ramp
end

section
/-! ## Weak solutions and ramp solutions coincide. -/

namespace WaveKinetic.Ramp

open MeasureTheory Set Filter Topology Real _root_.WaveKinetic.Frame

noncomputable section

theorem integrable_cc {φ : ℝ → ℝ} (hφ : IsCc φ) {g : Measure ℝ} (hg : IsRadon g) :
    Integrable φ g := by
  obtain ⟨hc, R, hR⟩ := hφ
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ((integrable_ramp hg (R + 1)).const_mul (max M 0)).mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_nonneg hg] with x hx
  rcases le_total R x with h | h
  · rw [hR x h, norm_zero]; exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
  · exact ((hM x ⟨hx, h⟩).trans (le_max_left _ _)).trans
      (le_mul_of_one_le_right (le_max_right _ _) (le_max_of_le_left (by linarith)))

def interp1 (φ : ℝ → ℝ) (h : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), hat h j x * φ (j * h)

def interpI1 (φ : ℝ → ℝ) (h : ℝ) (n : ℕ) (g : Measure ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), hatI h j g * φ (j * h)

theorem interp1_err {φ : ℝ → ℝ} {h R δ ε : ℝ} {n : ℕ} (hh : 0 < h) (hδ : h < δ)
    (hn : R ≤ n * h) (hz : ∀ x, R ≤ x → φ x = 0)
    (H : ∀ x ∈ Icc 0 (((n : ℝ) + 1) * h), ∀ y ∈ Icc 0 (((n : ℝ) + 1) * h),
      |x - y| < δ → |φ y - φ x| ≤ ε) {x : ℝ} (hx : 0 ≤ x) :
    |φ x - interp1 φ h n x| ≤ ε * cut h n x := by
  have e : φ x = (∑ j ∈ Finset.range (n + 1), hat h j x) * φ x := by
    rw [sum_hat]
    rcases le_total x (n * h) with h' | h'
    · rw [cut_one hh h', one_mul]
    · rw [hz x (hn.trans h'), mul_zero]
  rw [e, interp1, ← sum_hat]
  refine abs_comb_sub_le _ _ _ _ _ (fun j _ => hat_nonneg hh j x) fun j hj hne => ?_
  have hj : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hs := hat_supp hh hx hne
  have hjh : (j : ℝ) * h ≤ n * h := mul_le_mul_of_nonneg_right hj hh.le
  have := (abs_le.1 hs).2
  exact H x ⟨hx, by linarith⟩ _ ⟨by positivity, by linarith⟩ (hs.trans_lt hδ)

theorem abs_interpI1_sub_le {φ : ℝ → ℝ} (hφ : IsCc φ) {h ε : ℝ} {n : ℕ}
    (H : ∀ x, 0 ≤ x → |φ x - interp1 φ h n x| ≤ ε * cut h n x) {g : Measure ℝ}
    (hg : IsRadon g) : |(∫ x, φ x ∂g) - interpI1 φ h n g| ≤ ε * cutI h n g := by
  have hi : ∀ j ∈ Finset.range (n + 1), Integrable (fun x => hat h j x * φ (j * h)) g :=
    fun j _ => (integrable_hat hg h j).mul_const _
  have hI : Integrable (interp1 φ h n) g := integrable_finsetSum _ hi
  have e : interpI1 φ h n g = ∫ x, interp1 φ h n x ∂g := by
    unfold interp1 interpI1
    rw [integral_finsetSum _ hi]
    simp only [integral_mul_const, integral_hat hg]
  rw [e, ← integral_sub (integrable_cc hφ hg) hI, ← integral_cut hg, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae
    ((integrable_cc hφ hg).sub hI).abs ((integrable_cut hg h n).const_mul _)
    ((ae_nonneg hg).mono H))

/-- Convergence of ramp transforms implies vague convergence. -/
theorem tendsto_cc {ι : Type} {l : Filter ι} {gs : ι → Measure ℝ} {g : Measure ℝ}
    (hg : IsRadon g) (hgs : ∀ᶠ i in l, IsRadon (gs i)) (hW : WTendsto gs l g)
    {φ : ℝ → ℝ} (hφ : IsCc φ) :
    Tendsto (fun i => ∫ x, φ x ∂(gs i)) l (𝓝 (∫ x, φ x ∂g)) := by
  refine tendsto_of_approx (F := fun g => ∫ x, φ x ∂g) fun ε hε => ?_
  obtain ⟨hc, R₀, hR₀⟩ := hφ
  set R := max R₀ 1 with hRdef
  have hR : 0 < R := lt_max_of_lt_right one_pos
  set T := 2 * R + 1 with hT
  have hT0 : 0 < T + 1 := by positivity
  set M := W g (T + 1) + 1 with hM
  have hM0 : 0 < M := by have := W_nonneg g (T + 1); positivity
  have hε' : 0 < ε / M := div_pos hε hM0
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := T)).uniformContinuousOn_of_continuous hc.continuousOn)
    _ hε'
  obtain ⟨h, n, hh, hδ', hn, hnR⟩ := exists_grid (lt_min hδ one_pos) hR
  have hnR : ((n : ℝ) + 1) * h ≤ T := hnR.trans (by linarith [min_le_right δ 1])
  have herr : ∀ x, 0 ≤ x → |φ x - interp1 φ h n x| ≤ ε / M * cut h n x := fun x hx =>
    interp1_err hh (hδ'.trans_le (min_le_left _ _)) hn
      (fun x hx => hR₀ x ((le_max_left _ _).trans hx))
      (fun x hx y hy hxy => (H y ⟨hy.1, hy.2.trans hnR⟩ x ⟨hx.1, hx.2.trans hnR⟩
        (by rwa [dist_comm])).le) hx
  have key : ∀ g', IsRadon g' → W g' (T + 1) ≤ M →
      |(∫ x, φ x ∂g') - interpI1 φ h n g'| ≤ ε := fun g' h1 h2 =>
    (abs_interpI1_sub_le ⟨hc, R₀, hR₀⟩ herr h1).trans
      ((mul_le_mul_of_nonneg_left ((cutI_le h1 hh hnR).trans h2) hε'.le).trans
        (div_mul_cancel₀ ε hM0.ne').le)
  refine ⟨interpI1 φ h n, tendsto_finsetSum _ fun j _ =>
    (tendsto_hatI hg hgs hW hh j).mul_const _, key g hg (by linarith), ?_⟩
  filter_upwards [hgs, (hW _ hT0).eventually (ge_mem_nhds (lt_add_one (W g (T + 1))))]
    with i h1 h2 using key _ h1 h2

/-! ### From ramp solutions to weak solutions -/

theorem continuousOn_W_time {ρ : ℝ} {I : Set ℝ} {g : ℝ → Measure ℝ} (hρ : Adm ρ)
    (hI : TimeDom I) (h : RampSol ρ I g) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun τ => W (g τ) r) I := by
  intro τ hτ
  obtain ⟨s, hs, t, ht, hst, hnb⟩ := exists_window hI hτ
  obtain ⟨A, hA⟩ := h.bdd s hs t ht hst
  have sub := icc_subset_dom (t := t) hI hs
  have hτ' : τ ∈ Icc s t := mem_of_mem_nhdsWithin hτ hnb
  set B := bθ ρ A (2 * r) ^ 3
  have key : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, u < v → |W (g v) r - W (g u) r| ≤ B * |v - u| := by
    intro u hu v hv huv
    rw [h.ramp u (sub hu) v (sub hv) huv r hr]
    rw [← Real.norm_eq_abs]; refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le huv.le] at hx
    have hx' : x ∈ Icc s t := ⟨hu.1.trans hx.1.le, hx.2.trans hv.2⟩
    have rx := (h.mem x (sub hx')).1
    rw [Real.norm_of_nonneg (D_nonneg rx r)]
    exact (D_le hρ rx (hA x hx') hr).2
  have key' : ∀ u ∈ Icc s t, |W (g u) r - W (g τ) r| ≤ B * |u - τ| := by
    intro u hu
    rcases lt_trichotomy u τ with h' | rfl | h'
    · rw [abs_sub_comm, abs_sub_comm u]; exact key u hu τ hτ' h'
    · simp
    · exact key τ hτ' u hu h'
  have hc : Tendsto (fun u => B * |u - τ|) (𝓝[I] τ) (𝓝 0) := by
    have : Continuous fun u => B * |u - τ| := by fun_prop
    simpa using (this.tendsto τ).mono_left nhdsWithin_le_nhds
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hc
  filter_upwards [hnb] with u hu using key' u hu

theorem weak_of_rampSol {ρ : ℝ} {I : Set ℝ} {g : ℝ → Measure ℝ} (hρ : Adm ρ) (hI : TimeDom I)
    (h : RampSol ρ I g) : IsWeakSolution ρ I g := by
  refine ⟨h.mem, fun φ hφ τ hτ => ?_, h.bdd, fun s hs t ht hst φ hφ => ?_⟩
  · exact tendsto_cc (h.mem τ hτ).1 (mem_of_superset self_mem_nhdsWithin fun x hx =>
      (h.mem x hx).1) (fun r hr => continuousOn_W_time hρ hI h hr τ hτ) hφ
  obtain ⟨A, hA⟩ := h.bdd s hs t ht hst.le
  obtain ⟨R, hm⟩ := exists_isMix hφ
  have sub := icc_subset_dom (t := t) hI hs
  have hw : Window ρ g s t A := ⟨hρ, hst.le, fun τ hτ => (h.mem τ (sub hτ)).1, hA,
    fun q hq => (h.dcont q hq).mono sub⟩
  have rs := (h.mem s hs).1
  have rt := (h.mem t ht).1
  rw [integral_mix hm rt, integral_mix hm rs,
    ← integral_sub (integrableOn_mul_cont (continuous_W rt) hm.cont)
      (integrableOn_mul_cont (continuous_W rs) hm.cont),
    intervalIntegral.integral_congr (g := fun τ => ∫ u in Ioc 0 R, D (g τ) u * deriv (deriv φ) u)
      fun τ hτ => collision_mix hρ hm (h.mem τ (sub (by rwa [uIcc_of_le hst.le] at hτ))),
    hw.swap hm.cont]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  rw [← sub_mul, h.ramp s hs t ht hst u hu.1]

theorem rampC : RampC := fun ρ hρ I hI g => ⟨rampSol_of_weak hρ hI, weak_of_rampSol hρ hI⟩

end
end WaveKinetic.Ramp
end

section
/-! ## Dominated variation of `D`. -/

namespace WaveKinetic.Ramp

open MeasureTheory Set Filter Topology Real _root_.WaveKinetic.Frame
open scoped ENNReal

noncomputable section

/-- The constant `w` on `(l, h]`. -/
def step (w l h s : ℝ) : ℝ≥0∞ := if l < s ∧ s ≤ h then ENNReal.ofReal w else 0

theorem lintegral_step {w : ℝ} (hw : 0 ≤ w) (l h u v : ℝ) :
    ∫⁻ s in Ioc u v, step w l h s = ENNReal.ofReal (w * overlap l h u v) := by
  have : step w l h = (Ioc l h).indicator fun _ => ENNReal.ofReal w := by
    ext s; simp [step, indicator_apply]
  rw [this, lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    setLIntegral_const, Ioc_inter_Ioc, volume_Ioc, ENNReal.ofReal_mul hw, overlap, max_comm u l,
    min_comm v h]
  congr 1
  rcases le_total (min h v - max l u) 0 with h0 | h0
  · rw [max_eq_right h0, ENNReal.ofReal_of_nonpos h0, ENNReal.ofReal_zero]
  · rw [max_eq_left h0]

theorem measurable_step {X : Type*} [MeasurableSpace X] {w l h s : X → ℝ} (hw : Measurable w)
    (hl : Measurable l) (hh : Measurable h) (hs : Measurable s) :
    Measurable fun p => step (w p) (l p) (h p) (s p) :=
  Measurable.ite ((measurableSet_lt hl hs).inter (measurableSet_le hs hh)) hw.ennreal_ofReal
    measurable_const

/-- A majorant for the slope of `k` in the radius. -/
def slope (a b c s : ℝ) : ℝ≥0∞ :=
  step (w1 b c / 3) (c - (b - a)) (c + (b - a)) s + step (w2 a b c / 3) (a + b - c) c s

def slope3 (p : ℝ × ℝ × ℝ) (s : ℝ) : ℝ≥0∞ :=
  slope (lo3 p.1 p.2.1 p.2.2) (mid3 p.1 p.2.1 p.2.2) (hi3 p.1 p.2.1 p.2.2) s

theorem measurable_slope3 : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ => slope3 q.1 q.2 := by
  obtain ⟨h1, h2, h3⟩ := measurable_sym (X := (ℝ × ℝ × ℝ) × ℝ) (x := fun q => q.1.1)
    (y := fun q => q.1.2.1) (z := fun q => q.1.2.2) (by fun_prop) (by fun_prop) (by fun_prop)
  unfold slope3 slope w1 w2
  exact (measurable_step (by fun_prop) (by fun_prop) (by fun_prop) measurable_snd).add
    (measurable_step (by fun_prop) (by fun_prop) (by fun_prop) measurable_snd)

theorem lintegral_slope (a b c u v : ℝ) : ∫⁻ s in Ioc u v, slope a b c s =
    ENNReal.ofReal ((w1 b c * overlap (c - (b - a)) (c + (b - a)) u v +
        w2 a b c * overlap (a + b - c) c u v) / 3) := by
  have h1 := w1_nonneg b c
  have h2 := w2_nonneg a b c
  have := overlap_nonneg (c - (b - a)) (c + (b - a)) u v
  have := overlap_nonneg (a + b - c) c u v
  unfold slope
  rw [lintegral_add_left (f := step (w1 b c / 3) (c - (b - a)) (c + (b - a)))
    (measurable_step measurable_const measurable_const measurable_const measurable_id), lintegral_step (by positivity), lintegral_step (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

theorem var_le_theta {a b c u v R : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hR : 0 < R)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ R) :
    (w1 b c * overlap (c - (b - a)) (c + (b - a)) u v +
        w2 a b c * overlap (a + b - c) c u v) / 3 ≤
      2 * (theta (2 * R) a * theta (2 * R) b * theta (2 * R) c) := by
  have hR2 : 0 < 2 * R := by positivity
  have n1 := theta_nonneg (2 * R) a
  have n2 := theta_nonneg (2 * R) b
  have n3 := theta_nonneg (2 * R) c
  refine (var_le ha hab hbc hR hu huv hv).trans ?_
  split_ifs with hc hb
  · rw [theta_of_le hR2 hc.le, theta_of_le hR2 (hbc.trans hc.le),
      theta_of_le hR2 (hab.trans (hbc.trans hc.le))]; norm_num
  · have hc := not_lt.1 hc
    have hc0 : 0 < c := by linarith
    have hprod : R / c ≤ theta (2 * R) b * theta (2 * R) c := by
      have hcb := theta_anti hR2 (a := b) hbc
      calc R / c ≤ 2 * R / c := by gcongr; linarith
        _ = theta (2 * R) c * theta (2 * R) c := by
          rw [theta_of_ge hc, mul_self_sqrt (by positivity)]
        _ ≤ _ := by gcongr
    calc R / c * theta R a ≤ theta (2 * R) b * theta (2 * R) c * theta (2 * R) a :=
          mul_le_mul hprod (theta_mono hR (by linarith) a) (theta_nonneg _ _) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg n1 n2) n3]
  · positivity

theorem domC : DomC := by
  intro ρ hρ g hg r₁ r₂ h1 h12
  obtain ⟨hg0, A, hA⟩ := hg
  have := sfinite hg0
  have : SFinite (cube g) := by unfold cube; infer_instance
  have h2 : 0 < r₂ := h1.trans h12
  let H : ℝ → ℝ≥0∞ := fun s => ∫⁻ p, slope3 p s ∂(cube g)
  have mH : Measurable H := measurable_slope3.lintegral_prod_left (f := slope3)
  have swap : ∀ u v, ∫⁻ s in Ioc u v, H s = ∫⁻ p, ∫⁻ s in Ioc u v, slope3 p s ∂(volume) ∂(cube g) :=
    fun u v => (lintegral_lintegral_swap measurable_slope3.aemeasurable).symm
  have fin : ∫⁻ s in Ioc r₁ r₂, H s ≠ ∞ := by
    rw [swap]
    have hm := (measurable_theta (2 * r₂)).ennreal_ofReal
    have hθ := lintegral_theta_le' hρ hg0 hA (S := 2 * r₂) (by positivity)
    have hθ' := (hθ.trans_lt ENNReal.ofReal_lt_top).ne
    refine ne_top_of_le_ne_top (b := 2 * ∫⁻ p, ENNReal.ofReal (theta (2 * r₂) p.1) *
      (ENNReal.ofReal (theta (2 * r₂) p.2.1) * ENNReal.ofReal (theta (2 * r₂) p.2.2)) ∂(cube g))
      ?_ ?_
    · rw [lintegral_cube g hm hm hm]
      exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hθ' (ENNReal.mul_ne_top hθ' hθ'))
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_cube hg0] with p ⟨a1, a2, a3⟩
    have n1 := theta_nonneg (2 * r₂)
    rw [← ENNReal.ofReal_mul (n1 _), ← ENNReal.ofReal_mul (n1 _), ← mul_assoc,
      ← sym_mul (theta (2 * r₂)), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num), ]
    unfold slope3
    rw [lintegral_slope]
    exact ENNReal.ofReal_le_ofReal (sym_ind (P := fun a b c =>
      (w1 b c * overlap (c - (b - a)) (c + (b - a)) r₁ r₂ +
        w2 a b c * overlap (a + b - c) c r₁ r₂) / 3 ≤ 2 * (theta (2 * r₂) a *
      theta (2 * r₂) b * theta (2 * r₂) c)) a1 a2 a3 fun a b c ha hab hbc =>
        var_le_theta ha hab hbc h2 h1.le h12.le le_rfl)
  refine ⟨fun s => (H s).toReal, fun _ => ENNReal.toReal_nonneg, ?_, fun u v hu huv hv => ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h12.le]
    exact integrable_toReal_of_lintegral_ne_top mH.aemeasurable fin
  have hsub : Ioc u v ⊆ Ioc r₁ r₂ := Ioc_subset_Ioc hu hv
  have fin' : ∫⁻ s in Ioc u v, H s ≠ ∞ := ne_top_of_le_ne_top fin (lintegral_mono_set hsub)
  rw [intervalIntegral.integral_of_le huv, integral_toReal mH.aemeasurable
    (ae_lt_top mH fin'), swap]
  have iu := integrable_kr3 hρ ⟨hg0, A, hA⟩ (h1.trans_le hu)
  have iv := integrable_kr3 hρ ⟨hg0, A, hA⟩ (h1.trans_le (hu.trans huv))
  rw [D, D, ← integral_sub iv iu]
  refine abs_integral_le_integral_abs.trans ?_
  have hle : ∫⁻ p, ENNReal.ofReal |kr3 v p - kr3 u p| ∂(cube g) ≤
      ∫⁻ p, ∫⁻ s in Ioc u v, slope3 p s ∂volume ∂(cube g) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_cube hg0] with p ⟨a1, a2, a3⟩
    rw [kr3_eq u a1 a2 a3, kr3_eq v a1 a2 a3, ]; unfold slope3; rw [lintegral_slope]
    exact ENNReal.ofReal_le_ofReal (abs_ks_sub_le (sort3_le _ _ _).1 (sort3_le _ _ _).2 huv)
  rw [swap] at fin'
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun p => |kr3 v p - kr3 u p|)
    (Eventually.of_forall fun _ => abs_nonneg _)
    ((measurable_kr3 v).sub (measurable_kr3 u)).abs.aestronglyMeasurable]
  exact ENNReal.toReal_mono fin' hle

end
end WaveKinetic.Ramp
end

end
