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

public import HyperbolicWaveMap.Covariant

/-!
# The modified system on one horizon

The modified Cauchy problem outside the cone on one time horizon, and its solution.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

@[expose] public section

section
/-! ## The modified covariant system on one time horizon

Solver coordinates `q = (τ, x)` with physical time `t = τ - 2`. The constant `c` at infinity is
`i`, so the stored third component is `Z - i` and `y0 = 1`. -/

open Set Filter Topology Complex
open scoped ContDiff

namespace WaveMapProof.Frame


noncomputable section

/-- A globally smooth profile, valid up to `z = 1 + 10 ε`. -/
structure Prof where
  w : ℝ
  ε : ℝ
  G : ℝ → ℂ
  ε_pos : 0 < ε
  ε_le : ε ≤ 1 / 40
  sm : ContDiff ℝ ∞ G
  pos : ∀ s, 0 ≤ s → s ≤ (1 + 10 * ε) ^ 2 → 0 < (G s).im
  ode : ∀ s, 0 ≤ s → s ≤ (1 + 10 * ε) ^ 2 →
    profileODE w s (G s) (deriv G s) (deriv (deriv G) s) = 0

namespace Prof
variable (P : Prof)

def kk (j : ℝ) : ℝ := 1 + j * P.ε

theorem kk_lt {i j : ℝ} (h : i < j) : P.kk i < P.kk j := by
  unfold kk; nlinarith [P.ε_pos]

theorem one_lt_kk {j : ℝ} (h : 0 < j) : 1 < P.kk j := by
  unfold kk; nlinarith [P.ε_pos]

theorem kk_le {j : ℝ} (h : j ≤ 10) : P.kk j ≤ 5 / 4 := by
  unfold kk; nlinarith [P.ε_pos, P.ε_le]

/-- The profile blended to `i` outside the valid range. -/
def Gb (s : ℝ) : ℂ := blend (step (P.kk 8 ^ 2) (P.kk 10 ^ 2) s) (P.G s) I

theorem kk_sq_lt {i j : ℝ} (hi : 0 ≤ i) (h : i < j) : P.kk i ^ 2 < P.kk j ^ 2 := by
  have : 0 < P.kk i := by unfold kk; nlinarith [P.ε_pos]
  exact pow_lt_pow_left₀ (P.kk_lt h) this.le two_ne_zero

theorem sm_Gb : ContDiff ℝ ∞ P.Gb := sm_blend (sm_step _ _ contDiff_id) P.sm contDiff_const

theorem Gb_eq {s : ℝ} (hs : s ≤ P.kk 8 ^ 2) : P.Gb s = P.G s := by
  rw [Gb, step_zero (P.kk_sq_lt (by norm_num) (by norm_num)) hs, blend_zero]

theorem Gb_pos {s : ℝ} (hs : 0 ≤ s) : 0 < (P.Gb s).im := by
  refine blend_im_pos (step_nonneg _ _ _) (step_le_one _ _ _) (fun h => P.pos s hs ?_) (by simp)
  by_contra hc
  rw [step_one (P.kk_sq_lt (by norm_num) (by norm_num)) (not_le.1 hc).le] at h
  exact lt_irrefl _ h

end Prof

/-- A horizon: the solution is used for `τ ≤ 2 - e`. -/
structure Hor extends Prof where
  e : ℝ
  e_pos : 0 < e
  e_le : e ≤ 1 / 2

namespace Hor
variable (H : Hor)

/-- Clamped `-t`. -/
def hh (τ : ℝ) : ℝ :=
  (1 - step (2 - H.e / 4) (2 - H.e / 8) τ) * (2 - τ) + step (2 - H.e / 4) (2 - H.e / 8) τ * (H.e / 8)

theorem hh_lt : 2 - H.e / 4 < 2 - H.e / 8 := by linarith [H.e_pos]

theorem hh_eq {τ : ℝ} (h : τ ≤ 2 - H.e / 4) : H.hh τ = 2 - τ := by
  simp [hh, step_zero H.hh_lt h]

theorem hh_pos (τ : ℝ) : 0 < H.hh τ := by
  have := H.e_pos
  by_cases h : 2 - H.e / 8 ≤ τ
  · rw [hh, step_one H.hh_lt h]; linarith
  · have h0 := step_nonneg (2 - H.e / 4) (2 - H.e / 8) τ
    have h1 := step_le_one (2 - H.e / 4) (2 - H.e / 8) τ
    unfold hh
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ 2 - τ - H.e / 8 by linarith)]

theorem sm_hh : ContDiff ℝ ∞ H.hh :=
  ((contDiff_const.sub (sm_step _ _ contDiff_id)).mul (contDiff_const.sub contDiff_id)).add
    ((sm_step _ _ contDiff_id).mul contDiff_const)

/-- Clamped `x`. -/
def rho (x : ℝ) : ℝ := step (H.e / 8) (H.e / 4) x * x + (1 - step (H.e / 8) (H.e / 4) x) * (H.e / 4)

theorem rho_lt : H.e / 8 < H.e / 4 := by linarith [H.e_pos]

theorem rho_pos (x : ℝ) : 0 < H.rho x := by
  have := H.e_pos
  by_cases h : x ≤ H.e / 8
  · rw [rho, step_zero H.rho_lt h]; linarith
  · have h0 := step_nonneg (H.e / 8) (H.e / 4) x
    have h1 := step_le_one (H.e / 8) (H.e / 4) x
    unfold rho
    nlinarith [mul_nonneg h0 (show 0 ≤ x - H.e / 8 by linarith),
      mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ H.e / 4 - H.e / 8 by linarith)]

def kap (q : ℝ × ℝ) : ℝ := 1 / H.rho q.2

theorem kap_eq {q : ℝ × ℝ} (h : H.e / 4 ≤ q.2) : H.kap q = 1 / q.2 := by
  simp [kap, rho, step_one H.rho_lt h]

theorem sm_kap : ContDiff ℝ ∞ H.kap := by
  have : ContDiff ℝ ∞ fun q : ℝ × ℝ => H.rho q.2 :=
    ((sm_step _ _ contDiff_snd).mul contDiff_snd).add
      ((contDiff_const.sub (sm_step _ _ contDiff_snd)).mul contDiff_const)
  exact contDiff_const.div this fun q => (H.rho_pos _).ne'

/-- Similarity variable. -/
def zz (q : ℝ × ℝ) : ℝ := q.2 / H.hh q.1

theorem sm_zz : ContDiff ℝ ∞ H.zz :=
  contDiff_snd.div (H.sm_hh.comp contDiff_fst) fun _ => (H.hh_pos _).ne'

/-! ### Reference -/

def Zr (q : ℝ × ℝ) : ℂ := ssf H.w H.Gb (-H.hh q.1, q.2)

theorem sm_Zr : ContDiff ℝ ∞ H.Zr := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  exact ContDiffAt.comp (g := ssf H.w H.Gb) (f := fun q : ℝ × ℝ => (-H.hh q.1, q.2)) q
    (smAt_ssf H.sm_Gb (neg_neg_of_pos (H.hh_pos _)))
    ((H.sm_hh.comp contDiff_fst).neg.prodMk contDiff_snd).contDiffAt

theorem Zr_pos (q : ℝ × ℝ) : 0 < (H.Zr q).im := by
  unfold Zr ssf iV
  rw [mm_im, neg_neg]
  exact mul_pos (Real.rpow_pos_of_pos (H.hh_pos _) _) (H.Gb_pos (by positivity))

def ar (q : ℝ × ℝ) : ℂ := ((q.2 / (H.Zr q).im : ℝ) : ℂ) * D vr H.Zr q
def br (q : ℝ × ℝ) : ℂ := ((q.2 / (H.Zr q).im : ℝ) : ℂ) * D vl H.Zr q

theorem sm_fac : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.2 / (H.Zr q).im : ℝ) : ℂ) :=
  sm_ofReal (contDiff_snd.div (sm_im H.sm_Zr) fun q => (H.Zr_pos q).ne')

theorem sm_ar : ContDiff ℝ ∞ H.ar := H.sm_fac.mul (D_smooth H.sm_Zr vr)
theorem sm_br : ContDiff ℝ ∞ H.br := H.sm_fac.mul (D_smooth H.sm_Zr vl)

def R (q : ℝ × ℝ) : St := (H.ar q, H.br q, H.Zr q - I)

theorem sm_R : ContDiff ℝ ∞ H.R := H.sm_ar.prodMk (H.sm_br.prodMk (H.sm_Zr.sub contDiff_const))

/-! ### Coefficients -/

def chi (q : ℝ × ℝ) : ℝ := step (H.kk 1) (H.kk 2) (H.zz q)
def theta (q : ℝ × ℝ) : ℝ := 1 - step (H.kk 2) (H.kk 3) (H.zz q)

/-- Window in which coefficients are exact. -/
def mu (q : ℝ × ℝ) : ℝ :=
  step (-1) (-1 / 2) q.1 * (1 - step (2 - H.e / 2) (2 - H.e / 4) q.1) *
    (step (-4) (-3) q.2 * (1 - step 20 21 q.2))

def c0 (q : ℝ × ℝ) : ℝ := H.chi q * H.kap q
def cf (q : ℝ × ℝ) : ℝ := H.mu q * H.c0 q
def src (q : ℝ × ℝ) : St := (H.mu q * H.theta q) • (covD H.R q - covN (H.c0 q) 1 (H.R q))

theorem sm_mu : ContDiff ℝ ∞ H.mu :=
  ((sm_step _ _ contDiff_fst).mul (contDiff_const.sub (sm_step _ _ contDiff_fst))).mul
    ((sm_step _ _ contDiff_snd).mul (contDiff_const.sub (sm_step _ _ contDiff_snd)))

theorem sm_c0 : ContDiff ℝ ∞ H.c0 := (sm_step _ _ H.sm_zz).mul H.sm_kap
theorem sm_cf : ContDiff ℝ ∞ H.cf := H.sm_mu.mul H.sm_c0
theorem sm_src : ContDiff ℝ ∞ H.src :=
  (H.sm_mu.mul (contDiff_const.sub (sm_step _ _ H.sm_zz))).smul
    ((sm_covD H.sm_R).sub (sm_covN 1 H.sm_c0 H.sm_R))

theorem mu_lt : 2 - H.e / 2 < 2 - H.e / 4 := by linarith [H.e_pos]

/-- The exact window. -/
def win (q : ℝ × ℝ) : Prop := -1 / 2 ≤ q.1 ∧ q.1 ≤ 2 - H.e / 2 ∧ -3 ≤ q.2 ∧ q.2 ≤ 20

theorem mu_one {q : ℝ × ℝ} (h : H.win q) : H.mu q = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [mu, step_one (by norm_num) h1, step_zero H.mu_lt h2, step_one (by norm_num) h3,
    step_zero (by norm_num) h4]; norm_num

theorem supp (q : ℝ × ℝ) (h : 30 ≤ |q.1| ∨ 30 ≤ |q.2|) : H.cf q = 0 ∧ H.src q = 0 := by
  have := H.e_pos; have := H.e_le
  have hm : H.mu q = 0 := by
    unfold mu
    rcases h with h | h <;> rcases le_abs'.1 h with h | h
    · rw [step_zero (lo := -1) (by norm_num) (by linarith)]; simp
    · rw [step_one H.mu_lt (by linarith)]; simp
    · rw [step_zero (lo := -4) (by norm_num) (by linarith)]; simp
    · rw [step_one (lo := 20) (hi := 21) (by norm_num) (by linarith)]; simp
  simp [cf, src, hm]

/-! ### Data -/

def sig (x : ℝ) : ℝ := step 3 4 x
def Z0 (x : ℝ) : ℂ := blend (sig x) (H.Zr (0, x)) I
def b0 (x : ℝ) : ℂ := blend (sig x) (H.br (0, x)) 0
def a0 (x : ℝ) : ℂ := H.b0 x + ((2 * x / (H.Z0 x).im : ℝ) : ℂ) * deriv H.Z0 x
def X0 (x : ℝ) : St := step (-4) (-3) x • ((H.a0 x, H.b0 x, H.Z0 x - I) : St)

theorem sm_Z0 : ContDiff ℝ ∞ H.Z0 :=
  sm_blend (sm_step _ _ contDiff_id) (H.sm_Zr.comp (contDiff_const.prodMk contDiff_id))
    contDiff_const

theorem sm_b0 : ContDiff ℝ ∞ H.b0 :=
  sm_blend (sm_step _ _ contDiff_id) (H.sm_br.comp (contDiff_const.prodMk contDiff_id))
    contDiff_const

theorem Z0_pos (x : ℝ) : 0 < (H.Z0 x).im :=
  blend_im_pos (step_nonneg _ _ _) (step_le_one _ _ _) (fun _ => H.Zr_pos _) (by simp)

theorem sm_a0 : ContDiff ℝ ∞ H.a0 :=
  H.sm_b0.add ((ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).div
    (imCLM.contDiff.comp H.sm_Z0) fun x => (H.Z0_pos x).ne')).mul
    (contDiff_infty_iff_deriv.1 H.sm_Z0).2)

theorem sm_X0 : ContDiff ℝ ∞ H.X0 :=
  (sm_step _ _ contDiff_id).smul (H.sm_a0.prodMk (H.sm_b0.prodMk (H.sm_Z0.sub contDiff_const)))

theorem Z0_far {x : ℝ} (hx : 4 < x) : H.Z0 x = I ∧ H.b0 x = 0 ∧ H.a0 x = 0 := by
  have hz : ∀ y, 4 ≤ y → H.Z0 y = I := fun y hy => by
    rw [Z0, sig, step_one (by norm_num) hy, blend_one]
  have hb : H.b0 x = 0 := by rw [b0, sig, step_one (by norm_num) hx.le, blend_one]
  have hd : deriv H.Z0 x = 0 := by
    have : H.Z0 =ᶠ[𝓝 x] fun _ => I := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using hz y (le_of_lt hy)
    rw [this.deriv_eq, deriv_const]
  exact ⟨hz x hx.le, hb, by simp [a0, hb, hd]⟩

theorem X0_far {x : ℝ} (hx : 4 < x) : H.X0 x = 0 := by
  obtain ⟨h1, h2, h3⟩ := H.Z0_far hx
  simp [X0, h1, h2, h3]

theorem X0_supp (x : ℝ) (h : 30 ≤ |x|) : H.X0 x = 0 := by
  rcases le_abs'.1 h with h | h
  · simp [X0, step_zero (lo := -4) (hi := -3) (by norm_num) (show x ≤ -4 by linarith)]
  · exact H.X0_far (by linarith)

theorem X0_near {x : ℝ} (hx : -3 ≤ x) : H.X0 x = (H.a0 x, H.b0 x, H.Z0 x - I) := by
  simp [X0, step_one (lo := -4) (hi := -3) (by norm_num) hx]

end Hor

end

end WaveMapProof.Frame
end

section
/-! ## Zones of the modified system and the reference solution -/

open Set Filter Topology Complex
open scoped ContDiff

namespace WaveMapProof.Frame


noncomputable section

/-! ### Time shifts -/

def shift (c : ℝ) (W : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := W (p.1 + c, p.2)

theorem dT_shift (c : ℝ) (W : ℝ × ℝ → ℂ) : dT (shift c W) = shift c (dT W) :=
  funext fun p => deriv_comp_add_const (fun t => W (t, p.2)) c p.1

theorem dR_shift (c : ℝ) (W : ℝ × ℝ → ℂ) : dR (shift c W) = shift c (dR W) := rfl

theorem radialEq_shift (c : ℝ) (W : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    RadialEq (shift c W) p ↔ RadialEq W (p.1 + c, p.2) := by
  simp only [RadialEq, dT_shift, dR_shift, shift]

theorem D_add_const {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (c : ℂ) (v p : ℝ × ℝ) :
    D v (fun q => f q + c) p = D v f p :=
  D_eq (hf.add contDiff_const) ((D_line0 hf v p).add_const c)

theorem D_sub_const {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (c : ℂ) (v p : ℝ × ℝ) :
    D v (fun q => f q - c) p = D v f p :=
  D_eq (hf.sub contDiff_const) ((D_line0 hf v p).sub_const c)

theorem D_dx {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (t x : ℝ) :
    deriv (fun y => f (t, y)) x = D (0, 1) f (t, x) :=
  (hd_dR (q := (t, x)) (hf.differentiable (by simp) _)).deriv

theorem D_vl_eq (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : D vl f p = D vr f p - 2 * D (0, 1) f p := by
  rw [D_vl, D_vr]; ring

theorem covN_cov {c : ℝ} {u : St} :
    covN c 1 u = ((c : ℂ) * Na u.1 u.2.1, (c : ℂ) * Nb u.1 u.2.1,
      ((c * (u.2.2 + I).im : ℝ) : ℂ) * u.1) := by
  simp [covN, Na, Nb]

/-- The covariant equations in state form. -/
theorem covD_iff {κ : ℝ × ℝ → ℝ} {X : ℝ × ℝ → St} (hX : ContDiff ℝ ∞ X) {p : ℝ × ℝ}
    (kl : D vl κ p = κ p ^ 2) (kr : D vr κ p = -κ p ^ 2) :
    covD X p = covN (κ p) 1 (X p) ↔
      CovTrue κ (fun q => (X q).1) (fun q => (X q).2.1) (fun q => (X q).2.2 + I) p := by
  rw [covD_eq hX, covN_cov, Prod.mk.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [D_add_const hX.snd.snd]; exact h3, kl, kr⟩
  · intro h
    refine ⟨h.ha, h.hb, ?_⟩
    rw [← D_add_const hX.snd.snd I]; exact h.hZ

theorem CovTrue.congr {κ : ℝ × ℝ → ℝ} {a b Z a' b' Z' : ℝ × ℝ → ℂ} (ha : a = a') (hb : b = b')
    (hZ : Z = Z') {p : ℝ × ℝ} (h : CovTrue κ a b Z p) : CovTrue κ a' b' Z' p := by
  subst ha hb hZ; exact h

namespace Hor
variable (H : Hor)

/-! ### Geometry -/

/-- Open time slab in which the coefficients are exact. -/
def slab (q : ℝ × ℝ) : Prop := -1 / 4 < q.1 ∧ q.1 < 2 - 3 * H.e / 4

theorem isOpen_slab : IsOpen {q | H.slab q} := by
  have a : IsOpen {q : ℝ × ℝ | -1 / 4 < q.1} := isOpen_lt continuous_const continuous_fst
  have b : IsOpen {q : ℝ × ℝ | q.1 < 2 - 3 * H.e / 4} := isOpen_lt continuous_fst continuous_const
  exact a.inter b

theorem cont_cone (k : ℝ) : Continuous fun q : ℝ × ℝ => k * (2 - q.1) := by fun_prop

theorem slab_win {q : ℝ × ℝ} (h : H.slab q) (h1 : -3 ≤ q.2) (h2 : q.2 ≤ 20) : H.win q :=
  ⟨by linarith [h.1], by linarith [h.2, H.e_pos], h1, h2⟩

theorem slab_pos {q : ℝ × ℝ} (h : H.slab q) : 0 < 2 - q.1 := by linarith [h.2, H.e_pos]

theorem slab_hh {q : ℝ × ℝ} (h : H.slab q) : H.hh q.1 = 2 - q.1 :=
  H.hh_eq (by linarith [h.2, H.e_pos])

theorem zz_le {q : ℝ × ℝ} {k : ℝ} (h : H.slab q) (hk : q.2 ≤ k * (2 - q.1)) : H.zz q ≤ k := by
  rw [zz, H.slab_hh h, div_le_iff₀ (H.slab_pos h)]; exact hk

theorem le_zz {q : ℝ × ℝ} {k : ℝ} (h : H.slab q) (hk : k * (2 - q.1) ≤ q.2) : k ≤ H.zz q := by
  rw [zz, H.slab_hh h, le_div_iff₀ (H.slab_pos h)]; exact hk

theorem kk_mul_le {i j : ℝ} (hij : i ≤ j) {q : ℝ × ℝ} (h : H.slab q) :
    H.kk i * (2 - q.1) ≤ H.kk j * (2 - q.1) :=
  mul_le_mul_of_nonneg_right (by unfold Prof.kk; nlinarith [H.ε_pos]) (H.slab_pos h).le

/-- Points outside the cone are away from the axis. -/
theorem far_axis {j : ℝ} (hj : 0 < j) {q : ℝ × ℝ} (h : H.slab q)
    (hk : H.kk j * (2 - q.1) ≤ q.2) : H.e / 4 < q.2 ∧ 0 < q.2 := by
  have := H.one_lt_kk hj
  have := H.slab_pos h
  have : 2 - q.1 ≤ H.kk j * (2 - q.1) := by nlinarith
  constructor <;> linarith [h.2, H.e_pos]

theorem near_axis {j : ℝ} (hj : j ≤ 10) {q : ℝ × ℝ} (h : H.slab q)
    (hk : q.2 ≤ H.kk j * (2 - q.1)) : q.2 ≤ 3 - 1 / 8 := by
  have := H.kk_le hj
  have := H.slab_pos h
  have : H.kk j * (2 - q.1) ≤ 5 / 4 * (2 - q.1) := by nlinarith
  linarith [h.1]

/-- The zone where the true equations hold. -/
def O : Set (ℝ × ℝ) := {q | H.slab q ∧ H.kk 3 * (2 - q.1) < q.2 ∧ q.2 < 15}

theorem isOpen_O : IsOpen H.O :=
by
  have a : IsOpen {q : ℝ × ℝ | H.kk 3 * (2 - q.1) < q.2} := isOpen_lt (cont_cone _) continuous_snd
  have b : IsOpen {q : ℝ × ℝ | q.2 < 15} := isOpen_lt continuous_snd continuous_const
  exact H.isOpen_slab.inter (a.inter b)

/-- The zone where the reference solves the true equations. -/
def V : Set (ℝ × ℝ) := {q | H.slab q ∧ H.kk 2 * (2 - q.1) < q.2 ∧ q.2 < H.kk 7 * (2 - q.1)}

theorem isOpen_V : IsOpen H.V :=
by
  have a : IsOpen {q : ℝ × ℝ | H.kk 2 * (2 - q.1) < q.2} := isOpen_lt (cont_cone _) continuous_snd
  have b : IsOpen {q : ℝ × ℝ | q.2 < H.kk 7 * (2 - q.1)} := isOpen_lt continuous_snd (cont_cone _)
  exact H.isOpen_slab.inter (a.inter b)

/-! ### The coefficient -/

theorem kap_ev {q : ℝ × ℝ} (h : H.e / 4 < q.2) : H.kap =ᶠ[𝓝 q] fun q => q.2⁻¹ := by
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h] with q' hq'
  rw [H.kap_eq (le_of_lt hq'), one_div]

theorem D_kap {q : ℝ × ℝ} (h : H.e / 4 < q.2) (v : ℝ × ℝ) :
    D v H.kap q = -(q.2 ^ 2)⁻¹ * v.2 := by
  have hq : q.2 ≠ 0 := by have := H.e_pos; intro e; linarith
  refine D_eq H.sm_kap ?_
  have h1 : HasDerivAt (fun s : ℝ => q.2 + s * v.2) v.2 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const v.2).const_add q.2
  have h2 : HasDerivAt (fun s : ℝ => (q.2 + s * v.2)⁻¹) (-(q.2 ^ 2)⁻¹ * v.2) 0 := by
    exact (h1.inv (by simpa using hq)).congr_deriv (by ring)
  refine h2.congr_of_eventuallyEq ?_
  have hc : Continuous fun s : ℝ => q + s • v := by fun_prop
  have hev : ∀ᶠ q' in 𝓝 (q + (0:ℝ) • v), H.kap q' = q'.2⁻¹ := by
    rw [zero_smul, add_zero]; exact H.kap_ev h
  exact (hc.tendsto 0).eventually hev

theorem kap_facts {q : ℝ × ℝ} (h : H.e / 4 < q.2) :
    H.kap q = 1 / q.2 ∧ D vl H.kap q = H.kap q ^ 2 ∧ D vr H.kap q = -H.kap q ^ 2 := by
  rw [H.D_kap h, H.D_kap h, H.kap_eq h.le]
  simp [vl, vr]

/-! ### Coefficients in the zones -/

theorem c0_eq {q : ℝ × ℝ} (h : H.slab q) (hk : H.kk 2 * (2 - q.1) ≤ q.2) : H.c0 q = H.kap q := by
  rw [c0, chi, step_one (H.kk_lt (by norm_num)) (H.le_zz h hk), one_mul]

theorem src_zero {q : ℝ × ℝ} (h : H.slab q) (hk : H.kk 3 * (2 - q.1) ≤ q.2) : H.src q = 0 := by
  rw [src, theta, step_one (H.kk_lt (by norm_num)) (H.le_zz h hk)]; simp

theorem cf_eq {q : ℝ × ℝ} (h : H.slab q) (hk : H.kk 2 * (2 - q.1) ≤ q.2) (h2 : q.2 ≤ 20) :
    H.cf q = H.kap q := by
  have := H.far_axis (by norm_num) h hk
  rw [cf, H.mu_one (H.slab_win h (by linarith) h2), one_mul, H.c0_eq h hk]

theorem src_far {q : ℝ × ℝ} (h : H.slab q) (hk : 4 ≤ q.2) : H.src q = 0 := by
  refine H.src_zero h ?_
  have := H.kk_le (j := 3) (by norm_num)
  have := H.slab_pos h
  nlinarith [h.1]

/-! ### The reference -/

theorem Zr_eq {q : ℝ × ℝ} (h : H.slab q) : H.Zr q = shift (-2) (ssf H.w H.Gb) q := by
  rw [Zr, H.slab_hh h]; rw [shift, show -(2 - q.1) = q.1 + -2 by ring]

theorem phi_le {q : ℝ × ℝ} {j : ℝ} (h : H.slab q) (h0 : 0 ≤ q.2)
    (hk : q.2 ≤ H.kk j * (2 - q.1)) : q.2 ^ 2 / (q.1 + -2) ^ 2 ≤ H.kk j ^ 2 := by
  have hp := H.slab_pos h
  rw [show (q.1 + -2) ^ 2 = (2 - q.1) ^ 2 by ring, div_le_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ h0 hk 2

theorem Zr_eqG {q : ℝ × ℝ} (h : H.slab q) (h0 : 0 ≤ q.2) (hk : q.2 ≤ H.kk 7 * (2 - q.1)) :
    H.Zr q = shift (-2) (ssf H.w H.G) q := by
  rw [H.Zr_eq h]
  simp only [shift, ssf, iV]
  rw [H.Gb_eq ((H.phi_le h h0 hk).trans
    (H.kk_sq_lt (by norm_num) (by norm_num)).le)]

theorem Zr_eqn {q : ℝ × ℝ} (hq : q ∈ H.V) : RadialEq H.Zr q := by
  obtain ⟨h, h1, h2⟩ := hq
  have hx := (H.far_axis (by norm_num) h h1.le).2
  rw [radialEq_congr H.isOpen_V (W' := shift (-2) (ssf H.w H.G))
    (fun q' hq' => H.Zr_eqG hq'.1 (H.far_axis (by norm_num) hq'.1 hq'.2.1.le).2.le hq'.2.2.le)
    ⟨h, h1, h2⟩, radialEq_shift]
  have hle : q.2 ^ 2 / (q.1 + -2) ^ 2 ≤ (1 + 10 * H.ε) ^ 2 :=
    (H.phi_le h hx.le h2.le).trans (H.kk_sq_lt (j := 10) (by norm_num) (by norm_num)).le
  exact radialEq_ssf H.sm (show q.1 + -2 < 0 by linarith [H.slab_pos h]) hx.ne'
    (H.pos _ (by positivity) hle) (H.ode _ (by positivity) hle)

theorem fac_inv {q : ℝ × ℝ} (h : H.e / 4 < q.2) :
    ((H.kap q * (H.Zr q).im : ℝ) : ℂ) * ((q.2 / (H.Zr q).im : ℝ) : ℂ) = 1 := by
  have hx : q.2 ≠ 0 := by have := H.e_pos; intro e; linarith
  have hy := (H.Zr_pos q).ne'
  rw [← ofReal_mul, H.kap_eq h.le, ← ofReal_one]
  congr 1; field_simp

theorem ref_a {q : ℝ × ℝ} (h : H.e / 4 < q.2) :
    D vr H.Zr q = ((H.kap q * (H.Zr q).im : ℝ) : ℂ) * H.ar q := by
  rw [ar, ← mul_assoc, H.fac_inv h, one_mul]

theorem ref_b {q : ℝ × ℝ} (h : H.e / 4 < q.2) :
    D vl H.Zr q = ((H.kap q * (H.Zr q).im : ℝ) : ℂ) * H.br q := by
  rw [br, ← mul_assoc, H.fac_inv h, one_mul]

theorem R_cov {q : ℝ × ℝ} (hq : q ∈ H.V) : covD H.R q = covN (H.kap q) 1 (H.R q) := by
  have hx := (H.far_axis (by norm_num) hq.1 hq.2.1.le).1
  obtain ⟨k, kl, kr⟩ := H.kap_facts hx
  have hV : ∀ q' ∈ H.V, H.e / 4 < q'.2 := fun q' h' => (H.far_axis (by norm_num) h'.1 h'.2.1.le).1
  rw [covD_iff H.sm_R kl kr]
  refine (cov_of_radialEq H.sm_kap H.sm_ar H.sm_br H.sm_Zr H.isOpen_V
    (fun q' h' => H.ref_a (hV q' h')) (fun q' h' => H.ref_b (hV q' h')) hq k kl kr ?_
    (H.Zr_pos q) (H.Zr_eqn hq)).congr rfl rfl (funext fun q' => by simp [R])
  rw [k]; exact one_div_ne_zero (H.far_axis (by norm_num) hq.1 hq.2.1.le).2.ne'

/-- The reference solves the modified system inside the cone `kk 6`. -/
theorem R_solves {q : ℝ × ℝ} (h : H.slab q) (h0 : -3 ≤ q.2) (hk : q.2 ≤ H.kk 6 * (2 - q.1)) :
    CovAt H.cf 1 H.src H.R q := by
  have hm := H.mu_one (H.slab_win h h0 (by linarith [H.near_axis (by norm_num) h hk]))
  unfold CovAt
  rw [cf, src, hm, one_mul, one_mul]
  by_cases hc : q.2 ≤ H.kk 2 * (2 - q.1)
  · rw [theta, step_zero (H.kk_lt (by norm_num)) (H.zz_le h hc)]; simp
  · have hc := not_le.1 hc
    have hV : q ∈ H.V := ⟨h, hc, hk.trans_lt (mul_lt_mul_of_pos_right
      (H.kk_lt (by norm_num)) (H.slab_pos h))⟩
    rw [H.c0_eq h hc.le, H.R_cov hV]; simp

/-! ### Data -/

theorem Z0_near {x : ℝ} (hx : x ≤ 3) : H.Z0 x = H.Zr (0, x) := by
  rw [Z0, sig, step_zero (by norm_num) hx, blend_zero]

theorem b0_near {x : ℝ} (hx : x ≤ 3) : H.b0 x = H.br (0, x) := by
  rw [b0, sig, step_zero (by norm_num) hx, blend_zero]

theorem X0_ref {x : ℝ} (h0 : -3 ≤ x) (hx : x < 3) : H.X0 x = H.R (0, x) := by
  have hd : deriv H.Z0 x = D (0, 1) H.Zr (0, x) := by
    rw [← D_dx H.sm_Zr]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy using H.Z0_near (le_of_lt hy)
  rw [H.X0_near h0, a0, hd, H.Z0_near hx.le, H.b0_near hx.le]
  simp only [R, ar, br, D_vl_eq, Prod.mk.injEq, and_true]
  push_cast; ring

end Hor

end

end WaveMapProof.Frame
end

section
/-! ## Properties of the solution on one horizon -/

open Set Filter Topology Complex
open scoped ContDiff

namespace WaveMapProof.Frame


noncomputable section

def fa (X : ℝ × ℝ → St) (q : ℝ × ℝ) : ℂ := (X q).1
def fb (X : ℝ × ℝ → St) (q : ℝ × ℝ) : ℂ := (X q).2.1
def fZ (X : ℝ × ℝ → St) (q : ℝ × ℝ) : ℂ := (X q).2.2 + I

/-- A solution of the modified system with local uniqueness. -/
structure Sol (H : Hor) (X : ℝ × ℝ → St) : Prop where
  sm : ContDiff ℝ ∞ X
  init : ∀ x, X (0, x) = H.X0 x
  eq : ∀ p, CovAt H.cf 1 H.src X p
  uniq : ∀ (Y : ℝ × ℝ → St) (t x : ℝ), 0 ≤ t → ContDiff ℝ ∞ Y →
    (∀ y, |y - x| ≤ t → Y (0, y) = H.X0 y) → (∀ p ∈ tri t x, CovAt H.cf 1 H.src Y p) →
    X (t, x) = Y (t, x)

theorem Hor.exists_sol (hS : CovSolver) (H : Hor) : ∃ X, Sol H X := by
  obtain ⟨X, a, b, c, d⟩ := hS 30 1 H.cf H.src H.X0 (by norm_num) H.sm_cf H.sm_src H.sm_X0
    H.supp H.X0_supp
  exact ⟨X, a, b, c, d⟩

theorem mem_tri {t x : ℝ} {p : ℝ × ℝ} (h : p ∈ tri t x) :
    0 ≤ p.1 ∧ p.1 ≤ t ∧ x - (t - p.1) ≤ p.2 ∧ p.2 ≤ x + (t - p.1) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  exact ⟨h1, h2, by linarith, by linarith⟩

namespace Sol
variable {H : Hor} {X : ℝ × ℝ → St} (S : Sol H X)

include S in
theorem smZ : ContDiff ℝ ∞ (fZ X) := S.sm.snd.snd.add contDiff_const

include S in
theorem slab_of {t x : ℝ} (ht : 0 ≤ t) (ht' : t < 2 - 3 * H.e / 4) : H.slab (t, x) :=
  ⟨show -1 / 4 < t by linarith, ht'⟩

include S in
/-- Agreement with the reference inside the cone `kk 6`. -/
theorem agree {t x : ℝ} (ht : 0 ≤ t) (ht' : t < 2 - 3 * H.e / 4) (hx : -1 ≤ x)
    (hk : x ≤ H.kk 6 * (2 - t)) : X (t, x) = H.R (t, x) := by
  have hk1 := H.one_lt_kk (j := 6) (by norm_num)
  have key : ∀ s y : ℝ, 0 ≤ s → s ≤ t → x - (t - s) ≤ y → y ≤ x + (t - s) →
      H.slab (s, y) ∧ -3 ≤ y ∧ y ≤ H.kk 6 * (2 - s) := fun s y h1 h2 h3 h4 =>
    ⟨S.slab_of h1 (by linarith), by linarith [H.e_pos], by nlinarith⟩
  refine S.uniq H.R t x ht H.sm_R (fun y hy => ?_) (fun p hp => ?_)
  · obtain ⟨h1, h2⟩ := abs_le.1 hy
    obtain ⟨a, b, c⟩ := key 0 y le_rfl ht (by linarith) (by linarith)
    exact (H.X0_ref b (by have := H.near_axis (by norm_num) a c; simp at this; linarith)).symm
  · obtain ⟨h1, h2, h3, h4⟩ := mem_tri hp
    obtain ⟨a, b, c⟩ := key _ _ h1 h2 h3 h4
    exact H.R_solves a b c

include S in
theorem far {t x : ℝ} (ht : 0 ≤ t) (ht' : t < 2 - 3 * H.e / 4) (hx : 4 < x - t) :
    X (t, x) = 0 := by
  refine S.uniq (fun _ => 0) t x ht contDiff_const (fun y hy => ?_) (fun p hp => ?_)
  · exact (H.X0_far (by linarith [(abs_le.1 hy).1])).symm
  · obtain ⟨h1, h2, h3, h4⟩ := mem_tri hp
    rw [CovAt, covD_zero, covN_zero, H.src_far (S.slab_of h1 (by linarith))
      (show 4 ≤ p.2 by linarith), add_zero]

include S in
theorem cov {q : ℝ × ℝ} (hq : q ∈ H.O) : CovTrue H.kap (fa X) (fb X) (fZ X) q := by
  obtain ⟨h, h1, h2⟩ := hq
  obtain ⟨-, kl, kr⟩ := H.kap_facts (H.far_axis (by norm_num) h h1.le).1
  have := S.eq q
  rw [CovAt, H.src_zero h h1.le, add_zero,
    H.cf_eq h ((H.kk_mul_le (by norm_num) h).trans h1.le) (by linarith)] at this
  exact (covD_iff S.sm kl kr).1 this

/-- The region where the solution is used. -/
def good (H : Hor) (q : ℝ × ℝ) : Prop :=
  0 ≤ q.1 ∧ q.1 < 2 - 3 * H.e / 4 ∧ H.kk 4 * (2 - q.1) ≤ q.2 ∧ q.2 ≤ q.1 + 5

theorem good_O {q : ℝ × ℝ} (hq : good H q) : q ∈ H.O := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have hs : H.slab q := ⟨by linarith, h2⟩
  exact ⟨hs, (mul_lt_mul_of_pos_right (H.kk_lt (by norm_num)) (H.slab_pos hs)).trans_le h3,
    by linarith [H.e_pos]⟩

include S in
/-- The constraint holds on the initial line. -/
theorem entry_init {x : ℝ} (hq : good H (0, x)) :
    defect H.kap (fb X) (fZ X) (0, x) = 0 ∧ 0 < (fZ X (0, x)).im := by
  have hO := good_O hq
  have hx := (H.far_axis (by norm_num) hO.1 hO.2.1.le)
  have hZ : ∀ y, 0 ≤ y → fZ X (0, y) = H.Z0 y := fun y hy => by
    simp [fZ, S.init, H.X0_near (show -3 ≤ y by linarith)]
  have ha : fa X (0, x) = H.a0 x := by
    simp [fa, S.init, H.X0_near (show -3 ≤ x by linarith)]
  have hb : fb X (0, x) = H.b0 x := by
    simp [fb, S.init, H.X0_near (show -3 ≤ x by linarith)]
  have hd : D (0, 1) (fZ X) (0, x) = deriv H.Z0 x := by
    rw [← D_dx S.smZ]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds hx.2] with y hy using hZ y (le_of_lt hy)
  have hy := H.Z0_pos x
  refine ⟨?_, by rwa [hZ x hx.2.le]⟩
  rw [defect, D_vl_eq, (S.cov hO).hZ, hd, ha, hb, hZ x hx.2.le, Hor.a0, H.kap_eq hx.1.le]
  have : ((1 / x * (H.Z0 x).im : ℝ) : ℂ) * ((2 * x / (H.Z0 x).im : ℝ) : ℂ) = 2 := by
    rw [← ofReal_mul]
    have e : 1 / x * (H.Z0 x).im * (2 * x / (H.Z0 x).im) = 2 := by
      have := hx.2.ne'; have := hy.ne'; field_simp
    rw [e]; norm_num
  linear_combination deriv H.Z0 x * this

include S in
/-- The constraint holds on the cone `kk 4`. -/
theorem entry_cone {q : ℝ × ℝ} (hq : good H q) (h0 : 0 < q.1) (hk : q.2 = H.kk 4 * (2 - q.1)) :
    defect H.kap (fb X) (fZ X) q = 0 ∧ 0 < (fZ X q).im := by
  have hO := good_O hq
  have hx := H.far_axis (by norm_num) hO.1 hO.2.1.le
  have hlt : q.2 < H.kk 6 * (2 - q.1) := by
    rw [hk]; exact mul_lt_mul_of_pos_right (H.kk_lt (by norm_num)) (H.slab_pos hO.1)
  have a : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
  have b : IsOpen {q : ℝ × ℝ | q.2 < H.kk 6 * (2 - q.1)} :=
    isOpen_lt continuous_snd (Hor.cont_cone _)
  have hev : X =ᶠ[𝓝 q] H.R := by
    filter_upwards [(H.isOpen_O.inter (a.inter b)).mem_nhds ⟨hO, h0, hlt⟩] with q' hq'
    have := (H.far_axis (by norm_num) hq'.1.1 hq'.1.2.1.le).2
    exact S.agree (le_of_lt hq'.2.1) hq'.1.1.2 (by linarith) (le_of_lt hq'.2.2)
  have hZ : fZ X =ᶠ[𝓝 q] H.Zr := hev.mono fun q' h => by simp [fZ, h, Hor.R]
  have hb : fb X q = H.br q := by simp [fb, hev.eq_of_nhds, Hor.R]
  rw [defect, D_congr hZ, hZ.eq_of_nhds, hb, H.ref_b hx.1, sub_self]
  exact ⟨rfl, H.Zr_pos q⟩

include S in
/-- The constraint and positivity hold throughout the good region. -/
theorem valid {q : ℝ × ℝ} (hq : good H q) :
    defect H.kap (fb X) (fZ X) q = 0 ∧ 0 < (fZ X q).im := by
  obtain ⟨t, x⟩ := q
  obtain ⟨h1, h2, h3, h4⟩ := hq
  dsimp only at h1 h2 h3 h4
  set k := H.kk 4 with hkdef
  have hk : 1 < k := H.one_lt_kk (by norm_num)
  have hk1 : 0 < 1 + k := by linarith
  set s1 := -(x - k * (2 - t)) / (1 + k) with hs1
  have e1 : (1 + k) * s1 = -(x - k * (2 - t)) := by rw [hs1]; field_simp
  have hs1' : s1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hk1.le
  set s0 := max (-t) s1
  have m1 : -t ≤ s0 := le_max_left _ _
  have m2 : s1 ≤ s0 := le_max_right _ _
  have hs0 : s0 ≤ 0 := max_le (by linarith) hs1'
  have hg : ∀ s ∈ Icc s0 0, good H (t + s, x + s) := fun s hs =>
    ⟨by simp only; linarith [hs.1], by simp only; linarith [hs.2],
      show k * (2 - (t + s)) ≤ x + s by nlinarith [hs.1], by simp only; linarith⟩
  have hent : defect H.kap (fb X) (fZ X) (t + s0, x + s0) = 0 ∧ 0 < (fZ X (t + s0, x + s0)).im := by
    have g0 := hg s0 ⟨le_rfl, hs0⟩
    rcases le_total s1 (-t) with hc | hc
    · rw [show s0 = -t from max_eq_left hc, add_neg_cancel] at g0 ⊢
      exact S.entry_init g0
    · rcases hc.lt_or_eq with hc | hc
      · have : s0 = s1 := max_eq_right hc.le
        refine S.entry_cone g0 (show 0 < t + s0 by linarith) ?_
        show x + s0 = k * (2 - (t + s0))
        rw [this]; linear_combination e1
      · rw [show s0 = -t by simp [s0, hc], add_neg_cancel] at g0 ⊢
        exact S.entry_init g0
  refine propagate (a := fa X) H.sm_kap S.sm.fst S.sm.snd.fst S.smZ H.isOpen_O
    (fun _ h => S.cov h) hs0 (fun s hs => ?_) ?_ ?_
  · rw [along_vr]; exact good_O (hg s hs)
  · rw [along_vr]; exact hent.1
  · rw [along_vr]; exact hent.2

include S in
theorem eqn {q : ℝ × ℝ} (hq : good H q) : RadialEq (fZ X) q :=
  radialEq_of_cov H.sm_kap S.sm.fst S.smZ H.isOpen_O (fun _ h => S.cov h) (good_O hq)
    (H.kap_eq (H.far_axis (by norm_num) (good_O hq).1 hq.2.2.1).1.le) (S.valid hq).1
    (S.valid hq).2

end Sol

end

end WaveMapProof.Frame
end

end
