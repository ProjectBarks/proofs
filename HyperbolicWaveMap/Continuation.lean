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
public import HyperbolicWaveMap.Center
public import HyperbolicWaveMap.Singular

/-!
# The perturbed system and backward estimates

The reduced system about the outer solution, continuation on compact intervals, and backward
estimates in amplitude coordinates.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

@[expose] public section

section

/-! ## The system (2.3) in the variables `V = (ξ, h, c)` -/

open Set Filter Topology Real

namespace WaveMapProof.Bwd

noncomputable section

section alg
variable {𝕜 : Type} [Field 𝕜]

/-- `L(z) V`. -/
def linV (z : 𝕜) (v : V3 𝕜) : V3 𝕜 :=
  (-(1 + z ^ 2) * v.2.1, 2 * v.1 - (1 - z ^ 2) * v.2.1, 2 * z * v.2.1)

/-- `F(z)`. -/
def frcV (z : 𝕜) : V3 𝕜 := (z ^ 2, -z ^ 2, -z)

/-- Bilinear form with `Q(z, V, d) = qb z v d v d`. -/
def qb (z : 𝕜) (v : V3 𝕜) (_d : 𝕜) (v' : V3 𝕜) (d' : 𝕜) : V3 𝕜 :=
  (-(1 + z ^ 2) * v.1 * v'.2.1 + z ^ 2 * v.1 * d' - z * v.2.2 * (2 * v'.2.1 - d'),
    v.1 * v'.1 - v.2.2 * v'.2.2,
    z * v.1 * (2 * v'.2.1 - d') + v.2.2 * ((1 + z ^ 2) * v'.2.1 - z ^ 2 * d'))

/-- `Λ V_t = L V + d F + k Q`. -/
def rhsV (k d z : 𝕜) (v : V3 𝕜) : V3 𝕜 := linV z v + d • frcV z + k • qb z v d v d

end alg

lemma cx_add (v w : V3 ℝ) : cx (v + w) = cx v + cx w := by ext <;> simp
lemma cx_sub (v w : V3 ℝ) : cx (v - w) = cx v - cx w := by ext <;> simp
lemma cx_smul (c : ℝ) (v : V3 ℝ) : cx (c • v) = (c : ℂ) • cx v := by ext <;> simp
lemma hd1 {f : ℝ → V3 ℝ} {f' : V3 ℝ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun t => (f t).1) f'.1 t := h.fst
lemma hd2 {f : ℝ → V3 ℝ} {f' : V3 ℝ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun t => (f t).2.1) f'.2.1 t := h.snd.fst
lemma hd3 {f : ℝ → V3 ℝ} {f' : V3 ℝ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun t => (f t).2.2) f'.2.2 t := h.snd.snd
lemma hdmk {f g k : ℝ → ℝ} {f' g' k' t : ℝ} (h1 : HasDerivAt f f' t) (h2 : HasDerivAt g g' t)
    (h3 : HasDerivAt k k' t) : HasDerivAt (fun t => ((f t, g t, k t) : V3 ℝ)) (f', g', k') t :=
  h1.prodMk (h2.prodMk h3)

lemma re_add (v w : V3 ℂ) : re (v + w) = re v + re w := by ext <;> simp
lemma re_sub (v w : V3 ℂ) : re (v - w) = re v - re w := by ext <;> simp

lemma cx_rhsV (k d z : ℝ) (v : V3 ℝ) : cx (rhsV k d z v) = rhsV (k : ℂ) d z (cx v) := by
  ext <;> simp [rhsV, linV, frcV, qb]

/-- `V` solves `Λ V_t = L V + d F + k Q` at `t`. -/
def VSol (k d : ℝ) (V : ℝ → V3 ℝ) (t : ℝ) : Prop :=
  HasDerivAt V ((1 - exp t ^ 2)⁻¹ • rhsV k d (exp t) (V t)) t

lemma lam_pos {t : ℝ} (ht : t < 0) : 0 < 1 - exp t ^ 2 := by
  have : exp t < 1 := exp_lt_one_iff.2 ht
  nlinarith [exp_pos t]

/-- Back to `(G, q, p)`. -/
def toG (V : ℝ → V3 ℝ) (t : ℝ) : ℝ := 1 + (V t).1 + exp t * (V t).2.2
def toQ (V : ℝ → V3 ℝ) (t : ℝ) : ℝ := 1 + (V t).2.1
def toP (V : ℝ → V3 ℝ) (t : ℝ) : ℝ := (V t).2.2

lemma VSol.isSol {d : ℝ} {V : ℝ → V3 ℝ} {I : Set ℝ} (hI : ∀ t ∈ I, t < 0)
    (h : ∀ t ∈ I, VSol 1 d V t) : WaveMapProof.Frame.IsSol (1 + d) (toG V) (toQ V) (toP V) I := by
  intro t ht
  have hL := (lam_pos (hI t ht)).ne'
  have h1 := hd1 (h t ht)
  have h2 := hd2 (h t ht)
  have h3 := hd3 (h t ht)
  refine ⟨((h1.const_add 1).add ((hasDerivAt_exp t).mul h3)).congr_deriv ?_,
    (h2.const_add 1).congr_deriv ?_, h3.congr_deriv ?_⟩ <;>
  simp only [toG, toQ, toP, WaveMapProof.Frame.rhsG, WaveMapProof.Frame.rhsQ, WaveMapProof.Frame.rhsP, rhsV, linV, frcV, qb,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
  field_simp <;> ring

lemma amp_to (V : ℝ → V3 ℝ) (t : ℝ) : WaveMapProof.Frame.amp (toG V) (toQ V) (toP V) t =
    Complex.exp (-WaveMapProof.Frame.lam * t) * WaveMapProof.Frame.beta (V t).1 (V t).2.1 := by
  unfold WaveMapProof.Frame.amp toG toQ toP; congr 2 <;> ring

end
end WaveMapProof.Bwd
end

section

/-! ## Continuation of solutions on compact intervals

We use the clock `τ = t - log (1 - e^{2t}) / 2`, in which the system is `V_τ = rhsV`. -/

open Set Filter Topology Real Metric

namespace WaveMapProof.Bwd

noncomputable section

def clk (t : ℝ) : ℝ := t - log (1 - exp t ^ 2) / 2

def unclk (τ : ℝ) : ℝ := τ - log (1 + exp τ ^ 2) / 2

lemma one_add_exp_pos (τ : ℝ) : 0 < 1 + exp τ ^ 2 := by positivity

lemma exp_clk_sq {t : ℝ} (ht : t < 0) : exp (clk t) ^ 2 = exp t ^ 2 / (1 - exp t ^ 2) := by
  have hL := lam_pos ht
  rw [← exp_nat_mul, ← exp_nat_mul]
  have : ((2:ℕ):ℝ) * clk t = ((2:ℕ):ℝ) * t - log (1 - exp t ^ 2) := by unfold clk; push_cast; ring
  rw [this, exp_sub, exp_log hL, exp_nat_mul]

lemma exp_unclk_sq (τ : ℝ) : exp (unclk τ) ^ 2 = exp τ ^ 2 / (1 + exp τ ^ 2) := by
  rw [← exp_nat_mul]
  have : ((2:ℕ):ℝ) * unclk τ = ((2:ℕ):ℝ) * τ - log (1 + exp τ ^ 2) := by
    unfold unclk; push_cast; ring
  rw [this, exp_sub, exp_log (one_add_exp_pos τ), exp_nat_mul]

lemma unclk_clk {t : ℝ} (ht : t < 0) : unclk (clk t) = t := by
  have hL := lam_pos ht
  have : 1 + exp (clk t) ^ 2 = (1 - exp t ^ 2)⁻¹ := by
    rw [exp_clk_sq ht]; field_simp; ring
  rw [unclk, this, log_inv, clk]; ring

lemma clk_unclk (τ : ℝ) : clk (unclk τ) = τ := by
  have hL := one_add_exp_pos τ
  have : 1 - exp (unclk τ) ^ 2 = (1 + exp τ ^ 2)⁻¹ := by
    rw [exp_unclk_sq]; field_simp; ring
  rw [clk, this, log_inv, unclk]; ring

lemma hasDerivAt_clk {t : ℝ} (ht : t < 0) : HasDerivAt clk (1 - exp t ^ 2)⁻¹ t := by
  have hL := lam_pos ht
  have := (hasDerivAt_id' t).fun_sub
    (((((hasDerivAt_exp t).fun_pow 2).const_sub 1).log hL.ne').div_const 2)
  refine this.congr_deriv ?_
  field_simp; push_cast; ring

lemma hasDerivAt_unclk (τ : ℝ) : HasDerivAt unclk (1 - exp (unclk τ) ^ 2) τ := by
  have hL := one_add_exp_pos τ
  have := (hasDerivAt_id' τ).fun_sub
    (((((hasDerivAt_exp τ).fun_pow 2).const_add 1).log hL.ne').div_const 2)
  refine this.congr_deriv ?_
  rw [exp_unclk_sq]
  field_simp; push_cast; ring

lemma continuous_unclk : Continuous unclk :=
  continuous_iff_continuousAt.2 fun τ => (hasDerivAt_unclk τ).continuousAt

lemma clk_mono {s t : ℝ} (hst : s ≤ t) (ht : t < 0) : clk s ≤ clk t := by
  have h1 := lam_pos ht
  have h2 : exp s ≤ exp t := exp_le_exp.2 hst
  have h3 : 1 - exp t ^ 2 ≤ 1 - exp s ^ 2 := by gcongr
  have := log_le_log h1 h3
  unfold clk; linarith

abbrev St := (ℝ × ℝ) × V3 ℝ

def fld (k : ℝ) (x : St) : V3 ℝ := rhsV k x.1.2 (exp (unclk x.1.1)) x.2

lemma contDiff_rhsV {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (k : ℝ) {d z : A → ℝ}
    {v : A → V3 ℝ} (hd : ContDiff ℝ 1 d) (hz : ContDiff ℝ 1 z) (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 fun x => rhsV k (d x) (z x) (v x) := by
  unfold rhsV linV frcV qb; fun_prop

lemma contDiff_fld (k : ℝ) : ContDiff ℝ 1 (fld k) := by
  have hu : ContDiff ℝ 1 unclk := by
    unfold unclk
    exact contDiff_id.sub ((ContDiff.log (by fun_prop) fun τ => (one_add_exp_pos τ).ne').div_const 2)
  exact contDiff_rhsV k (by fun_prop) (hu.comp (by fun_prop)).exp (by fun_prop)

lemma eq_add_mul_const {y : ℝ → ℝ} {c : ℝ} (h : ∀ t, HasDerivAt y c t) (t : ℝ) :
    y t = y 0 + c * t := by
  have hd : ∀ t, HasDerivAt (fun t => y t - c * t) 0 t := fun t =>
    ((h t).fun_sub ((hasDerivAt_id' t).const_mul c)).congr_deriv (by ring)
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  simp at this; linarith

/-- A totalized flow of a `C¹` nonautonomous field with a parameter. -/
lemma exists_tflow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : (ℝ × ℝ) × E → E} (hF : ContDiff ℝ 1 F) {R : ℝ} (hR : 0 ≤ R) (τ0 : ℝ) :
    ∃ W : ℝ → E → ℝ → E, Continuous (fun p : (ℝ × E) × ℝ => W p.1.1 p.1.2 p.2) ∧
      (∀ d x, W d x τ0 = x) ∧
      (∀ d x τ, ‖((τ, d), W d x τ)‖ ≤ R → HasDerivAt (W d x) (F ((τ, d), W d x τ)) τ) ∧
      ∀ d (γ : ℝ → E) a, a ≤ τ0 →
        (∀ τ ∈ Icc a τ0, HasDerivAt γ (F ((τ, d), γ τ)) τ ∧ ‖((τ, d), γ τ)‖ ≤ R) →
        ∀ τ ∈ Icc a τ0, γ τ = W d (γ τ0) τ := by
  obtain ⟨K, hK⟩ := hF.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 R)
    (isCompact_closedBall (0 : (ℝ × ℝ) × E) R)
  have hG := hK.comp_radialRetraction hR
  let g : (ℝ × ℝ) × E → (ℝ × ℝ) × E := fun x => ((1, 0), F (TauCeti.radialRetraction R x))
  have lg : LipschitzWith (K * 2) g := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    have := hG.dist_le_mul u v
    simp only [g, Prod.dist_eq, dist_self]
    exact max_le (by positivity) this
  let γ := fun (d : ℝ) (x : E) => ODE.globalSolution g lg ((τ0, d), x)
  have dγ : ∀ d x u, HasDerivAt (γ d x) (g (γ d x u)) u := fun d x u =>
    ODE.hasDerivAt_globalSolution g lg _ u
  have haux : ∀ d x u, (γ d x u).1 = (τ0 + u, d) := by
    intro d x u
    have h1 : ∀ u, HasDerivAt (fun u => (γ d x u).1) (1, 0) u := fun u => (dγ d x u).fst
    have a1 := eq_add_mul_const (c := 1) (fun u => (h1 u).fst) u
    have a2 := eq_add_mul_const (c := 0) (fun u => (h1 u).snd) u
    simp only [γ, ODE.globalSolution_zero] at a1 a2
    exact Prod.ext (by rw [a1]; ring) (by rw [a2]; simp)
  have hst : ∀ d x τ, γ d x (τ - τ0) = ((τ, d), (γ d x (τ - τ0)).2) := fun d x τ =>
    Prod.ext (by rw [haux]; simp) rfl
  refine ⟨fun d x τ => (γ d x (τ - τ0)).2, ?_, fun d x => by simp [γ], ?_, ?_⟩
  · exact ((ODE.continuous_globalSolution g lg).comp
      (f := fun p : (ℝ × E) × ℝ => (p.2 - τ0, ((τ0, p.1.1), p.1.2))) (by fun_prop)).snd
  · intro d x τ h
    have := HasDerivAt.comp_sub_const τ τ0 (f := fun u => (γ d x u).2) (dγ d x (τ - τ0)).snd
    rw [hst d x τ] at this
    simpa only [g, TauCeti.radialRetraction_of_norm_le h] using this
  · intro d c a ha hc τ hτ
    have key := WaveMapProof.Fwd.eqOn_of_lipschitz lg (f₁ := fun τ => ((τ, d), c τ))
      (f₂ := fun τ => γ d (c τ0) (τ - τ0)) (right_mem_Icc.2 ha)
      (fun s hs => by
        simp only [g, TauCeti.radialRetraction_of_norm_le (hc s hs).2]
        exact ((hasDerivAt_id' s).prodMk (hasDerivAt_const s d)).prodMk (hc s hs).1)
      (fun s _ => HasDerivAt.comp_sub_const s τ0 (dγ d (c τ0) (s - τ0)))
      (by simp [γ]) hτ
    exact congrArg Prod.snd key

lemma unclk_mem {a b τ : ℝ} (ha : a < 0) (hb : b < 0) (h : τ ∈ Icc (clk a) (clk b)) :
    unclk τ ∈ Icc a b := by
  have hm : Monotone unclk := monotone_of_deriv_nonneg
    (fun τ => (hasDerivAt_unclk τ).differentiableAt) fun τ => by
      rw [(hasDerivAt_unclk τ).deriv, exp_unclk_sq, sub_nonneg, div_le_one (one_add_exp_pos τ)]
      linarith
  exact ⟨unclk_clk ha ▸ hm h.1, unclk_clk hb ▸ hm h.2⟩

/-- Continuation backward from `b` on `[a, b]`, valid while the state is bounded by `B`. -/
theorem exists_cont (k : ℝ) {a b B : ℝ} (hb : b < 0) (hB : 0 ≤ B) :
    ∃ W : ℝ → V3 ℝ → ℝ → V3 ℝ, (∀ t, Continuous fun p : ℝ × V3 ℝ => W p.1 p.2 t) ∧
      (∀ d x, ContinuousOn (W d x) (Icc a b)) ∧ (∀ d x, W d x b = x) ∧
      (∀ d x, |d| ≤ B → ∀ t ∈ Icc a b, ‖W d x t‖ ≤ B → VSol k d (W d x) t) ∧
      ∀ d (X : ℝ → V3 ℝ) a', |d| ≤ B → a ≤ a' → a' ≤ b →
        (∀ t ∈ Icc a' b, VSol k d X t ∧ ‖X t‖ ≤ B) → ∀ t ∈ Icc a' b, X t = W d (X b) t := by
  obtain ⟨R, hR⟩ : ∃ R, R = B + |clk a| + |clk b| := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hBR : B ≤ R := by rw [hR]; linarith [abs_nonneg (clk a), abs_nonneg (clk b)]
  have hclk : ∀ τ ∈ Icc (clk a) (clk b), |τ| ≤ R := fun τ hτ => by
    rw [hR, abs_le]
    constructor <;> linarith [neg_abs_le (clk a), le_abs_self (clk b), abs_nonneg (clk a),
      abs_nonneg (clk b), hτ.1, hτ.2]
  have hmem : ∀ τ d (x : V3 ℝ), τ ∈ Icc (clk a) (clk b) → |d| ≤ B → ‖x‖ ≤ B →
      ‖((τ, d), x)‖ ≤ R := fun τ d x h1 h2 h3 => by
    simp only [Prod.norm_def]
    exact max_le (max_le (hclk τ h1) (h2.trans hBR)) (h3.trans hBR)
  obtain ⟨W, hWc, hW0, hWd, hWu⟩ := exists_tflow (contDiff_fld k) hR0 (clk b)
  have hneg : ∀ t, t ≤ b → t < 0 := fun t ht => ht.trans_lt hb
  have hin : ∀ t ∈ Icc a b, clk t ∈ Icc (clk a) (clk b) := fun t ht =>
    ⟨clk_mono ht.1 (hneg t ht.2), clk_mono ht.2 hb⟩
  have hfld : ∀ d t (x : V3 ℝ), t < 0 → fld k ((clk t, d), x) = rhsV k d (exp t) x :=
    fun d t x ht => by simp only [fld, unclk_clk ht]
  refine ⟨fun d x t => W d x (clk t), fun t => ?_, fun d x t ht => ?_, fun d x => hW0 d x,
    ?_, ?_⟩
  · exact hWc.comp (f := fun p : ℝ × V3 ℝ => (p, clk t)) (by fun_prop)
  · have h1 : Continuous (W d x) := hWc.comp (f := fun τ => ((d, x), τ)) (by fun_prop)
    exact (h1.continuousAt.comp (hasDerivAt_clk (hneg t ht.2)).continuousAt).continuousWithinAt
  · intro d x hd t ht hx
    have h1 := hWd d x (clk t) (hmem _ d _ (hin t ht) hd hx)
    rw [hfld d t _ (hneg t ht.2)] at h1
    exact h1.scomp t (hasDerivAt_clk (hneg t ht.2))
  · intro d X a' hd ha' ha'b hX t ht
    have ha0 := hneg a' ha'b
    have key := hWu d (fun τ => X (unclk τ)) (clk a') (clk_mono ha'b hb) (fun τ hτ => by
      have hm := unclk_mem ha0 hb hτ
      obtain ⟨h1, h2⟩ := hX _ hm
      refine ⟨?_, hmem τ d _ ⟨(clk_mono ha' ha0).trans hτ.1, hτ.2⟩ hd h2⟩
      have h3 : HasDerivAt (fun τ => X (unclk τ)) _ τ := HasDerivAt.scomp τ h1 (hasDerivAt_unclk τ)
      refine h3.congr_deriv ?_
      rw [smul_smul, mul_inv_cancel₀ (lam_pos (hneg _ hm.2)).ne', one_smul]; rfl)
      (clk t) ⟨clk_mono ht.1 (hneg t ht.2), clk_mono ht.2 hb⟩
    simpa only [unclk_clk hb, unclk_clk (hneg t ht.2)] using key

/-- Glue two solutions meeting at `b`. -/
def glue (b : ℝ) (X Y : ℝ → V3 ℝ) (t : ℝ) : V3 ℝ := if t ≤ b then X t else Y t

lemma vsol_glue {k d b t : ℝ} {X Y : ℝ → V3 ℝ} (h : X b = Y b)
    (hX : t ≤ b → VSol k d X t) (hY : b ≤ t → VSol k d Y t) : VSol k d (glue b X Y) t := by
  have eX : ∀ s ≤ b, glue b X Y s = X s := fun s hs => ite_eq_left hs
  have eY : ∀ s, b ≤ s → glue b X Y s = Y s := fun s hs => by
    rcases hs.eq_or_lt with rfl | hs
    · rw [eX _ le_rfl, h]
    · exact ite_eq_right (not_le.2 hs)
  unfold VSol
  rcases lt_trichotomy t b with ht | rfl | ht
  · rw [eX t ht.le]
    exact (hX ht.le).congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds ht) fun s hs => eX s (le_of_lt hs))
  · have h1 : HasDerivWithinAt (glue t X Y) ((1 - exp t ^ 2)⁻¹ • rhsV k d (exp t) (X t))
        (Iic t) t := (hX le_rfl).hasDerivWithinAt.congr eX (eX t le_rfl)
    have h2 := (hY le_rfl).hasDerivWithinAt (s := Ici t) |>.congr eY (eY t le_rfl)
    rw [← h] at h2
    rw [eX t le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici]
    exact h1.union h2
  · rw [eY t ht.le]
    exact (hY ht.le).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioi_mem_nhds ht) fun s hs => eY s (le_of_lt hs))

end
end WaveMapProof.Bwd
end

section

/-! ## Amplitude coordinates and backward estimates -/

open Set Filter Topology Real Metric
open WaveMapProof.Fwd (unrot)

namespace WaveMapProof.Bwd

noncomputable section

/-! ### Coordinates -/

/-- `e^{t/2}`. -/
def sq (t : ℝ) : ℝ := exp (t / 2)

lemma sq_pos (t : ℝ) : 0 < sq t := exp_pos _

lemma sq_sq (t : ℝ) : sq t ^ 2 = exp t := by
  rw [sq, ← exp_nat_mul]; congr 1; push_cast; ring

lemma sq_le_one {t : ℝ} (ht : t ≤ 0) : sq t ≤ 1 := exp_le_one_iff.2 (by linarith)

lemma sq_mono {s t : ℝ} (h : s ≤ t) : sq s ≤ sq t := exp_le_exp.2 (by linarith)

lemma hasDerivAt_sq (t : ℝ) : HasDerivAt sq (sq t / 2) t :=
  ((hasDerivAt_id' t).div_const 2).exp.congr_deriv (by unfold sq; ring)

/-- Amplitude and third component. -/
def co (t : ℝ) (v : V3 ℝ) : ℂ × ℝ := (unrot t * WaveMapProof.Fwd.amp v.1 v.2.1, v.2.2)

/-- Weighted components. -/
def wt (t : ℝ) (v : V3 ℝ) : V3 ℝ := (sq t * v.1, sq t * v.2.1, v.2.2)

lemma amp_smul (c ξ h : ℝ) : WaveMapProof.Fwd.amp (c * ξ) (c * h) = c * WaveMapProof.Fwd.amp ξ h := by
  apply Complex.ext <;> simp <;> ring

lemma amp_sub (ξ h ξ' h' : ℝ) :
    WaveMapProof.Fwd.amp (ξ - ξ') (h - h') = WaveMapProof.Fwd.amp ξ h - WaveMapProof.Fwd.amp ξ' h' := by
  apply Complex.ext <;> simp <;> ring

lemma co_add (t : ℝ) (v w : V3 ℝ) : co t (v + w) = co t v + co t w := by
  ext <;> simp [co, WaveMapProof.Fwd.amp_add, mul_add]

lemma co_sub (t : ℝ) (v w : V3 ℝ) : co t (v - w) = co t v - co t w := by
  ext <;> simp [co, amp_sub, mul_sub]

lemma co_smul (t c : ℝ) (v : V3 ℝ) : co t (c • v) = c • co t v := by
  ext <;> simp [co, amp_smul] <;> ring

lemma norm_co_fst (t : ℝ) (v : V3 ℝ) : ‖(co t v).1‖ = ‖WaveMapProof.Fwd.amp (sq t * v.1) (sq t * v.2.1)‖ := by
  rw [co, norm_mul, WaveMapProof.Fwd.norm_unrot, amp_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sq_pos t).le]; rfl

lemma norm_amp_le3 {ξ h M : ℝ} (h1 : |ξ| ≤ M) (h2 : |h| ≤ M) : ‖WaveMapProof.Fwd.amp ξ h‖ ≤ 3 * M := by
  have hM := (abs_nonneg _).trans h1
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [WaveMapProof.Fwd.norm_amp_sq]
  have a1 : ξ ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have a2 : h ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  nlinarith [WaveMapProof.Fwd.nrm_le ξ h]

lemma abs_le_amp3 (ξ h : ℝ) : |ξ| ≤ 3 * ‖WaveMapProof.Fwd.amp ξ h‖ ∧ |h| ≤ 3 * ‖WaveMapProof.Fwd.amp ξ h‖ := by
  have := WaveMapProof.Fwd.norm_amp_sq ξ h
  obtain ⟨a1, a2⟩ := WaveMapProof.Fwd.sq_le_nrm ξ h
  have := WaveMapProof.Fwd.nrm_nonneg ξ h
  constructor <;> refine abs_le_of_sq_le_sq ?_ (by positivity) <;> nlinarith

lemma abs_wt_le (t : ℝ) (v : V3 ℝ) :
    |sq t * v.1| ≤ 3 * ‖(co t v).1‖ ∧ |sq t * v.2.1| ≤ 3 * ‖(co t v).1‖ := by
  rw [norm_co_fst]; exact abs_le_amp3 _ _

lemma norm_co_fst_le {t M : ℝ} {v : V3 ℝ} (h1 : |sq t * v.1| ≤ M) (h2 : |sq t * v.2.1| ≤ M) :
    ‖(co t v).1‖ ≤ 3 * M := by
  rw [norm_co_fst]; exact norm_amp_le3 h1 h2

lemma norm_wt_le (t : ℝ) (v : V3 ℝ) : ‖wt t v‖ ≤ 3 * ‖co t v‖ := by
  have h1 : 3 * ‖(co t v).1‖ ≤ 3 * ‖co t v‖ := by gcongr; exact norm_fst_le _
  have h2 : ‖v.2.2‖ ≤ ‖co t v‖ := norm_snd_le (co t v)
  exact norm3_le ((abs_wt_le t v).1.trans h1) ((abs_wt_le t v).2.trans h1)
    (by change ‖v.2.2‖ ≤ _; linarith [norm_nonneg v.2.2])

lemma norm_co_le {t M : ℝ} {v : V3 ℝ} (h : ‖wt t v‖ ≤ M) : ‖co t v‖ ≤ 3 * M := by
  obtain ⟨h1, h2, h3⟩ := abs_le_norm3 (wt t v)
  have hM := (norm_nonneg _).trans h
  rw [Prod.norm_def]
  exact max_le (norm_co_fst_le (h1.trans h) (h2.trans h)) ((h3.trans h).trans (by linarith))

lemma norm_le_of_co {t M : ℝ} {v : V3 ℝ} (ht : t ≤ 0) (h : ‖co t v‖ ≤ M) :
    ‖v‖ ≤ 3 * M / sq t := by
  have hs := sq_pos t
  have hs1 := sq_le_one ht
  have hM := (norm_nonneg _).trans h
  obtain ⟨h1, h2, h3⟩ := abs_le_norm3 (wt t v)
  have hw : ‖wt t v‖ ≤ 3 * M := (norm_wt_le t v).trans (by linarith)
  unfold wt at h1 h2 h3 hw
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hs] at h1 h2 h3
  refine norm3_le ?_ ?_ ?_ <;> rw [Real.norm_eq_abs, le_div_iff₀ hs]
  · linarith
  · linarith
  · nlinarith [abs_nonneg v.2.2]

lemma norm_co_le_of_norm {t M : ℝ} {v : V3 ℝ} (ht : t ≤ 0) (h : ‖v‖ ≤ M) : ‖co t v‖ ≤ 3 * M := by
  have hs := sq_pos t
  have hs1 := sq_le_one ht
  obtain ⟨h1, h2, h3⟩ := abs_le_norm3 v
  simp only [Real.norm_eq_abs] at h1 h2 h3
  refine norm_co_le (norm3_le ?_ ?_ (h3.trans h)) <;>
    simp only [wt, Real.norm_eq_abs, abs_mul, abs_of_pos hs]
  · exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans (h1.trans h)
  · exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans (h2.trans h)

lemma continuous_co : Continuous fun p : ℝ × V3 ℝ => co p.1 p.2 := by
  unfold co unrot WaveMapProof.Fwd.amp; fun_prop

/-! ### Perturbed linear equation -/

/-- `Λ V_t = L V + d F + N`. -/
def PSol (d : ℝ) (N V : ℝ → V3 ℝ) (t : ℝ) : Prop :=
  HasDerivAt V ((1 - exp t ^ 2)⁻¹ • (linV (exp t) (V t) + d • frcV (exp t) + N t)) t

lemma VSol.psol {k d t : ℝ} {V : ℝ → V3 ℝ} (h : VSol k d V t) :
    PSol d (fun t => k • qb (exp t) (V t) d (V t) d) V t := h

/-- Residual with respect to the inner linearization, times `Λ`. -/
def res (z d : ℝ) (v n : V3 ℝ) : V3 ℝ :=
  (-2 * z ^ 2 * v.2.1 + d * z ^ 2 + n.1, 2 * z ^ 2 * v.1 - d * z ^ 2 + n.2.1,
    2 * z * v.2.1 - d * z + n.2.2)

def dco (d : ℝ) (N V : ℝ → V3 ℝ) (t : ℝ) : ℂ × ℝ :=
  (1 - exp t ^ 2)⁻¹ • co t (res (exp t) d (V t) (N t))

lemma PSol.dco {d t : ℝ} {N V : ℝ → V3 ℝ} (ht : t < 0) (h : PSol d N V t) :
    HasDerivAt (fun t => co t (V t)) (dco d N V t) t := by
  have hL := (lam_pos ht).ne'
  have h1 := (WaveMapProof.Fwd.hasDerivAt_unrot t).fun_mul (WaveMapProof.Fwd.hasDerivAt_amp (hd1 h) (hd2 h))
  refine (h1.prodMk (hd3 h)).congr_deriv ?_
  have hinv : (1 - exp t ^ 2)⁻¹ * (1 - exp t ^ 2) = 1 := inv_mul_cancel₀ hL
  set L := 1 - exp t ^ 2 with hLdef
  set r := res (exp t) d (V t) (N t) with hr
  have e1 : L⁻¹ * (linV (exp t) (V t) + d • frcV (exp t) + N t).1 = -(V t).2.1 + L⁻¹ * r.1 := by
    simp only [hr, res, linV, frcV, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [hLdef] at hinv ⊢
    linear_combination (-(V t).2.1) * hinv
  have e2 : L⁻¹ * (linV (exp t) (V t) + d • frcV (exp t) + N t).2.1 =
      (2 * (V t).1 - (V t).2.1) + L⁻¹ * r.2.1 := by
    simp only [hr, res, linV, frcV, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    rw [hLdef] at hinv ⊢
    linear_combination (2 * (V t).1 - (V t).2.1) * hinv
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, e1, e2, WaveMapProof.Fwd.amp_add,
      WaveMapProof.Fwd.amp_lin, amp_smul]
    change _ = ((L⁻¹ : ℝ) : ℂ) * (unrot t * WaveMapProof.Fwd.amp r.1 r.2.1)
    ring
  · change L⁻¹ * (linV (exp t) (V t) + d • frcV (exp t) + N t).2.2 = L⁻¹ * r.2.2
    simp only [hr, res, linV, frcV, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring

/-! ### Bounds on the residual -/

/-- A continuous family of homogeneous maps is uniformly bounded for `s ∈ [0,1]`. -/
lemma hom_bound {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : ℝ → X → Y}
    (hF : Continuous fun p : ℝ × X => F p.1 p.2) (hh : ∀ s (c : ℝ) w, F s (c • w) = c • F s w) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ w, ‖F s w‖ ≤ C * ‖w‖ := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_closedBall (0:X) 1)).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s hs w => ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · have := hh s 0 0
    simp only [zero_smul] at this
    simp [this]
  · have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have h1 := hC (s, ‖w‖⁻¹ • w) ⟨hs, mem_closedBall_zero_iff.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])⟩
    simp only [hh, norm_smul, norm_inv, norm_norm] at h1
    rw [inv_mul_le_iff₀ hn, mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn.le)

/-- Weighted linear residual for `w = (s ξ, s h, d)`, without the factors `s⁴` and `s`. -/
def lres (s : ℝ) (w : V3 ℝ) : V3 ℝ :=
  (-2 * w.2.1 + s * w.2.2, 2 * w.1 - s * w.2.2, 2 * w.2.1 - s * w.2.2)

lemma inv_lam_le {t b : ℝ} (htb : t ≤ b) (hb : b < 0) :
    (1 - exp t ^ 2)⁻¹ ≤ (1 - exp b ^ 2)⁻¹ :=
  inv_anti₀ (lam_pos hb) (by gcongr)

lemma exists_dco_bound {b : ℝ} (hb : b < 0) : ∃ K, 0 ≤ K ∧ ∀ (d : ℝ) (N V : ℝ → V3 ℝ) (t : ℝ),
    t ≤ b → ‖(dco d N V t).1‖ ≤ K * (exp t ^ 2 * (‖(co t (V t)).1‖ + |d|) + ‖(co t (N t)).1‖) ∧
      ‖dco d N V t‖ ≤ K * (sq t * (‖co t (V t)‖ + |d|) + ‖co t (N t)‖) := by
  obtain ⟨C, hC, hCb⟩ := hom_bound (F := lres) (by unfold lres; fun_prop)
    (fun s c w => by ext <;> simp [lres] <;> ring)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = (1 - exp b ^ 2)⁻¹ := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := hℓ ▸ inv_pos.2 (lam_pos hb)
  refine ⟨ℓ * (9 * C + 1), by positivity, fun d N V t htb => ?_⟩
  have ht := htb.trans_lt hb
  have hs := sq_pos t
  have hs1 := sq_le_one ht.le
  have hL := inv_pos.2 (lam_pos ht)
  have hLle : (1 - exp t ^ 2)⁻¹ ≤ ℓ := hℓ ▸ inv_lam_le htb hb
  set w : V3 ℝ := (sq t * (V t).1, sq t * (V t).2.1, d) with hw
  obtain ⟨a1, a2⟩ := abs_wt_le t (V t)
  set A := ‖(co t (V t)).1‖ with hA
  have hA0 : 0 ≤ A := norm_nonneg _
  have hwn : ‖w‖ ≤ 3 * (A + |d|) := norm3_le (a1.trans (by linarith [abs_nonneg d]))
    (a2.trans (by linarith [abs_nonneg d])) (by
      change |d| ≤ _; linarith [abs_nonneg d])
  have hr : ‖lres (sq t) w‖ ≤ 3 * C * (A + |d|) :=
    (hCb _ ⟨hs.le, hs1⟩ w).trans (by nlinarith)
  obtain ⟨r1, r2, r3⟩ := abs_le_norm3 (lres (sq t) w)
  simp only [Real.norm_eq_abs] at r1 r2 r3
  have hsplit : res (exp t) d (V t) (N t) = res (exp t) d (V t) 0 + N t := by
    ext <;> simp [res]
  have h4 : 0 ≤ sq t ^ 4 := by positivity
  have b1 : ‖(co t (res (exp t) d (V t) 0)).1‖ ≤ 9 * C * (exp t ^ 2 * (A + |d|)) := by
    have e1 : sq t * (res (exp t) d (V t) 0).1 = sq t ^ 4 * (lres (sq t) w).1 := by
      rw [← sq_sq]; simp [res, lres, hw]; ring
    have e2 : sq t * (res (exp t) d (V t) 0).2.1 = sq t ^ 4 * (lres (sq t) w).2.1 := by
      rw [← sq_sq]; simp [res, lres, hw]; ring
    refine (norm_co_fst_le (M := sq t ^ 4 * (3 * C * (A + |d|))) ?_ ?_).trans_eq ?_
    · rw [e1, abs_mul, abs_of_nonneg h4]; gcongr; exact r1.trans hr
    · rw [e2, abs_mul, abs_of_nonneg h4]; gcongr; exact r2.trans hr
    · rw [← sq_sq]; ring
  have b2 : |(res (exp t) d (V t) 0).2.2| ≤ 9 * C * (sq t * (A + |d|)) := by
    have e3 : (res (exp t) d (V t) 0).2.2 = sq t * (lres (sq t) w).2.2 := by
      rw [← sq_sq]; simp [res, lres, hw]; ring
    rw [e3, abs_mul, abs_of_pos hs]
    have : 0 ≤ C * (sq t * (A + |d|)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (r3.trans hr) hs.le]
  have fin : ∀ x y n : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ n → x ≤ 9 * C * y + n →
      (1 - exp t ^ 2)⁻¹ * x ≤ ℓ * (9 * C + 1) * (y + n) := fun x y n hx hy hn h => by
    calc _ ≤ ℓ * (9 * C * y + n) := mul_le_mul hLle h hx hℓ0.le
      _ ≤ ℓ * ((9 * C + 1) * (y + n)) := by gcongr; nlinarith [mul_nonneg hC hn]
      _ = _ := by ring
  rw [dco, hsplit, co_add]
  constructor
  · rw [Prod.smul_fst, norm_smul, Real.norm_of_nonneg hL.le]
    exact fin _ _ _ (norm_nonneg _) (by positivity) (norm_nonneg _) (norm_add_le_of_le b1 le_rfl)
  · rw [norm_smul, Real.norm_of_nonneg hL.le]
    refine fin _ _ _ (norm_nonneg _) (by positivity) (norm_nonneg _)
      (norm_add_le_of_le ?_ le_rfl)
    have hAM : A ≤ ‖co t (V t)‖ := norm_fst_le _
    have hz : exp t ^ 2 ≤ sq t := by
      rw [← sq_sq, ← pow_mul]; exact pow_le_of_le_one hs.le hs1 (by norm_num)
    rw [Prod.norm_def]
    exact max_le (b1.trans (by gcongr)) (b2.trans (by gcongr))

/-- Weighted quadratic term: `(s² Q₁, s² Q₂, s Q₃)` in terms of `(s ξ, s h, c)`. -/
def wq (s d : ℝ) (w : V3 ℝ) : V3 ℝ :=
  (-(1 + s ^ 4) * w.1 * w.2.1 + s ^ 5 * w.1 * d - s ^ 3 * w.2.2 * (2 * w.2.1 - s * d),
    w.1 ^ 2 - s ^ 2 * w.2.2 ^ 2,
    s * w.1 * (2 * w.2.1 - s * d) + w.2.2 * ((1 + s ^ 4) * w.2.1 - s ^ 5 * d))

lemma exists_q_bound (M : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (t d : ℝ) (v : V3 ℝ), t ≤ 0 → |d| ≤ M →
    ‖co t v‖ ≤ M → ‖co t (qb (exp t) v d v d)‖ ≤ C / sq t := by
  have hc : Continuous fun p : (ℝ × ℝ) × V3 ℝ => wq p.1.1 p.1.2 p.2 := by unfold wq; fun_prop
  obtain ⟨C, hC⟩ := (((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_closedBall (0:ℝ) M)).prod
    (isCompact_closedBall (0 : V3 ℝ) (3 * M))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨3 * max C 0, by positivity, fun t d v ht hd hv => ?_⟩
  have hs := sq_pos t
  have hw : ‖wt t v‖ ≤ 3 * M := (norm_wt_le t v).trans (by linarith)
  have hb : ‖wq (sq t) d (wt t v)‖ ≤ max C 0 :=
    (hC ((sq t, d), wt t v) ⟨⟨⟨hs.le, sq_le_one ht⟩, mem_closedBall_zero_iff.2 hd⟩,
      mem_closedBall_zero_iff.2 hw⟩).trans (le_max_left _ _)
  have e : sq t • wt t (qb (exp t) v d v d) = wq (sq t) d (wt t v) := by
    rw [← sq_sq]; ext <;> simp [wt, wq, qb] <;> ring
  rw [← e, norm_smul, Real.norm_of_nonneg hs.le] at hb
  rw [mul_div_assoc]
  exact norm_co_le ((le_div_iff₀' hs).2 hb)

/-! ### Backward fencing -/

lemma back_fence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E}
    {B B' : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hB : ∀ t, HasDerivAt B (B' t) t) (hb : ‖f b‖ < B b)
    (h : ∀ t ∈ Icc a b, ‖f t‖ ≤ B t → HasDerivAt f (f' t) t ∧ ‖f' t‖ ≤ -B' t) :
    ∀ t ∈ Icc a b, ‖f t‖ < B t := by
  have hBc : Continuous B := continuous_iff_continuousAt.2 fun t => (hB t).continuousAt
  have hmap : MapsTo (fun u : ℝ => -u) (Icc (-b) (-a)) (Icc a b) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have key := WaveMapProof.Fwd.bootstrap_lt (g := fun u => ‖f (-u)‖ - B (-u)) (M := 0) (a := -b) (b := -a)
    (((hc.comp continuous_neg.continuousOn hmap).norm).sub (hBc.comp continuous_neg).continuousOn)
    (by simp only [neg_neg]; linarith) (fun u hu hin => ?_)
  · intro t ht
    have := key (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simp only [neg_neg] at this; linarith
  · have hsub : ∀ s ∈ Icc (-u) b, s ∈ Icc a b ∧ ‖f s‖ ≤ B s := fun s hs => by
      refine ⟨⟨by linarith [hu.2, hs.1], hs.2⟩, ?_⟩
      have := hin (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      simp only [neg_neg] at this; linarith
    have hle : -u ≤ b := by linarith [hu.1]
    have := WaveMapProof.Fwd.norm_sub_le_of_deriv_le (f := f) (f' := f') (ψ := fun s => -B s)
      (ψ' := fun s => -B' s) hle (fun s hs => (h s (hsub s hs).1 (hsub s hs).2).1)
      (fun s _ => (hB s).neg) (fun s hs => (h s (hsub s hs).1 (hsub s hs).2).2)
    have h2 := norm_sub_norm_le (f (-u)) (f b)
    rw [norm_sub_rev] at h2
    linarith

/-- Barrier for `‖f'‖ ≤ K e^{t/2} ‖f‖ + m₁ e^{t/2} + m₂ e^{-t/2}`. -/
def bar (K m1 m2 c0 b t : ℝ) : ℝ :=
  (c0 + 2 * m1 * (sq b - sq t) + 2 * m2 * ((sq t)⁻¹ - (sq b)⁻¹)) * exp (2 * K * (sq b - sq t))

lemma bar_self (K m1 m2 c0 b : ℝ) : bar K m1 m2 c0 b b = c0 := by simp [bar]

lemma bar_le {K m1 m2 c0 a b t : ℝ} (hK : 0 ≤ K) (h1 : 0 ≤ m1) (h2 : 0 ≤ m2) (hc : 0 ≤ c0)
    (ht : t ∈ Icc a b) :
    bar K m1 m2 c0 b t ≤ (c0 + 2 * m1 * sq b + 2 * m2 / sq a) * exp (2 * K * sq b) := by
  have := sq_pos t
  have := sq_pos b
  have := sq_pos a
  have d1 : 0 ≤ sq b - sq t := sub_nonneg.2 (sq_mono ht.2)
  have d2 : 0 ≤ (sq t)⁻¹ - (sq b)⁻¹ := sub_nonneg.2 (inv_anti₀ (sq_pos t) (sq_mono ht.2))
  have d3 : (sq t)⁻¹ ≤ (sq a)⁻¹ := inv_anti₀ (sq_pos a) (sq_mono ht.1)
  have i1 := inv_pos.2 (sq_pos b)
  unfold bar
  rw [div_eq_mul_inv]
  gcongr <;> linarith

/-- Backward Gronwall estimate with bootstrap. -/
lemma back_gronwall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E}
    {K m1 m2 c0 a b : ℝ} (hK : 0 ≤ K) (h1 : 0 ≤ m1) (h2 : 0 ≤ m2)
    (hc : ContinuousOn f (Icc a b)) (hb : ‖f b‖ < c0)
    (h : ∀ t ∈ Icc a b, ‖f t‖ ≤ (c0 + 2 * m1 * sq b + 2 * m2 / sq a) * exp (2 * K * sq b) →
      HasDerivAt f (f' t) t ∧ ‖f' t‖ ≤ K * sq t * ‖f t‖ + m1 * sq t + m2 / sq t) :
    ∀ t ∈ Icc a b, ‖f t‖ < (c0 + 2 * m1 * sq b + 2 * m2 / sq a) * exp (2 * K * sq b) := by
  have hc0 : 0 ≤ c0 := (norm_nonneg _).trans hb.le
  have hder : ∀ t, HasDerivAt (bar K m1 m2 c0 b)
      (-((m1 * sq t + m2 / sq t) * exp (2 * K * (sq b - sq t)) +
        K * sq t * bar K m1 m2 c0 b t)) t := fun t => by
    have hs := (sq_pos t).ne'
    have d0 := (hasDerivAt_sq t).const_sub (sq b)
    have d1 := ((d0.const_mul (2 * m1)).const_add c0).fun_add
      ((((hasDerivAt_sq t).fun_inv hs).sub_const (sq b)⁻¹).const_mul (2 * m2))
    refine (d1.fun_mul (d0.const_mul (2 * K)).exp).congr_deriv ?_
    unfold bar; field_simp; ring
  intro t ht
  refine (back_fence (f' := f') hc hder (by rwa [bar_self]) (fun s hs hfs => ?_) t ht).trans_le
    (bar_le hK h1 h2 hc0 ht)
  obtain ⟨g1, g2⟩ := h s hs (hfs.trans (bar_le hK h1 h2 hc0 hs))
  refine ⟨g1, g2.trans ?_⟩
  have := sq_pos s
  have e1 : 1 ≤ exp (2 * K * (sq b - sq s)) :=
    one_le_exp (mul_nonneg (by positivity) (sub_nonneg.2 (sq_mono hs.2)))
  have e2 : 0 ≤ m1 * sq s + m2 / sq s := by positivity
  have e3 : K * sq s * ‖f s‖ ≤ K * sq s * bar K m1 m2 c0 b s := by gcongr
  nlinarith

end
end WaveMapProof.Bwd
end

end
