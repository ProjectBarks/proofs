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

public import ThinPart.OrbitGeom.GlobalVol

@[expose] public section

set_option linter.all false

/-!
# Comparison of pulled-back norms without self-duality

Let `N u = ‖L u‖` be the norm on `ℂ^n` induced by an injective linear map `L : ℂ^n → ℂ^m`, and
let `g` be an invertible matrix preserving a nonzero bilinear form. If the members of a family
with nonzero discriminant have norm at most `exp t` both for `N` and for `N ∘ g`, then
`N (g u) ≤ exp (logConst n 1 + logSlope n * t + log⁺ |disc|⁻¹) N u`. The constant does not depend
on `L` or on the form.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace OrbitGeom

open Finset Matrix Module Real
open scoped ENNReal

/-- The absolute value of `ℂ`. -/
noncomputable abbrev cAbs : AbsoluteValue ℂ ℝ := NormedField.toAbsoluteValue ℂ

theorem cAbs_apply (z : ℂ) : cAbs z = ‖z‖ := rfl

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- The norm induced by an injective linear map into `ℂ^m` with the sup norm. -/
noncomputable def indGauge (L : (n → ℂ) →ₗ[ℂ] (m → ℂ)) (hL : Function.Injective L) :
    Gauge cAbs (n → ℂ) := (Gauge.ofNorm ℂ (m → ℂ)).comap L hL

theorem indGauge_apply (L : (n → ℂ) →ₗ[ℂ] (m → ℂ)) (hL : Function.Injective L) (u : n → ℂ) :
    indGauge L hL u = ‖L u‖ := rfl

/-- A norming functional for an induced norm. -/
theorem exists_norming (L : (n → ℂ) →ₗ[ℂ] (m → ℂ)) (v : n → ℂ) :
    ∃ φ : (n → ℂ) →ₗ[ℂ] ℂ, ‖φ v‖ = ‖L v‖ ∧ ∀ u, ‖φ u‖ ≤ ‖L u‖ := by
  rcases isEmpty_or_nonempty m with h | h
  · exact ⟨0, by simp [Subsingleton.elim (L v) 0], fun u => by simp⟩
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun j => ‖L v j‖) univ_nonempty
  refine ⟨LinearMap.proj j ∘ₗ L, le_antisymm (norm_le_pi_norm _ j) ?_,
    fun u => norm_le_pi_norm _ j⟩
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => hj i (mem_univ i)

variable {b : n × n → Matrix n n ℂ}

theorem norm_trace_le_of_gauge (N : Gauge cAbs (n → ℂ)) {T : Matrix n n ℂ} {M : ℝ}
    (hT : ∀ u, N (T *ᵥ u) ≤ M * N u) : ‖T.trace‖ ≤ Fintype.card n * M :=
  abs_trace_le N hT (IsAlgClosed.splits _)

theorem card_le_four_pow : (Fintype.card n : ℝ) ≤ (4 * (1 : ℝ) ^ 2) ^ Fintype.card n := by
  have : Fintype.card n ≤ 4 ^ Fintype.card n :=
    (Nat.lt_pow_self (by norm_num : 1 < 4)).le
  simpa using (Nat.cast_le (α := ℝ)).2 this

/-- The comparison loss over `ℂ` is at most the exponential bound with `K = 1`. -/
theorem loss_le_exp (N : Gauge cAbs (n → ℂ)) (hb : disc b ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    (h : Bdd b N (exp t)) :
    cond cAbs b * (exp t * exp t) ≤
      exp (logConst n 1 + logSlope n * t + max (-log ‖disc b‖) 0) := by
  have hgr : ∀ i j, cAbs (gram b i j) ≤ trBound n 1 t := fun i j => by
    refine (norm_trace_le_of_gauge N fun u => ?_).trans
      (mul_le_mul_of_nonneg_right card_le_four_pow (by positivity))
    rw [← mulVec_mulVec, mul_assoc]
    exact (h i _).trans (mul_le_mul_of_nonneg_left (h j u) (exp_pos t).le)
  have hd : 0 < ‖disc b‖ := norm_pos_iff.2 hb
  have hcond := cond_le cAbs (one_le_trBound le_rfl ht) hgr
  rw [detBound_trBound le_rfl, cAbs_apply] at hcond
  have hinv : ‖disc b‖⁻¹ ≤ exp (max (-log ‖disc b‖) 0) := by
    rw [← exp_log (inv_pos.2 hd), log_inv]; exact exp_le_exp.2 (le_max_left _ _)
  have e : exp (logConst n 1 + logSlope n * t + max (-log ‖disc b‖) 0) =
      ((dim2 n : ℝ) + 1) ^ 2 * exp (log (dim2 n).factorial +
      dim2 n * (Fintype.card n * log (4 * (1 : ℝ) ^ 2)) + 2 * dim2 n * t) *
        exp (max (-log ‖disc b‖) 0) * (exp t * exp t) := by
    rw [show logConst n 1 + logSlope n * t + max (-log ‖disc b‖) 0 =
      ((2 : ℕ) * log ((dim2 n : ℝ) + 1)) +
        (log (dim2 n).factorial + dim2 n * (Fintype.card n * log (4 * (1 : ℝ) ^ 2)) +
          2 * dim2 n * t) + max (-log ‖disc b‖) 0 + (t + t) by
        unfold logConst logSlope; push_cast; rw [log_one]; ring]
    simp only [exp_add, exp_nat_mul, exp_log (show (0 : ℝ) < dim2 n + 1 by positivity)]
  rw [e]
  gcongr
  refine hcond.trans ?_
  rw [div_eq_mul_inv]
  gcongr
  exact_mod_cast Nat.le_succ _

/-- Comparison of two induced norms up to scaling. -/
theorem ind_ratio_le (hb : disc b ≠ 0) {M : ℝ} (hM : 0 ≤ M)
    {L L' : (n → ℂ) →ₗ[ℂ] (m → ℂ)} (hL : Function.Injective L)
    (h : ∀ i u, ‖L (b i *ᵥ u)‖ ≤ M * ‖L u‖) (h' : ∀ i u, ‖L' (b i *ᵥ u)‖ ≤ M * ‖L' u‖)
    (u v : n → ℂ) : ‖L' v‖ * ‖L u‖ ≤ cond cAbs b * (M * M) * (‖L' u‖ * ‖L v‖) := by
  obtain ⟨φ, hφ, hle⟩ := exists_norming L' v
  have := rankOne_le hb (indGauge L hL) h φ u v (P := M * ‖L' u‖) fun j => (hle _).trans (h' j u)
  simp only [cAbs_apply, hφ, indGauge_apply] at this
  linarith

theorem norm_form_le (B : Matrix n n ℂ) (u v : n → ℂ) :
    ‖u ⬝ᵥ B *ᵥ v‖ ≤ (∑ i, ∑ j, ‖B i j‖) * ‖u‖ * ‖v‖ := by
  rw [sum_mul, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [sum_mul, sum_mul, mulVec, dotProduct, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul]
  calc ‖u i‖ * (‖B i j‖ * ‖v j‖) ≤ ‖u‖ * (‖B i j‖ * ‖v‖) := by
        gcongr <;> exact norm_le_pi_norm _ _
    _ = _ := by ring

/-- Every induced norm dominates a multiple of the sup norm. -/
theorem exists_norm_le_ind {L : (n → ℂ) →ₗ[ℂ] (m → ℂ)} (hL : Function.Injective L) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ u, ‖u‖ ≤ S * ‖L u‖ := by
  obtain ⟨R, hR⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hL)
  refine ⟨‖R.toContinuousLinearMap‖, norm_nonneg _, fun u => ?_⟩
  have := R.toContinuousLinearMap.le_opNorm (L u)
  rwa [show R.toContinuousLinearMap (L u) = u from LinearMap.congr_fun hR u] at this

theorem form_pow_invariant {B g : Matrix n n ℂ} (hg : gᵀ * B * g = B) (k : ℕ) (u v : n → ℂ) :
    (g ^ k *ᵥ u) ⬝ᵥ B *ᵥ (g ^ k *ᵥ v) = u ⬝ᵥ B *ᵥ v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih, pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ B g,
      ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, hg]

/-- A matrix preserving a nonzero bilinear form does not contract every vector. -/
theorem one_le_of_preserves {L : (n → ℂ) →ₗ[ℂ] (m → ℂ)} (hL : Function.Injective L)
    {B : Matrix n n ℂ} (hB : B ≠ 0) {g : Matrix n n ℂ} (hg : gᵀ * B * g = B) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ u, ‖L (g *ᵥ u)‖ ≤ r * ‖L u‖) : 1 ≤ r := by
  by_contra! hlt
  obtain ⟨i, j, hij⟩ : ∃ i j, B i j ≠ 0 := by
    by_contra! h; exact hB (Matrix.ext h)
  obtain ⟨S, hS0, hS⟩ := exists_norm_le_ind hL
  have hpow : ∀ (k : ℕ) u, ‖L (g ^ k *ᵥ u)‖ ≤ r ^ k * ‖L u‖ := fun k u => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, pow_succ', mul_assoc]
      exact (h _).trans (mul_le_mul_of_nonneg_left ih hr)
  set u : n → ℂ := Pi.single i 1
  set v : n → ℂ := Pi.single j 1
  set β := ∑ i, ∑ j, ‖B i j‖
  have hβ : 0 ≤ β := by positivity
  have key : ∀ k : ℕ, ‖B i j‖ ≤ β * (S * ‖L u‖) * (S * ‖L v‖) * (r * r) ^ k := fun k => by
    have e : u ⬝ᵥ B *ᵥ v = B i j := by simp [u, v]
    rw [← e, ← form_pow_invariant hg k]
    refine (norm_form_le B _ _).trans ?_
    calc β * ‖g ^ k *ᵥ u‖ * ‖g ^ k *ᵥ v‖ ≤ β * (S * (r ^ k * ‖L u‖)) * (S * (r ^ k * ‖L v‖)) := by
          gcongr <;> exact (hS _).trans (mul_le_mul_of_nonneg_left (hpow k _) hS0)
      _ = _ := by rw [mul_pow]; ring
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hr hr)
    (by nlinarith : r * r < 1)).const_mul (β * (S * ‖L u‖) * (S * ‖L v‖))
  rw [mul_zero] at ht
  exact hij (norm_le_zero_iff.1 (ge_of_tendsto' ht key))

/-- **Pinned comparison.** If `g` preserves a nonzero bilinear form and the family `b` is
bounded by `exp t` for the norm `‖L ·‖` and for its pullback by `g`, then `g` is bounded. -/
theorem ind_le_exp (hb : disc b ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    {L : (n → ℂ) →ₗ[ℂ] (m → ℂ)} (hL : Function.Injective L)
    {B g g' : Matrix n n ℂ} (hB : B ≠ 0) (hg : gᵀ * B * g = B) (hg' : g * g' = 1)
    (h : ∀ i u, ‖L (b i *ᵥ u)‖ ≤ exp t * ‖L u‖)
    (h' : ∀ i u, ‖L (g *ᵥ (b i *ᵥ u))‖ ≤ exp t * ‖L (g *ᵥ u)‖) (u : n → ℂ) :
    ‖L (g *ᵥ u)‖ ≤ exp (logConst n 1 + logSlope n * t + max (-log ‖disc b‖) 0) * ‖L u‖ := by
  set Q := cond cAbs b * (exp t * exp t) with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg (cond_nonneg _ _) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (loss_le_exp (indGauge L hL) hb ht h)
    (norm_nonneg _))
  rw [← hQ]
  by_cases hu : ‖L (g *ᵥ u)‖ = 0
  · rw [hu]; positivity
  have hpos : 0 < ‖L (g *ᵥ u)‖ := (norm_nonneg _).lt_of_ne' hu
  have hinv : g'ᵀ * B * g' = B := by
    conv_lhs => rw [← hg]
    rw [show g'ᵀ * (gᵀ * B * g) * g' = (g * g')ᵀ * B * (g * g') by
      simp only [transpose_mul, Matrix.mul_assoc], hg']
    simp
  have := one_le_of_preserves hL hB hinv (r := Q * ‖L u‖ / ‖L (g *ᵥ u)‖) (by positivity)
    fun w => by
      have := ind_ratio_le hb (exp_pos t).le hL (L' := L ∘ₗ toLin' g) h h' (g' *ᵥ w) u
      simp only [LinearMap.comp_apply, toLin'_apply, mulVec_mulVec (M := g), hg', one_mulVec,
        ← hQ] at this
      rw [div_mul_eq_mul_div, le_div_iff₀' hpos]
      linarith
  rwa [le_div_iff₀ hpos, one_mul] at this

/-! ### The global bound for pinned norms -/

section Global

open GapTheory

variable {F Γ X ι : Type*} [Field F] [NumberField F] [Group Γ] [Group X] [PDist X]
  [MulAction Γ X] [Fintype ι]

/-- A group `X` with a left-invariant distance, on which `Γ` acts through `j`. At each place
`e i`, `X` acts on `ℂ^n` through `τ i`, preserving a nonzero form `B i`, compatibly with `ρ`.
The norm at the point `x` is `u ↦ ‖L i (τ i x⁻¹ u)‖`. -/
structure PinSpace (ρ : Γ →* Matrix n n F) (j : Γ →* X) (e : ι → F →+* ℂ) (m : Type*)
    [Fintype m] (vol : Set X → ℝ≥0∞) (c s : ℝ) where
  τ : ι → X →* Matrix n n ℂ
  L : ι → (n → ℂ) →ₗ[ℂ] (m → ℂ)
  inj : ∀ i, Function.Injective (L i)
  B : ι → Matrix n n ℂ
  B_ne : ∀ i, B i ≠ 0
  pres : ∀ i x, (τ i x)ᵀ * B i * τ i x = B i
  compat : ∀ i g, τ i (j g) = (ρ g).map (e i)
  smul_eq : ∀ (g : Γ) (x : X), g • x = j g * x
  w : (F →+* ℂ) → ℝ
  one_le : 1 ≤ c
  w_nonneg : ∀ σ, 0 ≤ w σ
  sum_w_le : ∑ σ, w σ ≤ s
  integral : ∀ g, IsIntegral ℤ (ρ g).trace
  iso : ∀ (g x y : X), dst (g * x) (g * y) = dst x y
  tr_le : ∀ (x : X) (g : Γ) (σ : F →+* ℂ), ‖σ (ρ g).trace‖ ≤ exp (c + w σ * dst x (g • x))
  op_le : ∀ i (x y : X) u, ‖L i (τ i (x⁻¹ * y) *ᵥ u)‖ ≤ exp (dst x y) * ‖L i u‖
  dst_le : ∀ (x y : X) (t : ι → ℝ), (∀ i, 0 ≤ t i) →
    (∀ i u, ‖L i (τ i (x⁻¹ * y) *ᵥ u)‖ ≤ exp (t i) * ‖L i u‖) →
    (∀ i u, ‖L i (τ i (y⁻¹ * x) *ᵥ u)‖ ≤ exp (t i) * ‖L i u‖) → dst x y ≤ c * (∑ i, t i + 1)
  vol_le : ∀ (x : X) (r : ℝ), 0 ≤ r → vol {y | dst x y ≤ r} ≤ ENNReal.ofReal (exp (c * (r + 1)))
  link : ∀ Δ : F, Δ ≠ 0 →
    ∑ i, max (-log ‖e i Δ‖) 0 ≤ ∑ σ : F →+* ℂ, max (-log ‖σ Δ‖) 0

namespace PinSpace

variable {ρ : Γ →* Matrix n n F} {j : Γ →* X} {e : ι → F →+* ℂ} {vol : Set X → ℝ≥0∞} {c s : ℝ}
  (G : PinSpace ρ j e m vol c s)

theorem τ_mul_inv (i : ι) (x : X) : G.τ i x * G.τ i x⁻¹ = 1 := by rw [← map_mul]; simp

theorem τ_inv_mul (i : ι) (x : X) : G.τ i x⁻¹ * G.τ i x = 1 := by rw [← map_mul]; simp

theorem bdd (i : ι) {x : X} {g : Γ} {r : ℝ} (hr : dst x (g • x) ≤ r) (u : n → ℂ) :
    ‖G.L i (G.τ i x⁻¹ *ᵥ ((ρ g).map (e i) *ᵥ u))‖ ≤ exp r * ‖G.L i (G.τ i x⁻¹ *ᵥ u)‖ := by
  have := G.op_le i x (g • x) (G.τ i x⁻¹ *ᵥ u)
  rw [G.smul_eq, mulVec_mulVec, ← map_mul, show x⁻¹ * (j g * x) * x⁻¹ = x⁻¹ * j g by group, map_mul, G.compat,
    ← mulVec_mulVec] at this
  rw [G.smul_eq] at hr
  exact this.trans (by gcongr)

include G in
theorem loss_nonneg (g : Fam n Γ) {R : ℝ} (hR : 0 ≤ R) (i : ι) :
    0 ≤ famLoss ρ e 1 c g R i := by
  have := zero_le_one.trans G.one_le
  have := logConst_nonneg (n := n) le_rfl
  have := logSlope_nonneg (n := n)
  unfold famLoss; positivity

include G in
theorem le_of_mem {R : ℝ} (hR : 0 ≤ R) {g : Fam n Γ} {x y : X} (hx : x ∈ famMoved ρ g R)
    (hy : y ∈ famMoved ρ g R) (i : ι) (u : n → ℂ) :
    ‖G.L i (G.τ i (x⁻¹ * y) *ᵥ u)‖ ≤ exp (famLoss ρ e 1 c g R i) * ‖G.L i u‖ := by
  have hc := G.one_le
  let L' : (n → ℂ) →ₗ[ℂ] (m → ℂ) := G.L i ∘ₗ toLin' (G.τ i y⁻¹)
  have hL' : Function.Injective L' := (G.inj i).comp fun a b h => by
    have := congrArg (G.τ i y *ᵥ ·) h
    simpa [mulVec_mulVec, G.τ_mul_inv] using this
  have h := ind_le_exp (b := fun k => (ρ (g k)).map (e i)) (by rw [disc_map]; simpa using hx.1)
    (t := dim2 n * R) (by positivity) hL' (G.B_ne i) (G.pres i (y * x⁻¹)) (G.τ_mul_inv i _)
    (fun k u => G.bdd i (hy.2 k) u)
    (fun k u => by
      simpa only [L', LinearMap.comp_apply, toLin'_apply, mulVec_mulVec _ (G.τ i y⁻¹),
        ← map_mul, inv_mul_cancel_left] using G.bdd i (hx.2 k) u) (G.τ i y *ᵥ u)
  simp only [L', LinearMap.comp_apply, toLin'_apply, mulVec_mulVec, ← map_mul,
    show y⁻¹ * (y * x⁻¹ * y) = x⁻¹ * y by group, inv_mul_cancel, map_one, one_mulVec,
    disc_map] at h
  refine h.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (norm_nonneg _))
  have := logSlope_nonneg (n := n)
  unfold famLoss
  have := mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (show 0 ≤ (dim2 n : ℝ) * R by positivity) hc) this
  linarith

/-- The abstract form of `G`. -/
def toCore : CoreSpace ρ e vol 1 c s where
  w := G.w
  one_le := le_rfl
  c_nonneg := zero_le_one.trans G.one_le
  w_nonneg := G.w_nonneg
  sum_w_le := G.sum_w_le
  integral := G.integral
  iso g x y := by rw [G.smul_eq, G.smul_eq, G.iso]
  tr_le := G.tr_le
  near g R hR x y hx hy := G.dst_le x y _ (G.loss_nonneg g hR) (G.le_of_mem hR hx hy)
    (G.le_of_mem hR hy hx)
  vol_le := G.vol_le
  link := G.link

end PinSpace

end Global

end OrbitGeom
