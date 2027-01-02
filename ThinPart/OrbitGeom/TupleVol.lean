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

public import ThinPart.OrbitGeom.Span
public import ThinPart.GapTheory.Envelope

@[expose] public section

set_option linter.all false

/-!
# Points moved little by an irreducible tuple

Let `S` be a subset of a group `Γ` whose image in `Matrix n n F` generates the full matrix
algebra. Products of at most `|n|²` elements of `S` contain a family `g` with nonzero
discriminant. On a space `X` whose points carry self-dual gauges, with displacement controlling
operator norms and closeness of gauges controlling distance, the set of points moved by at most
`R` by every element of `S` has diameter `O(R + log⁺ |disc|⁻¹ + 1)` and exponentially bounded
volume.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace OrbitGeom

open Finset Matrix Module Real
open scoped Pointwise ENNReal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The number of matrices in a basis of `Matrix n n`. -/
abbrev dim2 (n : Type*) [Fintype n] : ℕ := Fintype.card (n × n)

/-- A generating set contains, among products of length `|n|²`, a family with nonzero
discriminant. -/
theorem exists_family {F Γ : Type*} [Field F] [Group Γ] (ρ : Γ →* Matrix n n F) {S : Set Γ}
    (h1 : (1 : Γ) ∈ S) (hS : GapTheory.env F ρ S = ⊤) :
    ∃ g : n × n → Γ, (∀ i, g i ∈ S ^ dim2 n) ∧ disc (fun i => ρ (g i)) ≠ 0 := by
  have hdim : finrank F (GapTheory.envTop F ρ) ≤ dim2 n :=
    (Submodule.finrank_le _).trans (by simp [finrank_matrix])
  rw [GapTheory.env_eq_span_pow h1 hdim] at hS
  obtain ⟨b, hb, hd⟩ := exists_disc_ne_zero hS
  choose g hg hgb using hb
  exact ⟨g, hg, by simpa only [hgb] using hd⟩

/-! ### The bound in exponential form -/

variable (n) in
/-- The additive constant in the logarithmic comparison. -/
noncomputable def logConst (K : ℝ) : ℝ :=
  2 * log K + 2 * log (dim2 n + 1) + log (dim2 n).factorial +
    dim2 n * (Fintype.card n * log (4 * K ^ 2))

/-- The slope in the logarithmic comparison. -/
def logSlope (n : Type*) [Fintype n] : ℝ := 2 + 2 * dim2 n

theorem logConst_nonneg {K : ℝ} (hK : 1 ≤ K) : 0 ≤ logConst n K := by
  have := log_nonneg hK
  have : 0 ≤ log ((dim2 n : ℝ) + 1) := log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have : 0 ≤ log ((dim2 n).factorial : ℝ) := log_nonneg (by exact_mod_cast Nat.factorial_pos _)
  have : 0 ≤ log (4 * K ^ 2) := log_nonneg (by nlinarith)
  unfold logConst; positivity

theorem logSlope_nonneg : 0 ≤ logSlope n := by unfold logSlope; positivity

section Exp

variable {E : Type*} [Field E] {A : AbsoluteValue E ℝ} {b : n × n → Matrix n n E}
  {B : (n → E) →ₗ[E] (n → E) →ₗ[E] E} {N N' : Gauge A (n → E)} {K t : ℝ}

/-- Upper bound for the trace of a product of two members. -/
noncomputable def trBound (n : Type*) [Fintype n] (K t : ℝ) : ℝ :=
  (4 * K ^ 2) ^ Fintype.card n * (exp t * exp t)

theorem one_le_trBound (hK : 1 ≤ K) (ht : 0 ≤ t) : 1 ≤ trBound n K t := by
  have : 1 ≤ exp t := one_le_exp ht
  have : 1 ≤ (4 * K ^ 2) ^ Fintype.card n := one_le_pow₀ (by nlinarith)
  unfold trBound
  exact one_le_mul_of_one_le_of_one_le ‹_› (one_le_mul_of_one_le_of_one_le ‹_› ‹_›)

theorem detBound_trBound (hK : 1 ≤ K) (t : ℝ) :
    detBound n (trBound n K t) = exp (log (dim2 n).factorial +
      dim2 n * (Fintype.card n * log (4 * K ^ 2)) + 2 * dim2 n * t) := by
  have hK0 : 0 < 4 * K ^ 2 := by positivity
  have hf : (0 : ℝ) < (dim2 n).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [exp_add, exp_add, exp_log hf, exp_nat_mul, exp_nat_mul, exp_log hK0,
    show 2 * (dim2 n : ℝ) * t = dim2 n * (t + t) by ring, exp_nat_mul, exp_add, detBound,
    trBound, mul_pow, mul_assoc]

theorem Bdd.abs_gram_le_trBound (s : SelfDual B N K) (h : Bdd b N (exp t)) (i j : n × n) :
    A (gram b i j) ≤ trBound n K t :=
  h.abs_gram_le s (exp_pos t).le i j

/-- The discriminant is at most `exp (logConst + logSlope t)`. -/
theorem log_disc_le (hb : disc b ≠ 0) (ht : 0 ≤ t) (s : SelfDual B N K)
    (h : Bdd b N (exp t)) : log (A (disc b)) ≤ logConst n K + logSlope n * t := by
  rw [log_le_iff_le_exp (A.pos hb)]
  refine (abs_disc_le A (h.abs_gram_le_trBound s)).trans ?_
  rw [detBound_trBound s.one_le, exp_le_exp]
  have := log_nonneg s.one_le
  have : 0 ≤ log ((dim2 n : ℝ) + 1) := log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  unfold logConst logSlope; nlinarith

theorem cmpLoss_le_exp (hb : disc b ≠ 0) (ht : 0 ≤ t) (s : SelfDual B N K)
    (h : Bdd b N (exp t)) :
    cmpLoss A b K (exp t) ≤
      exp (logConst n K + logSlope n * t + max (-log (A (disc b))) 0) := by
  have hK := s.one_le
  have hK0 : 0 < K := by linarith
  have hc := logConst_nonneg (n := n) hK
  have hsl := logSlope_nonneg (n := n)
  have hm : 0 ≤ max (-log (A (disc b))) 0 := le_max_right _ _
  refine max_le (one_le_exp (by positivity)) ?_
  have hd := A.pos hb
  have hcond := cond_le A (one_le_trBound hK ht) (h.abs_gram_le_trBound s)
  rw [detBound_trBound hK] at hcond
  have hinv : (A (disc b))⁻¹ ≤ exp (max (-log (A (disc b))) 0) := by
    rw [← exp_log (inv_pos.2 hd), log_inv]; exact exp_le_exp.2 (le_max_left _ _)
  have hD : 0 ≤ detBound n (trBound n K t) := by rw [detBound_trBound hK]; positivity
  rw [detBound_trBound hK] at hD
  have e : exp (logConst n K + logSlope n * t + max (-log (A (disc b))) 0) =
      K ^ 2 * exp t ^ 2 * (((dim2 n : ℝ) + 1) ^ 2 * exp (log (dim2 n).factorial +
      dim2 n * (Fintype.card n * log (4 * K ^ 2)) + 2 * dim2 n * t) *
        exp (max (-log (A (disc b))) 0)) := by
    rw [show logConst n K + logSlope n * t + max (-log (A (disc b))) 0 =
      ((2 : ℕ) * log K) + (2 : ℕ) * t + (((2 : ℕ) * log ((dim2 n : ℝ) + 1)) +
        (log (dim2 n).factorial + dim2 n * (Fintype.card n * log (4 * K ^ 2)) +
          2 * dim2 n * t) + max (-log (A (disc b))) 0) by
        unfold logConst logSlope; push_cast; ring]
    simp only [exp_add, exp_nat_mul, exp_log hK0,
      exp_log (show (0 : ℝ) < dim2 n + 1 by positivity)]
  rw [e]
  gcongr
  refine hcond.trans ?_
  rw [div_eq_mul_inv]
  gcongr
  exact_mod_cast Nat.le_succ _

end Exp

theorem gauge_le_exp {E : Type*} [Field E] {A : AbsoluteValue E ℝ} {b : n × n → Matrix n n E}
    {B : (n → E) →ₗ[E] (n → E) →ₗ[E] E} {N N' : Gauge A (n → E)} {K t : ℝ}
    (hb : disc b ≠ 0) (ht : 0 ≤ t) (h : Bdd b N (exp t)) (h' : Bdd b N' (exp t))
    (s : SelfDual B N K) (s' : SelfDual B N' K) (u : n → E) :
    N u ≤ exp (logConst n K + logSlope n * t + max (-log (A (disc b))) 0) * N' u :=
  (gauge_le_of_bdd hb (exp_pos t).le h h' s s' u).trans
    (mul_le_mul_of_nonneg_right (cmpLoss_le_exp hb ht s h) (N'.nonneg u))

/-! ### Spaces of gauges -/

/-- A space `X` with a distance `dst`, each point carrying a self-dual gauge, on which `Γ` acts
through the matrices `ρ`. Displacement `r` bounds operator norms by `exp (c r)`, gauges within
a factor `exp t` come from points at distance at most `c (t + 1)`, and balls of radius `r` have
volume at most `exp (c (r + 1))`. -/
structure GaugeSpace {E Γ X : Type*} [Field E] [Group Γ] [MulAction Γ X]
    (A : AbsoluteValue E ℝ) (B : (n → E) →ₗ[E] (n → E) →ₗ[E] E) (ρ : Γ →* Matrix n n E)
    (dst : X → X → ℝ) (vol : Set X → ℝ≥0∞) (K c : ℝ) where
  N : X → Gauge A (n → E)
  c_nonneg : 0 ≤ c
  selfDual : ∀ x, SelfDual B (N x) K
  op_le : ∀ x g u, N x (ρ g *ᵥ u) ≤ exp (c * dst x (g • x)) * N x u
  dst_le : ∀ x y (t : ℝ), 0 ≤ t → (∀ u, N x u ≤ exp t * N y u) → (∀ u, N y u ≤ exp t * N x u) →
    dst x y ≤ c * (t + 1)
  vol_le : ∀ x (r : ℝ), 0 ≤ r → vol {y | dst x y ≤ r} ≤ ENNReal.ofReal (exp (c * (r + 1)))

/-- Displacement under a product of `k` elements. -/
theorem dst_pow_le {Γ X : Type*} [Group Γ] [MulAction Γ X] {dst : X → X → ℝ}
    (hself : ∀ x, dst x x = 0) (htri : ∀ x y z, dst x z ≤ dst x y + dst y z)
    (hiso : ∀ (g : Γ) x y, dst (g • x) (g • y) = dst x y) {S : Set Γ} {x : X} {R : ℝ}
    (hS : ∀ g ∈ S, dst x (g • x) ≤ R) (k : ℕ) : ∀ g ∈ S ^ k, dst x (g • x) ≤ k * R := by
  induction k with
  | zero => intro g hg; rw [pow_zero, Set.mem_one] at hg; simp [hg, hself]
  | succ k ih =>
    intro g hg
    rw [pow_succ] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := hg
    have := htri x (a • x) ((a * b) • x)
    rw [mul_smul, hiso] at this
    rw [mul_smul]; push_cast
    linarith [ih a ha, hS b hb]

variable (n) in
/-- The constant in the volume bound. -/
noncomputable def volConst (K c : ℝ) : ℝ :=
  c * (c * (logConst n K + logSlope n * (c * dim2 n) + 2) + 1)

namespace GaugeSpace

variable {E Γ X : Type*} [Field E] [Group Γ] [MulAction Γ X] {A : AbsoluteValue E ℝ}
  {B : (n → E) →ₗ[E] (n → E) →ₗ[E] E} {ρ : Γ →* Matrix n n E} {dst : X → X → ℝ}
  {vol : Set X → ℝ≥0∞} {K c : ℝ} (G : GaugeSpace A B ρ dst vol K c) {g : n × n → Γ}

/-- Points moved by at most `R` by every member of the family `g`. -/
def moved (dst : X → X → ℝ) (g : n × n → Γ) (R : ℝ) : Set X := {x | ∀ i, dst x (g i • x) ≤ R}

theorem bdd {R : ℝ} {x : X} (hx : x ∈ moved dst g R) :
    Bdd (fun i => ρ (g i)) (G.N x) (exp (c * R)) := fun i u =>
  (G.op_le x (g i) u).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.2 (mul_le_mul_of_nonneg_left (hx i) G.c_nonneg)) ((G.N x).nonneg u))

/-- The radius of the set of points moved little by the family. -/
noncomputable def radius (A : AbsoluteValue E ℝ) (ρ : Γ →* Matrix n n E) (K c : ℝ)
    (g : n × n → Γ) (R : ℝ) : ℝ :=
  c * (logConst n K + logSlope n * (c * R) + max (-log (A (disc fun i => ρ (g i)))) 0 + 1)

include G in
theorem radius_nonneg (x : X) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ radius A ρ K c g R := by
  have := G.c_nonneg
  have := logConst_nonneg (n := n) (G.selfDual x).one_le
  have := logSlope_nonneg (n := n)
  unfold radius; positivity

include G in
/-- Any two points moved little by the family are close. -/
theorem dst_le_radius (hg : disc (fun i => ρ (g i)) ≠ 0) {R : ℝ} (hR : 0 ≤ R) {x y : X}
    (hx : x ∈ moved dst g R) (hy : y ∈ moved dst g R) : dst x y ≤ radius A ρ K c g R := by
  have ht := mul_nonneg G.c_nonneg hR
  have := logConst_nonneg (n := n) (G.selfDual x).one_le
  have := logSlope_nonneg (n := n)
  exact G.dst_le x y _ (by positivity)
    (gauge_le_exp hg ht (G.bdd hx) (G.bdd hy) (G.selfDual x) (G.selfDual y))
    (gauge_le_exp hg ht (G.bdd hy) (G.bdd hx) (G.selfDual y) (G.selfDual x))

include G in
/-- The volume of the set of points moved little by the family. -/
theorem vol_moved_le (hmono : Monotone vol) (h0 : vol ∅ = 0)
    (hg : disc (fun i => ρ (g i)) ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    vol (moved dst g R) ≤ ENNReal.ofReal (exp (c * (radius A ρ K c g R + 1))) := by
  rcases (moved dst g R).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h, h0]; exact zero_le
  exact (hmono fun y hy => G.dst_le_radius hg hR hx hy).trans
    (G.vol_le x _ (G.radius_nonneg x hR))

include G in
/-- **Volume bound for a tuple.** If every element of `S` moves `x` by at most `R` and the
family `g` consists of products of `|n|²` elements of `S`, the set of such `x` has volume at
most `exp (volConst n K c * (R + log⁺ |disc|⁻¹ + 1))`. -/
theorem vol_tuple_le (hmono : Monotone vol) (h0 : vol ∅ = 0) (hK : 1 ≤ K)
    (hself : ∀ x, dst x x = 0) (htri : ∀ x y z, dst x z ≤ dst x y + dst y z)
    (hiso : ∀ (g : Γ) x y, dst (g • x) (g • y) = dst x y) {S : Set Γ}
    (hgS : ∀ i, g i ∈ S ^ dim2 n) (hg : disc (fun i => ρ (g i)) ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    vol {x | ∀ a ∈ S, dst x (a • x) ≤ R} ≤ ENNReal.ofReal (exp (volConst n K c *
      (R + max (-log (A (disc fun i => ρ (g i)))) 0 + 1))) := by
  refine (hmono (a := {x | ∀ a ∈ S, dst x (a • x) ≤ R}) (b := moved dst g (dim2 n * R))
    fun x hx i => dst_pow_le hself htri hiso hx _ _ (hgS i)).trans
    ((G.vol_moved_le hmono h0 hg (by positivity)).trans ?_)
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
  have hc := G.c_nonneg
  have h1 := logConst_nonneg (n := n) hK
  have h2 := logSlope_nonneg (n := n)
  set ω := max (-log (A (disc fun i => ρ (g i)))) 0
  have hω : 0 ≤ ω := le_max_right _ _
  set a := logSlope n * (c * dim2 n) with ha
  have ha0 : 0 ≤ a := by positivity
  have : radius A ρ K c g (dim2 n * R) = c * (logConst n K + a * R + ω + 1) := by
    simp only [radius, ha, ω]; ring
  rw [this, volConst, ← ha]
  have hin : logConst n K + a * R + ω + 1 ≤ (logConst n K + a + 2) * (R + ω + 1) := by
    nlinarith [mul_nonneg h1 hR, mul_nonneg h1 hω, mul_nonneg ha0 hω]
  have := mul_le_mul_of_nonneg_left hin hc
  have : c * (logConst n K + a * R + ω + 1) + 1 ≤
      (c * (logConst n K + a + 2) + 1) * (R + ω + 1) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this hc]

end GaugeSpace

/-! ### Global control of the discriminant -/

theorem isIntegral_disc {F : Type*} [Field F] {b : n × n → Matrix n n F}
    (h : ∀ i j, IsIntegral ℤ (gram b i j)) : IsIntegral ℤ (disc b) := by
  let G : Matrix (n × n) (n × n) (integralClosure ℤ F) := Matrix.of fun i j => ⟨_, h i j⟩
  have : gram b = (algebraMap (integralClosure ℤ F) F).mapMatrix G := rfl
  rw [disc, this, ← RingHom.map_det]
  exact G.det.2

/-- For a nonzero algebraic integer `Δ` in a number field, if `log ‖σ Δ‖ ≤ f σ` at every
embedding, then both `log |N Δ|` and the sum of `log⁺ ‖σ Δ‖⁻¹` are at most `∑ f`. -/
theorem sum_negLog_le {F : Type*} [Field F] [NumberField F] {Δ : F} (hΔ : IsIntegral ℤ Δ)
    (h0 : Δ ≠ 0) (f : (F →+* ℂ) → ℝ) (hf0 : ∀ σ, 0 ≤ f σ) (hf : ∀ σ, log ‖σ Δ‖ ≤ f σ) :
    log ‖∏ σ : F →+* ℂ, σ Δ‖ ≤ ∑ σ, f σ ∧ ∑ σ : F →+* ℂ, max (-log ‖σ Δ‖) 0 ≤ ∑ σ, f σ := by
  have hne : ∀ σ ∈ (univ : Finset (F →+* ℂ)), ‖σ Δ‖ ≠ 0 := fun σ _ => by simpa using h0
  have hprod : ∏ σ : F →+* ℂ, σ Δ = algebraMap ℚ ℂ (Algebra.norm ℚ Δ) := by
    rw [Algebra.norm_eq_prod_embeddings ℚ ℂ Δ]
    exact Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) _ _ fun _ => rfl
  have hlog : log ‖∏ σ : F →+* ℂ, σ Δ‖ = ∑ σ : F →+* ℂ, log ‖σ Δ‖ := by
    rw [norm_prod, log_prod hne]
  have hpos : 0 ≤ ∑ σ : F →+* ℂ, log ‖σ Δ‖ := by
    rw [← hlog, hprod]
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm ℚ hΔ)
    have hz0 : z ≠ 0 := by
      rintro rfl; exact ((Algebra.norm_ne_zero_iff (R := ℚ)).2 h0) (by simpa using hz.symm)
    rw [← hz]
    refine log_nonneg ?_
    simp only [eq_intCast, map_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hz0
  refine ⟨hlog ▸ sum_le_sum fun σ _ => hf σ, ?_⟩
  have : ∑ σ : F →+* ℂ, max (-log ‖σ Δ‖) 0 ≤ ∑ σ : F →+* ℂ, (f σ - log ‖σ Δ‖) :=
    sum_le_sum fun σ _ => max_le (by linarith [hf0 σ]) (by linarith [hf σ])
  rw [sum_sub_distrib] at this
  linarith

end OrbitGeom
