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

public import Fried.Full.Base

/-! §8: the columns at one scale, their limit, and the torus of phases (Lemma 8.1). -/

@[expose] public section


set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Fried.Full.Span

open Finset Filter Topology ComplexConjugate

noncomputable section

variable (R : Roots)

/-! ### Roots -/

lemma iv_iv (θ : R.Θ) : R.iv (R.iv θ) = θ := R.inj (by rw [R.hiv, R.hiv, inv_inv])
lemma cj_cj (θ : R.Θ) : R.cj (R.cj θ) = θ := R.inj (by rw [R.hcj, R.hcj, Complex.conj_conj])

lemma norm_iv (θ : R.Θ) : ‖R.b (R.iv θ)‖ = ‖R.b θ‖⁻¹ := by rw [R.hiv, norm_inv]
lemma norm_cj (θ : R.Θ) : ‖R.b (R.cj θ)‖ = ‖R.b θ‖ := by rw [R.hcj, Complex.norm_conj]

lemma norm_pos' (θ : R.Θ) : 0 < ‖R.b θ‖ := by
  have hμ : 0 < R.μ := by linarith [R.hμ]
  by_cases h : θ = R.o
  · rw [h, R.ho]; simpa [abs_of_pos hμ] using hμ
  by_cases h' : θ = R.iv R.o
  · rw [h', norm_iv, R.ho]; simpa [abs_of_pos hμ] using hμ
  exact (inv_pos.2 hμ).trans (R.inside θ h h').1

lemma b_ne (θ : R.Θ) : R.b θ ≠ 0 := norm_pos_iff.1 (norm_pos' R θ)

lemma iv_gt {θ : R.Θ} (h : 1 < ‖R.b θ‖) : ‖R.b (R.iv θ)‖ < 1 := by
  rw [norm_iv]; exact inv_lt_one_of_one_lt₀ h
lemma iv_lt {θ : R.Θ} (h : ‖R.b θ‖ < 1) : 1 < ‖R.b (R.iv θ)‖ := by
  rw [norm_iv]; exact (one_lt_inv₀ (norm_pos' R θ)).2 h
lemma iv_eq {θ : R.Θ} (h : ‖R.b θ‖ = 1) : ‖R.b (R.iv θ)‖ = 1 := by rw [norm_iv, h, inv_one]

/-! ### Columns -/

/-- `E_ij(z)`. -/
lemma gen_apply (q : Bool → R.E) (i j : Bool) (z : R.E) (side r : Bool) (θ : R.Θ) :
    R.gen q i j z ((side, r), θ) = if side then (if r = j then z (R.iv θ) * q i θ else 0)
      else (if r = i then z θ * q j θ else 0) := by
  cases side <;> simp only [Roots.gen, Roots.mk', Bool.false_eq_true, ite_true, ite_false] <;>
    split_ifs <;> rfl

/-- The coefficient of a column on the `X` side. -/
def cf (ω : R.E) (s : Fin (Fintype.card R.Θ)) (e : Bool) : R.E :=
  fun θ => R.coef ω (false, false, s, e) false θ

lemma cf_circle {ω : R.E} {θ : R.Θ} (h : ‖R.b θ‖ = 1) (s : Fin (Fintype.card R.Θ)) (e : Bool) :
    cf R ω s e θ = if e then ω θ * (R.b θ ^ (s : ℕ))⁻¹ else (ω θ * (R.b θ ^ (s : ℕ))⁻¹)⁻¹ := by
  cases e <;> simp [cf, Roots.coef, h]

lemma cf_gt {ω : R.E} {θ : R.Θ} (h : 1 < ‖R.b θ‖) (s : Fin (Fintype.card R.Θ)) (e : Bool) :
    cf R ω s e θ = if e then (R.b θ ^ (s : ℕ))⁻¹ else 0 := by
  cases e <;> simp [cf, Roots.coef, h, h.ne']

lemma cf_lt {ω : R.E} {θ : R.Θ} (h : ‖R.b θ‖ < 1) (s : Fin (Fintype.card R.Θ)) (e : Bool) :
    cf R ω s e θ = if e then 0 else R.b θ ^ (s : ℕ) := by
  cases e <;> simp [cf, Roots.coef, h.ne, h.not_gt]

lemma coef_true {ω : R.E} (hω : R.Phase ω) (τ : R.I) (θ : R.Θ) :
    R.coef ω τ true θ = cf R ω τ.2.2.1 τ.2.2.2 (R.iv θ) := by
  obtain ⟨i, j, s, e⟩ := τ
  rcases lt_trichotomy ‖R.b θ‖ 1 with h | h | h
  · rw [cf_gt R (iv_lt R h), R.hiv]
    cases e <;> simp [Roots.coef, h.ne, h.not_gt]
  · rw [cf_circle R (iv_eq R h)]
    have hc : R.iv θ = R.cj θ := R.inj (by rw [R.hiv, R.hcj, Complex.inv_eq_conj h])
    rw [hc, hω.1 θ, R.hcj, ← Complex.inv_eq_conj ((hω.2 θ).1 h), ← Complex.inv_eq_conj h]
    cases e <;> simp [Roots.coef, h, mul_comm]
  · rw [cf_lt R (iv_gt R h), R.hiv]
    cases e <;> simp [Roots.coef, h, h.ne']

lemma L_eq {ω : R.E} (hω : R.Phase ω) (q : Bool → R.E) (τ : R.I) :
    R.L q ω τ = R.gen q τ.1 τ.2.1 (cf R ω τ.2.2.1 τ.2.2.2) := by
  funext ⟨⟨side, r⟩, θ⟩
  rw [gen_apply]
  cases side
  · rfl
  · simp [Roots.L, Roots.mk', coef_true R hω]

lemma W_gen (q : Bool → R.E) (i j : Bool) (z : R.E) : R.W q (R.gen q i j z) := by
  funext θ
  cases i <;> cases j <;> simp [Roots.gen, Roots.mk', Roots.ι, Roots.X, Roots.Y, iv_iv] <;> ring

lemma sym_gen {q : Bool → R.E} (hq : R.SymQ q) (i j : Bool) {z : R.E} (hz : Sym R.cj z) :
    Sym R.σ (R.gen q i j z) := by
  rintro ⟨⟨side, r⟩, θ⟩
  have hc : R.iv (R.cj θ) = R.cj (R.iv θ) := R.inj (by simp [R.hiv, R.hcj])
  simp only [Roots.σ, gen_apply, hc, hz θ, hz (R.iv θ), hq i θ, hq j θ]
  split_ifs <;> simp

lemma sym_cf {ω : R.E} (hω : R.Phase ω) (s : Fin (Fintype.card R.Θ)) (e : Bool) :
    Sym R.cj (cf R ω s e) := fun θ => by
  rcases lt_trichotomy ‖R.b θ‖ 1 with h | h | h
  · rw [cf_lt R h, cf_lt R ((norm_cj R θ).trans_lt h), R.hcj]; cases e <;> simp
  · rw [cf_circle R h, cf_circle R ((norm_cj R θ).trans h), R.hcj, hω.1 θ]; cases e <;> simp
  · rw [cf_gt R h, cf_gt R (h.trans_eq (norm_cj R θ).symm), R.hcj]; cases e <;> simp

/-! ### Phases -/

lemma phase_circle {θ : R.Θ} (h : ‖R.b θ‖ = 1) (t : ℕ) : R.phase t θ = R.b θ ^ t := by
  simp [Roots.phase, h]

lemma phase_phase (t : ℕ) : R.Phase (R.phase t) := by
  refine ⟨fun θ => ?_, fun θ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · unfold Roots.phase; rw [norm_cj, R.hcj]; split_ifs <;> simp
  · rw [phase_circle R h, norm_pow, h, one_pow]
  · simp [Roots.phase, show ‖R.b θ‖ ≠ 1 from h]

lemma isCompact_phase : IsCompact {ω | R.Phase ω} := by
  refine (isCompact_closedBall (0 : R.E) 1).of_isClosed_subset ?_ fun ω hω => ?_
  · have h1 : IsClosed {ω : R.E | Sym R.cj ω} := by
      simp only [Sym, Set.ofPred_forall]
      exact isClosed_iInter fun θ => isClosed_eq (by fun_prop) (by fun_prop)
    have h2 : ∀ θ, IsClosed {ω : R.E | (R.onCircle θ → ‖ω θ‖ = 1) ∧ (¬ R.onCircle θ → ω θ = 1)} :=
      fun θ => by
        by_cases h : R.onCircle θ
        · simpa [h] using isClosed_eq (f := fun ω : R.E => ‖ω θ‖) (by fun_prop) continuous_const
        · simpa [h] using isClosed_eq (f := fun ω : R.E => ω θ) (g := fun _ => 1) (by fun_prop)
            continuous_const
    have h3 := isClosed_iInter h2
    convert h1.inter h3 using 1
    ext ω; simp [Roots.Phase]
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro θ
    by_cases h : R.onCircle θ
    · exact ((hω.2 θ).1 h).le
    · simp [(hω.2 θ).2 h]

/-! ### Lemma 8.1 -/

/-- The scaled coefficient at scale `t`. -/
def cft (t : ℕ) (s : Fin (Fintype.card R.Θ)) (e : Bool) : R.E :=
  fun θ => R.sc t θ * R.b θ ^ (if e then (t : ℤ) - (s : ℕ) else -((t : ℤ) - (s : ℕ)))

lemma sc_lt {θ : R.Θ} (h : ‖R.b θ‖ < 1) (t : ℕ) : R.sc t θ = R.b θ ^ t := by
  simp [Roots.sc, h.ne, h.not_gt]
lemma sc_eq {θ : R.Θ} (h : ‖R.b θ‖ = 1) (t : ℕ) : R.sc t θ = 1 := by simp [Roots.sc, h]
lemma sc_gt {θ : R.Θ} (h : 1 < ‖R.b θ‖) (t : ℕ) : R.sc t θ = (R.b θ ^ t)⁻¹ := by
  simp [Roots.sc, h.ne', h]

lemma sc_iv (t : ℕ) (θ : R.Θ) : R.sc t (R.iv θ) = R.sc t θ := by
  rcases lt_trichotomy ‖R.b θ‖ 1 with h | h | h
  · rw [sc_lt R h, sc_gt R (iv_lt R h), R.hiv, inv_pow, inv_inv]
  · rw [sc_eq R h, sc_eq R (iv_eq R h)]
  · rw [sc_gt R h, sc_lt R (iv_gt R h), R.hiv, inv_pow]

lemma Lt_eq (q : Bool → R.E) (t : ℕ) (τ : R.I) :
    R.Lt q t τ = R.gen q τ.1 τ.2.1 (cft R t τ.2.2.1 τ.2.2.2) := by
  funext ⟨⟨side, r⟩, θ⟩
  simp only [Roots.Lt, Roots.N, Roots.G, Roots.term, gen_apply, cft, Roots.pw, sc_iv]
  split_ifs <;> simp [mul_assoc]

/-- The larger of `|θ|` and `|θ|⁻¹`. -/
def sharp (θ : R.Θ) : ℝ := max ‖R.b θ‖ ‖R.b θ‖⁻¹

lemma one_lt_sharp {θ : R.Θ} (h : ‖R.b θ‖ ≠ 1) : 1 < sharp R θ := by
  rcases h.lt_or_gt with h | h
  · exact lt_max_of_lt_right ((one_lt_inv₀ (norm_pos' R θ)).2 h)
  · exact lt_max_of_lt_left h

lemma exists_beta : ∃ β : ℝ, 1 < β ∧ ∀ θ, ‖R.b θ‖ ≠ 1 → β ≤ sharp R θ := by
  classical
  obtain ⟨θ, hm, hθ⟩ := (univ.filter fun θ => ‖R.b θ‖ ≠ 1).exists_min_image (sharp R)
    ⟨R.o, by
      have := R.hμ
      simp only [mem_filter, mem_univ, true_and, R.ho, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by linarith)]; exact this.ne'⟩
  exact ⟨_, one_lt_sharp R (mem_filter.1 hm).2, fun θ h => hθ θ (by simpa using h)⟩

lemma cft_sub_le {β : ℝ} (hβ : 1 < β) (hle : ∀ θ, ‖R.b θ‖ ≠ 1 → β ≤ sharp R θ) {t : ℕ}
    (ht : Fintype.card R.Θ ≤ t) (s : Fin (Fintype.card R.Θ)) (e : Bool) (θ : R.Θ) :
    ‖cft R t s e θ - cf R (R.phase t) s e θ‖ ≤ 1 / β ^ t := by
  have h0 : 0 ≤ 1 / β ^ t := by positivity
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (s.2.le.trans ht)
  have hb := b_ne R θ
  have hk : ((s + k : ℕ) : ℤ) - (s : ℕ) = k := by push_cast; ring
  have small : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → r ^ k ≤ 1 := fun r h h' => pow_le_one₀ h h'
  unfold cft
  rw [hk, apply_ite (R.b θ ^ ·), zpow_neg, zpow_natCast]
  rcases lt_trichotomy ‖R.b θ‖ 1 with h | h | h
  · rw [sc_lt R h, cf_lt R h]
    cases e
    · simp only [Bool.false_eq_true, ite_false]
      rw [show R.b θ ^ (s + k : ℕ) * (R.b θ ^ k)⁻¹ = R.b θ ^ (s : ℕ) by
        rw [pow_add, mul_inv_cancel_right₀ (pow_ne_zero _ hb)], sub_self, norm_zero]
      exact h0
    · simp only [ite_true, sub_zero, norm_mul, norm_pow]
      have := hle θ h.ne
      rw [sharp, max_eq_right (h.le.trans ((one_lt_inv₀ (norm_pos' R θ)).2 h).le)] at this
      have h1 : ‖R.b θ‖ ^ (s + k : ℕ) ≤ 1 / β ^ (s + k : ℕ) := by
        rw [one_div, ← inv_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((le_inv_comm₀ (by linarith) (norm_pos' R θ)).1 this) _
      exact (mul_le_of_le_one_right (by positivity) (small _ (norm_nonneg _) h.le)).trans h1
  · 
    have e1 : R.b θ ^ (s + k : ℕ) * (R.b θ ^ (s : ℕ))⁻¹ = R.b θ ^ k := by
      rw [pow_add, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ hb), one_mul]
    rw [sc_eq R h, cf_circle R h, phase_circle R h, e1]
    cases e <;> simpa using h0
  · rw [sc_gt R h, cf_gt R h]
    cases e
    · simp only [Bool.false_eq_true, ite_false, sub_zero, norm_mul, norm_pow, norm_inv]
      have := hle θ h.ne'
      rw [sharp, max_eq_left ((inv_lt_one_of_one_lt₀ h).le.trans h.le)] at this
      have h1 : (‖R.b θ‖ ^ (s + k : ℕ))⁻¹ ≤ 1 / β ^ (s + k : ℕ) := by
        rw [one_div]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) this _)
      refine (mul_le_of_le_one_right (by positivity) ?_).trans h1
      rw [← inv_pow]
      exact small _ (by positivity) (inv_lt_one_of_one_lt₀ h).le
    · simp only [ite_true]
      rw [show (R.b θ ^ (s + k : ℕ))⁻¹ * R.b θ ^ k = (R.b θ ^ (s : ℕ))⁻¹ by field_simp; ring,
        sub_self, norm_zero]
      exact h0

lemma norm_gen_sub_le (q : Bool → R.E) (i j : Bool) (z z' : R.E) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ θ, ‖z θ - z' θ‖ ≤ c) : ‖R.gen q i j z - R.gen q i j z'‖ ≤ ‖q‖ * c := by
  have hq : ∀ i θ, ‖q i θ‖ ≤ ‖q‖ := fun i θ => (norm_le_pi_norm (q i) θ).trans (norm_le_pi_norm q i)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  rintro ⟨⟨side, r⟩, θ⟩
  simp only [Pi.sub_apply, gen_apply]
  split_ifs
  · rw [← sub_mul, norm_mul, mul_comm]; exact mul_le_mul (hq _ _) (h _) (norm_nonneg _) (norm_nonneg _)
  · simp; positivity
  · rw [← sub_mul, norm_mul, mul_comm]; exact mul_le_mul (hq _ _) (h _) (norm_nonneg _) (norm_nonneg _)
  · simp; positivity

/-- Lemma 8.1. -/
theorem exists_limit_bound (q : Bool → R.E) : ∃ C₁ β : ℝ, 1 < β ∧ ∀ t : ℕ,
    Fintype.card R.Θ ≤ t → ∀ τ, ‖R.Lt q t τ - R.L q (R.phase t) τ‖ ≤ C₁ / β ^ t := by
  obtain ⟨β, hβ, hle⟩ := exists_beta R
  refine ⟨‖q‖, β, hβ, fun t ht τ => ?_⟩
  rw [Lt_eq, L_eq R (phase_phase R t), ← mul_one_div]
  exact norm_gen_sub_le R q _ _ _ _ (by positivity) (cft_sub_le R hβ hle ht _ _)

end
end Fried.Full.Span
