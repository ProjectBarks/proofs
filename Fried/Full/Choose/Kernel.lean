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

/-! The scalar kernel of `L_{q,ω}` and a right inverse bounded uniformly in `ω`. -/

@[expose] public section


set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.openClassical false
set_option autoImplicit false

namespace Fried.Full.Choose

open Finset
open scoped Classical

noncomputable section

/-- Vandermonde interpolation with a linear bound. -/
lemma vander {Θ : Type} [Fintype Θ] (a : Θ → ℂ) (ha : Function.Injective a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (w : Θ → ℂ) (r : ℝ), 0 ≤ r → (∀ θ, ‖w θ‖ ≤ r) →
      ∃ c : Fin (Fintype.card Θ) → ℂ,
        (∀ θ, ∑ s : Fin (Fintype.card Θ), c s * a θ ^ (s : ℕ) = w θ) ∧ ∀ s, ‖c s‖ ≤ K * r := by
  let e := Fintype.equivFin Θ
  have hu : IsUnit (Matrix.vandermonde (a ∘ e.symm)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2
      (Matrix.det_vandermonde_ne_zero_iff.2 (ha.comp e.symm.injective)))
  have hsol : ∀ w : Θ → ℂ, ∃ c : Fin (Fintype.card Θ) → ℂ,
      ∀ θ, ∑ s : Fin (Fintype.card Θ), c s * a θ ^ (s : ℕ) = w θ := by
    intro w
    obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hu (w ∘ e.symm)
    refine ⟨c, fun θ => ?_⟩
    have := congrFun hc (e θ)
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  choose d hd using fun θ0 : Θ => hsol fun θ => if θ = θ0 then 1 else 0
  refine ⟨∑ θ0, ‖d θ0‖, by positivity, fun w r hr hw => ⟨fun s => ∑ θ0, w θ0 * d θ0 s, ?_, ?_⟩⟩
  · intro θ
    simp only [sum_mul, mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum, hd]
    simp
  · intro s
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun θ0 _ => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (norm_le_pi_norm _ s) (hw θ0) (norm_nonneg _) (norm_nonneg _)

variable (R : Roots)

/-- Exponent and sign of a column. -/
abbrev U := Fin (Fintype.card R.Θ) × Bool

lemma μ_pos : 0 < R.μ := by linarith [R.hμ]
lemma μ_ne : (R.μ : ℂ) ≠ 0 := by exact_mod_cast (μ_pos R).ne'
lemma norm_o : ‖R.b R.o‖ = R.μ := by rw [R.ho, Complex.norm_real, Real.norm_of_nonneg (μ_pos R).le]
lemma norm_iv (θ : R.Θ) : ‖R.b (R.iv θ)‖ = ‖R.b θ‖⁻¹ := by rw [R.hiv, norm_inv]
lemma norm_cj (θ : R.Θ) : ‖R.b (R.cj θ)‖ = ‖R.b θ‖ := by rw [R.hcj, Complex.norm_conj]
lemma iv_iv (θ : R.Θ) : R.iv (R.iv θ) = θ := R.inj (by rw [R.hiv, R.hiv, inv_inv])
lemma cj_cj (θ : R.Θ) : R.cj (R.cj θ) = θ := R.inj (by rw [R.hcj, R.hcj, Complex.conj_conj])
lemma iv_o_ne : R.iv R.o ≠ R.o := by
  intro h
  have := norm_iv R R.o
  rw [h, norm_o] at this
  linarith [R.hμ, inv_lt_one_of_one_lt₀ R.hμ]

lemma b_ne (θ : R.Θ) : R.b θ ≠ 0 := by
  refine norm_pos_iff.1 ?_
  by_cases h : θ = R.o
  · rw [h, norm_o]; exact μ_pos R
  by_cases h' : θ = R.iv R.o
  · rw [h', norm_iv, norm_o]; exact inv_pos.2 (μ_pos R)
  exact (inv_pos.2 (μ_pos R)).trans (R.inside θ h h').1

lemma iv_eq_cj {θ : R.Θ} (h : ‖R.b θ‖ = 1) : R.iv θ = R.cj θ :=
  R.inj (by rw [R.hiv, R.hcj, RCLike.inv_eq_conj h])

variable {R}

lemma norm_phase {ω : R.E} (hω : R.Phase ω) (θ : R.Θ) : ‖ω θ‖ = 1 := by
  by_cases h : ‖R.b θ‖ = 1
  · exact (hω.2 θ).1 h
  · rw [(hω.2 θ).2 h, norm_one]

lemma phase_ne {ω : R.E} (hω : R.Phase ω) (θ : R.Θ) : ω θ ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [norm_phase hω]; exact one_ne_zero)

lemma phase_iv {ω : R.E} (hω : R.Phase ω) (θ : R.Θ) : ω (R.iv θ) = (ω θ)⁻¹ := by
  by_cases h : ‖R.b θ‖ = 1
  · rw [iv_eq_cj R h, hω.1 θ, RCLike.inv_eq_conj (norm_phase hω θ)]
  · rw [(hω.2 θ).2 h, (hω.2 (R.iv θ)).2 (by simpa [Roots.onCircle, norm_iv] using h), inv_one]

variable (R)

/-- The coefficient of the generator `E_ij` at `θ` in a column of exponent and sign `u`. -/
def ker (ω : R.E) (u : U R) (θ : R.Θ) : ℂ :=
  if u.2 then (if 1 ≤ ‖R.b θ‖ then ω θ * (R.b θ)⁻¹ ^ (u.1 : ℕ) else 0)
  else (if ‖R.b θ‖ ≤ 1 then (ω θ)⁻¹ * R.b θ ^ (u.1 : ℕ) else 0)

/-- The generator coefficient realized by the coefficients `c`. -/
def ev (ω : R.E) (c : U R → ℂ) (θ : R.Θ) : ℂ := ∑ u, c u * ker R ω u θ

variable {R}

lemma ker_iv {ω : R.E} (hω : R.Phase ω) (u : U R) (θ : R.Θ) :
    ker R ω u (R.iv θ) = ker R ω (u.1, !u.2) θ := by
  have hp : 0 < ‖R.b θ‖ := norm_pos_iff.2 (b_ne R θ)
  obtain ⟨s, pos⟩ := u
  cases pos <;> simp [ker, R.hiv, phase_iv hω, one_le_inv₀ hp, inv_le_one₀ hp]

lemma ker_cj {ω : R.E} (hω : R.Phase ω) (u : U R) (θ : R.Θ) :
    ker R ω u (R.cj θ) = starRingEnd ℂ (ker R ω u θ) := by
  simp only [ker, norm_cj]
  rw [R.hcj, hω.1 θ]
  split_ifs <;> simp

lemma norm_ker_le {ω : R.E} (hω : R.Phase ω) (u : U R) (θ : R.Θ) : ‖ker R ω u θ‖ ≤ 1 := by
  unfold ker
  split_ifs with _ h h <;> simp only [norm_mul, norm_inv, norm_pow, norm_phase hω, inv_one, one_mul,
    norm_zero, zero_le_one]
  · exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h)
  · exact pow_le_one₀ (norm_nonneg _) h

lemma coef_false {ω : R.E} (hω : R.Phase ω) (τ : R.I) (θ : R.Θ) :
    R.coef ω τ false θ = ker R ω τ.2.2 θ := by
  obtain ⟨i, j, s, pos⟩ := τ
  rcases lt_trichotomy ‖R.b θ‖ 1 with h | h | h
  · have h1 := (hω.2 θ).2 h.ne
    cases pos <;> simp [Roots.coef, ker, h.ne, h.not_gt, h.not_ge, h.le, h1]
  · cases pos <;> simp [Roots.coef, ker, h, mul_comm]
  · have h1 := (hω.2 θ).2 h.ne'
    cases pos <;> simp [Roots.coef, ker, h.ne', h, h.le, h.not_ge, h1]

lemma coef_true {ω : R.E} (hω : R.Phase ω) (τ : R.I) (θ : R.Θ) :
    R.coef ω τ true θ = ker R ω τ.2.2 (R.iv θ) := by
  rw [ker_iv hω]
  obtain ⟨i, j, s, pos⟩ := τ
  rcases lt_trichotomy ‖R.b θ‖ 1 with h | h | h
  · have h1 := (hω.2 θ).2 h.ne
    cases pos <;> simp [Roots.coef, ker, h.ne, h.not_gt, h.not_ge, h.le, h1]
  · cases pos <;> simp [Roots.coef, ker, h, mul_comm]
  · have h1 := (hω.2 θ).2 h.ne'
    cases pos <;> simp [Roots.coef, ker, h.ne', h, h.le, h.not_ge, h1]

variable (R)

/-- `∑ z_ij(θ) E_ij(δ_θ)`. -/
def app (q : Bool → R.E) (z : Bool → Bool → R.E) : R.V :=
  R.mk' (fun i θ => ∑ j, z i j θ * q j θ) (fun j θ => ∑ i, z i j (R.iv θ) * q i θ)

variable {R}

lemma comb_L (q : Bool → R.E) {ω : R.E} (hω : R.Phase ω) (c : Bool → Bool → U R → ℂ) :
    comb (R.L q ω) (fun τ => c τ.1 τ.2.1 τ.2.2) = app R q fun i j => ev R ω (c i j) := by
  ext1 ⟨⟨side, r⟩, θ⟩
  simp only [comb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, app, ev,
    Roots.L, Roots.mk', coef_false hω, coef_true hω, sum_mul, mul_assoc]
  cases side <;> cases r <;> simp

lemma ev_add (ω : R.E) (c d : U R → ℂ) (θ : R.Θ) : ev R ω (c + d) θ = ev R ω c θ + ev R ω d θ := by
  simp [ev, add_mul, sum_add_distrib]

lemma norm_ev_le {ω : R.E} (hω : R.Phase ω) (c : U R → ℂ) (θ : R.Θ) :
    ‖ev R ω c θ‖ ≤ ∑ u, ‖c u‖ :=
  (norm_sum_le _ _).trans (sum_le_sum fun u _ => by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_ker_le hω u θ))

variable (R)

/-- Every generator coefficient is realized by coefficients bounded uniformly in the phase. -/
lemma solve_ev : ∃ K : ℝ, 0 ≤ K ∧ ∀ ω, R.Phase ω → ∀ (w : R.E) (r : ℝ), 0 ≤ r →
    (∀ θ, ‖w θ‖ ≤ r) → ∃ c : U R → ℂ, (∀ θ, ev R ω c θ = w θ) ∧ ∀ u, ‖c u‖ ≤ K * r := by
  obtain ⟨K1, hK1, h1⟩ := vander (fun θ => (R.b θ)⁻¹) (inv_injective.comp R.inj)
  obtain ⟨K2, hK2, h2⟩ := vander R.b R.inj
  refine ⟨K1 + K2, by positivity, fun ω hω w r hr hw => ?_⟩
  obtain ⟨c1, e1, b1⟩ := h1 (fun θ => (ω θ)⁻¹ * w θ) r hr fun θ => by
    simpa [norm_phase hω] using hw θ
  obtain ⟨c2, e2, b2⟩ := h2 (fun θ => if ‖R.b θ‖ < 1 then w θ else 0) r hr fun θ => by
    split_ifs
    · exact hw θ
    · simpa using hr
  refine ⟨fun u => if u.2 then c1 u.1 else c2 u.1, fun θ => ?_, ?_⟩
  · have f1 : ∑ s : Fin (Fintype.card R.Θ), c1 s * (ω θ * (R.b θ)⁻¹ ^ (s : ℕ)) = w θ := by
      have : ∑ s : Fin (Fintype.card R.Θ), c1 s * (ω θ * (R.b θ)⁻¹ ^ (s : ℕ)) =
          ω θ * ∑ s : Fin (Fintype.card R.Θ), c1 s * (R.b θ)⁻¹ ^ (s : ℕ) := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      rw [this, e1, mul_inv_cancel_left₀ (phase_ne hω θ)]
    have f2 : ∑ s : Fin (Fintype.card R.Θ), c2 s * ((ω θ)⁻¹ * R.b θ ^ (s : ℕ)) =
        (ω θ)⁻¹ * if ‖R.b θ‖ < 1 then w θ else 0 := by
      rw [← e2 θ, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    simp only [ev, ker, Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib, ite_true,
      Bool.false_eq_true, ite_false]
    rcases lt_or_ge ‖R.b θ‖ 1 with h | h
    · simp only [h.not_ge, h.le, ite_true, ite_false, mul_zero, sum_const_zero, zero_add]
      rw [f2, (hω.2 θ).2 h.ne, inv_one, one_mul, ite_eq_left h]
    · by_cases h' : ‖R.b θ‖ ≤ 1
      · simp only [h, h', ite_true, f1, f2, h.not_gt, ite_false, mul_zero, add_zero]
      · simp only [h, h', ite_true, ite_false, f1, mul_zero, sum_const_zero, add_zero]
  · rintro ⟨s, pos⟩
    cases pos
    · exact (b2 s).trans (by nlinarith)
    · exact (b1 s).trans (by nlinarith)

end

end Fried.Full.Choose
