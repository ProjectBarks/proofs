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

public import Fried.Full.Choose.Kernel

/-! Lemma 8.5: choice of the eigenvector. The first coordinate is kept equal to `1`, the second
approximates the model `q̂`, and the residual is removed with an explicit right inverse. -/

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

lemma rcomb_re {I J : Type} [Fintype I] {σ : J → J} (g : I → J → ℂ) (hg : ∀ i, Sym σ (g i))
    (c : I → ℂ) (hw : Sym σ (comb g c)) : rcomb g (fun i => (c i).re) = comb g c := by
  ext1 j
  have h : comb g c j = (comb g c j + starRingEnd ℂ (comb g c (σ j))) / 2 := by
    rw [hw j, Complex.conj_conj]; ring
  rw [h]
  simp only [rcomb, comb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
    ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [hg i j, Complex.conj_conj, ← add_mul, Complex.add_conj]
  push_cast; ring

variable (R : Roots)

/-- Indicator of `{μ, μ⁻¹}`. -/
def idem (θ : R.Θ) : ℂ := if θ = R.o ∨ θ = R.iv R.o then 1 else 0

/-- The model for the second coordinate. -/
def vhat (θ : R.Θ) : ℂ := 2 * idem R θ - 1

/-- The eigenvector `(1, v)`. -/
def qq (v : R.E) (i : Bool) : R.E := if i then v else fun _ => 1

def chat (s : Fin (Fintype.card R.Θ)) : ℝ := R.μ ^ (s : ℕ) / (2 * Fintype.card R.Θ)

def chatc (u : U R) : ℂ := chat R u.1

lemma card_pos : 0 < Fintype.card R.Θ := Fintype.card_pos_iff.2 ⟨R.o⟩

lemma y_eq (q : Bool → R.E) (j : R.J) : R.y q j = idem R j.2 * q j.1.2 j.2 := by
  unfold Roots.y idem; split_ifs <;> simp

lemma cj_o : R.cj R.o = R.o := R.inj (by rw [R.hcj, R.ho, Complex.conj_ofReal])
lemma cj_ivo : R.cj (R.iv R.o) = R.iv R.o :=
  R.inj (by rw [R.hcj, R.hiv, R.ho, map_inv₀, Complex.conj_ofReal])

lemma cj_eq_iff {θ θ' : R.Θ} (h : R.cj θ' = θ') : R.cj θ = θ' ↔ θ = θ' :=
  ⟨fun e => by rw [← cj_cj R θ, e, h], fun e => e ▸ h⟩

lemma idem_cj : Sym R.cj (idem R) := by
  intro θ
  simp only [idem, cj_eq_iff R (cj_o R), cj_eq_iff R (cj_ivo R)]
  split_ifs <;> simp

lemma iv_eq_iff (θ θ' : R.Θ) : R.iv θ = θ' ↔ θ = R.iv θ' :=
  ⟨fun e => by rw [← e, iv_iv], fun e => by rw [e, iv_iv]⟩

lemma idem_iv (θ : R.Θ) : idem R (R.iv θ) = idem R θ := by
  simp only [idem, iv_eq_iff, iv_iv, or_comm]

lemma norm_idem_le (θ : R.Θ) : ‖idem R θ‖ ≤ 1 := by unfold idem; split_ifs <;> simp

lemma norm_vhat (θ : R.Θ) : ‖vhat R θ‖ = 1 := by
  unfold vhat idem; split_ifs <;> norm_num

lemma sym_O {g : R.E} (hg : g ∈ R.O) : Sym R.cj g := by
  induction hg using Subring.closure_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; intro θ; simp [Roots.pw, R.hcj]
  | zero => intro θ; simp
  | one => intro θ; simp
  | add x y _ _ hx hy => intro θ; simp [hx θ, hy θ]
  | neg x _ hx => intro θ; simp [hx θ]
  | mul x y _ _ hx hy => intro θ; simp [hx θ, hy θ]

variable {R}

lemma sym_qq {v : R.E} (hv : Sym R.cj v) (i : Bool) : Sym R.cj (qq R v i) := by
  cases i
  · intro θ; simp [qq]
  · exact hv

lemma sym_L {q : Bool → R.E} (hq : R.SymQ q) {ω : R.E} (hω : R.Phase ω) (τ : R.I) :
    Sym R.σ (R.L q ω τ) := by
  rintro ⟨⟨side, r⟩, θ⟩
  have hc : R.iv (R.cj θ) = R.cj (R.iv θ) := R.inj (by rw [R.hiv, R.hcj, R.hcj, R.hiv, map_inv₀])
  simp only [Roots.σ, Roots.L, Roots.mk', coef_false hω, coef_true hω, hc, ker_cj hω, hq _ θ]
  split_ifs <;> simp

lemma sym_y {q : Bool → R.E} (hq : R.SymQ q) : Sym R.σ (R.y q) := by
  rintro ⟨k, θ⟩
  simp only [Roots.σ, y_eq, idem_cj R θ, hq _ θ, map_mul]

lemma ev_chat_iv {ω : R.E} (hω : R.Phase ω) (θ : R.Θ) :
    ev R ω (chatc R) (R.iv θ) = ev R ω (chatc R) θ := by
  simp only [ev, ker_iv hω, Fintype.sum_prod_type, Fintype.sum_bool, chatc, Bool.not_true,
    Bool.not_false, add_comm]

lemma ev_chat_o {ω : R.E} (hω : R.Phase ω) : ev R ω (chatc R) R.o = 1 / 2 := by
  have h := R.hμ
  have h1 := (hω.2 R.o).2 (by rw [Roots.onCircle, norm_o]; exact h.ne')
  have hc : (Fintype.card R.Θ : ℂ) ≠ 0 := by exact_mod_cast (card_pos R).ne'
  have hμ := μ_ne R
  have e : ∀ s : Fin (Fintype.card R.Θ), (chat R s : ℂ) * (R.μ : ℂ)⁻¹ ^ (s : ℕ) =
      1 / (2 * Fintype.card R.Θ) := by
    intro s
    simp only [chat]; push_cast; rw [inv_pow]; field_simp
  simp only [ev, ker, chatc, Fintype.sum_prod_type, Fintype.sum_bool, norm_o, h.le, h.not_ge,
    ite_true, ite_false, Bool.false_eq_true, h1, one_mul, mul_zero, add_zero]
  simp only [R.ho, e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma model {ω : R.E} (hω : R.Phase ω) (θ : R.Θ) :
    ev R ω (chatc R) θ * (1 + vhat R θ) = idem R θ := by
  by_cases h : θ = R.o ∨ θ = R.iv R.o
  · have : ev R ω (chatc R) θ = 1 / 2 := by
      rcases h with rfl | rfl
      · exact ev_chat_o hω
      · rw [ev_chat_iv hω, ev_chat_o hω]
    rw [this]; simp only [vhat, idem, h, ite_true]; norm_num
  · simp [vhat, idem, h]

lemma model' {ω : R.E} (hω : R.Phase ω) (θ : R.Θ) :
    ev R ω (chatc R) θ * (1 + vhat R θ) = idem R θ * vhat R θ := by
  rw [model hω]; unfold vhat idem; split_ifs <;> norm_num

variable (R)

/-- The residual `y_q - L ĉ` in coordinate `i`. -/
def res (ω v : R.E) (i : Bool) (θ : R.Θ) : ℂ :=
  idem R θ * qq R v i θ - ev R ω (chatc R) θ * (v θ + 1)

/-- Generator coefficients realizing the residual. -/
def lift (ω v : R.E) (i j : Bool) (θ : R.Θ) : ℂ :=
  match i, j with
  | false, false => res R ω v false θ - v θ * res R ω v true (R.iv θ)
  | false, true => res R ω v true (R.iv θ)
  | true, false => res R ω v true θ
  | true, true => 0

variable {R}

lemma res_rel {ω : R.E} (hω : R.Phase ω) (v : R.E) (θ : R.Θ) :
    res R ω v false (R.iv θ) - v (R.iv θ) * res R ω v true θ + res R ω v true (R.iv θ) * v θ =
      res R ω v false θ := by
  simp only [res, qq, idem_iv, ev_chat_iv hω, ite_true, Bool.false_eq_true, ite_false]
  ring

lemma app_lift {ω : R.E} (hω : R.Phase ω) (v : R.E) :
    app R (qq R v) (fun i j θ => ev R ω (chatc R) θ + lift R ω v i j θ) = R.y (qq R v) := by
  ext1 ⟨⟨side, r⟩, θ⟩
  have := res_rel hω v θ
  rw [y_eq]
  simp only [app, Roots.mk', Fintype.sum_bool, lift, iv_iv]
  simp only [res, qq, ite_true, Bool.false_eq_true, ite_false, ev_chat_iv hω] at this ⊢
  cases side <;> cases r <;> simp only [ite_true, Bool.false_eq_true, ite_false]
  · ring
  · ring
  · linear_combination this
  · ring

lemma norm_res_le {ω : R.E} (hω : R.Phase ω) (v : R.E) {ε : ℝ} (hv : ∀ θ, ‖v θ - vhat R θ‖ ≤ ε)
    (i : Bool) (θ : R.Θ) : ‖res R ω v i θ‖ ≤ (1 + ∑ u, ‖chatc R u‖) * ε := by
  have hS := norm_ev_le hω (chatc R) θ
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hv θ)
  have e : res R ω v i θ = ((if i then idem R θ else 0) - ev R ω (chatc R) θ) * (v θ - vhat R θ) := by
    cases i
    · simp only [res, qq, Bool.false_eq_true, ite_false]; linear_combination -model hω θ
    · simp only [res, qq, ite_true]; linear_combination -model' hω θ
  rw [e, norm_mul]
  refine mul_le_mul ((norm_sub_le _ _).trans (add_le_add ?_ hS)) (hv θ) (norm_nonneg _)
    (by positivity)
  split_ifs
  · exact norm_idem_le R θ
  · simp

lemma norm_lift_le {ω v : R.E} {r : ℝ} (hr : 0 ≤ r) (hv : ∀ θ, ‖v θ‖ ≤ 2)
    (hres : ∀ i θ, ‖res R ω v i θ‖ ≤ r) (i j : Bool) (θ : R.Θ) : ‖lift R ω v i j θ‖ ≤ 3 * r := by
  cases i <;> cases j <;> simp only [lift]
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have := mul_le_mul (hv θ) (hres true (R.iv θ)) (norm_nonneg _) zero_le_two
    linarith [hres false θ]
  · linarith [hres true (R.iv θ)]
  · linarith [hres true θ]
  · rw [norm_zero]; positivity

variable (R)

lemma exists_coeffs : ∃ ε > 0, ∃ δ > 0, ∀ v : R.E, Sym R.cj v → (∀ θ, ‖v θ - vhat R θ‖ ≤ ε) →
    ∀ ω, R.Phase ω → ∃ c : R.I → ℝ, (∀ τ, δ ≤ c τ) ∧ rcomb (R.L (qq R v) ω) c = R.y (qq R v) := by
  obtain ⟨K, hK, hsol⟩ := solve_ev R
  have hcp := card_pos R
  set δ : ℝ := 1 / (4 * Fintype.card R.Θ) with hδ
  have hδ0 : 0 < δ := by positivity
  have hchat : ∀ s, 2 * δ ≤ chat R s := fun s => by
    have : 2 * δ = 1 / (2 * Fintype.card R.Θ) := by rw [hδ]; ring
    rw [this]
    exact div_le_div_of_nonneg_right (one_le_pow₀ R.hμ.le) (by positivity)
  set B : ℝ := 1 + ∑ u, ‖chatc R u‖ with hB
  have hB0 : 0 < B := by positivity
  set ε : ℝ := min (1 / 2) (δ / ((K + 1) * (3 * B))) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε2 : K * (3 * (B * ε)) ≤ δ := by
    have h := (le_div_iff₀ (by positivity)).1 (min_le_right (1 / 2) (δ / ((K + 1) * (3 * B))))
    have : 0 ≤ 3 * (B * ε) := by positivity
    change ε * _ ≤ δ at h
    nlinarith
  refine ⟨ε, hε0, δ, hδ0, fun v hvs hv ω hω => ?_⟩
  have hv2 : ∀ θ, ‖v θ‖ ≤ 2 := fun θ => by
    have := norm_sub_norm_le (v θ) (vhat R θ)
    rw [norm_vhat] at this
    linarith [hv θ]
  have hr : 0 ≤ B * ε := by positivity
  choose c hc hcn using fun i j => hsol ω hω (lift R ω v i j) (3 * (B * ε)) (by positivity)
    (norm_lift_le hr hv2 (norm_res_le hω v hv) i j)
  let C : R.I → ℂ := fun τ => (chatc R + c τ.1 τ.2.1) τ.2.2
  have hC : comb (R.L (qq R v) ω) C = R.y (qq R v) := by
    rw [← app_lift hω v]
    refine (comb_L (qq R v) hω fun i j => chatc R + c i j).trans ?_
    congr 1
    funext i j θ
    rw [ev_add, hc]
  refine ⟨fun τ => (C τ).re, fun τ => ?_, ?_⟩
  · have h1 := (Complex.abs_re_le_norm (c τ.1 τ.2.1 τ.2.2)).trans ((hcn _ _ _).trans hε2)
    have h2 := neg_abs_le (c τ.1 τ.2.1 τ.2.2).re
    have h3 := hchat τ.2.2.1
    simp only [C, Pi.add_apply, chatc, Complex.add_re, Complex.ofReal_re]
    linarith
  · rw [rcomb_re _ (sym_L (sym_qq hvs) hω) C (hC ▸ sym_y (sym_qq hvs)), hC]

/-- Lemma 8.5. -/
theorem choose : Fried.Full.Contract.Choose := by
  intro R hR
  obtain ⟨ε, hε, δ, hδ, hmain⟩ := exists_coeffs R
  have hhat : Sym R.cj (vhat R) := fun θ => by
    simp [vhat, idem_cj R θ, map_ofNat]
  obtain ⟨g, hg, k, hk, hclose⟩ := hR.dense (vhat R) hhat (min ε (1 / 2)) (by positivity)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  set v : R.E := ((k : ℂ))⁻¹ • g with hvdef
  have hv : ∀ θ, ‖v θ - vhat R θ‖ ≤ min ε (1 / 2) := fun θ =>
    (norm_le_pi_norm (v - vhat R) θ).trans hclose.le
  have hvs : Sym R.cj v := fun θ => by simp [v, sym_O R hg θ]
  let p : Bool → R.E := fun i => if i then g else (k : R.E)
  have hp : (fun i => ((((k : ℝ)⁻¹ : ℝ)) : ℂ) • p i) = qq R v := by
    funext i θ
    cases i <;> simp [p, qq, v, hkc]
  have hre : 0 < (v R.o).re := by
    have h1 : vhat R R.o = 1 := by norm_num [vhat, idem]
    have h2 := (Complex.abs_re_le_norm _).trans ((hv R.o).trans (min_le_right _ _))
    rw [h1, Complex.sub_re, Complex.one_re] at h2
    linarith [neg_abs_le ((v R.o).re - 1)]
  have hne : ∀ θ, v θ ≠ 0 := fun θ h0 => by
    have := (hv θ).trans (min_le_right _ _)
    rw [h0, zero_sub, norm_neg, norm_vhat] at this
    linarith
  refine ⟨p, (k : ℝ)⁻¹, δ, fun i => ?_, by positivity, hδ, fun i θ => ?_, fun i => ?_, ?_⟩
  · cases i
    · exact natCast_mem _ k
    · exact hg
  · cases i
    · simpa [p] using hkc
    · intro h0
      apply hne θ
      simp only [p, ite_true] at h0
      simp [v, h0]
  · cases i
    · simpa [p] using hk0
    · simp only [v, Pi.smul_apply, smul_eq_mul] at hre
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul] at hre
      exact (mul_pos_iff_of_pos_left (inv_pos.2 hk0)).1 hre
  · rw [hp]
    exact hmain v hvs fun θ => (hv θ).trans (min_le_left _ _)

end

end Fried.Full.Choose
