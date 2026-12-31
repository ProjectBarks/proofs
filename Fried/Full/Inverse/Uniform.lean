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

public import Fried.Full.Inverse.Persist

/-! Lemma 8.4: at all large scales the generators span `W(q)` with uniformly bounded real
solutions. -/

@[expose] public section


set_option linter.unusedSectionVars false

namespace Fried.Full.Inverse

open Finset Filter Topology Module Set

noncomputable section

section Compact
variable {I J : Type} [Fintype I] [Fintype J]

/-- Systems near `g` inside `W` have solutions bounded by `κ`. -/
def Solvable (W : Submodule ℂ (J → ℂ)) (κ ε : ℝ) (g0 : I → J → ℂ) : Prop :=
  ∀ g : I → J → ℂ, ‖g - g0‖ ≤ ε → (∀ i, g i ∈ W) →
    ∀ w ∈ W, ∃ c, comb g c = w ∧ ‖c‖ ≤ κ * ‖w‖

lemma Solvable.mono {W : Submodule ℂ (J → ℂ)} {κ κ' ε ε' : ℝ} {g0 : I → J → ℂ}
    (h : Solvable W κ ε g0) (hκ : κ ≤ κ') (hε : ε' ≤ ε) : Solvable W κ' ε' g0 :=
  fun g hg hW w hw =>
    let ⟨c, hc, hn⟩ := h g (hg.trans hε) hW w hw
    ⟨c, hc, hn.trans (mul_le_mul_of_nonneg_right hκ (norm_nonneg _))⟩

lemma solvable_of_span (W : Submodule ℂ (J → ℂ)) (g0 : I → J → ℂ)
    (h0 : Submodule.span ℂ (Set.range g0) = W) : ∃ κ > 0, ∃ ε > 0, Solvable W κ ε g0 := by
  obtain ⟨κ, hκ, ε, hε, h⟩ := stable_span g0
  refine ⟨κ, hκ, ε, hε, fun g hg hW w hw => ?_⟩
  obtain ⟨h1, h2⟩ := h g fun i => (norm_le_pi_norm (g - g0) i).trans hg
  rw [h0] at h1 h2
  have hle : Submodule.span ℂ (Set.range g) ≤ W :=
    Submodule.span_le.2 (range_subset_iff.2 hW)
  exact h2 (Submodule.finrank_mono hle) w
    (Submodule.eq_of_le_of_finrank_le hle h1 ▸ hw)

/-- The same uniformly over a compact family of systems spanning `W`. -/
lemma solvable_compact {X : Type} [TopologicalSpace X] (W : Submodule ℂ (J → ℂ))
    {K : Set X} (hK : IsCompact K) {f : X → I → J → ℂ} (hf : ContinuousOn f K)
    (hW : ∀ x ∈ K, Submodule.span ℂ (Set.range (f x)) = W) :
    ∃ κ > 0, ∃ ε > 0, ∀ x ∈ K, Solvable W κ ε (f x) := by
  refine hK.induction_on (p := fun s => ∃ κ > 0, ∃ ε > 0, ∀ x ∈ s, Solvable W κ ε (f x))
    ⟨1, one_pos, 1, one_pos, fun _ h => h.elim⟩ ?_ ?_ ?_
  · rintro s t hst ⟨κ, hκ, ε, hε, h⟩
    exact ⟨κ, hκ, ε, hε, fun x hx => h x (hst hx)⟩
  · rintro s t ⟨κ, hκ, ε, hε, h⟩ ⟨κ', hκ', ε', hε', h'⟩
    refine ⟨max κ κ', lt_max_of_lt_left hκ, min ε ε', lt_min hε hε', ?_⟩
    rintro x (hx | hx)
    · exact (h x hx).mono (le_max_left _ _) (min_le_left _ _)
    · exact (h' x hx).mono (le_max_right _ _) (min_le_right _ _)
  · intro x hx
    obtain ⟨κ, hκ, ε, hε, h⟩ := solvable_of_span W (f x) (hW x hx)
    refine ⟨{y | dist (f y) (f x) < ε / 2},
      Metric.tendsto_nhds.1 (hf x hx) _ (half_pos hε), κ, hκ, ε / 2, half_pos hε,
      fun y hy g hg => h g ?_⟩
    have hy' : ‖f y - f x‖ < ε / 2 := by rw [← dist_eq_norm]; exact hy
    linarith [norm_sub_le_norm_sub_add_norm_sub g (f y) (f x)]

end Compact

variable (R : Roots)

lemma b_ne (θ : R.Θ) : R.b θ ≠ 0 := by
  have hμ : 0 < R.μ := one_pos.trans R.hμ
  by_cases h : θ = R.o
  · rw [h, R.ho]; exact_mod_cast hμ.ne'
  by_cases h' : θ = R.iv R.o
  · rw [h', R.hiv, R.ho]; exact inv_ne_zero (by exact_mod_cast hμ.ne')
  exact norm_pos_iff.1 ((inv_pos.2 hμ).trans (R.inside θ h h').1)

lemma iv_iv (θ : R.Θ) : R.iv (R.iv θ) = θ := R.inj (by rw [R.hiv, R.hiv, inv_inv])

lemma iv_cj (θ : R.Θ) : R.iv (R.cj θ) = R.cj (R.iv θ) :=
  R.inj (by rw [R.hiv, R.hcj, R.hcj, R.hiv, map_inv₀])

lemma sc_iv (t : ℕ) (θ : R.Θ) : R.sc t (R.iv θ) = R.sc t θ := by
  have hb : 0 < ‖R.b θ‖ := norm_pos_iff.2 (b_ne R θ)
  unfold Roots.sc
  rw [R.hiv, norm_inv]
  rcases lt_trichotomy ‖R.b θ‖ 1 with h | h | h
  · rw [if_neg h.ne, if_neg h.not_gt, if_neg (one_lt_inv₀ hb |>.2 h).ne',
      if_pos ((one_lt_inv₀ hb).2 h), inv_pow, inv_inv]
  · simp [h]
  · have h' : ‖R.b θ‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
    rw [if_neg h.ne', if_pos h, if_neg h'.ne, if_neg h'.not_gt, inv_pow]

lemma sc_cj (t : ℕ) (θ : R.Θ) : R.sc t (R.cj θ) = starRingEnd ℂ (R.sc t θ) := by
  unfold Roots.sc
  rw [R.hcj, Complex.norm_conj]
  split_ifs <;> simp

variable {R} (q : Bool → R.E)

/-- `W(q)` as a subspace. -/
def Wsub : Submodule ℂ R.V where
  carrier := {Z | R.W q Z}
  zero_mem' := by
    change R.W q 0
    funext θ
    simp [Roots.X, Roots.Y, Roots.ι]
  add_mem' {Z Z'} h h' := by
    change R.W q Z at h; change R.W q Z' at h'; change R.W q (Z + Z')
    funext θ
    have h1 := congrFun h θ; have h2 := congrFun h' θ
    simp only [Roots.W, Roots.X, Roots.Y, Roots.ι, Fintype.sum_bool, Pi.add_apply,
      Pi.mul_apply] at h1 h2 ⊢
    linear_combination h1 + h2
  smul_mem' a Z h := by
    change R.W q Z at h; change R.W q (a • Z)
    funext θ
    have h1 := congrFun h θ
    simp only [Roots.W, Roots.X, Roots.Y, Roots.ι, Fintype.sum_bool, Pi.add_apply,
      Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    linear_combination a * h1

lemma W_Lt (t : ℕ) (τ : R.I) : R.W q (R.Lt q t τ) := by
  obtain ⟨i, j, s, e⟩ := τ
  funext θ
  cases i <;> cases j <;>
    simp [Roots.Lt, Roots.G, Roots.gen, Roots.term, Roots.N, Roots.mk', Roots.X, Roots.Y,
      Roots.ι, sc_iv, iv_iv] <;> ring

variable {q}

lemma sym_Lt (hq : R.SymQ q) (t : ℕ) (τ : R.I) : Sym R.σ (R.Lt q t τ) := by
  obtain ⟨i, j, s, e⟩ := τ
  rintro ⟨⟨side, r⟩, θ⟩
  unfold Roots.Lt
  generalize R.term t (i, j, s, e) = c
  obtain ⟨i, j, l⟩ := c
  cases side <;> cases r <;> cases i <;> cases j <;>
    simp [Roots.σ, Roots.G, Roots.gen, Roots.N, Roots.mk', Roots.ι,
      Roots.pw, sc_cj, iv_cj, R.hcj, hq _ θ]

variable (q)

lemma continuousAt_coef {ω : R.E} (hω : R.Phase ω) (τ : R.I) (side : Bool) (θ : R.Θ) :
    ContinuousAt (fun ω => R.coef ω τ side θ) ω := by
  unfold Roots.coef
  by_cases h : ‖R.b θ‖ = 1
  · simp only [h, if_true]
    have hc : ContinuousAt (fun ω : R.E => ω θ * (R.b θ ^ (τ.2.2.1 : ℕ))⁻¹) ω :=
      (continuous_apply θ).continuousAt.mul continuousAt_const
    split_ifs
    · exact hc
    · refine hc.inv₀ (mul_ne_zero ?_ (inv_ne_zero (pow_ne_zero _ (b_ne R θ))))
      exact norm_ne_zero_iff.1 (by rw [(hω.2 θ).1 h]; exact one_ne_zero)
  · simp only [h, if_false]
    exact continuousAt_const

lemma continuousOn_L : ContinuousOn (R.L q) {ω | R.Phase ω} := fun ω hω => by
  refine ContinuousAt.continuousWithinAt (continuousAt_pi.2 fun τ => continuousAt_pi.2 ?_)
  rintro ⟨⟨side, r⟩, θ⟩
  have h0 := continuousAt_coef hω τ side θ
  cases side
  · change ContinuousAt (fun ω => if r = τ.1 then R.coef ω τ false θ * q τ.2.1 θ else 0) ω
    by_cases h : r = τ.1
    · simp only [h, if_true]; exact h0.mul continuousAt_const
    · simp only [h, if_false]; exact continuousAt_const
  · change ContinuousAt (fun ω => if r = τ.2.1 then R.coef ω τ true θ * q τ.1 θ else 0) ω
    by_cases h : r = τ.2.1
    · simp only [h, if_true]; exact h0.mul continuousAt_const
    · simp only [h, if_false]; exact continuousAt_const

/-- Lemma 8.4, from Lemmas 8.1 and 8.2. -/
theorem uniform_of_span (hS : Contract.Span) : Contract.Uniform := by
  intro R q ha hq
  obtain ⟨⟨C₁, β, hβ, hC⟩, hph, hK, hL⟩ := hS R q ha hq
  have hspan : ∀ ω ∈ {ω | R.Phase ω}, Submodule.span ℂ (Set.range (R.L q ω)) = Wsub q :=
    fun ω hω => le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun τ => ((hL ω hω).1 τ).1))
      fun Z hZ => (mem_span_iff _ _).2 ((hL ω hω).2 Z hZ)
  obtain ⟨κ, hκ, ε, hε, hsol⟩ := solvable_compact (Wsub q) hK (continuousOn_L q) hspan
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuousOn_L q)
  have hlim : Tendsto (fun t : ℕ => C₁ / β ^ t) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (zero_le_one.trans hβ.le))
        (inv_lt_one_of_one_lt₀ hβ)).const_mul C₁
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds hε))
  refine ⟨max t₁ (2 * Fintype.card R.Θ), κ, max B 0 + ε, le_max_right _ _, hκ, by positivity,
    fun t ht => ?_⟩
  have hd : Fintype.card R.Θ ≤ t := by omega
  have hnear : ‖R.Lt q t - R.L q (R.phase t)‖ ≤ ε :=
    (pi_norm_le_iff_of_nonneg hε.le).2 fun τ => (hC t hd τ).trans (ht₁ t (le_of_max_le_left ht))
  refine ⟨fun τ => ?_, fun Z hZ hZs => ?_⟩
  · have h1 : ‖R.Lt q t τ - R.L q (R.phase t) τ‖ ≤ ε := (norm_le_pi_norm _ τ).trans hnear
    have h2 : ‖R.L q (R.phase t) τ‖ ≤ max B 0 :=
      ((norm_le_pi_norm _ τ).trans (hB _ (hph t))).trans (le_max_left _ _)
    linarith [norm_le_norm_sub_add (R.Lt q t τ) (R.L q (R.phase t) τ)]
  · obtain ⟨c, hc, hn⟩ := hsol _ (hph t) _ hnear (W_Lt q t) Z hZ
    exact real_sol (sym_Lt hq t) hZs hc hn

end
end Fried.Full.Inverse
