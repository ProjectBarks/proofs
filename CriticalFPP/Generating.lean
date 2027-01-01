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

public import CriticalFPP.Subdivision

/-!
# From generating functions to means and tails

The generating function bounds imply the bound on the mean and the Chernoff tail bound.
-/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CriticalFPP.Proof
open Finset Real MeasureTheory ProbabilityTheory Filter Topology
open Classical

noncomputable section

/-! ### From generating functions to the full set of bounds -/

/-- Generating function bounds for `T` under `P`, relative to `g`. -/
def GenB {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : Ω → ℕ) (g : ℝ) : Prop :=
  (∀ z : ℝ, 0 < z → z < 1 → Integrable (fun ω => z ^ T ω) P ∧ g ^ (1 - z) ≤ ∫ ω, z ^ T ω ∂P) ∧
  (∀ z : ℝ, 1 < z → Integrable (fun ω => z ^ T ω) P ∧ ∫ ω, z ^ T ω ∂P ≤ g ^ (1 - z))

lemma measurable_comp {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℕ} (hT : Measurable T)
    (f : ℕ → ℝ) : Measurable fun ω => f (T ω) := (measurable_of_countable f).comp hT

lemma int_ind {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] {T : Ω → ℕ}
    (hT : Measurable T) (Q : ℕ → Prop) :
    Integrable (fun ω => ind (Q (T ω))) P ∧
      ∫ ω, ind (Q (T ω)) ∂P = P.real {ω | Q (T ω)} := by
  have hs : MeasurableSet {ω | Q (T ω)} := hT (MeasurableSet.of_discrete (s := {n | Q n}))
  have : (fun ω => ind (Q (T ω))) = Set.indicator {ω | Q (T ω)} fun _ => (1 : ℝ) := by
    ext ω; by_cases h : Q (T ω) <;> simp [ind, h]
  rw [this]
  exact ⟨(integrable_const _).indicator hs, by rw [integral_indicator_const _ hs]; simp⟩

lemma rpow_one_sub {g : ℝ} (hg : 0 < g) (z : ℝ) : g ^ (1 - z) = exp ((z - 1) * -log g) := by
  rw [rpow_def_of_pos hg]; congr 1; ring

lemma bern (t : ℕ) {h : ℝ} (hh : 0 ≤ h) : t * h ≤ (1 + h) ^ t - 1 := by
  have := one_add_mul_le_pow (a := h) (by linarith) t
  linarith

lemma mean_of_gen {m μ : ℝ} (hμ : 0 ≤ μ)
    (h : ∀ t : ℝ, 0 < t → t * m ≤ exp (t * μ) - 1) : m ≤ μ := by
  have key : ∀ t : ℝ, 0 < t → t * μ < 1 → m * (1 - t * μ) ≤ μ := by
    intro t ht htμ
    have h1 := h t ht
    have h2 := exp_bound_div_one_sub_of_interval (mul_nonneg ht.le hμ) htμ
    have hpos : 0 < 1 - t * μ := by linarith
    rw [le_div_iff₀ hpos] at h2
    have h3 : t * (m * (1 - t * μ)) ≤ t * μ := by
      nlinarith [mul_le_mul_of_nonneg_right h1 hpos.le]
    exact le_of_mul_le_mul_left h3 ht
  have hc : Tendsto (fun t : ℝ => m * (1 - t * μ)) (𝓝[>] 0) (𝓝 (m * (1 - 0 * μ))) :=
    ((by fun_prop : Continuous fun t : ℝ => m * (1 - t * μ)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  simp only [zero_mul, sub_zero, mul_one] at hc
  refine le_of_tendsto hc ?_
  have hlt : (0 : ℝ) < 1 / (μ + 1) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hlt] with t ht
  refine key t ht.1 ?_
  have := (lt_div_iff₀ (by linarith : 0 < μ + 1)).1 ht.2
  nlinarith [ht.1]

lemma chernoff_eq {μ k : ℝ} (hμ : 0 < μ) (hk : μ < k) :
    exp ((k / μ - 1) * μ) / (k / μ) ^ k = tailBound μ k := by
  have hk0 : 0 < k := hμ.trans hk
  unfold tailBound
  rw [rpow_def_of_pos (by positivity), rpow_def_of_pos (by positivity), ← exp_sub, ← exp_add,
    log_div hk0.ne' hμ.ne', log_div (by positivity) hk0.ne', log_mul (exp_pos 1).ne' hμ.ne',
    log_exp]
  congr 1; field_simp; ring

lemma tail_of_gen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → ℕ} (hT : Measurable T) {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (h : GenB P T g) :
    TailControl P T (-log g) := by
  intro k hk
  set μ := -log g with hμdef
  have hμ : 0 ≤ μ := neg_nonneg.2 (log_nonpos hg.le hg1)
  have hk0 : 0 < k := hμ.trans_lt hk
  obtain ⟨hi, he⟩ := int_ind P hT fun n => k ≤ (n : ℝ)
  rw [← he]
  have markov : ∀ z : ℝ, 1 < z → ∫ ω, ind (k ≤ (T ω : ℝ)) ∂P ≤ exp ((z - 1) * μ) / z ^ k := by
    intro z hz
    have hz0 : 0 < z := by linarith
    obtain ⟨hz1, hz2⟩ := h.2 z hz
    rw [rpow_one_sub hg] at hz2
    rw [le_div_iff₀ (rpow_pos_of_pos hz0 _), mul_comm, ← integral_const_mul]
    refine le_trans (integral_mono (hi.const_mul _) hz1 fun ω => ?_) hz2
    by_cases hc : k ≤ (T ω : ℝ)
    · simp only [ind_pos hc, mul_one]
      rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le hz.le hc
    · simp only [ind_neg hc, mul_zero]; positivity
  rcases hμ.eq_or_lt with h0 | hpos
  · have : tailBound μ k = 0 := by
      rw [tailBound, ← h0, mul_zero, zero_div, zero_rpow hk0.ne', mul_zero]
    rw [this]
    by_contra hcon
    rw [not_le] at hcon
    set c := ∫ ω, ind (k ≤ (T ω : ℝ)) ∂P
    set z := max 2 ((2 / c) ^ (1 / k)) with hzdef
    have hz : 1 < z := lt_of_lt_of_le one_lt_two (le_max_left _ _)
    have h1 := markov z hz
    rw [← h0, mul_zero, exp_zero, le_div_iff₀ (by positivity)] at h1
    have h2 : 2 / c ≤ z ^ k := by
      have := rpow_le_rpow (by positivity) (le_max_right 2 ((2 / c) ^ (1 / k))) hk0.le
      rwa [← rpow_mul (by positivity), one_div_mul_cancel hk0.ne', rpow_one] at this
    rw [div_le_iff₀ hcon] at h2
    linarith
  · rw [← chernoff_eq hpos hk]
    exact markov _ ((one_lt_div hpos).2 hk)

lemma bounds_of_gen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → ℕ} (hT : Measurable T) (h : 0 < P.real {ω | T ω = 0} → GenB P T (P.real {ω | T ω = 0})) :
    GraphBounds P T := by
  intro hg
  have hG := h hg
  change _ ∧ _ ≤ -log (P.real {ω | T ω = 0}) ∧ _
  set g := P.real {ω | T ω = 0}
  set μ := -log g
  have hg1 : g ≤ 1 := measureReal_le_one
  have hμ : 0 ≤ μ := neg_nonneg.2 (log_nonpos hg.le hg1)
  have hint : Integrable (fun ω => (T ω : ℝ)) P := by
    obtain ⟨h2, _⟩ := hG.2 (1 + 1) (by norm_num)
    refine h2.mono' (measurable_comp hT (fun n => (n : ℝ))).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    linarith [bern (T ω) zero_le_one]
  refine ⟨hint, mean_of_gen hμ fun t ht => ?_, hG.1, hG.2, tail_of_gen hT hg hg1 hG⟩
  obtain ⟨h2, h3⟩ := hG.2 (1 + t) (by linarith)
  rw [rpow_one_sub hg, add_sub_cancel_left] at h3
  rw [← integral_const_mul]
  refine le_trans (integral_mono (hint.const_mul t) (h2.sub (integrable_const 1))
    fun ω => ?_) ?_
  · change t * T ω ≤ (1 + t) ^ T ω - 1
    rw [mul_comm]; exact bern _ ht.le
  · simp only [Pi.sub_apply]
    rw [integral_sub h2 (integrable_const 1)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact sub_le_sub_right h3 1

/-! ### Grouping coins -/

section Group
variable {E : Type*} [Fintype E] {N : ℕ}

lemma prod_ind {α : Type*} (x y : E → α) : ∏ e, ind (x e = y e) = ind (x = y) := by
  by_cases h : x = y
  · subst h; simp [ind]
  · rw [ind_neg h]
    obtain ⟨e, he⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ e) (ind_neg he)

lemma ex_push {α : Type*} (r : E → ℝ) (h : E → (Fin N → Bool) → α) (B : E → Finset α)
    (hB : ∀ e v, h e v ∈ B e) (f : (E → α) → ℝ) :
    ex (fun i : E × Fin N => r i.1) (fun ω => f fun e => h e fun j => ω (e, j)) =
      ∑ x ∈ Fintype.piFinset B, (∏ e, ex (fun _ : Fin N => r e) fun v => ind (h e v = x e)) * f x := by
  have : ∀ x : E → α, (∏ e, ex (fun _ : Fin N => r e) fun v => ind (h e v = x e)) * f x =
      ex (fun i : E × Fin N => r i.1) fun ω => f x * ind ((fun e => h e fun j => ω (e, j)) = x) := by
    intro x
    rw [ex_mul_left, mul_comm, ← ex_group (N := N) r fun e v => ind (h e v = x e)]
    simp only [prod_ind]
  simp_rw [this]
  rw [← ex_sum]
  refine ex_congr _ fun ω => ?_
  simp only [ind, mul_ite, mul_one, mul_zero, sum_ite_eq, Fintype.mem_piFinset]
  rw [ite_eq_left fun e => hB e _]

end Group
end
end CriticalFPP.Proof

