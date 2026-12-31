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
public import Fried.Core.Rounding

/-! Lemma 8.3 in uniform form: near a linear system, systems of no larger rank have uniformly
bounded solutions. -/

@[expose] public section


set_option linter.unusedSectionVars false

namespace Fried.Full.Inverse

open Finset Module
open Fried.Core.Build (combL comb_sub_left norm_comb_le rcomb_re symm_of_sym)

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

lemma range_combL (g : I → J → ℂ) :
    LinearMap.range (combL g) = Submodule.span ℂ (Set.range g) :=
  Fintype.range_linearCombination ℂ g

lemma mem_span_iff (g : I → J → ℂ) (w : J → ℂ) :
    w ∈ Submodule.span ℂ (Set.range g) ↔ ∃ c, comb g c = w := by
  rw [← range_combL]; rfl

/-- Near `g0`, the rank does not drop, and where it does not rise complex solutions stay
uniformly bounded. -/
lemma stable_span (g0 : I → J → ℂ) :
    ∃ κ > 0, ∃ ε > 0, ∀ g : I → J → ℂ, (∀ i, ‖g i - g0 i‖ ≤ ε) →
      finrank ℂ (Submodule.span ℂ (Set.range g0)) ≤ finrank ℂ (Submodule.span ℂ (Set.range g)) ∧
      (finrank ℂ (Submodule.span ℂ (Set.range g)) ≤ finrank ℂ (Submodule.span ℂ (Set.range g0)) →
        ∀ w ∈ Submodule.span ℂ (Set.range g), ∃ c, comb g c = w ∧ ‖c‖ ≤ κ * ‖w‖) := by
  rw [← range_combL g0]
  set S0 := LinearMap.range (combL g0) with hS0
  obtain ⟨R0, hR0⟩ := (combL g0).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  obtain ⟨R, hR⟩ := R0.exists_extend
  have hR' : ∀ u ∈ S0, comb g0 (R u) = u := fun u hu => by
    have h1 : R u = R0 ⟨u, hu⟩ := LinearMap.congr_fun hR ⟨u, hu⟩
    rw [h1]; exact congrArg Subtype.val (LinearMap.congr_fun hR0 ⟨u, hu⟩)
  let R' := LinearMap.toContinuousLinearMap R
  set K := ‖R'‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have hKb : ∀ w, ‖R w‖ ≤ K * ‖w‖ := fun w =>
    (R'.le_opNorm w).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  set N : ℝ := Fintype.card I + 1 with hN
  have hN0 : 0 < N := by positivity
  refine ⟨2 * K, by positivity, 1 / (2 * N * K), by positivity, fun g hg => ?_⟩
  rw [← range_combL g]
  let A : S0 →ₗ[ℂ] (J → ℂ) := combL g ∘ₗ R ∘ₗ S0.subtype
  have hA : ∀ u : S0, ‖A u - u‖ ≤ ‖(u : J → ℂ)‖ / 2 := by
    intro u
    have : A u - u = comb (g - g0) (R u) := by
      conv_lhs => rw [← hR' u u.2]
      exact comb_sub_left _ _ _
    rw [this]
    refine (norm_comb_le _ _ (by positivity) (by positivity)
      (fun i => (norm_le_pi_norm _ i).trans (hKb u)) hg).trans ?_
    calc (Fintype.card I : ℝ) * (K * ‖(u : J → ℂ)‖ * (1 / (2 * N * K))) ≤
          N * (K * ‖(u : J → ℂ)‖ * (1 / (2 * N * K))) := by
          gcongr; linarith
      _ = ‖(u : J → ℂ)‖ / 2 := by field_simp
  have hA2 : ∀ u : S0, ‖(u : J → ℂ)‖ ≤ 2 * ‖A u‖ := by
    intro u
    have := norm_sub_norm_le (u : J → ℂ) (A u)
    rw [norm_sub_rev] at this
    linarith [hA u]
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have := hA2 u
    rw [hu, norm_zero, mul_zero] at this
    exact Subtype.ext (norm_le_zero_iff.1 this)
  have hle : LinearMap.range A ≤ LinearMap.range (combL g) := LinearMap.range_comp_le_range _ _
  have hfr : finrank ℂ (LinearMap.range A) = finrank ℂ S0 := LinearMap.finrank_range_of_inj hinj
  refine ⟨hfr ▸ Submodule.finrank_mono hle, fun hr w hw => ?_⟩
  rw [← Submodule.eq_of_le_of_finrank_le hle (hfr ▸ hr)] at hw
  obtain ⟨u, rfl⟩ := hw
  refine ⟨R u, rfl, (hKb u).trans ?_⟩
  have := mul_le_mul_of_nonneg_left (hA2 u) hK0.le
  linarith

/-- Real parts of a complex solution solve a symmetric system. -/
lemma real_sol {σ : J → J} {g : I → J → ℂ} (hg : ∀ i, Sym σ (g i)) {w : J → ℂ} (hw : Sym σ w)
    {c : I → ℂ} {κ : ℝ} (hc : comb g c = w) (hn : ‖c‖ ≤ κ * ‖w‖) :
    ∃ c : I → ℝ, rcomb g c = w ∧ ‖c‖ ≤ κ * ‖w‖ := by
  refine ⟨fun i => (c i).re, ?_, ?_⟩
  · have := rcomb_re g hg c
    change rcomb g _ = _ at this
    rw [this]
    change Core.Build.symm σ (comb g c) = w
    rw [hc]; exact symm_of_sym hw
  · exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hn)).2 fun i =>
      (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm c i).trans hn)

/-- Lemma 8.3 in uniform form. -/
theorem persist : Contract.Persist := by
  intro I J _ _ σ _ g0 _
  obtain ⟨κ, hκ, ε, hε, h⟩ := stable_span g0
  refine ⟨κ, hκ, ε, hε, fun g hg hgs hr w hw hws => ?_⟩
  obtain ⟨c, hc, hn⟩ := (h g hg).2 hr w hw
  exact real_sol hgs hws hc hn

end
end Fried.Full.Inverse
