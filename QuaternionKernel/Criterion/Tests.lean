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

public import QuaternionKernel.Criterion.Mass
public import QuaternionKernel.Crit.Tests.Regular
public import QuaternionKernel.Crit.Criterion.Asymp

/-! Lemma 14 and Proposition 20 over an arbitrary family of weights. -/

@[expose] public section

namespace QuaternionKernel.Criterion

open Crit Crit.Tests Finset

variable {Γ : Type} [Group Γ] {μ : ℕ → Γ → ℝ}

/-- The weighted sum of the function of a test is controlled by the decay on constituents. -/
theorem sum_fn_le (hμ : IsWeights μ) {H : Subgroup Γ} (t : Test H) (T : ℕ) {R : ℝ}
    (hR : 0 ≤ R)
    (hdec : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [FiniteDimensional ℂ E] (σ : URep H E), Displacing σ t.η →
        ∀ v : E, ‖avg μ T σ v‖ ≤ R * ‖v‖) :
    ∑ h ∈ subSupp hμ H T, μ T h * t.fn (t.hom h) ≤ R * Real.sqrt (Fintype.card t.Q) := by
  set σ : URep H (EuclideanSpace ℂ t.Q) := (reg t.Q).comp t.hom
  set s := subSupp hμ H T
  set w : H → ℂ := fun h => μ T h
  have key := norm_le_of_irreducible (reg t.Q) (average σ s w)
    (fun W hW v hv => by
      rw [average_apply]
      exact W.sum_mem fun h _ => W.smul_mem _ (hW (t.hom h) v hv))
    hR (stable_up_translateSpan t.fn) (fun W hle hW v hv => ?_) (vec t.fn) (vec_mem t.fn)
  · have hval : average σ s w (vec t.fn) 1 =
        ((∑ h ∈ s, μ T h * t.fn (t.hom h) : ℝ) : ℂ) := by
      rw [average_apply, WithLp.ofLp_sum, Finset.sum_apply]
      simp [σ, w, vec]
    refine le_trans ?_ ((PiLp.norm_apply_le _ 1).trans (key.trans
      (mul_le_mul_of_nonneg_left (norm_vec_le t.fn_mem) hR)))
    rw [hval, Complex.norm_real]; exact le_abs_self _
  · have := hdec W _ (displacing_restrict t.hom t.hom_surjective t.displacing hle hW) ⟨v, hv⟩
    have e : ((avg μ T (hW.2.1.restrict.comp t.hom) ⟨v, hv⟩ : W) : EuclideanSpace ℂ t.Q) =
        average σ s w v := by
      rw [average_apply, avg_eq_sum hμ, Submodule.coe_sum]
      rfl
    rw [← e]
    exact this

theorem mass_lift_le (hμ : IsWeights μ) {H : Subgroup Γ} (t : Test H) (T : ℕ) :
    mass μ T t.lift ≤ t.θ * mass μ T Set.univ +
      ∑ h ∈ subSupp hμ H T, μ T h * t.fn (t.hom h) := by
  classical
  have hsub : ∀ F : Γ → ℝ, ∑ h ∈ subSupp hμ H T, F h = ∑ g ∈ supp hμ T with g ∈ H, F g :=
    fun F => sum_subtype_eq_sum_filter F
  have e : mass μ T t.lift = ∑ h ∈ subSupp hμ H T,
      t.event.indicator (fun _ => (1 : ℝ)) (t.hom h) * μ T h := by
    rw [mass_eq_sum hμ, ← sum_subset (filter_subset (· ∈ H) _), ← hsub]
    · refine sum_congr rfl fun h _ => ?_
      by_cases he : t.hom h ∈ t.event
      · rw [ite_eq_left (show (h : Γ) ∈ t.lift from ⟨h.2, he⟩), Set.indicator_of_mem he, one_mul]
      · rw [ite_eq_right (show (h : Γ) ∉ t.lift from fun ⟨_, h'⟩ => he h'),
          Set.indicator_of_notMem he, zero_mul]
    · intro g _ hg
      exact ite_eq_right fun ⟨h, _⟩ => hg (mem_filter.mpr ⟨‹_›, h⟩)
  have htot : ∑ h ∈ subSupp hμ H T, μ T h ≤ mass μ T Set.univ := by
    rw [hsub (μ T), mass_univ hμ]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun g _ _ => (hμ T).2 g
  rw [e]
  calc _ ≤ ∑ h ∈ subSupp hμ H T, (t.θ * μ T h + μ T h * t.fn (t.hom h)) :=
        sum_le_sum fun h _ => by
          have := mul_le_mul_of_nonneg_right (t.majorize (t.hom h)) ((hμ T).2 h)
          linarith
    _ = t.θ * ∑ h ∈ subSupp hμ H T, μ T h + ∑ h ∈ subSupp hμ H T, μ T h * t.fn (t.hom h) := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ _ := by gcongr; exact t.θ_nonneg

/-- **Lemma 14.** -/
theorem Decay.testBound (h : Decay μ) : TestBound μ := by
  obtain ⟨hμ, C₀, C₂, c, hC₀, hC₂, hc, htot, hdec⟩ := h
  refine ⟨C₀, C₂, c, hC₀, hC₂, hc, htot, fun H _ _ t T hT => ?_⟩
  have h1 := mass_lift_le hμ t T
  have h2 := sum_fn_le hμ t T (R := C₂ * Real.sqrt H.index * rate c t.η H.index T)
    (by have := rate_pos c t.η H.index T; positivity)
    fun E _ _ _ σ hσ => hdec H E σ t.η t.η_pos t.η_le_one hσ T hT
  have h3 := mul_le_mul_of_nonneg_left (htot T hT) t.θ_nonneg
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  unfold rate at h2
  linarith

/-- **Proposition 20.** -/
theorem noCover {L : Type} {size : L → ℝ} {good : L → Set Γ} (hμ : IsWeights μ)
    (htests : TestBound μ) (hsup : Supply μ size good) : NoCover size good := by
  intro C₁ C₈ C₉ c₁₀ hC₁ hC₈ hC₉ hc₁₀
  obtain ⟨C₀, C₂, c, hC₀, hC₂, hc, -, hbound⟩ := htests
  obtain ⟨C₃, T₁, hgood⟩ := hsup C₁ hC₁
  refine Filter.eventually_atTop.1 ?_
  filter_upwards [Criterion.eventually_testBound_lt C₃ T₁ (by linarith : 0 ≤ C₈)
    (by linarith : 0 ≤ C₉) hc₁₀ hC₀.le hC₂.le hc, Filter.eventually_ge_atTop (1 : ℝ)] with
    X ⟨hT₁, hXT, hT, U, hU, hlt, hle⟩ hX l H m t hadm hcov
  obtain ⟨hsize, hN, hFI, hidx, hm, ht⟩ := hadm
  set T := Criterion.walkLen C₈ C₉ X
  have h1 : (T : ℝ) ^ (-C₃) ≤ mass μ T (good l) :=
    hgood T hT₁ l (hsize.trans (Real.rpow_le_rpow (by linarith) hXT (by linarith)))
  have hidx1 : (1 : ℝ) ≤ H.index := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
  have h2 : ∀ i, mass μ T (t i).lift ≤ U := by
    intro i
    obtain ⟨hθ, hcard, hη⟩ := ht i
    refine (hbound H (t i) T hT).trans (le_trans (le_of_eq ?_)
      (hle H.index (Fintype.card (t i).Q) (t i).θ (t i).η hidx1 hidx ?_ hcard hθ hη))
    · unfold Criterion.testBound; congr 3; ring
    · exact_mod_cast Fintype.card_pos
  have h3 : mass μ T (good l) ≤ X ^ C₈ * U := by
    calc mass μ T (good l) ≤ ∑ i, mass μ T (t i).lift := mass_le_sum hμ _ hcov
      _ ≤ ∑ _i : Fin m, U := sum_le_sum fun i _ => h2 i
      _ = m * U := by simp
      _ ≤ X ^ C₈ * U := by gcongr
  linarith

theorem Decay.noCover {L : Type} {size : L → ℝ} {good : L → Set Γ} (h : Decay μ)
    (hsup : Supply μ size good) : NoCover size good :=
  QuaternionKernel.Criterion.noCover h.1 h.testBound hsup

end QuaternionKernel.Criterion
