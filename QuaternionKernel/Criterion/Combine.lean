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
public import QuaternionKernel.Crit.Tests.Decay

/-! Building `Decay` from a contraction per step, and adding decaying families. -/

@[expose] public section

namespace QuaternionKernel.Criterion

open Crit Finset

set_option linter.unusedSectionVars false

variable {Γ : Type} [Group Γ] {μ : ℕ → Γ → ℝ}

/-- `Decay` with explicit constants. -/
def DecayWith (μ : ℕ → Γ → ℝ) (C₀ C₂ c : ℝ) : Prop :=
  IsWeights μ ∧ (∀ T : ℕ, 1 ≤ T → mass μ T Set.univ ≤ C₀) ∧
    ∀ (H : Subgroup Γ) [H.FiniteIndex]
      (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      (σ : URep H E) (η : ℝ), 0 < η → η ≤ 1 → Displacing σ η →
      ∀ T : ℕ, 1 ≤ T → ∀ v : E,
        ‖avg μ T σ v‖ ≤ C₂ * Real.sqrt H.index * rate c η H.index T * ‖v‖

theorem DecayWith.decay {C₀ C₂ c : ℝ} (h : DecayWith μ C₀ C₂ c) (hc : 0 < c) : Decay μ := by
  obtain ⟨hμ, htot, hdec⟩ := h
  refine ⟨hμ, max C₀ 1, max C₂ 1, c, by positivity, by positivity, hc,
    fun T hT => (htot T hT).trans (le_max_left _ _), ?_⟩
  intro H _ E _ _ _ σ η h0 h1 hσ T hT v
  refine (hdec H E σ η h0 h1 hσ T hT v).trans ?_
  have := rate_pos c η H.index T
  gcongr
  exact le_max_left _ _

theorem Decay.with' (h : Decay μ) : ∃ C₀ C₂ c : ℝ, 0 < c ∧ DecayWith μ C₀ C₂ c :=
  let ⟨hμ, C₀, C₂, c, _, _, hc, htot, hdec⟩ := h
  ⟨C₀, C₂, c, hc, hμ, htot, hdec⟩

theorem one_le_index (H : Subgroup Γ) [H.FiniteIndex] : (1 : ℝ) ≤ H.index := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr Subgroup.index_ne_zero_of_finite

/-- The gap per step, capped so that it is at most `1`. -/
noncomputable def gapOf (c η : ℝ) (n : ℕ) : ℝ := min c 1 * η ^ 2 / (n : ℝ) ^ 3

theorem gapOf_le {c η : ℝ} {n : ℕ} (hn : (1 : ℝ) ≤ n) (h0 : 0 < η) (h1 : η ≤ 1) :
    gapOf c η n ≤ 1 ∧ gapOf c η n ≤ c * η ^ 2 / (n : ℝ) ^ 3 := by
  unfold gapOf
  refine ⟨?_, by gcongr; exact min_le_left _ _⟩
  rw [div_le_one (by positivity)]
  calc min c 1 * η ^ 2 ≤ 1 * 1 ^ 2 := by gcongr; exact min_le_right _ _
    _ ≤ _ := by rw [one_pow, one_mul]; exact one_le_pow₀ hn

theorem pow_gapOf_le {c η : ℝ} {n : ℕ} (hn : (1 : ℝ) ≤ n) (h0 : 0 < η) (h1 : η ≤ 1) (T : ℕ) :
    (1 - gapOf c η n) ^ T ≤ rate (min c 1) η n T := by
  refine (Tests.one_sub_pow_le_exp (gapOf_le hn h0 h1).1 T).trans_eq ?_
  unfold rate gapOf; congr 1; ring

/-- Averages over any finite set containing the support. -/
theorem avg_eq_sum_of (T : ℕ) {H : Subgroup Γ} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (σ : URep H E) (v : E) (s : Finset H)
    (hs : ∀ h : H, μ T h ≠ 0 → h ∈ s) : avg μ T σ v = ∑ h ∈ s, (μ T h : ℂ) • σ h v := by
  refine finsum_eq_sum_of_support_subset _ fun h hh => hs h fun h0 => hh ?_
  simp [h0]

theorem isWeights_sum {ι : Type} (s : Finset ι) {ν : ι → ℕ → Γ → ℝ}
    (h : ∀ i ∈ s, IsWeights (ν i)) : IsWeights fun T g => ∑ i ∈ s, ν i T g := by
  intro T
  refine ⟨(s.finite_toSet.biUnion fun i hi => (h i hi T).1).subset fun g hg => ?_,
    fun g => sum_nonneg fun i hi => (h i hi T).2 g⟩
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero hg
  exact Set.mem_biUnion hi hne

theorem mass_sum {ι : Type} (s : Finset ι) {ν : ι → ℕ → Γ → ℝ}
    (h : ∀ i ∈ s, IsWeights (ν i)) (T : ℕ) (A : Set Γ) :
    mass (fun T g => ∑ i ∈ s, ν i T g) T A = ∑ i ∈ s, mass (ν i) T A :=
by
  classical
  set F := supp (isWeights_sum s h) T
  have key : ∀ ν' : ℕ → Γ → ℝ, (∀ g, ν' T g ≠ 0 → g ∈ F) →
      mass ν' T A = ∑ g ∈ F with g ∈ A, ν' T g := fun ν' hν' =>
    finsum_mem_eq_sum_of_subset _ (fun g hg => mem_filter.2 ⟨hν' g hg.2, hg.1⟩)
      fun g hg => (mem_filter.1 hg).2
  rw [key _ fun g hg => (mem_supp _).2 hg, sum_comm]
  refine sum_congr rfl fun i hi => (key _ fun g hg => (mem_supp _).2 ?_).symm
  exact (sum_pos' (fun j hj => (h j hj T).2 g) ⟨i, hi, ((h i hi T).2 g).lt_of_ne' hg⟩).ne'

/-- Finite sums of decaying families decay. -/
theorem Decay.sum {ι : Type} (s : Finset ι) {ν : ι → ℕ → Γ → ℝ} (h : ∀ i ∈ s, Decay (ν i)) :
    Decay fun T g => ∑ i ∈ s, ν i T g := by
  classical
  have h' : ∀ i : s, ∃ C₀ C₂ c : ℝ, 0 < c ∧ DecayWith (ν i) C₀ C₂ c := fun i => (h i i.2).with'
  choose C₀ C₂ c hc hd using h'
  have hw : ∀ i ∈ s, IsWeights (ν i) := fun i hi => (h i hi).1
  -- a common rate
  obtain ⟨c', hc', hle⟩ : ∃ c' : ℝ, 0 < c' ∧ ∀ i, c' ≤ c i := by
    rcases isEmpty_or_nonempty s with hs | hs
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min c
      exact ⟨c i, hc i, hi⟩
  refine DecayWith.decay (C₀ := ∑ i, C₀ i) (C₂ := ∑ i, max (C₂ i) 0) ⟨isWeights_sum s hw,
    fun T hT => ?_, ?_⟩ hc'
  · rw [mass_sum s hw, ← sum_coe_sort]
    exact sum_le_sum fun i _ => (hd i).2.1 T hT
  intro H _ E _ _ _ σ η h0 h1 hσ T hT v
  set F := subSupp (isWeights_sum s hw) H T
  have hF : ∀ i : s, ∀ g : H, ν i T g ≠ 0 → g ∈ F := fun i g hg => (mem_subSupp _).2
    (sum_pos' (fun j hj => (hw j hj T).2 g) ⟨i, i.2, ((hw i i.2 T).2 g).lt_of_ne' hg⟩).ne'
  rw [avg_eq_sum_of T σ v F fun g hg => (mem_subSupp _).2 hg]
  simp only [Complex.ofReal_sum, sum_smul]
  rw [sum_comm, ← sum_coe_sort, sum_mul, sum_mul, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← avg_eq_sum_of T σ v F (hF i)]
  refine ((hd i).2.2 H E σ η h0 h1 hσ T hT v).trans ?_
  have := rate_pos (c i) η H.index T
  have := rate_anti (hle i) η H.index T
  gcongr
  exact le_max_left _ _

end QuaternionKernel.Criterion
