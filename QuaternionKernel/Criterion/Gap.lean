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

public import QuaternionKernel.Criterion.Combine
public import QuaternionKernel.Crit.Gap.Main

/-!
# Lemma 13 for an abstract sequence of sections

A section at time `t` is seen only through its squared norm `N t` and its cell averages
`u t : Γ → E`. If the loss of norm controls the jumps of `u t` along a generating set and the
excess of `N t` over the averages, the norm decays exponentially.
-/

@[expose] public section

namespace QuaternionKernel.Criterion

open Crit Crit.Gap

variable {Γ : Type} [Group Γ]

/-- The data seen from one trajectory of sections in the representation induced from `σ`. -/
structure Traj {H : Subgroup Γ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (σ : URep H E) (S : Set Γ) (K : ℝ) where
  N : ℕ → ℝ
  u : ℕ → Γ → E
  N_nonneg : ∀ t, 0 ≤ N t
  drop : ∀ t, N (t + 1) ≤ N t
  equiv : ∀ t (h : H) g, u t (h * g) = σ h (u t g)
  excess : ∀ t, N t ≤ K * (csum H (fun g => ‖u t g‖ ^ 2) + (N t - N (t + 1)))
  jump : ∀ t g, ∀ s ∈ S, ‖u t (g * s) - u t g‖ ^ 2 ≤ K * (N t - N (t + 1))

/-- The constant produced by `Traj.poincare`. -/
def poincK (K : ℝ) : ℝ := 16 * K ^ 2 + K

theorem Traj.poincare {H : Subgroup Γ} [H.FiniteIndex] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {σ : URep H E} {S : Set Γ} {K η : ℝ} (P : Traj σ S K)
    (hS : Subgroup.closure S = ⊤) (hK : 0 ≤ K) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hσ : Displacing σ η) (t : ℕ) :
    η ^ 2 * P.N t ≤ poincK K * (H.index : ℝ) ^ 3 * (P.N t - P.N (t + 1)) := by
  have hn := one_le_index H
  have hn3 : (1 : ℝ) ≤ (H.index : ℝ) ^ 3 := one_le_pow₀ hn
  set D := P.N t - P.N (t + 1) with hD
  have hD0 : 0 ≤ D := sub_nonneg.2 (P.drop t)
  have hKD : 0 ≤ K * D := mul_nonneg hK hD0
  have hpt : ∀ g, η * ‖P.u t g‖ ≤ 4 * H.index * Real.sqrt (K * D) := by
    refine core_bound hS (fun h hh g => ?_) (fun h hh g g' => ?_) (Real.sqrt_nonneg _) hη0.le hη1
      (fun g s hs => Real.le_sqrt_of_sq_le (P.jump t g s hs)) (fun T hT => ?_)
    · rw [P.equiv t ⟨h, hh⟩, LinearIsometryEquiv.norm_map]
    · rw [P.equiv t ⟨h, hh⟩, P.equiv t ⟨h, hh⟩, ← map_sub, LinearIsometryEquiv.norm_map]
    · refine (displacing_of_ne_zero hσ hT (P.u t 1)).imp_right fun ⟨s, hs, hle⟩ => ⟨s, hs, ?_⟩
      have := P.equiv t s 1
      rw [mul_one] at this
      rwa [this]
  have hsq : ∀ g, η ^ 2 * ‖P.u t g‖ ^ 2 ≤ 16 * (H.index : ℝ) ^ 2 * (K * D) := fun g => by
    have := pow_le_pow_left₀ (by positivity) (hpt g) 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hKD] at this
    linarith
  have hsum : η ^ 2 * csum H (fun g => ‖P.u t g‖ ^ 2) ≤ 16 * (H.index : ℝ) ^ 3 * (K * D) := by
    rw [← csum_mul_left]
    exact (csum_le hsq).trans_eq (by ring)
  have hη2 : η ^ 2 ≤ (H.index : ℝ) ^ 3 := (pow_le_one₀ hη0.le hη1).trans hn3
  have h1 := mul_le_mul_of_nonneg_left (P.excess t) (sq_nonneg η)
  have h2 := mul_le_mul_of_nonneg_left hsum hK
  have h3 := mul_le_mul_of_nonneg_right hη2 hKD
  rw [← hD] at h1
  unfold poincK
  linarith

/-- The gap constant attached to `K`. -/
noncomputable def gapC (K : ℝ) : ℝ := 1 / (2 * (poincK K + 1))

theorem gapC_pos {K : ℝ} (hK : 0 ≤ K) : 0 < gapC K := by unfold gapC poincK; positivity

theorem Traj.decay_le {H : Subgroup Γ} [H.FiniteIndex] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {σ : URep H E} {S : Set Γ} {K η : ℝ} (P : Traj σ S K)
    (hS : Subgroup.closure S = ⊤) (hK : 0 ≤ K) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hσ : Displacing σ η) (T : ℕ) :
    Real.sqrt (P.N T) ≤ rate (gapC K) η H.index T * Real.sqrt (P.N 0) := by
  have hn := one_le_index H
  have hpK : 0 ≤ poincK K := by unfold poincK; positivity
  set a := gapC K * η ^ 2 / (H.index : ℝ) ^ 3 with ha
  have ha1 : a ≤ 1 := by
    have : gapC K ≤ 1 := by
      unfold gapC; rw [div_le_one (by positivity)]; linarith
    have h := (gapOf_le (c := gapC K) hn hη0 hη1).1
    rwa [gapOf, min_eq_left this] at h
  have hit := Tests.iterate_le_pow_mul (fun t : ℕ => t + 1) (fun t => Real.sqrt (P.N t))
    (fun _ => True) (sub_nonneg.2 ha1) (fun _ _ => trivial) (fun t _ => ?_) (x := 0) trivial T
  · have e : (fun t : ℕ => t + 1)^[T] 0 = T := by
      clear hit; induction T with
      | zero => rfl
      | succ T ih => rw [Function.iterate_succ_apply', ih]
    rw [e] at hit
    refine hit.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    refine (Tests.one_sub_pow_le_exp ha1 T).trans_eq ?_
    unfold rate; rw [ha]; congr 1; ring
  · exact sqrt_gap (P.N_nonneg t) hpK hη0 hη1 hn (P.drop t) (P.poincare hS hK hη0 hη1 hσ t)

/-- `Decay` from trajectories whose initial norm and readout are controlled. -/
theorem decay_of_traj {μ : ℕ → Γ → ℝ} {S : Set Γ} {K A C₀ : ℝ} (hμ : IsWeights μ)
    (hS : Subgroup.closure S = ⊤) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (htot : ∀ T, 1 ≤ T → mass μ T Set.univ ≤ C₀)
    (h : ∀ (H : Subgroup Γ) [H.FiniteIndex]
      (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      (σ : URep H E) (v : E), ∃ P : Traj σ S K, Real.sqrt (P.N 0) ≤ A * ‖v‖ ∧
        ∀ T, ‖avg μ T σ v‖ ≤ A * Real.sqrt (P.N T)) : Decay μ := by
  refine DecayWith.decay (C₂ := A * A) ⟨hμ, htot, ?_⟩ (gapC_pos hK)
  intro H _ E _ _ _ σ η h0 h1 hσ T _ v
  obtain ⟨P, hP0, hP⟩ := h H E σ v
  have hr := (rate_pos (gapC K) η H.index T).le
  have hs : 1 ≤ Real.sqrt H.index := Real.one_le_sqrt.2 (one_le_index H)
  calc ‖avg μ T σ v‖ ≤ A * Real.sqrt (P.N T) := hP T
    _ ≤ A * (rate (gapC K) η H.index T * (A * ‖v‖)) := by
        gcongr
        exact (P.decay_le hS hK h0 h1 hσ T).trans (mul_le_mul_of_nonneg_left hP0 hr)
    _ = A * A * 1 * rate (gapC K) η H.index T * ‖v‖ := by ring
    _ ≤ _ := by gcongr

end QuaternionKernel.Criterion
