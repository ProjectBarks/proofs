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

public import CubicKernel.Base

@[expose] public section

/-!
# The finite-level criterion (Proposition 13)

A finitely supported measure `μ X` on a group `Γ` that equidistributes in finite quotients
with error `C₃ √|Q| X^(-c₃)` and gives mass at least `c / log X` to the union of finitely
many sets `good v` forbids, for the heaviest of these sets, that its image in a finite
quotient of size at most `exp (T ^ C₅)` lies in a set of proportion `exp (-T)`.
-/

namespace CubicKernel.Layers

open Real Filter Finset

/-- The mass of a set under a finitely supported measure. -/
noncomputable def mass {Γ : Type*} (μ : Γ →₀ ℝ) (A : Set Γ) : ℝ :=
  open Classical in ∑ g ∈ μ.support, if g ∈ A then μ g else 0

theorem mass_mono {Γ : Type*} {μ : Γ →₀ ℝ} (hμ : ∀ g, 0 ≤ μ g) {A B : Set Γ} (h : A ⊆ B) :
    mass μ A ≤ mass μ B := by
  classical
  unfold mass
  refine sum_le_sum fun g _ => ?_
  by_cases hA : g ∈ A
  · simp [hA, h hA]
  · rw [ite_eq_right hA]; split_ifs <;> simp [hμ g]

theorem mass_biUnion_le {Γ ι : Type*} {μ : Γ →₀ ℝ} (hμ : ∀ g, 0 ≤ μ g) (s : Finset ι)
    (A : ι → Set Γ) : mass μ (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, mass μ (A i) := by
  classical
  unfold mass
  rw [sum_comm]
  refine sum_le_sum fun g _ => ?_
  have hnn : ∀ i ∈ s, 0 ≤ (if g ∈ A i then μ g else 0) := fun i _ => by
    split_ifs <;> simp [hμ g]
  split_ifs with hg
  · obtain ⟨i, hi, hgi⟩ := Set.mem_iUnion₂.1 hg
    calc μ g = if g ∈ A i then μ g else 0 := by rw [ite_eq_left hgi]
      _ ≤ _ := single_le_sum hnn hi
  · exact sum_nonneg hnn

/-- Some member of a finite family carries at least the average share of the mass of the
union. -/
theorem exists_heavy {Γ ι : Type*} {μ : Γ →₀ ℝ} (hμ : ∀ g, 0 ≤ μ g) {s : Finset ι}
    (hs : s.Nonempty) (A : ι → Set Γ) :
    ∃ i ∈ s, mass μ (⋃ i ∈ s, A i) / s.card ≤ mass μ (A i) := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  refine exists_le_of_sum_le hs ?_
  rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']
  exact mass_biUnion_le hμ s A

/-- The conclusion of Lemma 9. -/
def Equidistributes {Γ : Type} [Group Γ] (μ : ℝ → Γ →₀ ℝ) : Prop :=
  ∃ C₃ c₃ : ℝ, 0 < C₃ ∧ 0 < c₃ ∧ ∀ᶠ X in atTop,
    ∀ (Q : Type) [Group Q] [Finite Q] (pr : Γ →* Q), Function.Surjective pr → ∀ Ev : Set Q,
      |mass (μ X) (pr ⁻¹' Ev) - Nat.card Ev / Nat.card Q| ≤ C₃ * √(Nat.card Q) * X ^ (-c₃)

/-- The scale `X(T) = exp (T ^ (C₅ + 1))`. -/
noncomputable def scale (C₅ T : ℝ) : ℝ := exp (T ^ (C₅ + 1))

theorem tendsto_scale {C₅ : ℝ} (h : 0 < C₅) : Tendsto (scale C₅) atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_rpow_atTop (by linarith))

/-- `exp (-a T) T ^ b → 0`. -/
theorem eventually_exp_mul_rpow_lt {a b d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    ∀ᶠ T in atTop, T ^ b * exp (-a * T) < d :=
  (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero b a ha).eventually (gt_mem_nhds hd)

/-- The numerical content of Proposition 13. -/
theorem eventually_bound_lt {c C₃ c₃ C₅ : ℝ} (hc : 0 < c) (hC₃ : 0 < C₃) (hc₃ : 0 < c₃)
    (hC₅ : 0 < C₅) :
    ∀ᶠ T in atTop, exp (-T) + C₃ * exp (T ^ C₅) * scale C₅ T ^ (-c₃) < c / log (scale C₅ T) := by
  have h1 := eventually_exp_mul_rpow_lt (a := 1) (b := C₅ + 1) one_pos (half_pos hc)
  have h2 := eventually_exp_mul_rpow_lt (a := c₃ / 2) (b := (C₅ + 1) / C₅) (half_pos hc₃)
    (show 0 < c / 2 / C₃ by positivity)
  filter_upwards [h1, (tendsto_rpow_atTop hC₅).eventually h2, eventually_ge_atTop (2 / c₃ + 1),
    eventually_ge_atTop (1 : ℝ)] with T h1 h2 hT hT1
  have hT0 : 0 < T := by linarith
  set L := T ^ (C₅ + 1) with hL
  have hL0 : 0 < L := rpow_pos_of_pos hT0 _
  have hP0 : 0 < T ^ C₅ := rpow_pos_of_pos hT0 _
  rw [← rpow_mul hT0.le, mul_div_cancel₀ _ hC₅.ne', ← hL] at h2
  have hLT : L = T ^ C₅ * T := rpow_add_one hT0.ne' _
  have hdec : T ^ C₅ + L * -c₃ ≤ -(c₃ / 2) * T ^ C₅ := by
    have h5 : 2 + c₃ ≤ T * c₃ := by
      have : 2 / c₃ ≤ T - 1 := by linarith
      have := (div_le_iff₀ hc₃).1 this; linarith
    have h6 : (2 + c₃) * T ^ C₅ ≤ T * c₃ * T ^ C₅ := mul_le_mul_of_nonneg_right h5 hP0.le
    have h7 := mul_pos hc₃ hP0
    rw [hLT]; linarith

  have e1 : scale C₅ T ^ (-c₃) = exp (L * -c₃) := by
    rw [scale, ← exp_mul]
  rw [e1, scale, log_exp, ← hL, lt_div_iff₀ hL0, mul_assoc, ← exp_add]
  have h3 : C₃ * exp (T ^ C₅ + L * -c₃) * L ≤ C₃ * (L * exp (-(c₃ / 2) * T ^ C₅)) := by
    rw [mul_assoc, mul_comm (exp _) L]; gcongr
  have h4 : C₃ * (L * exp (-(c₃ / 2) * T ^ C₅)) < c / 2 := by
    have := (lt_div_iff₀ hC₃).1 h2; linarith
  rw [neg_one_mul] at h1
  linarith

/-- The conclusion of Proposition 13
 for a family of sets `good v`, `v ∈ s`. -/
def Criterion {Γ ι : Type} [Group Γ] (μ : ℝ → Γ →₀ ℝ) (s : Finset ι) (good : ι → Set Γ) :
    Prop :=
  ∀ C₅ : ℝ, 0 < C₅ → ∀ᶠ T in atTop,
    (∃ v ∈ s, mass (μ (scale C₅ T)) (⋃ v ∈ s, good v) / s.card ≤
      mass (μ (scale C₅ T)) (good v)) ∧
    ∀ v ∈ s, mass (μ (scale C₅ T)) (⋃ v ∈ s, good v) / s.card ≤
      mass (μ (scale C₅ T)) (good v) →
      ∀ (Q : Type) [Group Q] [Finite Q] (pr : Γ →* Q), Function.Surjective pr → ∀ Inv : Set Q,
        log (Nat.card Q) ≤ T ^ C₅ → (Nat.card Inv : ℝ) ≤ exp (-T) * Nat.card Q →
        ¬ good v ⊆ pr ⁻¹' Inv

/-- **Proposition 13.** -/
theorem criterion {Γ ι : Type} [Group Γ] {μ : ℝ → Γ →₀ ℝ} {s : Finset ι} {good : ι → Set Γ}
    (hs : s.Nonempty) (hμ : ∀ X g, 0 ≤ μ X g) (heq : Equidistributes μ) {c : ℝ} (hc : 0 < c)
    (hgood : ∀ᶠ X in atTop, c / log X ≤ mass (μ X) (⋃ v ∈ s, good v)) :
    Criterion μ s good := by
  intro C₅ hC₅
  obtain ⟨C₃, c₃, hC₃, hc₃, heq⟩ := heq
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hsc := tendsto_scale hC₅
  filter_upwards [hsc.eventually heq, hsc.eventually hgood,
    eventually_bound_lt (div_pos hc hcard) hC₃ hc₃ hC₅] with T heq hgood hlt
  refine ⟨exists_heavy (hμ _) hs good, fun v _ hv Q _ _ pr hpr Inv hQ hInv hsub => ?_⟩
  have hQ0 : (0 : ℝ) < Nat.card Q := by exact_mod_cast Nat.card_pos
  have hQ1 : (1 : ℝ) ≤ Nat.card Q := by exact_mod_cast Nat.card_pos
  have h1 := (abs_le.1 (heq Q pr hpr Inv)).2
  have h2 := mass_mono (hμ (scale C₅ T)) hsub
  have h3 : (Nat.card Inv : ℝ) / Nat.card Q ≤ exp (-T) := (div_le_iff₀ hQ0).2 hInv
  have h4 : √(Nat.card Q) ≤ exp (T ^ C₅) := by
    calc √(Nat.card Q) ≤ Nat.card Q := sqrt_le_iff.2 ⟨hQ0.le, by nlinarith⟩
      _ ≤ _ := (log_le_iff_le_exp hQ0).1 hQ
  have h5 : 0 ≤ scale C₅ T ^ (-c₃) := rpow_nonneg (exp_pos _).le _
  have h6 : C₃ * √(Nat.card Q) * scale C₅ T ^ (-c₃) ≤
      C₃ * exp (T ^ C₅) * scale C₅ T ^ (-c₃) := by gcongr
  have h7 : c / s.card / log (scale C₅ T) ≤ mass (μ (scale C₅ T)) (good v) := by
    rw [div_right_comm]; exact (div_le_div_of_nonneg_right hgood hcard.le).trans hv
  linarith

end CubicKernel.Layers
