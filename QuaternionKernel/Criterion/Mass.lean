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

public import QuaternionKernel.Criterion.Iface

/-! Elementary properties of finitely supported weights. -/

@[expose] public section

namespace QuaternionKernel.Criterion

open Finset Crit

noncomputable section

variable {Γ : Type} {μ : ℕ → Γ → ℝ}

/-- The support of `μ_T`. -/
def supp (hμ : IsWeights μ) (T : ℕ) : Finset Γ := (hμ T).1.toFinset

theorem mem_supp (hμ : IsWeights μ) {T : ℕ} {g : Γ} : g ∈ supp hμ T ↔ μ T g ≠ 0 :=
  Set.Finite.mem_toFinset _

open Classical in
theorem mass_eq_sum (hμ : IsWeights μ) (T : ℕ) (A : Set Γ) :
    mass μ T A = ∑ g ∈ supp hμ T, if g ∈ A then μ T g else 0 := by
  rw [← sum_filter]
  refine finsum_mem_eq_sum_of_subset _ (fun g hg => ?_) (fun g hg => (mem_filter.1 hg).2)
  exact mem_filter.2 ⟨(mem_supp hμ).2 hg.2, hg.1⟩

theorem mass_univ (hμ : IsWeights μ) (T : ℕ) : mass μ T Set.univ = ∑ g ∈ supp hμ T, μ T g := by
  simp [mass_eq_sum hμ]

theorem ite_nonneg' (hμ : IsWeights μ) (T : ℕ) (g : Γ) (p : Prop) [Decidable p] :
    0 ≤ if p then μ T g else 0 := by
  split_ifs; exacts [(hμ T).2 g, le_rfl]

theorem mass_nonneg (hμ : IsWeights μ) (T : ℕ) (A : Set Γ) : 0 ≤ mass μ T A := by
  classical
  rw [mass_eq_sum hμ]
  exact sum_nonneg fun g _ => ite_nonneg' hμ T g _

theorem mass_mono (hμ : IsWeights μ) (T : ℕ) {A B : Set Γ} (h : A ⊆ B) :
    mass μ T A ≤ mass μ T B := by
  classical
  rw [mass_eq_sum hμ, mass_eq_sum hμ]
  refine sum_le_sum fun g _ => ?_
  by_cases hg : g ∈ A
  · simp [hg, h hg]
  · rw [ite_eq_right hg]; exact ite_nonneg' hμ T g _

/-- A finite subset of `A` carries at most the mass of `A`. -/
theorem sum_le_mass (hμ : IsWeights μ) (T : ℕ) {A : Set Γ} (F : Finset Γ)
    (hF : ∀ g ∈ F, g ∈ A) : ∑ g ∈ F, μ T g ≤ mass μ T A := by
  classical
  have e : ∑ g ∈ F, μ T g = mass μ T F := (finsum_mem_coe_finset _ _).symm
  rw [e]; exact mass_mono hμ T hF

theorem mass_le_sum (hμ : IsWeights μ) {T : ℕ} {A : Set Γ} {ι : Type} [Fintype ι]
    (B : ι → Set Γ) (h : A ⊆ ⋃ i, B i) : mass μ T A ≤ ∑ i, mass μ T (B i) := by
  classical
  simp only [mass_eq_sum hμ]
  rw [sum_comm]
  refine sum_le_sum fun g _ => ?_
  have h0 : ∀ i ∈ (univ : Finset ι), 0 ≤ if g ∈ B i then μ T g else 0 := fun i _ =>
    ite_nonneg' hμ T g _
  split_ifs with hg
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (h hg)
    simpa [hi] using single_le_sum h0 (mem_univ i)
  · exact sum_nonneg h0

theorem rate_pos (c η : ℝ) (n T : ℕ) : 0 < rate c η n T := Real.exp_pos _

theorem rate_anti {c c' : ℝ} (h : c' ≤ c) (η : ℝ) (n T : ℕ) : rate c η n T ≤ rate c' η n T := by
  unfold rate
  gcongr

section Group

variable [Group Γ] {H : Subgroup Γ}

open Classical in
/-- The elements of `H` in the support of `μ_T`. -/
def subSupp (hμ : IsWeights μ) (H : Subgroup Γ) (T : ℕ) : Finset H :=
  (supp hμ T).subtype (· ∈ H)

theorem mem_subSupp (hμ : IsWeights μ) {T : ℕ} {h : H} : h ∈ subSupp hμ H T ↔ μ T h ≠ 0 := by
  classical
  rw [subSupp, mem_subtype, mem_supp]

theorem avg_eq_sum (hμ : IsWeights μ) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : ℕ) (σ : URep H E) (v : E) :
    avg μ T σ v = ∑ h ∈ subSupp hμ H T, (μ T h : ℂ) • σ h v := by
  refine finsum_eq_sum_of_support_subset _ fun h hh => (mem_subSupp hμ).2 fun h0 => hh ?_
  simp [h0]

end Group

end

end QuaternionKernel.Criterion
