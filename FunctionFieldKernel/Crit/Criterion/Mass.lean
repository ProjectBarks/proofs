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

public import FunctionFieldKernel.Crit.Defs

/-! Elementary properties of the measure `μ_T` of a model. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Criterion

open Finset

theorem kpow_zero_self {V : Type} (k : V → V → ℝ) (x : V) : kpow k 0 x x = 1 := by
  simp [kpow, ind]

theorem kpow_zero_ne {V : Type} (k : V → V → ℝ) {x y : V} (h : x ≠ y) : kpow k 0 x y = 0 := by
  simp [kpow, ind, h]

variable {Γ V : Type} [Group Γ] [MulAction Γ V] (M : Model Γ V)

theorem kpow_succ_eq (t : ℕ) (x y : V) :
    kpow M.kernel (t + 1) x y = ∑ z ∈ M.supp x, M.kernel x z * kpow M.kernel t z y := by
  rw [kpow]
  refine finsum_eq_sum_of_support_subset _ fun z hz => M.mem_supp x z fun h => hz ?_
  simp [h]

theorem kpow_nonneg (t : ℕ) (x y : V) : 0 ≤ kpow M.kernel t x y := by
  induction t generalizing x with
  | zero =>
    by_cases h : x = y
    · rw [h, kpow_zero_self]; norm_num
    · rw [kpow_zero_ne _ h]
  | succ t ih =>
    rw [kpow_succ_eq]
    exact sum_nonneg fun z _ => mul_nonneg (M.kernel_nonneg x z) (ih z)

theorem exists_kpow_supp (t : ℕ) (x : V) :
    ∃ F : Finset V, ∀ y, kpow M.kernel t x y ≠ 0 → y ∈ F := by
  classical
  induction t generalizing x with
  | zero =>
    refine ⟨{x}, fun y hy => ?_⟩
    by_contra h
    exact hy (kpow_zero_ne _ fun e : x = y => h (by simp [e]))
  | succ t ih =>
    choose F hF using ih
    refine ⟨(M.supp x).biUnion F, fun y hy => ?_⟩
    rw [kpow_succ_eq] at hy
    obtain ⟨z, hz, hzy⟩ := exists_ne_zero_of_sum_ne_zero hy
    exact mem_biUnion.2 ⟨z, hz, hF z y (right_ne_zero_of_mul hzy)⟩

theorem mu_nonneg (T : ℕ) (g : Γ) : 0 ≤ M.mu T g := by
  unfold Model.mu
  exact div_nonneg (sum_nonneg fun b _ => div_nonneg (kpow_nonneg M T _ _) (by positivity))
    (by positivity)

include M in
theorem finite_smul_eq (b y : V) : {g : Γ | g • b = y}.Finite := by
  rcases Set.eq_empty_or_nonempty {g : Γ | g • b = y} with h | ⟨g₀, hg₀⟩
  · rw [h]; exact Set.finite_empty
  have := M.finite_stab b
  refine (Set.finite_range fun s : MulAction.stabilizer Γ b => g₀ * s).subset fun g hg => ?_
  refine ⟨⟨g₀⁻¹ * g, ?_⟩, by simp⟩
  change g • b = y at hg
  change g₀ • b = y at hg₀
  rw [MulAction.mem_stabilizer_iff, mul_smul, hg, ← hg₀, inv_smul_smul]

theorem exists_mu_supp (T : ℕ) : ∃ F : Finset Γ, ∀ g, M.mu T g ≠ 0 → g ∈ F := by
  choose F hF using exists_kpow_supp M T
  have hfin : {g : Γ | ∃ b ∈ M.base, g • b ∈ F b}.Finite := by
    have : {g : Γ | ∃ b ∈ M.base, g • b ∈ F b} =
        ⋃ b ∈ (M.base : Set V), ⋃ y ∈ (F b : Set V), {g : Γ | g • b = y} := by
      ext g; simp
    rw [this]
    exact M.base.finite_toSet.biUnion fun b _ =>
      (F b).finite_toSet.biUnion fun y _ => finite_smul_eq M b y
  refine ⟨hfin.toFinset, fun g hg => ?_⟩
  rw [Set.Finite.mem_toFinset]
  by_contra hc
  apply hg
  unfold Model.mu
  rw [sum_eq_zero, zero_div]
  intro b hb
  rw [not_not.1 fun h => hc ⟨b, hb, hF b _ h⟩, zero_div]

open Classical in
theorem mass_eq_sum {T : ℕ} {F : Finset Γ} (hF : ∀ g, M.mu T g ≠ 0 → g ∈ F) (A : Set Γ) :
    M.mass T A = ∑ g ∈ F, if g ∈ A then M.mu T g else 0 := by
  rw [← sum_filter]
  refine finsum_mem_eq_sum_of_subset _ (fun g hg => ?_) (fun g hg => (mem_filter.1 hg).2)
  exact mem_filter.2 ⟨hF g hg.2, hg.1⟩

theorem mass_nonneg (T : ℕ) (A : Set Γ) : 0 ≤ M.mass T A := by
  obtain ⟨F, hF⟩ := exists_mu_supp M T
  rw [mass_eq_sum M hF]
  exact sum_nonneg fun g _ => by split_ifs; exacts [mu_nonneg M T g, le_rfl]

theorem mu_le_mass {T : ℕ} {A : Set Γ} {g : Γ} (hg : g ∈ A) : M.mu T g ≤ M.mass T A := by
  classical
  obtain ⟨F, hF⟩ := exists_mu_supp M T
  have hF' : ∀ g', M.mu T g' ≠ 0 → g' ∈ insert g F := fun g' h => mem_insert_of_mem (hF g' h)
  rw [mass_eq_sum M hF']
  have := single_le_sum (f := fun g => if g ∈ A then M.mu T g else 0)
    (fun g _ => by split_ifs; exacts [mu_nonneg M T g, le_rfl]) (mem_insert_self g F)
  simpa [hg] using this

/-- Union bound for `μ_T`. -/
theorem mass_le_sum {T : ℕ} {A : Set Γ} {ι : Type} [Fintype ι] (B : ι → Set Γ)
    (h : A ⊆ ⋃ i, B i) : M.mass T A ≤ ∑ i, M.mass T (B i) := by
  classical
  obtain ⟨F, hF⟩ := exists_mu_supp M T
  simp only [mass_eq_sum M hF]
  rw [sum_comm]
  refine sum_le_sum fun g _ => ?_
  have h0 : ∀ i ∈ (univ : Finset ι), 0 ≤ if g ∈ B i then M.mu T g else 0 := fun i _ => by
    split_ifs; exacts [mu_nonneg M T g, le_rfl]
  split_ifs with hg
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (h hg)
    simpa [hi] using single_le_sum h0 (mem_univ i)
  · exact sum_nonneg h0

end Crit.Criterion
