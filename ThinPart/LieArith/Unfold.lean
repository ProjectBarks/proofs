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

public import Mathlib

@[expose] public section

set_option linter.all false

/-!
# Bounding the measure of a union of translates by counting orbits

Let `Y t ⊆ X` be an equivariant family of sets indexed by labels `t`, and `D` a fundamental
domain. If every finite set of labels in distinct orbits with nonempty `Y t` has at most `N`
elements and each `Y t` has measure at most `B`, then the part of `⋃ t, Y t` in `D` has measure
at most `N B`.
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open MeasureTheory Set MulAction
open scoped ENNReal Pointwise

/-- A type in which every finite subset has at most `N` elements is finite of that size. -/
theorem finite_card_le_of_finset {α : Type*} {N : ℝ} (h : ∀ F : Finset α, (F.card : ℝ) ≤ N) :
    Finite α ∧ (Nat.card α : ℝ) ≤ N := by
  classical
  have hfin : Finite α := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq α (⌊N⌋₊ + 1)
    have := h F
    rw [hF] at this
    push_cast at this
    linarith [Nat.lt_floor_add_one N]
  have := Fintype.ofFinite α
  exact ⟨hfin, by simpa using h Finset.univ⟩

theorem tsum_le_mul_of_finset {α : Type*} (f : α → ℝ≥0∞) {N : ℝ} {B : ℝ≥0∞}
    (h : ∀ F : Finset α, (F.card : ℝ) ≤ N) (hB : ∀ a, f a ≤ B) :
    ∑' a, f a ≤ ENNReal.ofReal N * B := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  calc ∑ a ∈ F, f a ≤ ∑ _a ∈ F, B := Finset.sum_le_sum fun a _ => hB a
    _ = ENNReal.ofReal F.card * B := by simp
    _ ≤ _ := by gcongr; exact h F

variable {Γ X T : Type*} [Group Γ] [Countable Γ] [MeasurableSpace X] [MulAction Γ X]
  [MulAction Γ T] [MeasurableConstSMul Γ X] {μ : Measure X} [SMulInvariantMeasure Γ X μ]
  {D : Set X}

/-- The translates of a set meet a fundamental domain in total measure at most that of the
set. -/
theorem measure_iUnion_smul_inter_le (hD : IsFundamentalDomain Γ D μ) (Y : Set X) :
    μ ((⋃ g : Γ, g • Y) ∩ D) ≤ μ Y := by
  rw [iUnion_inter]
  refine (measure_iUnion_le _).trans ?_
  rw [hD.measure_eq_tsum Y]

/-- **Unfolding bound.** -/
theorem measure_iUnion_inter_le (hD : IsFundamentalDomain Γ D μ) (Y : T → Set X)
    (hY : ∀ (g : Γ) t x, g • x ∈ Y (g • t) ↔ x ∈ Y t) {N : ℝ} {B : ℝ≥0∞}
    (hB : ∀ t, μ (Y t) ≤ B)
    (hN : ∀ F : Finset T, (∀ t ∈ F, (Y t).Nonempty) →
      (∀ s ∈ F, ∀ t ∈ F, ∀ g : Γ, g • s = t → s = t) → (F.card : ℝ) ≤ N) :
    μ ((⋃ t, Y t) ∩ D) ≤ ENNReal.ofReal N * B := by
  classical
  let O := {o : orbitRel.Quotient Γ T // (Y o.out).Nonempty}
  have hsub : ∀ t, ∀ g : Γ, Y (g • t) = g • Y t := fun t g => by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem, ← hY g t, smul_inv_smul]
  have hcov : (⋃ t, Y t) ⊆ ⋃ o : O, ⋃ g : Γ, g • Y o.1.out := by
    intro x hx
    obtain ⟨t, ht⟩ := mem_iUnion.1 hx
    let o : orbitRel.Quotient Γ T := Quotient.mk'' t
    obtain ⟨g, hg⟩ : o.out ∈ orbit Γ t := Quotient.mk_out (s := orbitRel Γ T) t
    have hg' : g • t = o.out := hg
    have hne : (Y o.out).Nonempty := ⟨g • x, by rw [← hg', hY]; exact ht⟩
    refine mem_iUnion.2 ⟨⟨o, hne⟩, mem_iUnion.2 ⟨g⁻¹, ?_⟩⟩
    change x ∈ g⁻¹ • Y o.out
    rw [← hsub, ← hg', inv_smul_smul]; exact ht
  have hO : ∀ F : Finset O, (F.card : ℝ) ≤ N := fun F => by
    let f : O → T := fun o => o.1.out
    have hf : Function.Injective f := fun a b h =>
      Subtype.ext (Quotient.out_injective h)
    rw [← Finset.card_image_of_injective F hf]
    refine hN _ (fun t ht => ?_) fun s hs t ht g hg => ?_
    · obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 ht; exact o.2
    · obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨o', -, rfl⟩ := Finset.mem_image.1 ht
      have : o'.1 = o.1 := by
        rw [← Quotient.out_eq' o'.1, ← Quotient.out_eq' o.1]
        exact Quotient.sound' ⟨g, hg⟩
      simp only [f, this]
  have := (finite_card_le_of_finset hO).1
  calc μ ((⋃ t, Y t) ∩ D) ≤ μ (⋃ o : O, (⋃ g : Γ, g • Y o.1.out) ∩ D) := by
        rw [← iUnion_inter]; exact measure_mono (inter_subset_inter_left _ hcov)
    _ ≤ ∑' o : O, μ ((⋃ g : Γ, g • Y o.1.out) ∩ D) := measure_iUnion_le _
    _ ≤ _ := tsum_le_mul_of_finset _ hO fun o =>
        (measure_iUnion_smul_inter_le hD _).trans (hB _)
end LieArith
