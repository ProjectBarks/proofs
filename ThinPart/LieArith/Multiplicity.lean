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

public import ThinPart.LieArith.FamCount

@[expose] public section

set_option linter.all false

/-!
# Multiplicity of translates and a lower bound for the covolume

* `measure_le_mul_of_overlap`: if every point lies in at most `m` translates of a measurable
  set `Y`, then `μ Y ≤ m μ D` for a fundamental domain `D`.
* `measure_le_mul_of_diam`: the same when `Y` has diameter at most `r` and at most `m` group
  elements move a point of `Y` by at most `2r`.
* `card_rel_le`: the number of matrices whose pairings with a fixed spanning family are
  integral of size `≤ H`.
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open MeasureTheory Set MulAction
open scoped ENNReal Pointwise

section Measure

variable {Γ X : Type*} [Group Γ] [Countable Γ] [MeasurableSpace X] [MulAction Γ X]
  [MeasurableConstSMul Γ X] {μ : Measure X} [SMulInvariantMeasure Γ X μ] {D : Set X}

/-- **Lower bound for the covolume from bounded overlap.** -/
theorem measure_le_mul_of_overlap (hD : IsFundamentalDomain Γ D μ) {Y : Set X}
    (hY : MeasurableSet Y) {m : ℝ}
    (hm : ∀ (x : X) (F : Finset Γ), (∀ g ∈ F, g • x ∈ Y) → (F.card : ℝ) ≤ m) :
    μ Y ≤ ENNReal.ofReal m * μ D := by
  classical
  have hmeas : ∀ g : Γ, MeasurableSet (g • Y) := fun g => hY.const_smul g
  have hpt : ∀ x : X, ∑' g : Γ, (g • Y).indicator (1 : X → ℝ≥0∞) x ≤ ENNReal.ofReal m := by
    intro x
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    let F' := F.filter fun g : Γ => x ∈ g • Y
    have h1 : ∑ g ∈ F, (g • Y).indicator (1 : X → ℝ≥0∞) x = F'.card := by
      simp only [F', indicator_apply, Pi.one_apply, ← Finset.sum_filter]
      simp
    rw [h1, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hm x (F'.image (·⁻¹)) fun g hg => by
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hg
      exact mem_smul_set_iff_inv_smul_mem.1 (Finset.mem_filter.1 hh).2
    rwa [Finset.card_image_of_injective _ inv_injective] at this
  calc μ Y = ∑' g : Γ, μ (g • Y ∩ D) := hD.measure_eq_tsum Y
    _ = ∑' g : Γ, ∫⁻ x in D, (g • Y).indicator (1 : X → ℝ≥0∞) x ∂μ := tsum_congr fun g => by
        rw [lintegral_indicator_one (hmeas g), Measure.restrict_apply (hmeas g)]
    _ = ∫⁻ x in D, ∑' g : Γ, (g • Y).indicator (1 : X → ℝ≥0∞) x ∂μ :=
        (lintegral_tsum fun g => (measurable_one.indicator (hmeas g)).aemeasurable).symm
    _ ≤ ∫⁻ _x in D, ENNReal.ofReal m ∂μ := lintegral_mono hpt
    _ = _ := setLIntegral_const _ _

/-- The same when at most `m` translates of `Y` meet `Y`. -/
theorem measure_le_mul_of_meet (hD : IsFundamentalDomain Γ D μ) {Y : Set X}
    (hY : MeasurableSet Y) {m : ℝ}
    (hm : ∀ F : Finset Γ, (∀ g ∈ F, ∃ y ∈ Y, g • y ∈ Y) → (F.card : ℝ) ≤ m) :
    μ Y ≤ ENNReal.ofReal m * μ D := by
  classical
  refine measure_le_mul_of_overlap hD hY fun x F hF => ?_
  rcases F.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
  · exact hm ∅ (by simp)
  have := hm (F.image fun g => g * g₀⁻¹) fun h hh => by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hh
    exact ⟨g₀ • x, hF g₀ hg₀, by rw [← mul_smul, inv_mul_cancel_right]; exact hF g hg⟩
  rwa [Finset.card_image_of_injective _ (mul_left_injective _)] at this

/-- **Lower bound for the covolume from a set of bounded diameter.** If `Y` has diameter at
most `r` and at most `m` elements move `x₀ ∈ Y` by at most `2r`, then `μ Y ≤ m μ D`. -/
theorem measure_le_mul_of_diam (hD : IsFundamentalDomain Γ D μ) {Y : Set X}
    (hY : MeasurableSet Y) {dst : X → X → ℝ}
    (htri : ∀ x y z, dst x z ≤ dst x y + dst y z)
    (hiso : ∀ (g : Γ) x y, dst (g • x) (g • y) = dst x y) {x₀ : X} (hx₀ : x₀ ∈ Y) {r m : ℝ}
    (hr : ∀ x ∈ Y, ∀ y ∈ Y, dst x y ≤ r)
    (hm : ∀ F : Finset Γ, (∀ g ∈ F, dst x₀ (g • x₀) ≤ 2 * r) → (F.card : ℝ) ≤ m) :
    μ Y ≤ ENNReal.ofReal m * μ D := by
  refine measure_le_mul_of_meet hD hY fun F hF => hm F fun g hg => ?_
  obtain ⟨y, hy, hgy⟩ := hF g hg
  have h1 := hr x₀ hx₀ _ hgy
  have h2 := hr y hy x₀ hx₀
  rw [← hiso g] at h2
  linarith [htri x₀ (g • y) (g • x₀)]

end Measure

/-! ### Counting relative to a fixed family -/

section Count

open NumberField Module Finset Real Matrix

variable {K : Type*} [Field K] [NumberField K] {n : Type*} [Fintype n] [DecidableEq n]

/-- The pairings of a matrix with a family. -/
noncomputable def relCode (b : n × n → Matrix n n K) (M : Matrix n n K) : n × n → 𝓞 K :=
  fun k => toInt (M * b k).trace

theorem eq_of_relCode_eq {b : n × n → Matrix n n K} (hb : OrbitGeom.disc b ≠ 0)
    {M N : Matrix n n K} (hM : ∀ k, IsIntegral ℤ (M * b k).trace)
    (hN : ∀ k, IsIntegral ℤ (N * b k).trace) (h : relCode b M = relCode b N) : M = N := by
  refine ext_of_gram (β := mtrForm) (b := fbasis hb) (by rw [coe_fbasis]; exact hb) fun k => ?_
  rw [coe_fbasis]
  change (M * b k).trace = (N * b k).trace
  rw [← coe_toInt (hM k), ← coe_toInt (hN k)]
  exact congrArg _ (congrFun h k)

/-- **Counting relative to a fixed spanning family.** If the pairings of the matrices `M a`
with `b` are integral of size `≤ H` and at most `m` objects share a matrix, then `#F` is at
most `m exp (C (H + [K:ℚ]))`. -/
theorem card_rel_le {α : Type*} {b : n × n → Matrix n n K} (hb : OrbitGeom.disc b ≠ 0)
    (F : Finset α) (M : α → Matrix n n K) {H m : ℝ}
    (hM : ∀ a ∈ F, ∀ k, IsIntegral ℤ (M a * b k).trace)
    (hH : ∀ a ∈ F, Small H (relCode b (M a)))
    (hm : ∀ G : Finset α, G ⊆ F → (∀ x ∈ G, ∀ y ∈ G, M x = M y) → (G.card : ℝ) ≤ m) :
    (F.card : ℝ) ≤ m * exp (cntExp (Fintype.card (n × n)) (finrank ℚ K) H) :=
  card_of_code_le F (fun a => relCode b (M a)) hH fun G hG hc =>
    hm G hG fun x hx y hy =>
      eq_of_relCode_eq hb (hM x (hG hx)) (hM y (hG hy)) (hc x hx y hy)

/-- Counting group elements of a faithful representation with integral traces, from bounds on
the traces of their products with a spanning family at the complex embeddings. -/
theorem card_rel_rep_le {Γ : Type*} [Group Γ] (ρ : Γ →* Matrix n n K)
    (hinj : Function.Injective ρ) (hρ : ∀ γ, IsIntegral ℤ (ρ γ).trace) {g : n × n → Γ}
    (hg : OrbitGeom.disc (fun i => ρ (g i)) ≠ 0) (F : Finset Γ) (f : (K →+* ℂ) → ℝ)
    (hf : ∀ σ, 0 ≤ f σ) (hF : ∀ γ ∈ F, ∀ k σ, ‖σ (ρ (γ * g k)).trace‖ ≤ exp (f σ)) :
    (F.card : ℝ) ≤ exp (cntExp (Fintype.card (n × n)) (finrank ℚ K) (2 * ∑ σ, f σ)) := by
  have := card_rel_le hg F ρ (m := 1) (fun γ _ k => by rw [← map_mul]; exact hρ _)
    (fun γ hγ => small_of_emb f hf fun k σ => by
      simp only [relCode, ← map_mul, coe_toInt (hρ _)]; exact hF γ hγ k σ)
    fun G _ hG => by
      rw [Nat.cast_le_one, card_le_one]; exact fun x hx y hy => hinj (hG x hx y hy)
  rwa [one_mul] at this

end Count

end LieArith
