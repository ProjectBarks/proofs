/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/SiegelReflectionBound.lean, Apache License 2.0.
Copyright 2026 Brandon Barker (modifications).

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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/SiegelReflectionBound.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.Compact.ActionBounds
public import ThinPart.BorelHarishChandra.DiagonalActionSquareBound
public import ThinPart.BorelHarishChandra.ClosedOrbitBoundedRepresentatives

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Siegel Reflection Bound -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.SiegelReflectionBound.Construction

noncomputable section

/-! The qualitative reflection argument: a coordinate gap and bounded
unipotent conjugates bound the discrete points of a Siegel region in a
closed orbit whose stabilizer is preserved by a Cartan automorphism. -/

open Set MulAction
open scoped Pointwise

theorem siegel_reflection_orbit_bound
    {G V ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SigmaCompactSpace G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    [Fintype ι] [MulAction G V] [ContinuousSMul G V]
    (e : V ≃L[ℝ] (ι → ℝ)) (v : V) (hv : IsClosed (orbit G v))
    (θ : G →* G) (hθc : Continuous θ) (hθv : ∀ g : G, g • v = v → θ g • v = v)
    (N A K D D₂ : Set G) (hN : IsCompact N) (hK : IsCompact K)
    (hD : IsCompact D) (hD₂ : IsCompact D₂)
    (hconj : ∀ a ∈ A, ∀ n ∈ N, a⁻¹ * n * a ∈ D)
    (hconj₂ : ∀ a ∈ A, ∀ n ∈ N, a⁻¹ * a⁻¹ * n⁻¹ * a * a ∈ D₂)
    (hθa : ∀ a ∈ A, θ a = a⁻¹) (hθk : ∀ k ∈ K, θ k = k)
    (χ : G → ι → ℝ)
    (hdiag : ∀ a ∈ A, ∀ w : V, ∀ i, e (a⁻¹ • w) i = χ a i * e w i)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ n ∈ N, ∀ a ∈ A, ∀ k ∈ K,
      (∀ i, e ((n * a * k) • v) i = 0 ∨ ε ≤ |e ((n * a * k) • v) i|) →
      ‖(n * a * k) • v‖ ≤ R := by
  obtain ⟨R₁, hR₁, hfirst⟩ := Compact.ActionBounds.Construction.compact_orbit_bound (D * K) (hD.mul hK) v
  let R₂ := ‖e.symm.toContinuousLinearMap‖ * ((‖e.toContinuousLinearMap‖ * R₁) ^ 2 / ε)
  obtain ⟨R₃, _, hthird⟩ := Compact.ActionBounds.Construction.compact_action_bound (V := V) D₂ hD₂ R₂
  obtain ⟨R₄, hreflect⟩ := ClosedOrbitBoundedRepresentatives.Construction.closed_orbit_stabilizer_preserving_map_bound θ hθc v hv hθv R₃
  obtain ⟨R, _, hlast⟩ := Compact.ActionBounds.Construction.compact_action_bound (V := V) N hN R₄
  refine ⟨R, fun n hn a ha k hk hgap => ?_⟩
  let w := (n * a * k) • v
  have hw : ‖a⁻¹ • w‖ ≤ R₁ := by
    have he : a⁻¹ • w = ((a⁻¹ * n * a) * k) • v := by
      dsimp only [w]
      simp only [mul_smul]
    rw [he]
    exact hfirst _ ⟨_, hconj a ha n hn, k, hk, rfl⟩
  have hsq : ‖(a⁻¹ * a⁻¹) • w‖ ≤ R₂ :=
    DiagonalActionSquareBound.Construction.diagonal_action_square_bound e a⁻¹ (χ a) (hdiag a ha) w ε R₁ hε hR₁ hgap hw
  have hback : ‖(a⁻¹ * k) • v‖ ≤ R₃ := by
    have he : (a⁻¹ * a⁻¹ * n⁻¹ * a * a) • ((a⁻¹ * a⁻¹) • w) = (a⁻¹ * k) • v := by
      dsimp only [w]
      simp only [← mul_smul]
      congr 1
      group
    rw [← he]
    exact hthird _ (hconj₂ a ha n hn) _ hsq
  have hforward : ‖(a * k) • v‖ ≤ R₄ := by
    have he : θ (a⁻¹ * k) = a * k := by rw [map_mul, map_inv, hθa a ha, hθk k hk, inv_inv]
    rw [← he]
    exact hreflect _ hback
  have he : (n * a * k) • v = n • ((a * k) • v) := by simp only [mul_smul]
  rw [he]
  exact hlast n hn _ hforward

end

end OAI.NumberTheory.ArithmeticGroups.Lattices.SiegelReflectionBound.Construction
