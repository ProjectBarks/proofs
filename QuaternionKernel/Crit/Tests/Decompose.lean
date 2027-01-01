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

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.Algebra.Group.Subgroup.Map

/-!
# Orthogonal decomposition of a finite-dimensional unitary representation

A finite-dimensional space with a unitary group action splits, by induction on dimension, into
minimal nonzero invariant subspaces. This is what carries the bound of Lemma 13 from the
irreducible constituents of `Vf` to all of `Vf`.
-/

@[expose] public section

namespace Crit.Tests

variable {𝕜 G E : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- `U` is invariant under the action `σ`. -/
def Stable (σ : G →* (E ≃ₗᵢ[𝕜] E)) (U : Submodule 𝕜 E) : Prop :=
  ∀ g, ∀ v ∈ U, σ g v ∈ U

/-- `U` is a minimal nonzero invariant subspace. -/
def Irreducible (σ : G →* (E ≃ₗᵢ[𝕜] E)) (U : Submodule 𝕜 E) : Prop :=
  U ≠ ⊥ ∧ Stable σ U ∧ ∀ W ≤ U, Stable σ W → W = ⊥ ∨ W = U

theorem Stable.inf {σ : G →* (E ≃ₗᵢ[𝕜] E)} {U W : Submodule 𝕜 E}
    (hU : Stable σ U) (hW : Stable σ W) : Stable σ (U ⊓ W) :=
  fun g v hv => ⟨hU g v hv.1, hW g v hv.2⟩

/-- The orthogonal complement of an invariant subspace is invariant. -/
theorem Stable.orthogonal {σ : G →* (E ≃ₗᵢ[𝕜] E)} {U : Submodule 𝕜 E}
    (hU : Stable σ U) : Stable σ Uᗮ := by
  intro g v hv
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro u hu
  have h := hv _ (hU g⁻¹ u hu)
  rw [← (σ g).inner_map_map] at h
  have : σ g (σ g⁻¹ u) = u := by
    change (σ g * σ g⁻¹) u = u
    rw [← map_mul, mul_inv_cancel, map_one]; rfl
  rwa [this] at h

/-- Restriction of a unitary action to an invariant subspace. -/
def Stable.restrict {σ : G →* (E ≃ₗᵢ[𝕜] E)} {U : Submodule 𝕜 E} (hU : Stable σ U) :
    G →* (U ≃ₗᵢ[𝕜] U) where
  toFun g :=
    { toFun := fun v => ⟨σ g v, hU g v v.2⟩
      invFun := fun v => ⟨σ g⁻¹ v, hU g⁻¹ v v.2⟩
      map_add' := fun v w => Subtype.ext (map_add (σ g) _ _)
      map_smul' := fun c v => Subtype.ext (map_smul (σ g) _ _)
      left_inv := fun v => Subtype.ext (by
        change (σ g⁻¹ * σ g) v = v
        rw [← map_mul, inv_mul_cancel, map_one]; rfl)
      right_inv := fun v => Subtype.ext (by
        change (σ g * σ g⁻¹) v = v
        rw [← map_mul, mul_inv_cancel, map_one]; rfl)
      norm_map' := fun v => (σ g).norm_map v }
  map_one' := by ext v; simp
  map_mul' g h := by ext v; simp

@[simp] theorem Stable.restrict_apply {σ : G →* (E ≃ₗᵢ[𝕜] E)} {U : Submodule 𝕜 E}
    (hU : Stable σ U) (g : G) (v : U) : (hU.restrict g v : E) = σ g v := rfl

/-- Induction principle: a property of invariant subspaces that holds at `⊥` and on every
irreducible subspace, and passes to orthogonal sums, holds on every invariant subspace. -/
theorem induction_irreducible [FiniteDimensional 𝕜 E] (σ : G →* (E ≃ₗᵢ[𝕜] E))
    (P : Submodule 𝕜 E → Prop) (hbot : P ⊥) (U : Submodule 𝕜 E) (hU : Stable σ U)
    (hirr : ∀ W ≤ U, Irreducible σ W → P W)
    (hsum : ∀ W₁ W₂ : Submodule 𝕜 E, W₁ ≤ U → W₂ ≤ U → Stable σ W₁ → Stable σ W₂ →
      W₂ ≤ W₁ᗮ → P W₁ → P W₂ → P (W₁ ⊔ W₂)) : P U := by
  suffices h : ∀ n (V : Submodule 𝕜 E), Module.finrank 𝕜 V = n → V ≤ U → Stable σ V → P V from
    h _ U rfl le_rfl hU
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V hn hVU hV
  by_cases hV0 : V = ⊥
  · exact hV0 ▸ hbot
  obtain ⟨W, hWV, hW⟩ := exists_minimal_le_of_wellFoundedLT
    (fun W : Submodule 𝕜 E => W ≠ ⊥ ∧ Stable σ W) V ⟨hV0, hV⟩
  have hWirr : Irreducible σ W := ⟨hW.1.1, hW.1.2, fun Z hZ hZi => by
    by_cases hZ0 : Z = ⊥
    · exact Or.inl hZ0
    · exact Or.inr (le_antisymm hZ (hW.2 ⟨hZ0, hZi⟩ hZ))⟩
  have hC : Stable σ (Wᗮ ⊓ V) := hW.1.2.orthogonal.inf hV
  have hlt : Wᗮ ⊓ V < V := by
    refine lt_of_le_of_ne inf_le_right fun heq => hW.1.1 ?_
    have : W ≤ Wᗮ := (hWV.trans heq.ge).trans inf_le_left
    exact disjoint_self.mp (W.orthogonal_disjoint.mono_right this)
  have hlt' : Module.finrank 𝕜 ↥(Wᗮ ⊓ V) < n := hn ▸ Submodule.finrank_lt_finrank_of_lt hlt
  have := hsum W (Wᗮ ⊓ V) (hWV.trans hVU) (inf_le_right.trans hVU) hW.1.2 hC inf_le_left
    (hirr W (hWV.trans hVU) hWirr) (ih _ hlt' _ rfl (inf_le_right.trans hVU) hC)
  rwa [Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hWV] at this

/-- A bound `‖A v‖ ≤ r ‖v‖` for a linear map `A` that preserves invariant subspaces passes
from the irreducible subspaces of `U` to all of `U`. -/
theorem norm_le_of_irreducible [FiniteDimensional 𝕜 E] (σ : G →* (E ≃ₗᵢ[𝕜] E)) (A : E →ₗ[𝕜] E)
    (hA : ∀ W, Stable σ W → ∀ v ∈ W, A v ∈ W) {r : ℝ} (hr : 0 ≤ r) {U : Submodule 𝕜 E}
    (hU : Stable σ U) (hirr : ∀ W ≤ U, Irreducible σ W → ∀ v ∈ W, ‖A v‖ ≤ r * ‖v‖) :
    ∀ v ∈ U, ‖A v‖ ≤ r * ‖v‖ := by
  refine induction_irreducible σ (fun W => ∀ v ∈ W, ‖A v‖ ≤ r * ‖v‖) ?_ U hU hirr ?_
  · intro v hv
    rw [Submodule.mem_bot] at hv
    simp [hv]
  · intro W₁ W₂ _ _ h₁ h₂ horth p₁ p₂ v hv
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
    have e₁ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero a b
      (Submodule.inner_right_of_mem_orthogonal ha (horth hb))
    have e₂ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (A a) (A b)
      (Submodule.inner_right_of_mem_orthogonal (hA _ h₁ a ha) (horth (hA _ h₂ b hb)))
    rw [map_add]
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg hr (norm_nonneg _))).2
    have q₁ := mul_self_le_mul_self (norm_nonneg _) (p₁ a ha)
    have q₂ := mul_self_le_mul_self (norm_nonneg _) (p₂ b hb)
    calc ‖A a + A b‖ ^ 2 = ‖A a‖ * ‖A a‖ + ‖A b‖ * ‖A b‖ := by rw [sq, e₂]
      _ ≤ r * ‖a‖ * (r * ‖a‖) + r * ‖b‖ * (r * ‖b‖) := add_le_add q₁ q₂
      _ = r * r * (‖a‖ * ‖a‖ + ‖b‖ * ‖b‖) := by ring
      _ = (r * ‖a + b‖) ^ 2 := by rw [← e₁]; ring

/-- The operator `v ↦ ∑ g ∈ s, w g • σ g v`. -/
def average (σ : G →* (E ≃ₗᵢ[𝕜] E)) (s : Finset G) (w : G → 𝕜) : E →ₗ[𝕜] E :=
  ∑ g ∈ s, w g • (σ g).toLinearEquiv.toLinearMap

theorem average_apply (σ : G →* (E ≃ₗᵢ[𝕜] E)) (s : Finset G) (w : G → 𝕜) (v : E) :
    average σ s w v = ∑ g ∈ s, w g • σ g v := by
  simp [average]

/-- A generating set maps onto a generating set under a surjective homomorphism. -/
theorem closure_image_eq_top {H : Type*} [Group H] (f : G →* H) (hf : Function.Surjective f)
    {s : Set G} (hs : Subgroup.closure s = ⊤) : Subgroup.closure (f '' s) = ⊤ := by
  rw [← MonoidHom.map_closure, hs, Subgroup.map_top_of_surjective f hf]

end Crit.Tests
