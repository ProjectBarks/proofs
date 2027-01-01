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

public import QuaternionKernel.Lattice.Frame
public import QuaternionKernel.Hyperbolic.Mixed

/-!
# From `SL₁(D ⊗ ℝ)` to the product of hyperbolic spaces
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

namespace QuaternionKernel.Lattice

open NumberField NumberField.mixedEmbedding QuaternionKernel.Algebra
open QuaternionKernel.Hyperbolic (HArch toGArch HInf MixBdd mixToG mixToG_toGMix mixLift mixToG_mixLift
  exists_dist_le_of_mixBdd exists_mixBdd_of_dist)

noncomputable section

open scoped Classical

variable {K : Type} [Field K] [NumberField K] {a b : K}

theorem exists_coord_le (c : ℝ) : ∃ M : ℝ, ∀ x : V a b, sz x ≤ c →
    ∀ (w : InfinitePlace K) i, normAtPlace w (coord x i) ≤ M := by
  obtain ⟨M, h⟩ := exists_bound_of_continuous (a := a) (b := b) coord
    (continuous_pi continuous_coord) c
  refine ⟨M, fun x hx w i => le_trans ?_ ((norm_le_pi_norm (coord x) i).trans (h x hx))⟩
  rw [norm_eq_sup'_normAtPlace (coord x i)]
  exact Finset.le_sup' (fun w => normAtPlace w (coord x i)) (Finset.mem_univ w)

theorem exists_sz_le (M : ℝ) : ∃ c : ℝ, ∀ x : V a b,
    (∀ (w : InfinitePlace K) i, normAtPlace w (coord x i) ≤ M) → sz x ≤ c := by
  obtain ⟨c, h⟩ := (isCompact_closedBall (0 : Fin 4 → mixedSpace K)
    (max M 0)).exists_bound_of_continuousOn (f := fun v => E a b (ofCoord v))
    (continuous_E fun i => by simp only [coord_ofCoord]; exact continuous_apply i).continuousOn
  refine ⟨c, fun x hx => ?_⟩
  have := h (coord x) (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg
    (le_max_right M 0)).2 fun i => by
      rw [norm_eq_sup'_normAtPlace]
      exact Finset.sup'_le _ _ fun w _ => (hx w i).trans (le_max_left _ _)))
  rwa [ofCoord_coord] at this

variable {A : Alg}

/-- **Covering on hyperbolic space.** -/
theorem exists_cover_arch (F : Frame A.a A.b) : ∃ (R : Finset A.D) (ρ : ℝ),
    (∀ r ∈ R, nrd r ≠ 0) ∧ 0 ≤ ρ ∧ ∀ (x : HArch A) (X : AddSubgroup A.D), F.Adm X →
      ∃ r ∈ R, ∃ γ : F.ord.Γ, γ.1.val * r ∈ X ∧ dist (γ.1 • (HInf.o : HArch A)) x ≤ ρ := by
  obtain ⟨R, c, hR, -, h⟩ := F.exists_reduce
  obtain ⟨M, hM⟩ := exists_coord_le (a := A.a) (b := A.b) c
  obtain ⟨ρ, hρ, H⟩ := exists_dist_le_of_mixBdd A M
  refine ⟨R, ρ, hR, hρ, fun x X hX => ?_⟩
  set g : Ginf A.a A.b := mixLift (HInf.lift x)
  obtain ⟨r, hr, γ, h1, h2⟩ := h g X hX
  refine ⟨r, hr, γ, h1, ?_⟩
  have := H (g⁻¹ * toInf A.a A.b γ.1) (hM _ h2)
  rw [← HInf.dist_smul (mixToG A g), HInf.smul_pt, ← map_mul, mul_inv_cancel_left,
    HInf.smul_o, show mixToG A g = HInf.lift x from mixToG_mixLift _, HInf.pt_lift,
    mixToG_toGMix, dist_comm] at this
  rwa [Hyperbolic.smul_hArch, HInf.smul_o]

variable (A) in
/-- **Discreteness on hyperbolic space.** -/
theorem finite_of_dist_le {O : GMod A.a A.b} (hO : QuaternionKernel.IsOrder O) {m : A.k} (hm : m ≠ 0)
    (R : ℝ) : {γ : A.G | m • γ.val ∈ O ∧ dist (HInf.o : HArch A) (γ • HInf.o) ≤ R}.Finite := by
  obtain ⟨M, -, hM⟩ := exists_mixBdd_of_dist A R
  obtain ⟨c, hc⟩ := exists_sz_le (a := A.a) (b := A.b) M
  refine (finite_of_den_order hO hm c).subset fun γ ⟨h1, h2⟩ =>
    ⟨h1, hc _ (hM (toInf _ _ γ) ?_)⟩
  rwa [mixToG_toGMix, ← HInf.smul_o]

end

end QuaternionKernel.Lattice
