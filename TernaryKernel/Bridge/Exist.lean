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

public import TernaryKernel.Bridge.Model
public import TernaryKernel.Witness.Orders

/-!
# Existence of the data of the statement
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib.Br

open TernaryKernel NumberField
open CoreLib (QA cjQ)
open scoped Matrix

noncomputable section

section Gen

variable {K : Type} [Field K] [NumberField K] {σ : K ≃ₐ[ℚ] K}

theorem exists_lattice : ∃ L : Submodule (𝓞 K) (Fin 3 → K), IsLattice L := by
  refine ⟨Submodule.span (𝓞 K) (Set.range (Pi.basisFun K (Fin 3))),
    Submodule.fg_span (Set.finite_range _), ?_⟩
  rw [Submodule.span_span_of_tower, Module.Basis.span_eq]

theorem exists_norm_nonneg (hK : IsImagQuad K) (hσ : IsConj σ) (x : K) :
    ∃ r : ℚ, 0 ≤ r ∧ (x ≠ 0 → 0 < r) ∧ (r : K) = x * σ x := by
  obtain ⟨r, hr⟩ := OrbitLib.exists_norm hK hσ x
  by_cases hx : x = 0
  · subst hx
    rw [zero_mul] at hr
    obtain rfl : r = 0 := by exact_mod_cast hr
    exact ⟨0, le_rfl, fun h => absurd rfl h, by simp⟩
  · have := OrbitLib.norm_pos hK hσ hx hr
    exact ⟨r, this.le, fun _ => this, hr⟩

theorem isDefinite_one (hK : IsImagQuad K) (hσ : IsConj σ) : IsDefinite σ (1 : Mat K) := by
  refine ⟨fun i j => ?_, Or.inl fun x hx => ?_⟩
  · rw [Matrix.one_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), map_zero]
  · choose r h0 h1 hr using fun i => exists_norm_nonneg hK hσ (x i)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    refine ⟨∑ j, r j, Finset.sum_pos' (fun j _ => h0 j) ⟨i, Finset.mem_univ i, h1 i hi⟩, ?_⟩
    rw [herm, Matrix.one_mulVec, Rat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => (hr j).symm

end Gen

/-! ## `ℚ(i)` -/

instance : Fact (∀ r : ℚ, r ^ 2 ≠ -((1 : ℕ) : ℚ) + 0 * r) :=
  ⟨fun r h => by have := sq_nonneg r; push_cast at h; linarith⟩

instance : CharZero (QA ℚ 1) := charZero_of_injective_algebraMap (algebraMap ℚ (QA ℚ 1)).injective

instance : NumberField (QA ℚ 1) := {}

/-- The imaginary unit. -/
def iu : QA ℚ 1 := ⟨0, 1⟩

theorem iu_mul_iu : iu * iu = -1 := by
  refine QuadraticAlgebra.ext ?_ ?_
  · rw [re_mul']; change (0 : ℚ) * 0 - ((1 : ℕ) : ℚ) * (1 * 1) = -1; norm_num
  · rw [im_mul']; change (0 : ℚ) * 1 + 1 * 0 = -0; norm_num

theorem isImagQuad_qi : IsImagQuad (QA ℚ 1) := by
  refine ⟨QuadraticAlgebra.finrank_eq_two _ _, ⟨fun w => ?_⟩⟩
  refine InfinitePlace.not_isReal_iff_isComplex.1 fun hw => ?_
  have h := congrArg (InfinitePlace.isReal_iff.1 hw).embedding iu_mul_iu
  rw [map_mul, map_neg, map_one] at h
  nlinarith [mul_self_nonneg ((InfinitePlace.isReal_iff.1 hw).embedding iu)]

theorem exists_data :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K ≃ₐ[ℚ] K) (J : Mat K)
      (L : Submodule (𝓞 K) (Fin 3 → K)) (p : Place),
      IsImagQuad K ∧ IsConj σ ∧ IsDefinite σ J ∧ IsLattice L ∧ Splits K p := by
  obtain ⟨σ, hσ⟩ := OrbitLib.exists_conj isImagQuad_qi
  obtain ⟨L, hL⟩ := exists_lattice (K := QA ℚ 1)
  obtain ⟨p, -, -, hp⟩ := OrbitLib.exists_split_gt (δ := 1) one_pos 0
  exact ⟨QA ℚ 1, _, _, σ, 1, L, p, isImagQuad_qi, hσ, isDefinite_one isImagQuad_qi hσ, hL,
    splits_of (RingEquiv.refl _) hp⟩

end

end LayerLib.Br
