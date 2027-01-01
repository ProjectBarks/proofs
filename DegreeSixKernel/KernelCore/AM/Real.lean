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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.KernelCore.Ord.Norm
public import DegreeSixKernel.KernelCore.Loc.Elem
public import DegreeSixKernel.KernelCore.Loc.Sub
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The real place: reduced norms are positive and maximal subfields are totally complex -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace KernelCore.AM

open TensorProduct KernelCore KernelCore.Ord Quaternion
open scoped Quaternion

noncomputable section
theorem exists_sq {a : ℍ[ℝ]} (ha : normSq a = 1) : ∃ b : ℍ[ℝ], normSq b = 1 ∧ b * b = a := by
  by_cases h : 1 + a = 0
  · refine ⟨⟨0, 1, 0, 0⟩, by simp [normSq_def'], ?_⟩
    rw [eq_neg_of_add_eq_zero_right h]
    ext <;> simp
  · set t := normSq (1 + a) with ht
    have ht0 : 0 < t := lt_of_le_of_ne normSq_nonneg (Ne.symm (normSq_ne_zero.2 h))
    have hs : (1 + a) * (1 + a) = t • a := by
      have e1 : (t : ℍ[ℝ]) = (1 + a) * (1 + star a) := by rw [ht, ← self_mul_star]; simp
      have e2 : (1 + star a) * a = 1 + a := by
        rw [add_mul, star_mul_self, ha, one_mul, coe_one, add_comm]
      rw [← coe_mul_eq_smul, e1, mul_assoc, e2]
    have hr : 0 < √t := Real.sqrt_pos.2 ht0
    have hrr : (√t)⁻¹ * (√t)⁻¹ * t = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt ht0.le, inv_mul_cancel₀ ht0.ne']
    refine ⟨(√t)⁻¹ • (1 + a), ?_, ?_⟩
    · rw [normSq_smul, ← ht, sq, hrr]
    · rw [smul_mul_smul_comm, hs, smul_smul, hrr, one_smul]

theorem exists_quat_sq {a : ℍ[ℝ]} (ha : a ≠ 0) : ∃ b : ℍ[ℝ], b * b = a := by
  have hn : 0 < normSq a := lt_of_le_of_ne normSq_nonneg (Ne.symm (normSq_ne_zero.2 ha))
  have hr : 0 < √(normSq a) := Real.sqrt_pos.2 hn
  obtain ⟨b, -, hb⟩ := exists_sq (a := (√(normSq a))⁻¹ • a) (by
    rw [normSq_smul, sq, ← mul_inv, Real.mul_self_sqrt hn.le, inv_mul_cancel₀ hn.ne'])
  refine ⟨√(√(normSq a)) • b, ?_⟩
  rw [smul_mul_smul_comm, Real.mul_self_sqrt hr.le, hb, smul_smul, mul_inv_cancel₀ hr.ne',
    one_smul]

/-- Every homomorphism `GL₃(ℍ) → ℝ` takes positive values. -/
theorem hom_glH_pos (ν : GL (Fin 3) ℍ[ℝ] →* ℝ) (g : GL (Fin 3) ℍ[ℝ]) : 0 < ν g := by
  obtain ⟨a, ha⟩ := Loc.exists_dg_inv_mul_mem 0 g
  have h1 : ν ((Loc.dg 0 a)⁻¹ * g) = 1 := by
    have : Loc.El (Fin 3) ℍ[ℝ] ≤ ν.toHomUnits.ker :=
      (TauCeti.elementarySubgroup_le_commutator (n := Fin 3) (A := ℍ[ℝ]) (by simp)).trans
        (Group.Abelianization.commutator_le_ker ν.toHomUnits)
    exact congrArg Units.val (MonoidHom.mem_ker.1 (this ha))
  obtain ⟨b, hb⟩ := exists_quat_sq a.ne_zero
  have hb0 : b ≠ 0 := fun e ↦ a.ne_zero (by rw [← hb, e, mul_zero])
  have ha' : a = Units.mk0 b hb0 * Units.mk0 b hb0 := Units.ext hb.symm
  rw [← mul_inv_cancel_left (Loc.dg 0 a) g, map_mul, h1, mul_one, ha', map_mul, map_mul]
  exact mul_self_pos.2 ((Group.isUnit _).map ν).ne_zero

variable {Z : Setup}

/-- Reduced norms of nonzero elements are positive. -/
theorem nrdQ_pos {x : Z.D} (hx : x ≠ 0) : 0 < nrdQ x := by
  obtain ⟨E⟩ := Z.quat
  let ν : GL (Fin 3) ℍ[ℝ] →* ℝ :=
    (nrdB (Z := Z) (R := ℝ)).comp (E.symm.toAlgHom.toMonoidHom.comp (Units.coeHom _))
  let u : (ℝ ⊗[ℚ] Z.D)ˣ := Units.map (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℝ)
    (B := Z.D)).toMonoidHom (Units.mk0 x hx)
  have := hom_glH_pos ν (Units.map E.toAlgHom.toMonoidHom u)
  change 0 < nrdB (E.symm (E ((1 : ℝ) ⊗ₜ x))) at this
  rw [AlgEquiv.symm_apply_apply, nrdB_one_tmul] at this
  exact (Rat.cast_pos (K := ℝ)).1 this

/-- A maximal subfield has no real embedding. -/
theorem isEmpty_real_emb {L : Type} [Field L] [NumberField L] (f : L →ₐ[ℚ] Z.D)
    (hL : Module.finrank ℚ L = Z.n) : IsEmpty (L →+* ℝ) := by
  refine ⟨fun σ ↦ ?_⟩
  obtain ⟨E⟩ := Z.quat
  have hs := TauCeti.Algebra.isSplittingField_of_finrank_eq_deg f
    (hL.trans (TauCeti.Algebra.deg_eq_of_finrank_eq_sq Z.rank).symm)
  let _ : Algebra L ℝ := σ.toAlgebra
  have : IsScalarTower ℚ L ℝ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h1 := (TauCeti.Algebra.isSplittingField_self_iff_index_eq_one ℝ (ℝ ⊗[ℚ] Z.D)).1
    ((TauCeti.Algebra.isSplittingField_baseChange_self_iff ℚ Z.D ℝ).2 (hs.of_isScalarTower ℚ Z.D L ℝ))
  rw [TauCeti.Algebra.index_eq_deg_of_algEquiv_matrix E, TauCeti.Algebra.deg_eq_of_finrank_eq_sq
    (n := 2) (by rw [_root_.Quaternion.finrank_eq_four]; rfl)] at h1
  omega

end
end KernelCore.AM
end
