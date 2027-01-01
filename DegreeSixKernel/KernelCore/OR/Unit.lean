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
public import DegreeSixKernel.KernelCore.OR.Pair
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Every unit of `ℚ_v` is the reduced norm of a unit of `O_v` -/

set_option autoImplicit false
set_option linter.all false

namespace KernelCore.OR

open DegreeSixKernel KernelCore KernelCore.Ord KernelCore.Loc KernelCore.Ap WithZero Matrix Module

noncomputable section
section Fld

open TauCeti ValuativeRel

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Units are norms from the unramified extension. -/
theorem exists_unr_norm (d : ℕ) {a : F} (ha : valuation F a = 1) :
    ∃ y : Unr F d, Algebra.norm F y = a := by
  let _ := algebraicExtensionValuativeRel F (Unr F d)
  let _ := algebraicExtensionNormedFieldTopology F (Unr F d)
  have := finiteExtension_isNonarchimedeanLocalField F (Unr F d)
  have := algebraicExtension_valuativeExtension F (Unr F d)
  have : IsUnramified F (Unr F d) := isUnramified_unramifiedExtension
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have h : Units.mk0 a ha0 ∈ (unitFiltration (Unr F d) 0).map (Algebra.normUnits F) := by
    rw [map_normUnits_unitFiltration]; exact (mem_unitFiltration_zero _).2 ha
  obtain ⟨y, -, hy⟩ := h
  exact ⟨y, congrArg Units.val hy⟩

variable {D : Type} [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D]
  [FiniteDimensional F D]

theorem exists_div_norm {ν : D →* F} (hν : IsNrd ν) {a : F} (ha : Intg a) (ha' : Intg a⁻¹)
    (ha0 : a ≠ 0) : ∃ y : D, ν y = a := by
  have : NeZero (TauCeti.Algebra.deg F D) := ⟨(TauCeti.Algebra.deg_pos F D).ne'⟩
  obtain ⟨f⟩ := nonempty_emb (F := F) (D := D) rfl
  have h1 : valuation F a = 1 := by
    rw [Intg, map_inv₀] at ha'
    exact le_antisymm ha ((inv_le_one₀ (zero_lt_iff.2 (by simpa using ha0))).1 ha')
  obtain ⟨y, hy⟩ := exists_unr_norm (TauCeti.Algebra.deg F D) h1
  exact ⟨f y, (hν _ f (finrank_unramifiedExtension (NeZero.ne _)) y).trans hy⟩

end Fld

variable {Z : Setup} {v : Place}
  {Δ : Type} [DivisionRing Δ] [Algebra (Kv v) Δ] [Algebra.IsCentral (Kv v) Δ]
  [FiniteDimensional (Kv v) Δ] {r : ℕ} (e : Z.Dv v ≃ₐ[Kv v] Matrix (Fin r) (Fin r) Δ)
  (o : Fin r)

include e o in
/-- `O_v` is conjugate to the ring of integral matrices. -/
theorem exists_frame : ∃ u : (Z.Dv v)ˣ, ∀ x : Z.Dv v,
    (∀ i j, (dvOf e o).Dp' 0 (e x i j)) → Dp v 0 (cjl u x) := by
  obtain ⟨g0, hg0⟩ := (lat_latO e o).exists_basis _
  obtain ⟨k, hk⟩ := exists_dp_of_entries e o
  let u0 := (glE e).symm g0
  obtain ⟨l, hl⟩ := exists_dp_linear' (LinearMap.mulLeftRight (Kv v)
    ((u0 : Z.Dv v), ((u0⁻¹ : (Z.Dv v)ˣ) : Z.Dv v)))
  have hmem : ∀ z : Z.Dv v, z ∈ stabO e o ↔ ∀ i j, (dvOf e o).Dp' 0 (e (cjl u0 z) i j) :=
    fun z ↦ by rw [cjl_glE]; exact (dvOf e o).stab_iff hg0 _
  refine ⟨u0⁻¹, fun x hx ↦ dp_of_overorder (stabO e o) (k + l) (fun _ ↦ mem_stabO e o)
    (fun z hz ↦ ?_) ((hmem _).2 ?_)⟩
  · have := hl _ _ (hk _ ((hmem z).1 hz))
    rw [AlgEquiv.symm_apply_apply, LinearMap.mulLeftRight_apply] at this
    simp only [cjl, ← mul_assoc, Units.mul_inv, one_mul] at this
    rw [Units.mul_inv_cancel_right] at this
    exact this.mono (by push_cast; omega)
  · rwa [cjl_cjl, inv_mul_cancel, show cjl 1 x = x by simp [cjl]]

theorem nrdB_cjl (u : (Z.Dv v)ˣ) (x : Z.Dv v) : nrdB (cjl u x) = nrdB x := by
  rw [cjl, map_mul, map_mul, mul_right_comm, ← map_mul, Units.inv_mul, map_one, one_mul]

theorem dgm_int {a : Δ} (ha : (dvOf e o).Dp' 0 a) (i j : Fin r) :
    (dvOf e o).Dp' 0 (e (e.symm (dgm o a)) i j) := by
  rw [AlgEquiv.apply_symm_apply, dgm_apply, Matrix.diagonal_apply]
  split_ifs
  exacts [ha, (dvOf e o).one', (dvOf e o).zero' _]

include e o in
theorem exists_unit_nrd_of {a : Kv v} (ha : Valued.v a = 1) :
    ∃ b b' : Z.Dv v, Dp v 0 b ∧ Dp v 0 b' ∧ b * b' = 1 ∧ b' * b = 1 ∧ nrdB b = a := by
  have := finite_res v
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have h0 : VDeep v 0 a := vdeep_zero_iff.2 ha.le
  have h1 : VDeep v 0 a⁻¹ := vdeep_zero_iff.2 (by rw [map_inv₀, ha, inv_one])
  obtain ⟨y, hy⟩ := exists_div_norm (isNrd_nrdD e o) (intg_iff'.2 h0) (intg_iff'.2 h1) ha0
  have hy0 : y ≠ 0 := by rintro rfl; exact ha0 (hy ▸ (dvOf e o).ν_zero)
  have hy' : nrdD e o y⁻¹ = a⁻¹ := by rw [← hy]; exact (dvOf e o).ν_inv y
  obtain ⟨u, hu⟩ := exists_frame e o
  have hm : ∀ p q : Δ, cjl u (e.symm (dgm o p)) * cjl u (e.symm (dgm o q)) =
      cjl u (e.symm (dgm o (p * q))) := fun p q ↦ by
    simp only [cjl, map_mul, mul_assoc, Units.mul_inv_cancel_left]
  have hone : cjl u (e.symm (dgm o 1)) = 1 := by simp [cjl]
  refine ⟨cjl u (e.symm (dgm o y)), cjl u (e.symm (dgm o y⁻¹)),
    hu _ (dgm_int e o (show VDeep v 0 (nrdD e o y) from hy ▸ h0)),
    hu _ (dgm_int e o (show VDeep v 0 (nrdD e o y⁻¹) from hy' ▸ h1)),
    by rw [hm, mul_inv_cancel₀ hy0, hone], by rw [hm, inv_mul_cancel₀ hy0, hone],
    (nrdB_cjl u _).trans hy⟩

/-- Every unit of `ℚ_v` is the reduced norm of a unit of `O_v`. -/
theorem exists_unit_nrd {a : Kv v} (ha : Valued.v a = 1) :
    ∃ b b' : Z.Dv v, Dp v 0 b ∧ Dp v 0 b' ∧ b * b' = 1 ∧ b' * b = 1 ∧ nrdB b = a := by
  obtain ⟨r, _, Δ, _, _, _, _, ⟨e⟩⟩ := exists_wedderburn (Z := Z) v
  exact exists_unit_nrd_of e 0 ha

end

end KernelCore.OR
end
