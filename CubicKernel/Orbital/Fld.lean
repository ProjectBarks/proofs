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

public import CubicKernel.Base
public import CubicKernel.Orbital.Frame

@[expose] public section

/-! # The cubic field inside D -/

set_option linter.all false

namespace CubicKernel.Arith.Ob

open NumberField Module Finset Filter CubicKernel.Core CubicKernel.Core.MPf CubicKernel.Core.Sh Sv

noncomputable section

open Polynomial
open CubicKernel.Layers (mat)

variable {Z : Setup} {L : Type} [Field L] [NumberField L]

/-- An embedding of `L` into `D` sending `u` to a given root. -/
theorem exists_embD (h3 : finrank ℚ L = 3) {a b c : ℤ} {u : L} (hno : NoRoot a b c)
    (hu : cub (a : L) b c u = 0) {x : Z.D} (hx : aeval x (pol a b c) = 0) :
    ∃ f : L →ₐ[ℚ] Z.D, f u = x := by
  have : Fact (Irreducible (pol a b c)) := ⟨hno.irreducible⟩
  have h1 : aeval u (pol a b c) = 0 := by rw [aeval_pol, hu]
  let f := liftQ (pol a b c) u h1
  have hbij : Function.Bijective f := by
    refine ⟨f.toRingHom.injective, ?_⟩
    have hfr : finrank ℚ (AdjoinRoot (pol a b c)) = finrank ℚ L := by
      rw [(AdjoinRoot.powerBasis (pol_monic a b c).ne_zero).finrank, AdjoinRoot.powerBasis_dim,
        pol_natDegree, h3]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap)
      hfr).1 f.toRingHom.injective
  let e := AlgEquiv.ofBijective f hbij
  refine ⟨(liftD (pol a b c) x hx).comp e.symm.toAlgHom, ?_⟩
  have : e.symm u = AdjoinRoot.root _ := by
    rw [AlgEquiv.symm_apply_eq]; exact (liftQ_root _ u h1).symm
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, this, liftD_root]

/-- A frame for one element of `D`. -/
theorem exists_frame_of_hasChar {x : Z.D} {b c : ℤ} (hch : Z.HasChar x b c (-1))
    {r : Fin 3 → ℝ} (hr : Function.Injective r)
    (h1 : (b : ℝ) = -(r 0 + r 1 + r 2)) (h2 : (c : ℝ) = r 0 * r 1 + r 0 * r 2 + r 1 * r 2)
    (h3 : r 0 * r 1 * r 2 = 1) : ∃ h : SL3 ℝ, InFr h (toR Z x) r := by
  obtain ⟨e1, e2, e3⟩ := hasChar_iff.1 hch
  refine exists_frame hr ?_ ?_ ?_
  · rw [trace_rep, show trd x = -b by linarith]; simp; linarith
  · rw [trace_adjugate_rep, ← e2]; simpa using h2
  · rw [det_rep', show nrdQ x = 1 by linarith, h3]; simp

section
variable {a b c : ℤ} {u : L} (E : Emb L) (hno : NoRoot a b c) (hu : cub (a : L) b c u = 0)
  (f : L →ₐ[ℚ] Z.D)
include hno hu

/-- The whole field is diagonal in a frame for a generator. -/
theorem inFr_all {h : SL3 ℝ} (H : InFr h (toR Z (f u)) fun i => E.σ i u) (y : L) :
    InFr h (toR Z (f y)) fun i => E.σ i y := by
  obtain ⟨i, j, k, rfl⟩ := exists_el E.deg hno hu y
  have e1 : Matrix.diagonal (fun l => E.σ l (el u (i : L) j k)) =
      (i : ℝ) • (1 : M3 ℝ) + (j : ℝ) • Matrix.diagonal (fun l => E.σ l u) +
        (k : ℝ) • (Matrix.diagonal (fun l => E.σ l u) * Matrix.diagonal (fun l => E.σ l u)) := by
    refine Matrix.ext fun l m => ?_
    by_cases hlm : l = m
    · subst hlm; simp [el, sq]
    · simp [hlm]
  have e2 : toR Z (f (el u (i : L) j k)) =
      (i : ℝ) • (1 : M3 ℝ) + (j : ℝ) • toR Z (f u) + (k : ℝ) • (toR Z (f u) * toR Z (f u)) := by
    have hq : ∀ q : ℚ, toR Z (f (q : L)) = algebraMap ℝ (M3 ℝ) q := fun q => by
      rw [← eq_ratCast (algebraMap ℚ L), f.commutes, (toR Z).commutes,
        IsScalarTower.algebraMap_apply ℚ ℝ (M3 ℝ)]; rfl
    simp only [el, sq, map_add, map_mul, hq, Algebra.smul_def, mul_one]
  unfold InFr at H ⊢
  rw [e1, e2]
  have H2 : toR Z (f u) * toR Z (f u) * mat h = mat h *
      (Matrix.diagonal (fun l => E.σ l u) * Matrix.diagonal (fun l => E.σ l u)) := by
    rw [mul_assoc, H, ← mul_assoc, H, mul_assoc]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, H, H2]

/-- An element of `Γ` commuting with a generator is a unit of `L`. -/
theorem exists_unit (E : Emb L) (m : Z.Gamma) (hm : f u * Z.elt m = Z.elt m * f u) :
    ∃ w : (𝓞 L)ˣ, f (w : L) = Z.elt m := by
  obtain ⟨y, hy⟩ := mem_range_of_commute f E.deg (z := Z.elt m) fun y => by
    obtain ⟨i, j, k, rfl⟩ := exists_el E.deg hno hu y
    have hc : Commute (f u) (Z.elt m) := hm
    have hq : ∀ q : ℚ, Commute (f (q : L)) (Z.elt m) := fun q => by
      rw [map_ratCast, ← eq_ratCast (algebraMap ℚ Z.D)]; exact Algebra.commute_algebraMap_left _ _
    simp only [el, map_add, map_mul, map_pow]
    exact (((hq i).add_left ((hq j).mul_left hc)).add_left ((hq k).mul_left (hc.pow_left 2))).eq
  have hint : ∀ (z : L) (n : Z.Gamma), f z = Z.elt n → IsIntegral ℤ z := fun z n hz =>
    (isIntegral_algHom_iff (f.restrictScalars ℤ) f.toRingHom.injective).1
      (hz ▸ isIntegral_of_mem (ord Z) (elt_mem n))
  have hinv : Z.elt m * Z.elt m⁻¹ = 1 := congrArg (fun n : Z.Gamma => Z.elt n) (mul_inv_cancel m)
  have hy' : f y⁻¹ = Z.elt m⁻¹ := by
    rw [map_inv₀, hy]; exact inv_eq_of_mul_eq_one_right hinv
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [← hy, map_zero, zero_mul] at hinv; exact zero_ne_one hinv
  exact ⟨⟨⟨y, hint y m hy⟩, ⟨y⁻¹, hint _ _ hy'⟩,
    RingOfIntegers.coe_injective (mul_inv_cancel₀ hy0),
    RingOfIntegers.coe_injective (inv_mul_cancel₀ hy0)⟩, hy⟩

end

end

end CubicKernel.Arith.Ob
