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

public import SuperApproximation.Shared.Kernels
public import SuperApproximation.Affine.AffineForms

/-!
# Affine non-concentration in the adjoint model
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset SuperApproximation Module
open Expansion (sint)

set_option linter.unusedSectionVars false

noncomputable section

/-! ### Flattening matrices -/

/-- A matrix as a vector. -/
def flatV (D : ℕ) : QMat D ≃ₗ[ℚ] (Fin D × Fin D → ℚ) where
  toFun x ij := x ij.1 ij.2
  invFun y := Matrix.of fun i j => y (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem flatV_apply {D : ℕ} (x : QMat D) (ij : Fin D × Fin D) : flatV D x ij = x ij.1 ij.2 := rfl

theorem flatV_symm_apply {D : ℕ} (y : Fin D × Fin D → ℚ) (i j : Fin D) :
    (flatV D).symm y i j = y (i, j) := rfl

theorem flatV_forall {D : ℕ} (x : QMat D) (P : ℚ → Prop) :
    (∀ ij, P (flatV D x ij)) ↔ ∀ i j, P (x i j) := Prod.forall

/-- `mform l` as a linear map. -/
def mformL {D : ℕ} (l : QMat D) : QMat D →ₗ[ℚ] ℚ where
  toFun := mform l
  map_add' x y := by simp [mform, mul_add, sum_add_distrib]
  map_smul' c x := by simp [mform, mul_sum, mul_left_comm]

/-- Left multiplication on flattened matrices. -/
def lmul (D : ℕ) : QMat D →ₗ[ℚ] ((Fin D × Fin D → ℚ) →ₗ[ℚ] (Fin D × Fin D → ℚ)) where
  toFun x := (flatV D).toLinearMap ∘ₗ LinearMap.mulLeft ℚ x ∘ₗ (flatV D).symm.toLinearMap
  map_add' x y := LinearMap.ext fun z => by simp [add_mul]
  map_smul' c x := by ext; simp

theorem lmul_apply {D : ℕ} (x : QMat D) (y : Fin D × Fin D → ℚ) :
    lmul D x y = flatV D (x * (flatV D).symm y) := rfl

theorem mat_mul_sint {q₀ D : ℕ} {x y : QMat D} (hx : ∀ i j, x i j ∈ sint q₀)
    (hy : ∀ i j, y i j ∈ sint q₀) (i j : Fin D) : (x * y) i j ∈ sint q₀ := by
  rw [Matrix.mul_apply]
  exact (sint q₀).sum_mem fun k _ => (sint q₀).mul_mem (hx i k) (hy k j)

theorem one_sint {q₀ D : ℕ} (i j : Fin D) : (1 : QMat D) i j ∈ sint q₀ := by
  rw [Matrix.one_apply]; split_ifs
  exacts [(sint q₀).one_mem, (sint q₀).zero_mem]

namespace LieModel

variable (𝔤 : LieModel)

/-- `E` as a subalgebra. -/
def Ealg : Subalgebra ℚ (QMat 𝔤.D) := Subalgebra.centralizer ℚ {z | ∃ i a, 𝔤.sc i a = z}

theorem mem_Ealg {x : QMat 𝔤.D} : x ∈ 𝔤.Ealg ↔ x ∈ 𝔤.E := by
  rw [Ealg, Subalgebra.mem_centralizer_iff]
  exact ⟨fun h i a => (h _ ⟨i, a, rfl⟩).symm, fun h _ ⟨i, a, e⟩ => e ▸ (h i a).symm⟩

theorem mul_mem_E {x y : QMat 𝔤.D} (hx : x ∈ 𝔤.E) (hy : y ∈ 𝔤.E) : x * y ∈ 𝔤.E :=
  𝔤.mem_Ealg.1 (mul_mem (𝔤.mem_Ealg.2 hx) (𝔤.mem_Ealg.2 hy))

theorem one_mem_E : (1 : QMat 𝔤.D) ∈ 𝔤.E := 𝔤.mem_Ealg.1 (one_mem _)

/-- `E` as a space of vectors. -/
def EV : Submodule ℚ (Fin 𝔤.D × Fin 𝔤.D → ℚ) :=
  𝔤.Ealg.toSubmodule.comap (flatV 𝔤.D).symm.toLinearMap

theorem mem_EV {y : Fin 𝔤.D × Fin 𝔤.D → ℚ} : y ∈ 𝔤.EV ↔ (flatV 𝔤.D).symm y ∈ 𝔤.E := 𝔤.mem_Ealg

/-- Coordinates on `O`. -/
def coordO : Coord 𝔤.EV := coord 𝔤.EV

/-- A form on flattened matrices. -/
def formV (l : QMat 𝔤.D) : (Fin 𝔤.D × Fin 𝔤.D → ℚ) →ₗ[ℚ] ℚ :=
  mformL l ∘ₗ (flatV 𝔤.D).symm.toLinearMap

variable {𝔤}

theorem PrimForm.int {m : ℕ} {l : QMat 𝔤.D} (h : 𝔤.PrimForm m l) :
    ∀ y ∈ 𝔤.EV, (∀ i, (y i).den = 1) → (𝔤.formV l y).den = 1 :=
  fun y hy hi => h.1 _ ⟨𝔤.mem_EV.1 hy, fun i j => hi (i, j)⟩

theorem PrimForm.prim {m : ℕ} {l : QMat 𝔤.D} (h : 𝔤.PrimForm m l) :
    Primitive m (𝔤.coordO.form (𝔤.formV l)) := fun p hp hd => by
  obtain ⟨x, hx, hpx⟩ := h.2 p hp hd
  exact 𝔤.coordO.form_prim h.int ⟨flatV _ x, 𝔤.mem_EV.2 hx.1, fun ij => hx.2 _ _, hpx⟩

end LieModel

namespace Model

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω)

theorem A_mem (g : gen Ω) : M.A g ∈ M.𝔤.E := (M.aut g).1
theorem A_sint (g : gen Ω) (i j : Fin M.𝔤.D) : M.A g i j ∈ sint q₀ := (M.int g i j).1
theorem A_mul (g h : gen Ω) : M.A (g * h) = M.A g * M.A h := by simp [A]
theorem A_one : M.A 1 = 1 := by simp [A]
theorem A_inv_mul (g : gen Ω) : M.A g⁻¹ * M.A g = 1 := by rw [← A_mul, inv_mul_cancel, A_one]
theorem A_mul_inv (g : gen Ω) : M.A g * M.A g⁻¹ = 1 := by rw [← A_mul, mul_inv_cancel, A_one]

/-- Left multiplication on `E`. -/
def lact : Coord.Act (V := M.𝔤.EV) q₀ M.ρ where
  T := lmul _
  mem g y hy := M.𝔤.mem_EV.2 (M.𝔤.mul_mem_E (M.A_mem g) (M.𝔤.mem_EV.1 hy))
  one y _ := by rw [map_one, Units.val_one, lmul_apply, one_mul]; rfl
  mul g h y _ := by rw [map_mul, Units.val_mul, lmul_apply, lmul_apply, lmul_apply, mul_assoc]; rfl
  int g y _ hy ij := mat_mul_sint (M.A_sint g) (fun i j => hy (i, j)) ij.1 ij.2

theorem one_mem_EV : flatV M.𝔤.D 1 ∈ M.𝔤.EV := M.𝔤.mem_EV.2 M.𝔤.one_mem_E

theorem lact_one (g : gen Ω) : M.lact.T (M.ρ g) (flatV _ 1) = flatV _ (M.A g) := by
  change flatV _ (M.A g * 1) = _; rw [mul_one]

theorem lact_orbit : SpanningOrbit q₀ (M.lact.rep M.𝔤.coordO) (aug (M.𝔤.coordO.co (flatV _ 1))) := by
  refine M.lact.orbit (C := M.𝔤.coordO) M.valid M.conn M.one_mem_EV (fun ij => one_sint ij.1 ij.2) ?_
  intro y hy
  have := Submodule.mem_map_of_mem (f := (flatV M.𝔤.D).toLinearMap) (M.span_sub _ (M.𝔤.mem_EV.1 hy))
  rw [Submodule.map_span, ← Set.range_comp] at this
  simp only [M.lact_one]
  exact this

theorem formAt_lact {m : ℕ} {l : QMat M.𝔤.D} (hl : M.𝔤.PrimForm m l) (b : ℤ) (g : gen Ω) :
    formAt (M.lact.rep M.𝔤.coordO) (aug (M.𝔤.coordO.co (flatV _ 1)))
      (M.𝔤.coordO.aform (M.𝔤.formV l) b) g = mform l (M.A g) - b := by
  rw [M.lact.formAt_eq (C := M.𝔤.coordO) M.one_mem_EV hl.int, M.lact_one]; rfl

end Model

theorem affNonConc (H : NonConcC) : AffNonConcC := by
  intro q₀ d Ω M
  obtain ⟨C, c, hC, hc, H⟩ := H q₀ d _ Ω _ _ M.lact_orbit
  refine ⟨C, c, hC, hc, fun m hm l b hl n hn => ?_⟩
  have := H m hm _ (augF_prim (-b) hl.prim) n hn
  simp only [← M.formAt_lact hl b]
  exact this

theorem affSelection (H : SelectionC) : AffSelectionC := by
  intro q₀ d Ω M ϑ hϑ
  obtain ⟨c, hc, C, N, H⟩ := H q₀ d _ Ω _ _ M.lact_orbit ϑ hϑ
  refine ⟨c, hc, C, N, fun q hq hN I e l b hI hprod n hn => ?_⟩
  refine le_trans (walk_mono fun g hg => hg.trans_le (le_of_eq ?_))
    (H q hq hN I e (fun p => M.𝔤.coordO.aform (M.𝔤.formV (l p)) (b p))
      (fun p hp => ⟨(hI p hp).1, (hI p hp).2.1, augF_prim _ (hI p hp).2.2.prim⟩) hprod n hn)
  refine sum_congr rfl fun p hp => ?_
  rw [M.formAt_lact (hI p hp).2.2]

end

end Shared
