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
public import CubicKernel.Metaplectic.Gauss

@[expose] public section

/-!
# Generation of `SL₃(ℤ_v)` by transvections

Consequently a splitting of a central extension over `SL₃(ℚ_v)` agrees on `SL₃(ℤ_v)` with
any other splitting over `SL₃(ℤ_v)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false

noncomputable section

namespace CubicKernel.Layers.NC

open WithZero CubicKernel.Defs CubicKernel.Core CubicKernel.Arith

variable {v : Place}

theorem ks0 {g : SL3 (Kv v)} (hg : g ∈ KS v 0) (i j : Fin 3) : VDeep v 0 (mat g i j) :=
  mdp_int (mem_KS.1 hg) i j

theorem nz_of_unit {x : Kv v} (h : Valued.v x = 1) : x ≠ 0 := by rintro rfl; simp at h

theorem exists_unit_col {g : SL3 (Kv v)} (hg : g ∈ KS v 0) (j : Fin 3) :
    ∃ i, Valued.v (mat g i j) = 1 := by
  by_contra h
  push Not at h
  have h1 : ∀ i, VDeep v 1 (mat g i j) := fun i => by
    by_contra h'; exact h i (valued_eq_one (ks0 hg i j) h')
  have := vdeep_sum Finset.univ fun i _ => VDeep.mul0 (ks0 (inv_mem hg) j i) (h1 i)
  rw [← Matrix.mul_apply, mat_inv_mul, Matrix.one_apply_eq] at this
  exact not_vdeep_one (map_one _) this

theorem isU_of_int {a : (Kv v)ˣ} (h : VDeep v 0 (a : Kv v))
    (h' : VDeep v 0 ((a⁻¹ : (Kv v)ˣ) : Kv v)) : IsU a := valued_eq_one h fun h1 => by
  have := VDeep.mul0' h1 h'
  rw [Units.mul_inv] at this
  exact not_vdeep_one (map_one _) this

section Elim

variable {H : Subgroup (SL3 (Kv v))}
  (hH : ∀ (i j : Fin 3) (h : i ≠ j) (c : Kv v), VDeep v 0 c → tv h c ∈ H)
include hH

/-- A row operation. -/
theorem row0 {i j : Fin 3} (h : i ≠ j) {c : Kv v} (hc : VDeep v 0 c) {g : SL3 (Kv v)}
    (hg : g ∈ KS v 0)
    (H' : ∀ g' ∈ KS v 0, (∀ b, mat g' i b = mat g i b + c * mat g j b) →
      (∀ a b, a ≠ i ∨ mat g j b = 0 → mat g' a b = mat g a b) → g' ∈ H) : g ∈ H := by
  rw [← mul_mem_cancel_left (hH i j h _ hc)]
  refine H' _ (mul_mem (tv_mem_KS h hc) hg) (fun b => ?_) (fun a b hab => ?_)
  · rw [mat_mul, tv_mul_apply, ite_eq_left rfl]
  · rw [mat_mul, tv_mul_apply]
    rcases hab with ha | hb
    · rw [ite_eq_right ha, add_zero]
    · simp [hb]

/-- Clear the entry `(i, j)` by a row operation. -/
theorem clr_row {i j : Fin 3} (h : i ≠ j) {g : SL3 (Kv v)} (hg : g ∈ KS v 0)
    (hu : Valued.v (mat g j j) = 1)
    (H' : ∀ g' ∈ KS v 0, mat g' i j = 0 →
      (∀ a b, a ≠ i ∨ mat g j b = 0 → mat g' a b = mat g a b) → g' ∈ H) : g ∈ H := by
  have h0 := nz_of_unit hu
  refine row0 hH h (VDeep.neg (vdeep_div_unit (ks0 hg i j) hu)) hg fun g' hg' e k =>
    H' g' hg' ?_ k
  rw [e]; field_simp; ring

/-- Clear the entry `(i, j)` by a column operation. -/
theorem clr_col {i j : Fin 3} (h : i ≠ j) {g : SL3 (Kv v)} (hg : g ∈ KS v 0)
    (hu : Valued.v (mat g i i) = 1)
    (H' : ∀ g' ∈ KS v 0, mat g' i j = 0 →
      (∀ a b, b ≠ j ∨ mat g a i = 0 → mat g' a b = mat g a b) → g' ∈ H) : g ∈ H := by
  have h0 := nz_of_unit hu
  have hc : VDeep v 0 (-(mat g i j / mat g i i)) := VDeep.neg (vdeep_div_unit (ks0 hg i j) hu)
  rw [← mul_mem_cancel_right (hH i j h _ hc)]
  refine H' _ (mul_mem hg (tv_mem_KS h hc)) ?_ (fun a b hab => ?_)
  · rw [mat_mul, mul_tv_apply, ite_eq_left rfl]; field_simp; ring
  · rw [mat_mul, mul_tv_apply]
    rcases hab with hb | ha
    · rw [ite_eq_right hb, add_zero]
    · simp [ha]

/-- Make the entry `(j, j)` a unit. -/
theorem pivot {j : Fin 3} {g : SL3 (Kv v)} (hg : g ∈ KS v 0)
    (H' : ∀ g' ∈ KS v 0, Valued.v (mat g' j j) = 1 →
      (∀ a b, a ≠ j ∨ (∀ i, Valued.v (mat g i j) = 1 → mat g i b = 0) →
        mat g' a b = mat g a b) → g' ∈ H) : g ∈ H := by
  by_cases hu : Valued.v (mat g j j) = 1
  · exact H' g hg hu fun _ _ _ => rfl
  obtain ⟨i, hi⟩ := exists_unit_col hg j
  have hij : j ≠ i := by rintro rfl; exact hu hi
  have hd : VDeep v 1 (mat g j j) := by
    by_contra h'; exact hu (valued_eq_one (ks0 hg j j) h')
  refine row0 hH hij vdeep_one hg fun g' hg' e k => H' g' hg' ?_ fun a b hab =>
    k a b (hab.imp_right fun h => h i hi)
  rw [e, one_mul, add_comm]; exact valued_eq_one_add hi hd

theorem wd_mem {i j : Fin 3} (h : i ≠ j) {t : (Kv v)ˣ} (ht : IsU t) :
    Wd (tv h) (tv h.symm) t ∈ H :=
  mul_mem (mul_mem (hH _ _ _ _ ht.int) (hH _ _ _ _ (VDeep.neg (vdeep_inv ht))))
    (hH _ _ _ _ ht.int)

/-- Integral transvections generate `SL₃(ℤ_v)`. -/
theorem KS0_le : KS v 0 ≤ H := by
  intro g hg
  refine pivot hH (j := 0) hg fun g0 h0 u0 _ => ?_
  refine clr_row hH n01.symm h0 u0 fun g1 h1 e10 r1 => ?_
  rw [← r1 0 0 (by simp)] at u0
  refine clr_row hH n02.symm h1 u0 fun g2 h2 e20 r2 => ?_
  rw [← r2 0 0 (by simp)] at u0
  rw [← r2 1 0 (by simp)] at e10
  refine clr_col hH n01 h2 u0 fun g3 h3 e01 c3 => ?_
  rw [← c3 0 0 (by simp)] at u0
  rw [← c3 2 0 (by simp)] at e20
  rw [← c3 1 0 (by simp)] at e10
  refine clr_col hH n02 h3 u0 fun g4 h4 e02 c4 => ?_
  rw [← c4 2 0 (by simp)] at e20
  rw [← c4 1 0 (by simp)] at e10
  rw [← c4 0 1 (by simp)] at e01
  refine pivot hH (j := 1) h4 fun g4' h4' u1 p4 => ?_
  have z : ∀ i, Valued.v (mat g4 i 1) = 1 → mat g4 i 0 = 0 := fun i hi => by
    fin_cases i
    · exact absurd hi (by simp [e01])
    exacts [e10, e20]
  rw [← p4 2 0 (Or.inr z)] at e20
  rw [← p4 1 0 (Or.inr z)] at e10
  rw [← p4 0 1 (by simp)] at e01
  rw [← p4 0 2 (by simp)] at e02
  refine clr_row hH n12.symm h4' u1 fun g5 h5 e21 r5 => ?_
  rw [← r5 1 1 (by simp)] at u1
  rw [← r5 2 0 (Or.inr e10)] at e20
  rw [← r5 1 0 (by simp)] at e10
  rw [← r5 0 1 (by simp)] at e01
  rw [← r5 0 2 (by simp)] at e02
  refine clr_col hH n12 h5 u1 fun g6 h6 e12 c6 => ?_
  rw [← c6 0 2 (Or.inr e01)] at e02
  rw [← c6 2 0 (by simp)] at e20
  rw [← c6 1 0 (by simp)] at e10
  rw [← c6 0 1 (by simp)] at e01
  rw [← c6 2 1 (by simp)] at e21
  have hd : mat g6 = Matrix.diagonal (mat g6).diag := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [e10, e20, e01, e02, e21, e12]
  obtain ⟨a, b, rfl, -⟩ := exists_d3 hd
  have hinv := inv_mem h6
  rw [d3_inv] at hinv
  have ua : IsU a := isU_of_int (ks0 h6 0 0) (ks0 hinv 0 0)
  have ub : IsU b := isU_of_int (ks0 h6 1 1) (ks0 hinv 1 1)
  rw [d3_eq, ← Hd1, ← Hd2]
  exact mul_mem (mul_mem (wd_mem hH _ ua) (wd_mem hH _ isU_one.neg))
    (mul_mem (wd_mem hH _ (ua.mul ub)) (wd_mem hH _ isU_one.neg))

end Elim

/-- Commutators do not depend on the choice of lifts. -/
theorem Cov.comm_eq_comm {A E : Type} [Group A] [Group E] {q : ℕ} {C : Cov A E q}
    {e f e' f' : E} (h : C.θ e = C.θ e') (h' : C.θ f = C.θ f') :
    e * f * e⁻¹ * f⁻¹ = e' * f' * e'⁻¹ * f'⁻¹ := by
  obtain ⟨a, rfl⟩ := C.exists_ι h
  obtain ⟨b, rfl⟩ := C.exists_ι h'
  have k : ∀ (a : ZMod q) (x y : E), C.ι a * x * y * (C.ι a * x)⁻¹ = x * y * x⁻¹ :=
    fun a x y => by
      rw [show C.ι a * x * y * (C.ι a * x)⁻¹ = C.ι a * (x * y * x⁻¹) * (C.ι a)⁻¹ by group,
        ← C.cen, mul_inv_cancel_right]
  rw [k, mul_assoc e', mul_assoc e', k]; simp only [mul_assoc]

/-- A splitting of a central extension over `SL₃(ℚ_v)` lands, on `SL₃(ℤ_v)`, in any
subgroup `S` lying over `SL₃(ℤ_v)`. -/
theorem mem_of_KS0 {A E : Type} [Group A] [Group E] {q : ℕ}
    (C : Cov A E q) (j : SL3 (Kv v) →* A) (s : SL3 (Kv v) →* E) (hs : ∀ g, C.θ (s g) = j g)
    (S : Subgroup E) (hS : ∀ g ∈ KS v 0, ∃ e ∈ S, C.θ e = j g) {g : SL3 (Kv v)}
    (hg : g ∈ KS v 0) : s g ∈ S := by
  refine KS0_le (H := S.comap s) (fun i l h c hc => ?_) hg
  obtain ⟨h1, h2⟩ := third_ne i l h
  obtain ⟨e, he, he'⟩ := hS _ (tv_mem_KS (n := 0) h1 hc)
  obtain ⟨f, hf, hf'⟩ := hS _ (tv_mem_KS (n := 0) h2 vdeep_one)
  have := tv_comm' h1 h2 h c 1
  rw [mul_one] at this
  change s _ ∈ S
  rw [← this, map_mul, map_mul, map_mul, map_inv, map_inv,
    Cov.comm_eq_comm ((hs _).trans he'.symm) ((hs _).trans hf'.symm)]
  exact mul_mem (mul_mem (mul_mem he hf) (inv_mem he)) (inv_mem hf)

end CubicKernel.Layers.NC

end
