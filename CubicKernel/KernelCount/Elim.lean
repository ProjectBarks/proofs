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
public import CubicKernel.KernelCount.Stab
public import CubicKernel.Group.SL3

@[expose] public section

/-! # Elementary generation of SL3 over a ring of stable range one -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.BB

noncomputable section

open Matrix CubicKernel.Layers

variable {R : Type} [CommRing R]

/-- Lower unitriangular matrix. -/
def lo3 (u v w : R) : SL3 R := ⟨!![1, 0, 0; u, 1, 0; v, w, 1], by simp [det_fin_three]⟩

/-- Upper unitriangular matrix. -/
def up3 (u v w : R) : SL3 R := ⟨!![1, u, v; 0, 1, w; 0, 0, 1], by simp [det_fin_three]⟩

theorem mat_lo3 (u v w : R) : mat (lo3 u v w) = !![1, 0, 0; u, 1, 0; v, w, 1] := rfl
theorem mat_up3 (u v w : R) : mat (up3 u v w) = !![1, u, v; 0, 1, w; 0, 0, 1] := rfl

theorem lo3_vec (u v w a b c : R) :
    mat (lo3 u v w) *ᵥ ![a, b, c] = ![a, b + u * a, c + v * a + w * b] := by
  ext i; fin_cases i <;> simp [mat_lo3, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem up3_vec (u v w a b c : R) :
    mat (up3 u v w) *ᵥ ![a, b, c] = ![a + u * b + v * c, b + w * c, c] := by
  ext i; fin_cases i <;> simp [mat_up3, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Some element of `H` moves `v` to `w`. -/
def Mv (H : Subgroup (SL3 R)) (v w : Fin 3 → R) : Prop := ∃ g ∈ H, mat g *ᵥ v = w

variable {H : Subgroup (SL3 R)}

theorem Mv.refl (v : Fin 3 → R) : Mv H v v := ⟨1, one_mem _, one_mulVec _⟩

theorem Mv.step {g : SL3 R} (hg : g ∈ H) {v v' w : Fin 3 → R} (e : mat g *ᵥ v = v')
    (h : Mv H v' w) : Mv H v w :=
  let ⟨k, hk, e2⟩ := h; ⟨k * g, mul_mem hk hg, by rw [mat_mul, ← mulVec_mulVec, e, e2]⟩

/-- A subgroup containing the unitriangular matrices. -/
structure Elem (H : Subgroup (SL3 R)) : Prop where
  lo : ∀ u v w, lo3 u v w ∈ H
  up : ∀ u v w, up3 u v w ∈ H

theorem Elem.mv0 (hH : Elem H) {a b c i : R} (hi : a * i = 1) : Mv H ![a, b, c] ![1, 0, 0] := by
  refine Mv.step (hH.lo ((1 - a - b) * i) (-c * i) 0) (v' := ![a, 1 - a, 0]) ?_ ?_
  · rw [lo3_vec]; exact vec3_eq rfl (by linear_combination (1 - a - b) * hi)
      (by linear_combination -c * hi)
  refine Mv.step (hH.up 1 0 0) (v' := ![1, 1 - a, 0]) ?_ ?_
  · rw [up3_vec]; exact vec3_eq (by ring) (by ring) rfl
  refine Mv.step (hH.lo (a - 1) 0 0) ?_ (Mv.refl _)
  rw [lo3_vec]; exact vec3_eq rfl (by ring) (by ring)

/-- The elements of `H` fixing the first basis vector. -/
def stab0 (H : Subgroup (SL3 R)) : Subgroup (SL3 R) where
  carrier := {g | g ∈ H ∧ mat g *ᵥ ![1, 0, 0] = ![1, 0, 0]}
  mul_mem' {g h} hg hh := ⟨mul_mem hg.1 hh.1, by rw [mat_mul, ← mulVec_mulVec, hh.2, hg.2]⟩
  one_mem' := ⟨one_mem _, one_mulVec _⟩
  inv_mem' {g} hg := ⟨inv_mem hg.1, by
    conv_lhs => rw [← hg.2]
    rw [mulVec_mulVec, mat_inv_mul, one_mulVec]⟩

theorem Elem.lo' (hH : Elem H) (w : R) : lo3 0 0 w ∈ stab0 H :=
  ⟨hH.lo _ _ _, by rw [lo3_vec]; exact vec3_eq rfl (by ring) (by ring)⟩

theorem Elem.up' (hH : Elem H) (w : R) : up3 0 0 w ∈ stab0 H :=
  ⟨hH.up _ _ _, by rw [up3_vec]; exact vec3_eq (by ring) (by ring) rfl⟩

theorem Elem.mv1 (hH : Elem H) {z a b i : R} (hi : a * i = 1) :
    Mv (stab0 H) ![z, a, b] ![z, 1, 0] := by
  refine Mv.step (hH.lo' ((1 - a - b) * i)) (v' := ![z, a, 1 - a]) ?_ ?_
  · rw [lo3_vec]; exact vec3_eq rfl (by ring) (by linear_combination (1 - a - b) * hi)
  refine Mv.step (hH.up' 1) (v' := ![z, 1, 1 - a]) ?_ ?_
  · rw [up3_vec]; exact vec3_eq (by ring) (by ring) rfl
  refine Mv.step (hH.lo' (a - 1)) ?_ (Mv.refl _)
  rw [lo3_vec]; exact vec3_eq rfl (by ring) (by ring)

end

end CubicKernel.Core.BB
