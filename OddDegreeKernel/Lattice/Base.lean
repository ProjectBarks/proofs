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

public import OddDegreeKernel.Reduction.Mink
public import OddDegreeKernel.Shell.Ref
import all OddDegreeKernel.Reduction.Mink
import all OddDegreeKernel.Shell.Ref

/-! # The lattice `SLₙ(ℤ)` and entry bounds -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace DirectPart.K

noncomputable section

open Matrix Finset LayerPart.Sh
open Inputs (castM)
open Inputs.BB (Bd)

/-- `SLₙ(ℤ)`. -/
abbrev GZ (n : ℕ) := Matrix.SpecialLinearGroup (Fin n) ℤ

/-- `SLₙ(ℝ)`. -/
abbrev GR (n : ℕ) := SL n

/-- Integral `n × n` matrices. -/
abbrev MZ (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

variable {n : ℕ}

/-- The inclusion `SLₙ(ℤ) → SLₙ(ℝ)`. -/
def inc : GZ n →* GR n := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)

/-- The matrix of an integral element. -/
abbrev mz (γ : GZ n) : MZ n := γ.1

theorem mt_inc (γ : GZ n) : mt (inc γ) = castM ℝ (mz γ) := rfl

theorem inc_apply (γ : GZ n) (i j : Fin n) : mt (inc γ) i j = (mz γ i j : ℝ) := rfl

@[simp] theorem mz_mul (g h : GZ n) : mz (g * h) = mz g * mz h := rfl
@[simp] theorem mz_one : mz (1 : GZ n) = 1 := rfl
theorem det_mz (g : GZ n) : (mz g).det = 1 := g.2

/-- The radius of a ball containing all elements with entries bounded by `r`. -/
def rad (n : ℕ) (r : ℝ) : ℝ := n * n * (r + 1)

theorem mem_ball_of_bd {r : ℝ} {g : GR n} (h : Bd r (mt g)) : g ∈ ball (rad n r) := sz_le_of h

theorem bd_of_ball {r : ℝ} {g : GR n} (h : g ∈ ball r) : Bd (r + 1) (mt g) := ent_le h

theorem mt_inv (g : GR n) : mt g⁻¹ = (mt g).adjugate := rfl

theorem bd_inv {r : ℝ} (hr : 0 ≤ r) {g : GR n} (h : Bd r (mt g)) :
    Bd (n.factorial * (max r 1) ^ n) (mt g⁻¹) := h.adjugate hr

/-- The number of integral matrices with entries bounded by `N`. -/
theorem card_le_of_bnd (N : ℕ) (S : Finset (GZ n)) (h : ∀ γ ∈ S, Bd N (mt (inc γ))) :
    S.card ≤ (2 * N + 1) ^ (n * n) := by
  classical
  let T : Finset (Fin n → Fin n → ℤ) := Fintype.piFinset fun _ ↦ Fintype.piFinset fun _ ↦
    Icc (-(N : ℤ)) N
  have hT : T.card = (2 * N + 1) ^ (n * n) := by
    have : (Icc (-(N : ℤ)) N).card = 2 * N + 1 := by simp; omega
    simp only [T, Fintype.card_piFinset, this, prod_const, card_univ, Fintype.card_fin, pow_mul]
  rw [← hT]
  refine card_le_card_of_injOn (fun γ i j ↦ mz γ i j) (fun γ hγ ↦ ?_)
    fun γ _ δ _ e ↦ Subtype.ext e
  simp only [T, mem_coe, Fintype.mem_piFinset, mem_Icc]
  intro i j
  have := abs_le.1 (h γ hγ i j)
  rw [inc_apply] at this
  exact_mod_cast this

end

end DirectPart.K
