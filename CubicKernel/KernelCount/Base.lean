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
public import CubicKernel.KernelCount.Interface
public import CubicKernel.Shell.Low3

@[expose] public section

/-! # The lattice SL3(Z) and entry bounds -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.BB

noncomputable section

open Matrix Finset CubicKernel.Core.Sh

/-- `SL₃(ℤ)`. -/
abbrev GZ := SL3 ℤ

/-- The inclusion `SL₃(ℤ) → SL₃(ℝ)`. -/
def inc : GZ →* GR := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)

theorem mt_inc (γ : GZ) : mt (inc γ) = castM ℝ (γ : M3 ℤ) := rfl

theorem inc_apply (γ : GZ) (i j : Fin 3) : mt (inc γ) i j = ((γ : M3 ℤ) i j : ℝ) := rfl

theorem mul_app {R : Type} [CommRing R] (A B : M3 R) (i j : Fin 3) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]

theorem Bnd.nonneg {r : ℝ} {M : M3 ℝ} (h : Bnd r M) : 0 ≤ r := (abs_nonneg _).trans (h 0 0)

theorem Bnd.mono {r s : ℝ} {M : M3 ℝ} (h : Bnd r M) (hrs : r ≤ s) : Bnd s M :=
  fun i j ↦ (h i j).trans hrs

theorem abs_mul_le' {a b r s : ℝ} (h : |a| ≤ r) (h' : |b| ≤ s) : |a * b| ≤ r * s := by
  rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)

theorem abs3_le {a b c r : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) (hc : |c| ≤ r) :
    |a + b + c| ≤ 3 * r := by
  rw [abs_le] at *; constructor <;> linarith

theorem Bnd.mul {r s : ℝ} {A B : M3 ℝ} (h : Bnd r A) (h' : Bnd s B) : Bnd (3 * (r * s)) (A * B) :=
  fun i j ↦ by
    rw [mul_app]
    exact abs3_le (abs_mul_le' (h _ _) (h' _ _)) (abs_mul_le' (h _ _) (h' _ _))
      (abs_mul_le' (h _ _) (h' _ _))

theorem abs2_le {a b c d r : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) (hc : |c| ≤ r) (hd : |d| ≤ r) :
    |a * b - c * d| ≤ 2 * (r * r) := by
  have := abs_le.1 (abs_mul_le' ha hb); have := abs_le.1 (abs_mul_le' hc hd)
  rw [abs_le]; constructor <;> linarith

theorem abs2_le' {a b c d r : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) (hc : |c| ≤ r) (hd : |d| ≤ r) :
    |-(a * b) + c * d| ≤ 2 * (r * r) := by
  rw [neg_add_eq_sub]; exact abs2_le hc hd ha hb

theorem Bnd.adj {r : ℝ} {M : M3 ℝ} (h : Bnd r M) : Bnd (2 * (r * r)) M.adjugate := by
  rw [adjugate_fin_three]
  have k := fun i j k l m n o p ↦ abs2_le (h i j) (h k l) (h m n) (h o p)
  have k' := fun i j k l m n o p ↦ abs2_le' (h i j) (h k l) (h m n) (h o p)
  intro i j
  fin_cases i <;> fin_cases j
  exacts [k 1 1 2 2 1 2 2 1, k' 0 1 2 2 0 2 2 1, k 0 1 1 2 0 2 1 1,
    k' 1 0 2 2 1 2 2 0, k 0 0 2 2 0 2 2 0, k' 0 0 1 2 0 2 1 0,
    k 1 0 2 1 1 1 2 0, k' 0 0 2 1 0 1 2 0, k 0 0 1 1 0 1 1 0]

theorem Bnd.inv {r : ℝ} {g : GR} (h : Bnd r (mt g)) : Bnd (2 * (r * r)) (mt g⁻¹) := h.adj

theorem Bnd.nrm_le {r : ℝ} {g : GR} (h : Bnd r (mt g)) : nrm g ≤ 9 * (r + 1) :=
  Sh.nrm_le fun i j ↦ by
    have h2 : |(1 : M3 ℝ) i j| ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
    exact (abs_sub _ _).trans (add_le_add (h i j) h2)

theorem bnd_of_nrm {r : ℝ} {g : GR} (h : nrm g ≤ r) : Bnd (r + 1) (mt g) := fun i j ↦ by
  have h2 : |(1 : M3 ℝ) i j| ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
  linarith [abs_sub_abs_le_abs_sub (mt g i j) ((1 : M3 ℝ) i j), ent_le_nrm g i j]

/-- The number of integral matrices with entries bounded by `N`. -/
theorem card_le_of_bnd (N : ℕ) (S : Finset GZ) (h : ∀ γ ∈ S, Bnd N (mt (inc γ))) :
    S.card ≤ (2 * N + 1) ^ 9 := by
  classical
  let T : Finset (Fin 3 → Fin 3 → ℤ) := Fintype.piFinset fun _ ↦ Fintype.piFinset fun _ ↦
    Icc (-(N : ℤ)) N
  have hT : T.card = (2 * N + 1) ^ 9 := by
    have : (Icc (-(N : ℤ)) N).card = 2 * N + 1 := by simp; omega
    simp only [T, Fintype.card_piFinset, this, prod_const, card_univ, Fintype.card_fin]; ring
  rw [← hT]
  refine card_le_card_of_injOn (fun γ i j ↦ (γ : M3 ℤ) i j) (fun γ hγ ↦ ?_)
    fun γ _ δ _ e ↦ Subtype.ext e
  simp only [T, mem_coe, Fintype.mem_piFinset, mem_Icc]
  intro i j
  have := abs_le.1 (h γ hγ i j)
  rw [inc_apply] at this
  exact_mod_cast this

end

end CubicKernel.Core.BB
