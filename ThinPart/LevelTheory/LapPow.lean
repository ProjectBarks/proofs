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

public import ThinPart.LevelTheory.LapWitness

@[expose] public section

set_option linter.all false

/-!
# The determinant of the Laplacian of powers

The function `t ↦ lapDet ρ (fun i => t i ^ e)` has degree `e n² 2` in each variable and does
not vanish identically on a lattice when `e > 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace LevelTheory

open Matrix Finset ThinPart Shared GapTheory

noncomputable section

section Degree

variable {F G ι : Type*} [Field F] [Group G] [Fintype ι] [DecidableEq ι] {n : ℕ}
  (ρ : G →* Matrix (Fin n) (Fin n) F)

theorem polyFun_pow_pos (e : ℕ) : (fun g => ρ (g ^ e)) ∈
    polyFun F ρ e (Matrix (Fin n) (Fin n) F) :=
  polyFun_congr (polyFun_prod (ρ := ρ) (List.replicate e slotPos) (by simp)) fun g => by
    simp [slotPos, slotRep]

theorem polyFun_pow_neg (e : ℕ) : (fun g => ρ (g ^ e)⁻¹) ∈
    polyFun F ρ e (Matrix (Fin n) (Fin n) F) :=
  polyFun_congr (polyFun_prod (ρ := ρ) (List.replicate e slotNeg) (by simp)) fun g => by
    simp [slotNeg, slotRep, ← inv_pow]

theorem polyFun_sand_pow (e : ℕ) (a b : Fin n × Fin n) :
    (fun g => sand (ρ (g ^ e)) (ρ (g ^ e)⁻¹) a b) ∈ polyFun F ρ (e + e) F ∧
      (fun g => sand (ρ (g ^ e)⁻¹) (ρ (g ^ e)) a b) ∈ polyFun F ρ (e + e) F :=
  ⟨polyFun_mul (polyFun_map (polyFun_pow_pos ρ e) (entryLinearMap F F a.1 b.1))
      (polyFun_map (polyFun_pow_neg ρ e) (entryLinearMap F F b.2 a.2)),
    polyFun_mul (polyFun_map (polyFun_pow_neg ρ e) (entryLinearMap F F a.1 b.1))
      (polyFun_map (polyFun_pow_pos ρ e) (entryLinearMap F F b.2 a.2))⟩

/-- The degree of the determinant of the Laplacian of `e`-th powers. -/
def lapDegPow (n e : ℕ) : ℕ := n * n * (e + e)

theorem polyFun_lapDet_pow (e : ℕ) (v : ι → G) (i : ι) :
    (fun g => lapDet ρ fun j => Function.update v i g j ^ e) ∈
      polyFun F ρ (lapDegPow n e) F := by
  have := polyFun_det (F := F) (ρ := ρ) (q := e + e)
    (M := fun g => lapMat ρ fun j => Function.update v i g j ^ e) fun a b => by
      obtain ⟨h1, h2⟩ := polyFun_sand_pow ρ e a b
      set R := (∑ j ∈ univ.erase i, lap1Mat ρ (v j ^ e)) + trOp F n
      set o := (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) F) a b
      refine polyFun_congr (add_mem (add_mem h1 h2) (polyFun_const (R a b - 2 * o))) fun g => ?_
      have e' : (lapMat ρ fun j => Function.update v i g j ^ e) = lap1Mat ρ (g ^ e) + R := by
        rw [lapMat, ← add_sum_erase _ _ (mem_univ i), Function.update_self, add_assoc,
          sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]]
      simp only [e', o, Pi.add_apply, lap1Mat, Matrix.add_apply, Matrix.sub_apply]
      ring
  simpa [lapDegPow, lapDet] using this

end Degree

variable {A : Amb} {P : Arith A}

theorem rep_coords_injective : Function.Injective (coords A).rep := fun _ _ e =>
  have : Nonempty (Fin A.n) := ⟨⟨0, A.adm.1⟩⟩
  OrbitGeom.mat_injective ((coords A).cj.injective e)

/-- Every member of the Cartan tuple has an `e`-th root. -/
theorem exists_root_cartanTuple {e : ℕ} (he : 0 < e) (j : Fin A.n) :
    ∃ g : A.G, g ^ e = cartanTuple A j := by
  unfold cartanTuple
  split_ifs with h
  · refine ⟨(cartanFam A).ex ⟨j, h⟩ (1 / e), rep_coords_injective ?_⟩
    rw [map_pow, (cartanFam A).ex_spec, (cartanFam A).ex_spec, ← Matrix.exp_nsmul,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel (by positivity)]
  · exact ⟨1, one_pow e⟩

open OrbitGeom (locRep)

/-- Some family of `n` elements of `Γ` has `e`-th powers with nonzero `lapDet`. -/
theorem exists_lapDet_pow_ne_zero (r : Rat P) {e : ℕ} (he : 0 < e) :
    ∃ t : Fin A.n → P.Γ, lapDet r.σ (fun i => t i ^ e) ≠ 0 := by
  obtain ⟨σ⟩ := nonempty_pl P
  choose g hg using exists_root_cartanTuple (A := A) he
  refine exists_tuple_rat r σ (f := fun t => lapDet (locRep (multFree P) σ) fun i => t i ^ e)
    (polyFun_lapDet_pow _ e) (fun t => ?_) ⟨g, by simpa only [hg] using lapDet_cartanTuple σ⟩
  rw [← lapDet_map r.σ (σ : P.k →+* ℂ) ((locRep (multFree P) σ).comp P.Γ.subtype)
    (locRep_rat r), lapDet_comp]; rfl

end

end LevelTheory
