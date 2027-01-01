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
public import DegreeSixKernel.CountCover.Sg.Shim
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Reduction of bases of lattices in `ℝ³`

For `W ∈ SL₃(ℝ)` with Gram matrix `G = Wᵀ W` of its columns, there is `E ∈ SL₃(ℤ)` such that
the Gram matrix of `W E` is reduced in the sense of Korkine and Zolotarev.
-/

set_option linter.all false

namespace CountCover.Sg

open Matrix

noncomputable section
/-- `SL₃(ℤ)`. -/
abbrev GZ := SL3 ℤ

/-- `SL₃(ℝ)`. -/
abbrev SL := SL3 ℝ

/-- Cast of an integer matrix. -/
def zm (A : Mat3 ℤ) : Mat3 ℝ := of fun i j => (A i j : ℝ)

/-- Inclusion of integer matrices. -/
def zr : GZ →* SL where
  toFun g := ⟨zm (mat g), by
    have := det_mmap (Int.castRingHom ℝ) (mat g)
    rw [det_mat, map_one] at this; exact this⟩
  map_one' := sl_ext (mmap_one (Int.castRingHom ℝ))
  map_mul' g h := sl_ext (mmap_mul (Int.castRingHom ℝ) _ _)

theorem zr_eq (g : GZ) : mat (zr g) = zm (mat g) := rfl

theorem zm_apply (A : Mat3 ℤ) (i j : Fin 3) : zm A i j = (A i j : ℝ) := rfl

/-- Cast of an integer vector. -/
def zv (z : Vec3 ℤ) : Vec3 ℝ := fun i => (z i : ℝ)

/-- Pullback of a form. -/
def pb {R : Type*} [CommRing R] (E A : Mat3 R) : Mat3 R := Eᵀ * A * E

theorem pb_pb {R : Type*} [CommRing R] (E F A : Mat3 R) : pb F (pb E A) = pb (E * F) A := by
  simp only [pb, transpose_mul, Matrix.mul_assoc]

theorem pb_apply {R : Type*} [CommRing R] (E A : Mat3 R) (i j : Fin 3) :
    pb E A i j = ∑ k, ∑ l, E k i * A k l * E l j := by
  simp only [pb, Matrix.mul_apply, transpose_apply, Fin.sum_univ_three]; ring

theorem pb_one {R : Type*} [CommRing R] (A : Mat3 R) : pb 1 A = A := by simp [pb]

theorem det_pb {R : Type*} [CommRing R] (E : SL3 R) (A : Mat3 R) : (pb (mat E) A).det = A.det := by
  simp [pb, det_mat]

/-- Upper unitriangular matrices. -/
def ut {R : Type*} [CommRing R] (a b c : R) : SL3 R :=
  ⟨!![1, a, c; 0, 1, b; 0, 0, 1], by simp [det_fin_three]⟩

theorem mat_ut {R : Type*} [CommRing R] (a b c : R) :
    mat (ut a b c) = !![1, a, c; 0, 1, b; 0, 0, 1] := rfl

theorem ut_mul {R : Type*} [CommRing R] (a b c a' b' c' : R) :
    ut a b c * ut a' b' c' = ut (a + a') (b + b') (c' + a * b' + c) := by
  apply sl_ext
  rw [mat_mul, mat_ut, mat_ut, mat_ut, mul_fin_three]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem zr_ut (a b c : ℤ) : zr (ut a b c) = ut (a : ℝ) b c := by
  apply sl_ext; rw [zr_eq, mat_ut, mat_ut]; ext i j; fin_cases i <;> fin_cases j <;> simp [zm_apply]

/-- Gram matrix of the columns. -/
def gm (W : SL) : Mat3 ℝ := (mat W)ᵀ * mat W

theorem gm_apply (W : SL) (i j : Fin 3) :
    gm W i j = mat W 0 i * mat W 0 j + mat W 1 i * mat W 1 j + mat W 2 i * mat W 2 j := by
  simp only [gm, Matrix.mul_apply, transpose_apply, Fin.sum_univ_three]

theorem gm_mul (W V : SL) : gm (W * V) = pb (mat V) (gm W) := by
  simp only [gm, pb, mat_mul, transpose_mul, Matrix.mul_assoc]

theorem gm_symm (W : SL) (i j : Fin 3) : gm W i j = gm W j i := by
  rw [gm_apply, gm_apply]; ring

theorem det_gm (W : SL) : (gm W).det = 1 := by simp [gm, det_mat]

/-- Squared covolume of the first two columns. -/
def dl (G : Mat3 ℝ) : ℝ := G 0 0 * G 1 1 - G 0 1 ^ 2

/-- The numerator of the second Gram-Schmidt coefficient. -/
def nv (G : Mat3 ℝ) : ℝ := G 0 0 * G 1 2 - G 0 1 * G 0 2

/-! ### Minima -/

/-- Squared Euclidean norm. -/
def sq3 (v : Vec3 ℝ) : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

theorem sq3_nonneg (v : Vec3 ℝ) : 0 ≤ sq3 v := by unfold sq3; positivity

theorem abs_le_of_sq3 {v : Vec3 ℝ} {R : ℝ} (h : sq3 v ≤ R) (i : Fin 3) : |v i| ≤ R + 1 := by
  have : v i ^ 2 ≤ R := by
    unfold sq3 at h
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  rw [abs_le]; constructor <;> nlinarith [sq_abs (v i), abs_nonneg (v i)]

theorem mulVec_le {A : Mat3 ℝ} {v : Vec3 ℝ} {R : ℝ} (h : ∀ i, |v i| ≤ R) (i : Fin 3) :
    |(A *ᵥ v) i| ≤ (|A i 0| + |A i 1| + |A i 2|) * R := by
  simp only [mulVec, dotProduct, Fin.sum_univ_three, add_mul]
  refine (abs_add_three _ _ _).trans ?_
  simp only [abs_mul]
  gcongr <;> exact h _

/-- Finitely many integer vectors have bounded image under an invertible matrix. -/
theorem finite_sq3 (W : SL) (R : ℝ) :
    {z : Vec3 ℤ | sq3 (mat W *ᵥ zv (z)) ≤ R}.Finite := by
  set A := mat W⁻¹
  set B : ℝ := ∑ i, (|A i 0| + |A i 1| + |A i 2|) * (R + 1)
  have hR : ∀ z : Vec3 ℤ, sq3 (mat W *ᵥ zv (z)) ≤ R → ∀ i, |(z i : ℝ)| ≤ B := by
    intro z hz i
    have h0 : 0 ≤ R + 1 := by linarith [sq3_nonneg (mat W *ᵥ zv (z))]
    have := mulVec_le (A := A) (abs_le_of_sq3 hz) i
    rw [mulVec_mulVec, mat_inv_mul, one_mulVec] at this
    exact this.trans (Finset.single_le_sum (f := fun i => (|A i 0| + |A i 1| + |A i 2|) * (R + 1))
      (fun _ _ => by positivity) (Finset.mem_univ i))
  refine (Set.Finite.pi (t := fun _ : Fin 3 => Set.Icc (-⌈B⌉) ⌈B⌉)
    fun _ => Set.finite_Icc _ _).subset fun z hz i _ => ?_
  have := abs_le.1 ((hR z hz i).trans (Int.le_ceil B))
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

theorem exists_min_sq3 {α : Type*} (W : SL) (κ : α → Vec3 ℤ) (F : α → ℝ)
    (hF : ∀ a, F a = sq3 (mat W *ᵥ zv (κ a))) (s : Set α) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, F a ≤ F b := by
  simp only [hF]
  obtain ⟨a₀, ha₀⟩ := hs
  let f : Vec3 ℤ → ℝ := fun z => sq3 (mat W *ᵥ zv (z))
  obtain ⟨_, ⟨⟨a, ha, rfl⟩, hle⟩, hmin⟩ := Set.exists_min_image
    ((κ '' s) ∩ {z | f z ≤ f (κ a₀)}) f ((finite_sq3 W _).subset Set.inter_subset_right)
    ⟨_, ⟨a₀, ha₀, rfl⟩, le_rfl (a := f (κ a₀))⟩
  refine ⟨a, ha, fun b hb => ?_⟩
  by_cases h : f (κ b) ≤ f (κ a₀)
  · exact hmin _ ⟨⟨b, hb, rfl⟩, h⟩
  · exact hle.trans (le_of_not_ge h)

theorem gm_mul_00 (W : SL) (E : GZ) :
    gm (W * zr E) 0 0 = sq3 (mat W *ᵥ zv fun i => mat E i 0) := by
  simp only [gm_apply, sq3, mat_mul, zr_eq, zm_apply, zv, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- The inverse transpose. -/
def dual {R : Type*} [CommRing R] (g : SL3 R) : SL3 R :=
  ⟨(mat g⁻¹)ᵀ, by rw [det_transpose, det_mat]⟩

theorem dl_gm (W : SL) : dl (gm W) = sq3 (fun i => mat W⁻¹ 2 i) := by
  have : dl (gm W) = (gm W).adjugate 2 2 := by simp [dl, adjugate_fin_three, gm_symm W 1 0]; ring
  rw [this, gm, adjugate_mul_distrib, ← adjugate_transpose]
  change ((mat W⁻¹) * (mat W⁻¹)ᵀ) 2 2 = _
  simp only [sq3, Matrix.mul_apply, transpose_apply, Fin.sum_univ_three]; ring

theorem dl_mul (W : SL) (E : GZ) :
    dl (gm (W * zr E)) = sq3 (mat (dual W) *ᵥ zv fun i => mat E⁻¹ 2 i) := by
  rw [dl_gm, _root_.mul_inv_rev, ← map_inv, mat_mul]
  congr 1; ext i
  change _ = ((mat W⁻¹)ᵀ *ᵥ _) i
  generalize W⁻¹ = V
  generalize E⁻¹ = F
  simp only [zr_eq, zm_apply, zv, Matrix.mul_apply, transpose_apply, mulVec, dotProduct, Fin.sum_univ_three]; ring

/-! ### Positivity -/

theorem gm_pos (W : SL) : 0 < gm W 0 0 ∧ 0 < dl (gm W) := by
  have key : ∀ V : SL, ∀ j, 0 < sq3 (fun i => mat V i j) := by
    intro V j
    refine (sq3_nonneg _).lt_of_ne fun h => ?_
    have h' := congrFun (congrFun (mat_inv_mul V) j) j
    unfold sq3 at h
    have z : ∀ i, mat V i j = 0 := by
      intro i
      have : mat V i j ^ 2 ≤ 0 := by
        fin_cases i <;> simp <;>
          nlinarith [sq_nonneg (mat V 0 j), sq_nonneg (mat V 1 j), sq_nonneg (mat V 2 j)]
      nlinarith [sq_nonneg (mat V i j)]
    rw [Matrix.mul_apply] at h'
    simp [z] at h'
  refine ⟨?_, ?_⟩
  · convert key W 0 using 1; simp only [gm_apply, sq3]; ring
  · rw [dl_gm]; exact key (dual W) 2

/-! ### Size reduction -/

section
variable {G : Mat3 ℝ} (hs : ∀ i j, G i j = G j i)
include hs

theorem pb_ut (a b c : ℝ) :
    pb (mat (ut a b c)) G 0 0 = G 0 0 ∧ pb (mat (ut a b c)) G 0 1 = G 0 1 + a * G 0 0 ∧
    pb (mat (ut a b c)) G 0 2 = G 0 2 + b * G 0 1 + c * G 0 0 ∧
    dl (pb (mat (ut a b c)) G) = dl G ∧
    nv (pb (mat (ut a b c)) G) = nv G + b * dl G := by
  simp [dl, nv, pb_apply, mat_ut, Fin.sum_univ_three, hs 1 0, hs 2 0, hs 2 1]
  (repeat' constructor) <;> ring
end

theorem det_gm_eq (W : SL) :
    gm W 0 0 * (dl (gm W) * (gm W 0 0 * gm W 2 2 - gm W 0 2 ^ 2) - nv (gm W) ^ 2) =
      gm W 0 0 ^ 2 := by
  have h := det_gm W
  rw [det_fin_three, gm_symm W 1 0, gm_symm W 2 0, gm_symm W 2 1] at h
  unfold dl nv
  linear_combination gm W 0 0 ^ 2 * h

/-- A reduced Gram matrix. -/
structure Red (G : Mat3 ℝ) : Prop where
  pos : 0 < G 0 0
  dpos : 0 < dl G
  r01 : 2 * |G 0 1| ≤ G 0 0
  r02 : 2 * |G 0 2| ≤ G 0 0
  r12 : 2 * |nv G| ≤ dl G
  m1 : 3 / 4 * G 0 0 ^ 2 ≤ dl G
  m2 : 3 / 4 * dl G ^ 2 ≤ G 0 0

theorem half_round {x y : ℝ} (hy : 0 < y) : 2 * |x + (-round (x / y) : ℤ) * y| ≤ y := by
  have h := abs_sub_round (x / y)
  have : x + (-round (x / y) : ℤ) * y = (x / y - round (x / y)) * y := by
    push_cast; field_simp; ring
  rw [this, abs_mul, abs_of_pos hy]; nlinarith

theorem sq_le_of_half {x y : ℝ} (h : 2 * |x| ≤ y) : 4 * x ^ 2 ≤ y ^ 2 := by
  rw [← sq_abs x]; nlinarith [abs_nonneg x]

def sw01 {R : Type*} [CommRing R] : SL3 R := ⟨!![0, -1, 0; 1, 0, 0; 0, 0, 1], by simp [det_fin_three]⟩
def sw12 {R : Type*} [CommRing R] : SL3 R := ⟨!![1, 0, 0; 0, 0, -1; 0, 1, 0], by simp [det_fin_three]⟩

theorem gm_sw01 (W : SL) : gm (W * zr sw01) 0 0 = gm W 1 1 := by
  rw [gm_mul, zr_eq, show zm (mat sw01) = mat (sw01 : SL) by
    ext i j; fin_cases i <;> fin_cases j <;> simp [zm_apply, sw01]]
  simp [pb_apply, sw01, Fin.sum_univ_three]

theorem gm_sw12 (W : SL) : gm (W * zr sw12) 0 0 = gm W 0 0 ∧
    dl (gm (W * zr sw12)) = gm W 0 0 * gm W 2 2 - gm W 0 2 ^ 2 := by
  rw [gm_mul, zr_eq, show zm (mat sw12) = mat (sw12 : SL) by
    ext i j; fin_cases i <;> fin_cases j <;> simp [zm_apply, sw12]]
  simp [dl, pb_apply, sw12, Fin.sum_univ_three]

/-- **Reduction.** Every lattice in `ℝ³` has a reduced basis. -/
theorem exists_red (W : SL) : ∃ E : GZ, Red (gm (W * zr E)) := by
  obtain ⟨E₁, -, h₁⟩ := exists_min_sq3 W _ _ (gm_mul_00 W) _ ⟨1, Set.mem_univ _⟩
  obtain ⟨E₂, (h₂ : gm (W * zr E₂) 0 0 = gm (W * zr E₁) 0 0), h₃⟩ :=
    exists_min_sq3 (dual W) _ _ (dl_mul W)
    {E | gm (W * zr E) 0 0 = gm (W * zr E₁) 0 0} ⟨E₁, rfl⟩
  set G := gm (W * zr E₂) with hG
  obtain ⟨p0, p1⟩ := gm_pos (W * zr E₂)
  rw [← hG] at p0 p1
  set b : ℤ := -round (nv G / dl G)
  set a : ℤ := -round (G 0 1 / G 0 0)
  set c : ℤ := -round ((G 0 2 + b * G 0 1) / G 0 0)
  obtain ⟨e0, e1, e2, e3, e4⟩ := pb_ut (gm_symm (W * zr E₂)) a b c
  rw [← hG, ← zr_ut, ← gm_mul, mul_assoc, ← map_mul] at e0 e1 e2 e3 e4
  refine ⟨E₂ * ut a b c, ?_⟩
  set E := E₂ * ut a b c
  have r01 : 2 * |gm (W * zr E) 0 1| ≤ gm (W * zr E) 0 0 := by
    rw [e0, e1]; exact half_round p0
  have r02 : 2 * |gm (W * zr E) 0 2| ≤ gm (W * zr E) 0 0 := by
    rw [e0, e2]; exact half_round p0
  have r12 : 2 * |nv (gm (W * zr E))| ≤ dl (gm (W * zr E)) := by
    rw [e3, e4]; exact half_round p1
  have m1 : gm (W * zr E) 0 0 ≤ gm (W * zr E) 1 1 := by
    have := h₁ (E * sw01) trivial
    rwa [map_mul, ← mul_assoc, gm_sw01, ← h₂, ← e0] at this
  have m2 : dl (gm (W * zr E)) ≤ gm (W * zr E) 0 0 * gm (W * zr E) 2 2 - gm (W * zr E) 0 2 ^ 2 := by
    have := h₃ (E * sw12) (show gm _ 0 0 = _ by
      rw [map_mul, ← mul_assoc, (gm_sw12 _).1, e0, h₂])
    rwa [map_mul, ← mul_assoc, (gm_sw12 _).2, ← e3] at this
  rw [← e0] at p0; rw [← e3] at p1
  have hd := det_gm_eq (W * zr E)
  set H := gm (W * zr E)
  refine ⟨p0, p1, r01, r02, r12, ?_, ?_⟩
  · have := sq_le_of_half r01
    unfold dl; nlinarith
  · have := sq_le_of_half r12
    have k : 3 / 4 * dl H ^ 2 ≤ dl H * (H 0 0 * H 2 2 - H 0 2 ^ 2) - nv H ^ 2 := by nlinarith
    have : H 0 0 * (3 / 4 * dl H ^ 2) ≤ H 0 0 * H 0 0 := by nlinarith
    exact le_of_mul_le_mul_left this p0

end

end CountCover.Sg
end
