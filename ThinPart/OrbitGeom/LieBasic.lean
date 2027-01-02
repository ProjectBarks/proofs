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

public import ThinPart.Definitions

@[expose] public section

set_option linter.all false

/-!
# Basic facts on brackets given by structure constants

Bilinearity of the bracket, the adjoint representation and the Killing form of
`ThinPart`, invariance of the Killing form under automorphisms, and the fact that the
adjoint group consists of automorphisms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace OrbitGeom

open Matrix Finset ThinPart

section Lie

variable {n : ℕ} {R : Type} [CommRing R] (c : Bracket n R)

theorem ad_mulVec (x y : Vec n R) : ad c x *ᵥ y = br c x y := by
  ext l
  simp only [ad, br, mulVec, dotProduct, of_apply, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem ad_add (x y : Vec n R) : ad c (x + y) = ad c x + ad c y := by
  ext l j; simp [ad, add_mul, sum_add_distrib]

theorem ad_smul (r : R) (x : Vec n R) : ad c (r • x) = r • ad c x := by
  ext l j; simp [ad, mul_sum, mul_assoc]

theorem ad_zero : ad c 0 = 0 := by ext l j; simp [ad]

theorem ad_neg (x : Vec n R) : ad c (-x) = -ad c x := by ext l j; simp [ad]

theorem ad_sub (x y : Vec n R) : ad c (x - y) = ad c x - ad c y := by
  rw [sub_eq_add_neg, ad_add, ad_neg, sub_eq_add_neg]

/-- `ad` as a linear map. -/
def adL : Vec n R →ₗ[R] Mat n R where
  toFun := ad c
  map_add' := ad_add c
  map_smul' := ad_smul c

@[simp] theorem adL_apply (x : Vec n R) : adL c x = ad c x := rfl

/-- The bracket as a bilinear map. -/
def brL : Vec n R →ₗ[R] Vec n R →ₗ[R] Vec n R := (mulVecBilin R R) ∘ₗ adL c

@[simp] theorem brL_apply (x y : Vec n R) : brL c x y = br c x y := ad_mulVec c x y

theorem br_add_left (x y z : Vec n R) : br c (x + y) z = br c x z + br c y z := by
  simp only [← ad_mulVec, ad_add, add_mulVec]

theorem br_add_right (x y z : Vec n R) : br c x (y + z) = br c x y + br c x z := by
  simp only [← ad_mulVec, mulVec_add]

theorem br_smul_left (r : R) (x y : Vec n R) : br c (r • x) y = r • br c x y := by
  simp only [← ad_mulVec, ad_smul, smul_mulVec]

theorem br_smul_right (r : R) (x y : Vec n R) : br c x (r • y) = r • br c x y := by
  simp only [← ad_mulVec, mulVec_smul]

theorem br_neg_left (x y : Vec n R) : br c (-x) y = -br c x y := by
  simp only [← ad_mulVec, ad_neg, neg_mulVec]

theorem br_neg_right (x y : Vec n R) : br c x (-y) = -br c x y := by
  simp only [← ad_mulVec, mulVec_neg]

theorem br_zero_left (x : Vec n R) : br c 0 x = 0 := by simp only [← ad_mulVec, ad_zero, zero_mulVec]

theorem br_zero_right (x : Vec n R) : br c x 0 = 0 := by simp only [← ad_mulVec, mulVec_zero]

theorem br_sub_left (x y z : Vec n R) : br c (x - y) z = br c x z - br c y z := by
  simp only [← ad_mulVec, ad_sub, sub_mulVec]

theorem br_sub_right (x y z : Vec n R) : br c x (y - z) = br c x y - br c x z := by
  simp only [← ad_mulVec, mulVec_sub]

theorem br_single (i j : Fin n) : br c (Pi.single i 1) (Pi.single j 1) = c i j := by
  ext l; simp [br, Pi.single_apply]

/-- The Killing form as a bilinear map. -/
def killL : Vec n R →ₗ[R] Vec n R →ₗ[R] R :=
  LinearMap.mk₂ R (killing c)
    (fun x y z => by simp [killing, ad_add, add_mul])
    (fun r x y => by simp [killing, ad_smul])
    (fun x y z => by simp [killing, ad_add, mul_add])
    (fun r x y => by simp [killing, ad_smul])

@[simp] theorem killL_apply (x y : Vec n R) : killL c x y = killing c x y := rfl

theorem killing_comm (x y : Vec n R) : killing c x y = killing c y x := trace_mul_comm _ _

theorem killing_eq_dot (x y : Vec n R) : killing c x y = x ⬝ᵥ killingMat c *ᵥ y := by
  have : killL c = Matrix.toLinearMap₂' R (killingMat c) := by
    refine LinearMap.ext_basis (Pi.basisFun R (Fin n)) (Pi.basisFun R (Fin n)) fun i j => ?_
    simp [killingMat, Matrix.toLinearMap₂'_apply']
  rw [← killL_apply, this, Matrix.toLinearMap₂'_apply']

/-! ### Change of coefficients -/

variable {S : Type} [CommRing S] (f : R →+* S)

theorem ad_map (x : Vec n R) : ad (c.map f) (f ∘ x) = (ad c x).map f := by
  ext l j; simp [ad, Bracket.map]

theorem br_map (x y : Vec n R) : br (c.map f) (f ∘ x) (f ∘ y) = f ∘ br c x y := by
  rw [← ad_mulVec, ← ad_mulVec, ad_map]; ext l; exact (RingHom.map_mulVec f _ _ l).symm

theorem killing_map (x y : Vec n R) : killing (c.map f) (f ∘ x) (f ∘ y) = f (killing c x y) := by
  rw [killing, killing, ad_map, ad_map, ← Matrix.map_mul]; exact (AddMonoidHom.map_trace f _).symm

theorem map_single (i : Fin n) : f ∘ (Pi.single i 1 : Vec n R) = Pi.single i 1 := by
  ext j; simp [Pi.single_apply]

theorem killingMat_map : killingMat (c.map f) = (killingMat c).map f := by
  ext i j; simp only [killingMat, of_apply, map_apply, ← map_single f, killing_map]

/-! ### Semisimplicity -/

variable {c}

theorem br_swap (hc : IsSemisimple c) (x y : Vec n R) : br c y x = -br c x y := by
  have := hc.alt (x + y)
  rw [br_add_left, br_add_right, br_add_right, hc.alt, hc.alt, zero_add, add_zero] at this
  exact eq_neg_of_add_eq_zero_right this

theorem ad_br (hc : IsSemisimple c) (x y : Vec n R) :
    ad c (br c x y) = ad c x * ad c y - ad c y * ad c x := by
  refine ext_of_mulVec_single fun i => ?_
  simp only [sub_mulVec, ← mulVec_mulVec, ad_mulVec, hc.jacobi x y, add_sub_cancel_right]

theorem killing_br (hc : IsSemisimple c) (x y z : Vec n R) :
    killing c (br c x y) z = killing c x (br c y z) := by
  simp only [killing, ad_br hc, sub_mul, mul_sub, trace_sub, mul_assoc]
  rw [trace_mul_comm (ad c y), mul_assoc]

theorem eq_zero_of_killing (hc : IsSemisimple c) {x : Vec n R}
    (h : ∀ y, killing c x y = 0) : x = 0 := by
  have h0 : killingMat c *ᵥ x = 0 := funext fun i => by
    have := h (Pi.single i 1)
    rw [killing_comm, killing_eq_dot] at this
    simpa using this
  have := congrArg ((killingMat c)⁻¹ *ᵥ ·) h0
  simpa [mulVec_mulVec, nonsing_inv_mul _ hc.nondeg] using this

theorem ad_injective (hc : IsSemisimple c) : Function.Injective (ad c) := by
  refine (injective_iff_map_eq_zero (adL c)).2 fun x hx => eq_zero_of_killing hc fun y => ?_
  rw [adL_apply] at hx; simp [killing, hx]

/-! ### Automorphisms -/

theorem ad_mulVec_of_preserves {g : Mat n R} (hg : PreservesBracket c g) (x : Vec n R) :
    ad c (g *ᵥ x) * g = g * ad c x := by
  refine ext_of_mulVec_single fun i => ?_
  simp only [← mulVec_mulVec, ad_mulVec, hg x]

theorem killing_mulVec {g : (Mat n R)ˣ} (hg : PreservesBracket c (g : Mat n R)) (x y : Vec n R) :
    killing c ((g : Mat n R) *ᵥ x) ((g : Mat n R) *ᵥ y) = killing c x y := by
  have h : ∀ z, ad c ((g : Mat n R) *ᵥ z) = g * ad c z * (g⁻¹ : (Mat n R)ˣ) := fun z => by
    rw [← ad_mulVec_of_preserves hg, Units.mul_inv_cancel_right]
  rw [killing, killing, h, h, ← mul_assoc, ← mul_assoc, Units.inv_mul_cancel_right, mul_assoc (g : Mat n R),
    trace_units_conj]

theorem preserves_one : PreservesBracket c (1 : Mat n R) := fun x y => by simp

theorem preserves_mul {g h : Mat n R} (hg : PreservesBracket c g) (hh : PreservesBracket c h) :
    PreservesBracket c (g * h) := fun x y => by rw [← mulVec_mulVec, hh, hg, mulVec_mulVec,
      mulVec_mulVec]

theorem preserves_inv {g : (Mat n R)ˣ} (hg : PreservesBracket c (g : Mat n R)) :
    PreservesBracket c ((g⁻¹ : (Mat n R)ˣ) : Mat n R) := fun x y => by
  have := hg ((↑g⁻¹ : Mat n R) *ᵥ x) ((↑g⁻¹ : Mat n R) *ᵥ y)
  simp only [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
  rw [← this, mulVec_mulVec, Units.inv_mul, one_mulVec]

variable (c) in
/-- The group of automorphisms of the bracket `c`. -/
def autGroup : Subgroup (GL (Fin n) R) where
  carrier := {g | PreservesBracket c (g : Mat n R)}
  mul_mem' := preserves_mul
  one_mem' := preserves_one
  inv_mem' := preserves_inv

theorem mem_autGroup {g : GL (Fin n) R} : g ∈ autGroup c ↔ PreservesBracket c (g : Mat n R) :=
  Iff.rfl

end Lie

/-! ### The adjoint group -/

section Adj

variable {n : ℕ} {c : Bracket n ℝ}

theorem adjointGroup_le : AdjointGroup c ≤ autGroup c :=
  (Subgroup.closure_le _).2 (connectedComponentIn_subset _ _)

theorem preserves_mat (g : AdjointGroup c) : PreservesBracket c (mat g) :=
  mem_autGroup.1 (adjointGroup_le g.2)

@[simp] theorem mat_mul (g h : AdjointGroup c) : mat (g * h) = mat g * mat h := rfl

@[simp] theorem mat_one : mat (1 : AdjointGroup c) = 1 := rfl

theorem mat_inv_mul (g : AdjointGroup c) : mat g⁻¹ * mat g = 1 := by rw [← mat_mul]; simp

theorem mat_mul_inv (g : AdjointGroup c) : mat g * mat g⁻¹ = 1 := by rw [← mat_mul]; simp

theorem mat_injective : Function.Injective (mat : AdjointGroup c → Mat n ℝ) :=
  fun _ _ h => Subtype.ext (Units.ext h)

theorem killing_mat (g : AdjointGroup c) (x y : Vec n ℝ) :
    killing c (mat g *ᵥ x) (mat g *ᵥ y) = killing c x y := killing_mulVec (preserves_mat g) x y

theorem continuous_mat : Continuous (mat : AdjointGroup c → Mat n ℝ) :=
  Units.continuous_val.comp continuous_subtype_val

theorem continuous_ad : Continuous (ad c) := (adL c).continuous_of_finiteDimensional

theorem continuous_killing : Continuous fun p : Vec n ℝ × Vec n ℝ => killing c p.1 p.2 :=
  ((continuous_ad.comp continuous_fst).matrix_mul
    (continuous_ad.comp continuous_snd)).matrix_trace

end Adj

end OrbitGeom
