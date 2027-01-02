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

public import ThinPart.OrbitGeom.LieBasic

@[expose] public section

set_option linter.all false

/-!
# Homomorphisms of brackets, the Casimir element and inner derivations
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Matrix Finset ThinPart OrbitGeom

section Ring

variable {n : ℕ} {R : Type} [CommRing R]

/-- The `i`-th standard basis vector. -/
abbrev eb (i : Fin n) : Vec n R := Pi.single i 1

theorem vec_eq_sum (x : Vec n R) : x = ∑ i, x i • (eb i : Vec n R) := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

theorem br_ext {c d : Bracket n R} (h : ∀ x y, br c x y = br d x y) : c = d := by
  funext i j; rw [← br_single c, ← br_single d, h]

/-- The bracket with structure constants `F (e i) (e j)`. -/
def ofBil (F : Vec n R → Vec n R → Vec n R) : Bracket n R := fun i j => F (eb i) (eb j)

theorem br_ofBil (F : Vec n R →ₗ[R] Vec n R →ₗ[R] Vec n R) (x y : Vec n R) :
    br (ofBil fun x y => F x y) x y = F x y := by
  have : brL (ofBil fun x y => F x y) = F :=
    LinearMap.ext_basis (Pi.basisFun R (Fin n)) (Pi.basisFun R (Fin n)) fun i j => by
      simp [br_single, ofBil]
  rw [← brL_apply, this]

theorem bil_ext {W : Type*} [AddCommGroup W] [Module R W] {F G : Vec n R → Vec n R → W}
    (F' G' : Vec n R →ₗ[R] Vec n R →ₗ[R] W) (hF : ∀ x y, F x y = F' x y)
    (hG : ∀ x y, G x y = G' x y) (h : ∀ i j, F (eb i) (eb j) = G (eb i) (eb j)) (x y : Vec n R) :
    F x y = G x y := by
  have : F' = G' := LinearMap.ext_basis (Pi.basisFun R (Fin n)) (Pi.basisFun R (Fin n))
    fun i j => by simpa [← hF, ← hG] using h i j
  rw [hF, hG, this]

theorem br_add (c d : Bracket n R) (x y : Vec n R) : br (c + d) x y = br c x y + br d x y := by
  ext l; simp [br, mul_add, sum_add_distrib]

theorem br_sub (c d : Bracket n R) (x y : Vec n R) : br (c - d) x y = br c x y - br d x y := by
  ext l; simp [br, mul_sub, sum_sub_distrib]

theorem br_smul (r : R) (c : Bracket n R) (x y : Vec n R) : br (r • c) x y = r • br c x y := by
  ext l; simp [br, mul_sum, mul_left_comm]

theorem br_zero (x y : Vec n R) : br (0 : Bracket n R) x y = 0 := by ext l; simp [br]

theorem br_sum {ι : Type*} (s : Finset ι) (c : ι → Bracket n R) (x y : Vec n R) :
    br (∑ i ∈ s, c i) x y = ∑ i ∈ s, br (c i) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [br_zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, br_add, ih]

/-- `g` is a homomorphism from `c` to `d`. -/
def IsHom (c d : Bracket n R) (g : Mat n R) : Prop :=
  ∀ x y, g *ᵥ br c x y = br d (g *ᵥ x) (g *ᵥ y)

/-- The bracket `(x, y) ↦ g [h x, h y]`. -/
def chg (g h : Mat n R) (c : Bracket n R) : Bracket n R := ofBil fun x y => g *ᵥ br c (h *ᵥ x) (h *ᵥ y)

theorem br_chg (g h : Mat n R) (c : Bracket n R) (x y : Vec n R) :
    br (chg g h c) x y = g *ᵥ br c (h *ᵥ x) (h *ᵥ y) :=
  br_ofBil (LinearMap.mk₂ R (fun x y => g *ᵥ br c (h *ᵥ x) (h *ᵥ y))
    (by intros; simp [mulVec_add, br_add_left]) (by intros; simp [mulVec_smul, br_smul_left])
    (by intros; simp [mulVec_add, br_add_right]) (by intros; simp [mulVec_smul, br_smul_right])) x y

theorem isHom_chg {g h : Mat n R} (hh : h * g = 1) (c : Bracket n R) : IsHom c (chg g h c) g :=
  fun x y => by rw [br_chg, mulVec_mulVec, mulVec_mulVec, hh, one_mulVec, one_mulVec]

theorem IsHom.eq_chg {c d : Bracket n R} {g h : Mat n R} (H : IsHom c d g) (hg : g * h = 1) :
    d = chg g h c := br_ext fun x y => by rw [br_chg, H, mulVec_mulVec, mulVec_mulVec, hg]; simp

theorem IsHom.comp {c d e : Bracket n R} {g h : Mat n R} (H' : IsHom d e h) (H : IsHom c d g) :
    IsHom c e (h * g) := fun x y => by simp only [← mulVec_mulVec, H x y, H' _ _]

theorem IsHom.inv {c d : Bracket n R} {g h : Mat n R} (H : IsHom c d g) (hg : g * h = 1)
    (hh : h * g = 1) : IsHom d c h := fun x y => by
  rw [H.eq_chg hg, br_chg, mulVec_mulVec, hh, one_mulVec]

theorem IsHom.ad_mul {c d : Bracket n R} {g : Mat n R} (H : IsHom c d g) (x : Vec n R) :
    ad d (g *ᵥ x) * g = g * ad c x :=
  ext_of_mulVec_single fun i => by simp only [← mulVec_mulVec, ad_mulVec, H x]

theorem IsHom.killing {c d : Bracket n R} {g h : Mat n R} (H : IsHom c d g) (hg : g * h = 1)
    (hh : h * g = 1) (x y : Vec n R) : killing d (g *ᵥ x) (g *ᵥ y) = killing c x y := by
  have e : ∀ z, ad d (g *ᵥ z) = g * ad c z * h := fun z => by
    rw [← H.ad_mul, mul_assoc, hg, mul_one]
  rw [ThinPart.killing, ThinPart.killing, e, e]
  calc (g * ad c x * h * (g * ad c y * h)).trace = (g * (ad c x * (h * g) * ad c y) * h).trace := by
        simp only [mul_assoc]
    _ = _ := by rw [hh, mul_one, mul_assoc, trace_mul_comm, mul_assoc, hh, mul_one]

theorem IsHom.killingMat {c d : Bracket n R} {g h : Mat n R} (H : IsHom c d g) (hg : g * h = 1)
    (hh : h * g = 1) : gᵀ * ThinPart.killingMat d * g = ThinPart.killingMat c := by
  ext i j
  have := H.killing hg hh (eb i) (eb j)
  rw [killing_eq_dot, killing_eq_dot] at this
  have e : (eb i : Vec n R) ⬝ᵥ (gᵀ * ThinPart.killingMat d * g) *ᵥ eb j =
      (g *ᵥ eb i) ⬝ᵥ ThinPart.killingMat d *ᵥ (g *ᵥ eb j) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec,
      dotProduct_comm]
  simpa using e.trans this

theorem IsHom.det_killingMat {c d : Bracket n R} {g h : Mat n R} (H : IsHom c d g)
    (hg : g * h = 1) (hh : h * g = 1) : (ThinPart.killingMat d).det * g.det ^ 2 = (ThinPart.killingMat c).det := by
  rw [← H.killingMat hg hh, det_mul, det_mul, det_transpose]; ring

/-- The Lie axioms. -/
def IsLie (c : Bracket n R) : Prop :=
  (∀ x, br c x x = 0) ∧ ∀ x y z, br c x (br c y z) = br c (br c x y) z + br c y (br c x z)

theorem isLie_of {c : Bracket n R} (hc : IsSemisimple c) : IsLie c := ⟨hc.alt, hc.jacobi⟩

theorem IsLie.swap {c : Bracket n R} (hc : IsLie c) (x y : Vec n R) : br c y x = -br c x y := by
  have := hc.1 (x + y)
  rw [br_add_left, br_add_right, br_add_right, hc.1, hc.1, zero_add, add_zero] at this
  exact eq_neg_of_add_eq_zero_right this

theorem IsHom.isLie {c d : Bracket n R} {g h : Mat n R} (H : IsHom c d g) (hg : g * h = 1)
    (hc : IsLie c) : IsLie d := by
  rw [H.eq_chg hg]
  have e : ∀ x, h *ᵥ (g *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, mul_eq_one_comm.1 hg, one_mulVec]
  refine ⟨fun x => by rw [br_chg, hc.1, mulVec_zero], fun x y z => ?_⟩
  simp only [br_chg, e, ← mulVec_add, ← hc.2]

theorem IsHom.isSemisimple {c d : Bracket n R} {g h : Mat n R} (H : IsHom c d g)
    (hg : g * h = 1) (hc : IsSemisimple c) : IsSemisimple d := by
  have hl := H.isLie hg (isLie_of hc)
  refine ⟨hl.1, hl.2, ?_⟩
  have := hc.nondeg
  rw [← H.det_killingMat hg (mul_eq_one_comm.1 hg)] at this
  exact isUnit_of_mul_isUnit_left this

/-- `D` is a derivation of `c`. -/
def IsDer (c : Bracket n R) (D : Mat n R) : Prop :=
  ∀ x y, D *ᵥ br c x y = br c (D *ᵥ x) y + br c x (D *ᵥ y)

theorem isDer_ad {c : Bracket n R} (hc : IsSemisimple c) (x : Vec n R) : IsDer c (ad c x) :=
  fun y z => by simp only [ad_mulVec, hc.jacobi x]

theorem IsDer.ad_apply {c : Bracket n R} {D : Mat n R} (hD : IsDer c D) (x : Vec n R) :
    ad c (D *ᵥ x) = D * ad c x - ad c x * D :=
  ext_of_mulVec_single fun i => by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ad_mulVec, ad_mulVec, ad_mulVec, hD,
      add_sub_cancel_right]

end Ring

section Field

variable {n : ℕ} {R : Type} [Field R] {c : Bracket n R}

variable (c) in
/-- The Killing-dual basis. -/
noncomputable def db (i : Fin n) : Vec n R := (killingMat c)⁻¹ *ᵥ eb i

theorem killing_eb_left (i : Fin n) (x : Vec n R) : killing c (eb i) x = (killingMat c *ᵥ x) i := by
  rw [killing_eq_dot, single_dotProduct, one_mul]

theorem sum_smul_eb (x : Vec n R) : ∑ i, x i • (eb i : Vec n R) = x := (vec_eq_sum x).symm

variable (hc : IsSemisimple c)
include hc

theorem sum_db (x : Vec n R) : ∑ i, killing c (eb i) x • db c i = x := by
  simp only [db, killing_eb_left, ← mulVec_smul, ← mulVec_sum, sum_smul_eb, mulVec_mulVec,
    nonsing_inv_mul _ hc.nondeg, one_mulVec]

theorem killing_db (i : Fin n) (x : Vec n R) : killing c (db c i) x = x i := by
  have hs : (killingMat c)ᵀ = ThinPart.killingMat c := by ext a b; exact killing_comm c _ _
  rw [killing_eq_dot, db, ← vecMul_transpose, transpose_nonsing_inv, hs, ← dotProduct_mulVec,
    mulVec_mulVec, nonsing_inv_mul _ hc.nondeg, one_mulVec, single_dotProduct, one_mul]

theorem sum_eb (x : Vec n R) : ∑ i, killing c (db c i) x • (eb i : Vec n R) = x := by
  simp only [killing_db hc, sum_smul_eb]

theorem trace_eq_cas (M : Mat n R) : M.trace = ∑ i, killing c (db c i) (M *ᵥ eb i) := by
  simp [killing_db hc, Matrix.trace]

omit hc

variable (c) in
/-- Contraction of a bilinear map with the Casimir tensor. -/
noncomputable def cas {W : Type*} [AddCommGroup W] [Module R W]
    (β : Vec n R →ₗ[R] Vec n R →ₗ[R] W) : W := ∑ i, β (eb i) (db c i)

include hc

theorem cas_adj {W : Type*} [AddCommGroup W] [Module R W]
    (β : Vec n R →ₗ[R] Vec n R →ₗ[R] W) (T S : Mat n R)
    (h : ∀ x y, killing c (T *ᵥ x) y = killing c x (S *ᵥ y)) :
    ∑ i, β (T *ᵥ eb i) (db c i) = ∑ i, β (eb i) (S *ᵥ db c i) := by
  calc ∑ i, β (T *ᵥ eb i) (db c i)
      = ∑ i, ∑ j, killing c (db c j) (T *ᵥ eb i) • β (eb j) (db c i) := by
        refine sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← sum_eb hc (T *ᵥ eb i)]
        simp [LinearMap.sum_apply]
    _ = ∑ j, β (eb j) (S *ᵥ db c j) := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        conv_rhs => rw [← sum_db hc (S *ᵥ db c j)]
        simp only [map_sum, map_smul, ← h, killing_comm c (db c j)]

theorem killing_br_left (z x y : Vec n R) :
    killing c (ad c z *ᵥ x) y = killing c x ((-ad c z) *ᵥ y) := by
  rw [neg_mulVec, ad_mulVec, ad_mulVec, br_swap hc x z, ← killL_apply,
    ← killL_apply, map_neg, map_neg, LinearMap.neg_apply, killL_apply, killL_apply, killing_br hc]

/-- Invariance of the Casimir tensor. -/
theorem cas_inv {W : Type*} [AddCommGroup W] [Module R W]
    (β : Vec n R →ₗ[R] Vec n R →ₗ[R] W) (z : Vec n R) :
    ∑ i, β (br c z (eb i)) (db c i) = -∑ i, β (eb i) (br c z (db c i)) := by
  have := cas_adj hc β _ _ (killing_br_left hc z)
  simpa only [ad_mulVec, neg_mulVec, map_neg, sum_neg_distrib] using this

theorem cas_flip {W : Type*} [AddCommGroup W] [Module R W]
    (β : Vec n R →ₗ[R] Vec n R →ₗ[R] W) : ∑ i, β (db c i) (eb i) = ∑ i, β (eb i) (db c i) := by
  have hs : ((killingMat c)⁻¹)ᵀ = (killingMat c)⁻¹ := by
    rw [transpose_nonsing_inv]; congr 1; ext a b; exact killing_comm c _ _
  have e : ∀ i, db c i = ∑ j, (killingMat c)⁻¹ j i • (eb j : Vec n R) := fun i => by
    conv_lhs => rw [vec_eq_sum (db c i)]
    simp [db]
  simp only [e, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← transpose_apply ((killingMat c)⁻¹) j i, hs]

/-- The Casimir operator is the identity. -/
theorem cas_br (x : Vec n R) : ∑ i, br c (eb i) (br c (db c i) x) = x := by
  rw [← sub_eq_zero]
  refine eq_zero_of_killing hc fun y => ?_
  rw [← killL_apply, map_sub, LinearMap.sub_apply, sub_eq_zero, map_sum, LinearMap.sum_apply]
  simp only [killL_apply]
  let β : Vec n R →ₗ[R] Vec n R →ₗ[R] R :=
      LinearMap.mk₂ R (fun u v => killing c u (br c (br c v x) y))
        (fun a b v => by rw [← killL_apply, map_add]; rfl)
        (fun r a v => by rw [← killL_apply, map_smul]; rfl)
        (fun u a b => by simp only [br_add_left, ← killL_apply, map_add])
        (fun r u a => by simp only [br_smul_left, ← killL_apply, map_smul])
  calc ∑ i, killing c (br c (eb i) (br c (db c i) x)) y = ∑ i, β (eb i) (db c i) :=
        sum_congr rfl fun i _ => killing_br hc _ _ _
    _ = ∑ i, β (db c i) (eb i) := (cas_flip hc β).symm
    _ = (ad c y * ad c x).trace := by
        rw [trace_eq_cas hc]
        refine sum_congr rfl fun i _ => ?_
        change killing c _ (br c (br c (eb i) x) y) = _
        rw [← mulVec_mulVec, ad_mulVec, ad_mulVec, br_swap hc x (eb i), br_swap hc y, br_neg_right,
          neg_neg]
    _ = killing c x y := killing_comm c y x

/-- Every derivation is inner. -/
theorem IsDer.exists_ad {D : Mat n R} (hD : IsDer c D) : ∃ y, D = ad c y := by
  let y : Vec n R := ∑ i, (D * ad c (eb i)).trace • db c i
  have hy : ∀ z, killing c y z = (D * ad c z).trace := fun z => by
    conv_rhs => rw [← sum_eb hc z]
    rw [← killL_apply, map_sum, LinearMap.sum_apply, ← adL_apply, map_sum, mul_sum, trace_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, mul_smul_comm, trace_smul]; exact mul_comm _ _
  refine ⟨y, ?_⟩
  have hE : IsDer c (D - ad c y) := fun a b => by
    simp only [sub_mulVec, hD a b, isDer_ad hc y a b, br_sub_left, br_sub_right]; abel
  rw [← sub_eq_zero]
  refine ext_of_mulVec_single fun i => ?_
  rw [zero_mulVec]
  refine eq_zero_of_killing hc fun z => ?_
  have h0 : ∀ w, ((D - ad c y) * ad c w).trace = 0 := fun w => by
    rw [sub_mul, trace_sub, ← hy]; exact sub_self _
  rw [killing, hE.ad_apply, sub_mul, trace_sub, mul_assoc, mul_assoc, trace_mul_comm (ad c _),
    mul_assoc, ← trace_sub, ← mul_sub, ← ad_br hc, h0]

end Field

end GapTheory
