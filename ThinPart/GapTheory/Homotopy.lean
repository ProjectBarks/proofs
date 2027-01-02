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

public import ThinPart.GapTheory.Casimir

@[expose] public section

set_option linter.all false

/-!
# The Casimir homotopy for deformations of a semisimple bracket

For a bilinear map `φ` put `(hmt c φ) y = ∑ [e_i, φ(f_i, y)]`.  If `c + φ` is a Lie bracket,
then `φ - cob c (hmt c φ)` is quadratic in `φ`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Matrix Finset ThinPart OrbitGeom

variable {n : ℕ} {R : Type} [Field R]

/-- Bilinear maps on vectors. -/
abbrev Bil (n : ℕ) (R : Type) [CommRing R] := Vec n R →ₗ[R] Vec n R →ₗ[R] Vec n R

/-- `br` as a trilinear map. -/
def brT : Bracket n R →ₗ[R] Bil n R where
  toFun := brL
  map_add' c d := LinearMap.ext₂ fun x y => by simp [br_add]
  map_smul' r c := LinearMap.ext₂ fun x y => by simp [br_smul]

@[simp] theorem brT_apply (c : Bracket n R) (x y : Vec n R) : brT c x y = br c x y :=
  brL_apply c x y

/-- Structure constants of a bilinear map. -/
def ofB : Bil n R →ₗ[R] Bracket n R where
  toFun F := fun i j => F (eb i) (eb j)
  map_add' F G := rfl
  map_smul' r F := rfl

@[simp] theorem br_ofB (F : Bil n R) (x y : Vec n R) : br (ofB F) x y = F x y := br_ofBil F x y

/-- The coboundary `(cob c A)(x, y) = [A x, y] + [x, A y] - A [x, y]`. -/
def cobB (c : Bracket n R) (A : Mat n R) : Bil n R :=
  LinearMap.mk₂ R (fun x y => br c (A *ᵥ x) y + br c x (A *ᵥ y) - A *ᵥ br c x y)
    (fun x x' y => by simp only [mulVec_add, br_add_left]; abel)
    (fun r x y => by simp only [mulVec_smul, br_smul_left, smul_sub, smul_add])
    (fun x y y' => by simp only [mulVec_add, br_add_right]; abel)
    (fun r x y => by simp only [mulVec_smul, br_smul_right, smul_sub, smul_add])

theorem cobB_apply (c : Bracket n R) (A : Mat n R) (x y : Vec n R) :
    cobB c A x y = br c (A *ᵥ x) y + br c x (A *ᵥ y) - A *ᵥ br c x y := rfl

/-- The coboundary as a linear map. -/
def cob (c : Bracket n R) : Mat n R →ₗ[R] Bracket n R where
  toFun A := ofB (cobB c A)
  map_add' A B := br_ext fun x y => by
    simp only [br_add, br_ofB, cobB_apply, add_mulVec, br_add_left, br_add_right]
    abel
  map_smul' r A := br_ext fun x y => by
    simp only [br_smul, br_ofB, cobB_apply, smul_mulVec, br_smul_left, br_smul_right,
      RingHom.id_apply, smul_sub, smul_add]

theorem br_cob (c : Bracket n R) (A : Mat n R) (x y : Vec n R) :
    br (cob c A) x y = br c (A *ᵥ x) y + br c x (A *ᵥ y) - A *ᵥ br c x y :=
  br_ofB (cobB c A) x y

/-- The homotopy operator `(hmt c φ) y = ∑ [e_i, φ(f_i, y)]`. -/
noncomputable def hmt (c : Bracket n R) : Bracket n R →ₗ[R] Mat n R where
  toFun φ := ∑ i, ad c (eb i) * ad φ (db c i)
  map_add' φ ψ := by
    simp only [← sum_add_distrib, ← mul_add]
    refine sum_congr rfl fun i _ => ?_
    congr 1; ext l j; simp [ad, mul_add, sum_add_distrib]
  map_smul' r φ := by
    simp only [smul_sum, ← mul_smul_comm, RingHom.id_apply]
    refine sum_congr rfl fun i _ => ?_
    congr 1; ext l j; simp [ad, mul_sum, mul_left_comm]

theorem hmt_mulVec (c φ : Bracket n R) (y : Vec n R) :
    hmt c φ *ᵥ y = ∑ i, br c (eb i) (br φ (db c i) y) := by
  change (∑ i, ad c (eb i) * ad φ (db c i)) *ᵥ y = _
  simp only [sum_mulVec, ← mulVec_mulVec, ad_mulVec]

/-- The polarized Jacobi defect. -/
def jac (a b : Bracket n R) (z x y : Vec n R) : Vec n R :=
  br a z (br b x y) - br a (br b z x) y - br a x (br b z y)

theorem jac_self {c : Bracket n R} (hc : IsLie c) (z x y : Vec n R) : jac c c z x y = 0 := by
  rw [jac, hc.2 z x y]; abel

theorem jac_add_left (a a' b : Bracket n R) (z x y : Vec n R) :
    jac (a + a') b z x y = jac a b z x y + jac a' b z x y := by
  simp only [jac, br_add]; abel

theorem jac_add_right (a b b' : Bracket n R) (z x y : Vec n R) :
    jac a (b + b') z x y = jac a b z x y + jac a b' z x y := by
  simp only [jac, br_add, br_add_left, br_add_right]; abel

theorem jac_smul_left (r : R) (a b : Bracket n R) (z x y : Vec n R) :
    jac (r • a) b z x y = r • jac a b z x y := by
  simp only [jac, br_smul, smul_sub]

theorem jac_smul_right (r : R) (a b : Bracket n R) (z x y : Vec n R) :
    jac a (r • b) z x y = r • jac a b z x y := by
  simp only [jac, br_smul, br_smul_left, br_smul_right, smul_sub]

/-- The quadratic remainder `-∑ [e_i, jac a b (f_i, x, y)]`. -/
noncomputable def rem (c : Bracket n R) : Bracket n R →ₗ[R] Bracket n R →ₗ[R] Bracket n R :=
  LinearMap.mk₂ R (fun a b => ofBil fun x y => -∑ i, br c (eb i) (jac a b (db c i) x y))
    (fun a a' b => by funext i j l; simp [ofBil, jac_add_left, br_add_right, sum_add_distrib, add_comm])
    (fun r a b => by funext i j l; simp [ofBil, jac_smul_left, br_smul_right, mul_sum])
    (fun a b b' => by funext i j l; simp [ofBil, jac_add_right, br_add_right, sum_add_distrib, add_comm])
    (fun r a b => by funext i j l; simp [ofBil, jac_smul_right, br_smul_right, mul_sum])

theorem rem_apply (c a b : Bracket n R) (i j : Fin n) :
    rem c a b i j = -∑ k, br c (eb k) (jac a b (db c k) (eb i) (eb j)) := rfl

/-- The homotopy identity. -/
theorem sub_cob_hmt_apply {c φ : Bracket n R} (hc : IsSemisimple c) (hφ : IsLie (c + φ))
    (x y : Vec n R) : br φ x y - br (cob c (hmt c φ)) x y =
      -∑ k, br c (eb k) (jac φ φ (db c k) x y) := by
  have hsw : ∀ x y, br φ y x = -br φ x y := fun x y => by
    have := hφ.swap x y
    rw [br_add, br_add, br_swap hc x y, neg_add] at this
    exact add_left_cancel this
  rw [br_cob]
  simp only [hmt_mulVec, ← brL_apply, map_sum, LinearMap.sum_apply]
  simp only [brL_apply]
  -- invariance in the two cross terms
  have h1 : ∑ i, br c (br c x (eb i)) (br φ (db c i) y) =
      -∑ i, br c (eb i) (br φ (br c x (db c i)) y) := by
    have := cas_inv hc ((brL c).compl₂ ((brL φ).flip y)) x
    simpa using this
  have h2 : ∑ i, br c (br φ (db c i) x) (br c y (eb i)) =
      -∑ i, br c (br φ (br c y (db c i)) x) (eb i) := by
    have := cas_inv hc (((brL c).flip).compl₂ ((brL φ).flip x)) y
    simpa using this
  have e1 : ∀ i, br c (br c (eb i) (br φ (db c i) x)) y =
      br c (eb i) (br c (br φ (db c i) x) y) + br c (br φ (db c i) x) (br c y (eb i)) :=
    fun i => by rw [hc.jacobi, br_swap hc y (eb i), br_neg_right]; abel
  have e2 : ∀ i, br c x (br c (eb i) (br φ (db c i) y)) =
      br c (br c x (eb i)) (br φ (db c i) y) + br c (eb i) (br c x (br φ (db c i) y)) :=
    fun i => hc.jacobi _ _ _
  simp only [e1, e2, sum_add_distrib, h1, h2]
  have e3 : ∀ i, jac φ φ (db c i) x y = -(jac c φ (db c i) x y + jac φ c (db c i) x y) :=
    fun i => by
      have := jac_self hφ (db c i) x y
      rw [jac_add_left, jac_add_right, jac_add_right, jac_self (isLie_of hc), zero_add, ← add_assoc] at this
      exact eq_neg_of_add_eq_zero_right this
  have e4 : ∀ i, -br c (eb i) (jac φ φ (db c i) x y) =
      br c (eb i) (br c (db c i) (br φ x y)) - (br c (eb i) (br c (br φ (db c i) x) y) +
        br c (eb i) (br c x (br φ (db c i) y)) - br c (eb i) (br φ (br c x (db c i)) y) -
        br c (br φ (br c y (db c i)) x) (eb i) - br c (eb i) (br φ (db c i) (br c x y))) :=
    fun i => by
      rw [e3, br_neg_right, neg_neg, br_swap hc (eb i) (br φ (br c y (db c i)) x), br_swap hc (db c i) x,
        br_swap hc (db c i) y, br_neg_left, br_neg_left, hsw x (br c (db c i) y)]
      simp only [jac, br_neg_right, br_sub_right, br_add_right]
      abel
  rw [← sum_neg_distrib (f := fun k => br c (eb k) (jac φ φ (db c k) x y))]
  rw [sum_congr rfl fun i _ => e4 i]
  simp only [sum_sub_distrib, sum_add_distrib, cas_br hc]
  abel

theorem sub_cob_hmt {c φ : Bracket n R} (hc : IsSemisimple c) (hφ : IsLie (c + φ)) :
    φ - cob c (hmt c φ) = rem c φ φ := by
  funext p q
  have := sub_cob_hmt_apply hc hφ (eb p) (eb q)
  rwa [br_single, br_single] at this

end GapTheory
