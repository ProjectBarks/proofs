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
# The Casimir element of a semisimple Lie algebra given by structure constants

For a semisimple bracket `c` over a field we construct the basis `dual c` dual to the standard
basis for the Killing form, prove that the Casimir operator is the identity, and construct the
retraction `proj c` from endomorphisms onto the Lie algebra. The defect `D - ad (proj c D)` is
expressed exactly through the failure of `D` to be a derivation (`sub_ad_proj`).
-/

namespace LevelTheory.Ad

open Finset Matrix ThinPart

noncomputable section

variable {n : ℕ} {F : Type} [Field F] (c : Bracket n F)

/-- The standard basis vector. -/
abbrev bas (i : Fin n) : Vec n F := Pi.single i 1

theorem expand (x : Vec n F) : ∑ i, x i • (bas i : Vec n F) = x := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

theorem ad_mulVec (x y : Vec n F) : ad c x *ᵥ y = br c x y := by
  ext l
  simp only [ad, br, mulVec, dotProduct, of_apply, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- `ad` as a linear map. -/
def adL : Vec n F →ₗ[F] Mat n F where
  toFun := ad c
  map_add' x y := by ext l j; simp [ad, add_mul, sum_add_distrib]
  map_smul' r x := by ext l j; simp [ad, mul_assoc, mul_sum]

@[simp] theorem adL_apply (x : Vec n F) : adL c x = ad c x := rfl

/-- The bracket as a bilinear map. -/
def brL : Vec n F →ₗ[F] Vec n F →ₗ[F] Vec n F :=
  LinearMap.mk₂ F (br c)
    (fun x y z => by simp only [← ad_mulVec, ← adL_apply, map_add, add_mulVec])
    (fun r x y => by simp only [← ad_mulVec, ← adL_apply, map_smul, smul_mulVec])
    (fun x y z => by simp only [← ad_mulVec, mulVec_add])
    (fun r x y => by simp only [← ad_mulVec, mulVec_smul])

@[simp] theorem brL_apply (x y : Vec n F) : brL c x y = br c x y := rfl

/-- The Killing form as a bilinear map. -/
def kilL : Vec n F →ₗ[F] Vec n F →ₗ[F] F :=
  LinearMap.mk₂ F (killing c)
    (fun x y z => by simp [killing, ← adL_apply, add_mul])
    (fun r x y => by simp [killing, ← adL_apply])
    (fun x y z => by simp [killing, ← adL_apply, mul_add])
    (fun r x y => by simp [killing, ← adL_apply])

@[simp] theorem kilL_apply (x y : Vec n F) : kilL c x y = killing c x y := rfl

theorem kil_comm (x y : Vec n F) : killing c x y = killing c y x := trace_mul_comm _ _

theorem kil_eq (x y : Vec n F) : killing c x y = x ⬝ᵥ killingMat c *ᵥ y := by
  conv_lhs => rw [← expand x, ← expand y]
  rw [← kilL_apply]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, kilL_apply,
    smul_eq_mul, mulVec, dotProduct, killingMat, of_apply, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The basis dual to the standard basis for the Killing form. -/
def dual (i : Fin n) : Vec n F := (killingMat c)⁻¹ *ᵥ bas i

/-- The retraction `D ↦ ∑ tr(D ad f_i) e_i`. -/
def proj : Mat n F →ₗ[F] Vec n F where
  toFun D i := (D * ad c (dual c i)).trace
  map_add' D D' := by ext i; simp [add_mul]
  map_smul' r D := by ext i; simp

theorem proj_apply (D : Mat n F) (i : Fin n) : proj c D i = (D * ad c (dual c i)).trace := rfl

/-- The failure of `D` to be a derivation in the direction `u`. -/
def defect (D : Mat n F) (u : Vec n F) : Mat n F := D * ad c u - ad c u * D - ad c (D *ᵥ u)

theorem defect_mulVec (D : Mat n F) (u v : Vec n F) :
    defect c D u *ᵥ v = D *ᵥ br c u v - br c u (D *ᵥ v) - br c (D *ᵥ u) v := by
  simp only [defect, sub_mulVec, ← mulVec_mulVec, ad_mulVec]

variable {c}

section Lie
variable (hc : IsSemisimple c)
include hc

theorem br_swap (x y : Vec n F) : br c y x = -br c x y := by
  have := hc.alt (x + y)
  simp only [← brL_apply, map_add, LinearMap.add_apply] at this ⊢
  rw [brL_apply, hc.alt, brL_apply c y y, hc.alt, add_zero, zero_add] at this
  exact eq_neg_of_add_eq_zero_left this

theorem ad_br (x y : Vec n F) : ad c (br c x y) = ad c x * ad c y - ad c y * ad c x := by
  refine ext_iff_mulVec.2 fun z => ?_
  simp only [sub_mulVec, ← mulVec_mulVec, ad_mulVec]
  rw [hc.jacobi x y z, add_sub_cancel_right]

theorem kil_br (x y z : Vec n F) : killing c (br c x y) z = killing c x (br c y z) := by
  simp only [killing, ad_br hc, sub_mul, mul_sub, trace_sub, mul_assoc]
  rw [trace_mul_comm (ad c y), mul_assoc]

theorem kil_dual (i j : Fin n) : killing c (bas i) (dual c j) = if j = i then 1 else 0 := by
  rw [kil_eq, dual, mulVec_mulVec, mul_nonsing_inv _ hc.nondeg, one_mulVec]
  simp [Pi.single_apply]

theorem recon (x : Vec n F) : ∑ i, killing c x (dual c i) • (bas i : Vec n F) = x := by
  have : ∀ i, killing c x (dual c i) = x i := fun i => by
    conv_lhs => rw [← expand x]
    rw [← kilL_apply]
    simp [map_sum, LinearMap.sum_apply, kil_dual hc]
  simp only [this, expand]

theorem recon' (x : Vec n F) : ∑ i, killing c (bas i) x • dual c i = x := by
  have h : (killingMat c)⁻¹ *ᵥ killingMat c *ᵥ x = x := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hc.nondeg, one_mulVec]
  conv_rhs => rw [← h, ← expand (killingMat c *ᵥ x)]
  simp only [mulVec_sum, mulVec_smul, dual]
  refine sum_congr rfl fun i _ => ?_
  rw [kil_eq]; simp

theorem trace_eq (M : Mat n F) : M.trace = ∑ i, killing c (dual c i) (M *ᵥ bas i) := by
  refine sum_congr rfl fun i _ => ?_
  rw [kil_comm]
  conv_rhs => rw [← expand (M *ᵥ bas i)]
  rw [← kilL_apply]
  simp [map_sum, LinearMap.sum_apply, kil_dual hc]

theorem kil_ext {x y : Vec n F} (h : ∀ z, killing c x z = killing c y z) : x = y := by
  rw [← recon hc x, ← recon hc y]; simp only [h]

/-- The Casimir operator is the identity. -/
theorem casimir : ∑ i, ad c (bas i) * ad c (dual c i) = 1 := by
  refine ext_iff_mulVec.2 fun y => ?_
  rw [sum_mulVec, one_mulVec]
  refine kil_ext hc fun z => ?_
  simp only [← mulVec_mulVec, ad_mulVec]
  rw [← kilL_apply, map_sum, LinearMap.sum_apply, killing, trace_eq hc]
  refine sum_congr rfl fun i _ => ?_
  rw [kilL_apply, ← mulVec_mulVec, ad_mulVec, ad_mulVec, kil_br hc, kil_comm c (bas i),
    ← kil_br hc (dual c i), ← kil_br hc]

theorem casimir_apply (y : Vec n F) : ∑ i, br c (bas i) (br c (dual c i) y) = y := by
  have := congrArg (fun M => mulVec M y) (casimir hc)
  simpa only [sum_mulVec, ← mulVec_mulVec, ad_mulVec, one_mulVec] using this

theorem proj_ad (x : Vec n F) : proj c (ad c x) = x := by
  conv_rhs => rw [← recon hc x]
  ext i
  simp [proj_apply, Finset.sum_apply, Pi.single_apply, killing]

theorem kil_proj (D : Mat n F) (w : Vec n F) : killing c (proj c D) w = (D * ad c w).trace := by
  conv_rhs => rw [← recon' hc w]
  conv_lhs => rw [← expand (proj c D)]
  rw [← kilL_apply, ← adL_apply]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, kilL_apply,
    adL_apply, mul_sum, mul_smul_comm, trace_sum, trace_smul, smul_eq_mul, proj_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- The difference between an endomorphism and its projection onto inner derivations is
controlled by its failure to be a derivation. -/
theorem sub_ad_proj (D : Mat n F) (u : Vec n F) :
    (D - ad c (proj c D)) *ᵥ u = -∑ j, (defect c D u * ad c (dual c j)).trace • bas j := by
  refine kil_ext hc fun v => ?_
  rw [sub_mulVec, ad_mulVec, ← kilL_apply, map_sub, LinearMap.sub_apply, kilL_apply, kilL_apply,
    kil_br hc, kil_proj hc, ad_br hc]
  have h1 : (D * (ad c u * ad c v - ad c v * ad c u)).trace =
      ((D * ad c u - ad c u * D) * ad c v).trace := by
    simp only [mul_sub, sub_mul, trace_sub, mul_assoc]
    rw [← mul_assoc D (ad c v), trace_mul_comm (D * ad c v), ← mul_assoc]
  rw [h1]
  have h2 : -∑ j, (defect c D u * ad c (dual c j)).trace • (bas j : Vec n F) =
      proj c (-defect c D u) := by
    conv_rhs => rw [← expand (proj c (-defect c D u))]
    simp [proj_apply, sum_neg_distrib]
  rw [h2, kil_proj hc, defect, neg_mul, trace_neg]
  simp only [killing, sub_mul, trace_sub]
  ring

theorem defect_ad (x u : Vec n F) : defect c (ad c x) u = 0 := by
  rw [defect, ad_mulVec, ad_br hc, sub_self]

/-- Derivations are inner. -/
theorem eq_ad_proj {D : Mat n F} (hD : ∀ u v, D *ᵥ br c u v = br c (D *ᵥ u) v + br c u (D *ᵥ v)) :
    D = ad c (proj c D) := by
  rw [← sub_eq_zero]
  refine ext_iff_mulVec.2 fun u => ?_
  have : defect c D u = 0 := ext_iff_mulVec.2 fun v => by
    rw [defect_mulVec, hD, zero_mulVec]; abel
  rw [sub_ad_proj hc, this]; simp

end Lie

theorem intertwine {g : Mat n F} (hg : PreservesBracket c g) (x : Vec n F) :
    g * ad c x = ad c (g *ᵥ x) * g :=
  ext_iff_mulVec.2 fun y => by simp only [← mulVec_mulVec, ad_mulVec]; exact hg x y

theorem preserves_of_intertwine {g : Mat n F} (hg : ∀ x, g * ad c x = ad c (g *ᵥ x) * g) :
    PreservesBracket c g := fun x y => by
  rw [← ad_mulVec, ← ad_mulVec, mulVec_mulVec, hg, mulVec_mulVec]

end

end LevelTheory.Ad
