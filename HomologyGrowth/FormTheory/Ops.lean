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

public import HomologyGrowth.FormTheory.Quad

@[expose] public section

/-!
# Skew-adjoint endomorphisms supported on one or two lines
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace FormTheory

open Module Submodule HomologyGrowth Shared NumberField MulOpposite

noncomputable section

variable {X : Sp} [Eps X]

/-- The rank-one endomorphism `z ↦ (h(z, x) c) y`. -/
def r1 (x y : X.V) (c : X.Dᵐᵒᵖ) : EndV X.D X.m where
  toFun z := ((fm X).h z x * c) • y
  map_add' z w := by rw [Form.add_left, add_mul, add_smul]
  map_smul' d z := by rw [Form.smul_left, mul_assoc, mul_smul]; rfl

theorem r1_apply (x y : X.V) (c : X.Dᵐᵒᵖ) (z : X.V) : r1 x y c z = ((fm X).h z x * c) • y := rfl

theorem r1_mul (x y x' y' : X.V) (c c' : X.Dᵐᵒᵖ) :
    r1 x y c * r1 x' y' c' = r1 x' y (c' * (fm X).h y' x * c) := by
  refine LinearMap.ext fun z ↦ ?_
  rw [mul_apply_eq_comp, r1_apply, r1_apply, r1_apply, Form.smul_left]
  simp only [mul_assoc]

theorem r1_zero (x y : X.V) : r1 x y 0 = 0 := by
  refine LinearMap.ext fun z ↦ ?_; rw [r1_apply, mul_zero, zero_smul]; rfl

theorem r1_add (x y : X.V) (c d : X.Dᵐᵒᵖ) : r1 x y (c + d) = r1 x y c + r1 x y d := by
  refine LinearMap.ext fun z ↦ ?_; rw [LinearMap.add_apply, r1_apply, r1_apply, r1_apply, mul_add, add_smul]

theorem r1_neg (x y : X.V) (c : X.Dᵐᵒᵖ) : r1 x y (-c) = -r1 x y c := by
  refine LinearMap.ext fun z ↦ ?_; rw [LinearMap.neg_apply, r1_apply, r1_apply, mul_neg, neg_smul]

theorem r1_smul (k : X.F) (x y : X.V) (c : X.Dᵐᵒᵖ) :
    r1 x y (algebraMap X.F X.Dᵐᵒᵖ k * c) = k • r1 x y c := by
  refine LinearMap.ext fun z ↦ ?_
  rw [LinearMap.smul_apply, r1_apply, r1_apply, ← mul_assoc, ← Algebra.commutes, mul_assoc,
    mul_smul, algebraMap_smul]

theorem σ_alg (k : X.F) : (fm X).σ (algebraMap X.F X.Dᵐᵒᵖ k) = algebraMap X.F X.Dᵐᵒᵖ k :=
  congrArg op (X.ι.map_algebraMap k)

theorem σ_h (x y : X.V) : (fm X).σ ((fm X).h x y) = (fm X).ε * (fm X).h y x := by
  rw [(fm X).symm x y, ← mul_assoc, Form.ε_mul_ε, one_mul]

theorem adj_r1 (x y : X.V) (c : X.Dᵐᵒᵖ) : Adj (r1 x y c) (r1 y x ((fm X).ε * (fm X).σ c)) := by
  intro z w
  rw [r1_apply, r1_apply, Form.smul_left, Form.smul_right, Form.σ_mul, Form.σ_mul, Form.σ_σ,
    Form.σ_ε, σ_h w y, mul_assoc c, ← mul_assoc (fm X).ε, Form.ε_mul_ε, one_mul]
  simp only [mul_assoc]

theorem r1_inj {x y : X.V} (hx : (fm X).h x x ≠ 0) (hy : y ≠ 0) {c d : X.Dᵐᵒᵖ}
    (h : r1 x y c x = r1 x y d x) : c = d := by
  rw [r1_apply, r1_apply] at h
  exact mul_left_cancel₀ hx (smul_left_injective _ hy h)

theorem ne_of_h {x : X.V} (hx : (fm X).h x x ≠ 0) : x ≠ 0 := by
  rintro rfl; exact hx ((fm X).zero_left _)

/-! ### Two lines -/

/-- `z ↦ (h(z,x) α) y + (h(z,y) β) x`. -/
def r2 (x y : X.V) (α β : X.Dᵐᵒᵖ) : EndV X.D X.m := r1 x y α + r1 y x β

/-- `z ↦ (h(z,x) α) x + (h(z,y) β) y`. -/
def d2 (x y : X.V) (α β : X.Dᵐᵒᵖ) : EndV X.D X.m := r1 x x α + r1 y y β

section Pair

variable {x y : X.V} (hxy : (fm X).h x y = 0)
include hxy

theorem hyx : (fm X).h y x = 0 := (fm X).comm_zero.mp hxy

theorem r2_sq (α β : X.Dᵐᵒᵖ) :
    r2 x y α β * r2 x y α β = d2 x y (α * (fm X).h y y * β) (β * (fm X).h x x * α) := by
  simp only [r2, d2, add_mul, mul_add, r1_mul, hxy, hyx hxy, mul_zero, zero_mul, r1_zero,
    add_zero, zero_add]

theorem d2_mul_r2 (α β γ δ : X.Dᵐᵒᵖ) :
    d2 x y γ δ * r2 x y α β = r2 x y (α * (fm X).h y y * δ) (β * (fm X).h x x * γ) := by
  simp only [r2, d2, add_mul, mul_add, r1_mul, hxy, hyx hxy, mul_zero, zero_mul, r1_zero,
    add_zero, zero_add]

theorem r2_mul_d2 (α β γ δ : X.Dᵐᵒᵖ) :
    r2 x y α β * d2 x y γ δ = r2 x y (γ * (fm X).h x x * α) (δ * (fm X).h y y * β) := by
  simp only [r2, d2, add_mul, mul_add, r1_mul, hxy, hyx hxy, mul_zero, zero_mul, r1_zero,
    add_zero, zero_add]

theorem d2_mul_d2 (α β γ δ : X.Dᵐᵒᵖ) :
    d2 x y γ δ * d2 x y α β = d2 x y (α * (fm X).h x x * γ) (β * (fm X).h y y * δ) := by
  simp only [d2, add_mul, mul_add, r1_mul, hxy, hyx hxy, mul_zero, zero_mul, r1_zero,
    add_zero, zero_add]

theorem r2_left (α β : X.Dᵐᵒᵖ) : r2 x y α β x = ((fm X).h x x * α) • y := by
  rw [r2, LinearMap.add_apply, r1_apply, r1_apply, hxy, zero_mul, zero_smul, add_zero]

theorem r2_right (α β : X.Dᵐᵒᵖ) : r2 x y α β y = ((fm X).h y y * β) • x := by
  rw [r2, LinearMap.add_apply, r1_apply, r1_apply, hyx hxy, zero_mul, zero_smul, zero_add]

theorem d2_left (α β : X.Dᵐᵒᵖ) : d2 x y α β x = ((fm X).h x x * α) • x := by
  rw [d2, LinearMap.add_apply, r1_apply, r1_apply, hxy, zero_mul, zero_smul, add_zero]

theorem d2_right (α β : X.Dᵐᵒᵖ) : d2 x y α β y = ((fm X).h y y * β) • y := by
  rw [d2, LinearMap.add_apply, r1_apply, r1_apply, hyx hxy, zero_mul, zero_smul, zero_add]

end Pair

theorem d2_add (x y : X.V) (α β γ δ : X.Dᵐᵒᵖ) :
    d2 x y α β + d2 x y γ δ = d2 x y (α + γ) (β + δ) := by
  simp only [d2, r1_add]; abel

theorem d2_smul (k : X.F) (x y : X.V) (α β : X.Dᵐᵒᵖ) :
    k • d2 x y α β = d2 x y (algebraMap X.F X.Dᵐᵒᵖ k * α) (algebraMap X.F X.Dᵐᵒᵖ k * β) := by
  rw [d2, d2, smul_add, r1_smul, r1_smul]

theorem r2_smul (k : X.F) (x y : X.V) (α β : X.Dᵐᵒᵖ) :
    k • r2 x y α β = r2 x y (algebraMap X.F X.Dᵐᵒᵖ k * α) (algebraMap X.F X.Dᵐᵒᵖ k * β) := by
  rw [r2, r2, smul_add, r1_smul, r1_smul]

theorem adj_r2 (x y : X.V) (α : X.Dᵐᵒᵖ) :
    Adj (r2 x y α (-((fm X).ε * (fm X).σ α))) (-r2 x y α (-((fm X).ε * (fm X).σ α))) := by
  have h := (adj_r1 x y α).add (adj_r1 y x (-((fm X).ε * (fm X).σ α)))
  rw [Form.σ_neg, Form.σ_mul, Form.σ_σ, Form.σ_ε, ← (fm X).ε_comm α, mul_neg, ← mul_assoc,
    Form.ε_mul_ε, one_mul] at h
  rw [r2, neg_add, ← r1_neg, ← r1_neg, neg_neg, add_comm (r1 x y (-α))]
  exact h

theorem r2_mem {U : X.Sub} {x y : X.V} (hx : x ∈ U) (hy : y ∈ U) (α β : X.Dᵐᵒᵖ) (z : X.V) :
    r2 x y α β z ∈ U := add_mem (U.smul_mem _ hy) (U.smul_mem _ hx)

/-- The reflection in the line through `y`. -/
def refl (y : X.V) : EndV X.D X.m := 1 - (r1 y y ((fm X).h y y)⁻¹ + r1 y y ((fm X).h y y)⁻¹)

theorem refl_sq {y : X.V} (hy : (fm X).h y y ≠ 0) : refl y * refl y = 1 := by
  simp only [refl, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, r1_mul,
    inv_mul_cancel₀ hy]
  abel

theorem refl_unit {y : X.V} (hy : (fm X).h y y ≠ 0) : IsUnit (refl y) :=
  ⟨⟨_, _, refl_sq hy, refl_sq hy⟩, rfl⟩

theorem refl_comm {x y : X.V} (hy : (fm X).h y y ≠ 0) (hxy : (fm X).h x y = 0)
    (α β : X.Dᵐᵒᵖ) : refl y * r2 x y α β = -(r2 x y α β * refl y) := by
  simp only [refl, r2, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, r1_mul, hxy,
    hyx hxy, mul_zero, zero_mul, r1_zero, add_zero, zero_add, mul_inv_cancel_right₀ hy,
    inv_mul_cancel₀ hy]
  abel

/-! ### The hermitian case -/

theorem ε_one (hε : X.ε = 1) : (fm X).ε = 1 := by
  change ((X.ε : ℤ) : X.Dᵐᵒᵖ) = 1; rw [hε, Int.cast_one]

/-- The rotation in the plane spanned by two orthogonal vectors. -/
def skewPair (hε : X.ε = 1) {U : X.Sub} {x y : X.V} (hx : x ∈ U) (hy : y ∈ U)
    (hxy : (fm X).h x y = 0) {a b : X.F} (ha : algebraMap X.F X.Dᵐᵒᵖ a = (fm X).h x x)
    (hb : algebraMap X.F X.Dᵐᵒᵖ b = (fm X).h y y) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    Skew U (-(a * b)) :=
  have ha' : (fm X).h x x ≠ 0 := by rw [← ha]; simpa using ha0
  have hb' : (fm X).h y y ≠ 0 := by rw [← hb]; simpa using hb0
  { A := r2 x y 1 (-1)
    J := refl y
    ne := fun h ↦ by
      have := congrArg (· x) h
      simp only [r2_left hxy, mul_one, LinearMap.zero_apply, smul_eq_zero] at this
      exact this.elim ha' (ne_of_h hb')
    c_ne := neg_ne_zero.mpr (mul_ne_zero ha0 hb0)
    adj := by have := adj_r2 x y 1; rwa [ε_one hε, Form.σ_one, one_mul] at this
    supp := r2_mem hx hy _ _
    cube := by
      rw [r2_sq hxy, d2_mul_r2 hxy, r2_smul, ← ha, ← hb]
      congr 1 <;> simp only [← map_one (algebraMap X.F X.Dᵐᵒᵖ), ← map_neg, ← map_mul] <;>
        congr 1 <;> ring
    J_unit := refl_unit hb'
    J_comm := refl_comm hb' hxy _ _ }

end

end FormTheory
