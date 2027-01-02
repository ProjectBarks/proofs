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
# Semisimple Lie algebras of dimension at most three

A semisimple Lie algebra of dimension at most three has dimension three and satisfies
`[x, [y, z]] = (κ(x, y) z - κ(x, z) y) / 2`, where `κ` is the Killing form.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace GapTheory

open Matrix Finset ThinPart OrbitGeom

variable {F : Type} [Field F] [CharZero F]

theorem kil_smul_l {n : ℕ} (c : Bracket n F) (r : F) (x y : Vec n F) :
    killing c (r • x) y = r * killing c x y := by rw [← killL_apply, map_smul]; rfl

theorem kil_smul_r {n : ℕ} (c : Bracket n F) (r : F) (x y : Vec n F) :
    killing c x (r • y) = r * killing c x y := by rw [← killL_apply, map_smul]; rfl

theorem kil_add_l {n : ℕ} (c : Bracket n F) (x x' y : Vec n F) :
    killing c (x + x') y = killing c x y + killing c x' y := by rw [← killL_apply, map_add]; rfl

theorem kil_add_r {n : ℕ} (c : Bracket n F) (x y y' : Vec n F) :
    killing c x (y + y') = killing c x y + killing c x y' := by rw [← killL_apply, map_add]; rfl

theorem kil_sub_l {n : ℕ} (c : Bracket n F) (x x' y : Vec n F) :
    killing c (x - x') y = killing c x y - killing c x' y := by rw [← killL_apply, map_sub]; rfl

theorem kil_sub_r {n : ℕ} (c : Bracket n F) (x y y' : Vec n F) :
    killing c x (y - y') = killing c x y - killing c x y' := by rw [← killL_apply, map_sub]; rfl

theorem kil_neg_l {n : ℕ} (c : Bracket n F) (x y : Vec n F) :
    killing c (-x) y = -killing c x y := by rw [← killL_apply, map_neg]; rfl

theorem kil_zero_l {n : ℕ} (c : Bracket n F) (y : Vec n F) : killing c 0 y = 0 := by
  simp [killing, ad_zero]

theorem kil_zero_r {n : ℕ} (c : Bracket n F) (y : Vec n F) : killing c y 0 = 0 := by
  simp [killing, ad_zero]

theorem kil_self_br {n : ℕ} {c : Bracket n F} (hc : IsSemisimple c) (x y : Vec n F) :
    killing c (br c x y) y = 0 := by rw [killing_br hc, hc.alt, kil_zero_r]

theorem kil_self_br' {n : ℕ} {c : Bracket n F} (hc : IsSemisimple c) (x y : Vec n F) :
    killing c x (br c x y) = 0 := by
  rw [killing_comm, br_swap hc y x, kil_neg_l, kil_self_br hc, neg_zero]

theorem eq_of_kil {n : ℕ} {c : Bracket n F} (hc : IsSemisimple c) {x y : Vec n F}
    (h : ∀ z, killing c z x = killing c z y) : x = y :=
  sub_eq_zero.1 (eq_zero_of_killing hc fun z => by
    rw [kil_sub_l, killing_comm c x, killing_comm c y, h, sub_self])

theorem eb_ne_zero {n : ℕ} (i : Fin n) : (eb i : Vec n F) ≠ 0 := fun h => by
  simpa using congrFun h i

/-! ### Dimensions one and two -/

theorem not_semisimple_one {c : Bracket 1 F} (hc : IsSemisimple c) : False := by
  have h : ∀ x : Vec 1 F, x = x 0 • eb 0 := fun x => by ext i; fin_cases i; simp
  refine eb_ne_zero (0 : Fin 1) (eq_zero_of_killing hc fun y => ?_)
  have : ad c (eb 0) = 0 := ext_of_mulVec_single fun i => by
    rw [ad_mulVec, zero_mulVec, Subsingleton.elim i 0, hc.alt]
  simp [killing, this]

theorem not_semisimple_two {c : Bracket 2 F} (hc : IsSemisimple c) : False := by
  set w := br c (eb 0) (eb 1) with hw
  have hv : ∀ x : Vec 2 F, x = x 0 • eb 0 + x 1 • eb 1 := fun x => by
    ext i; fin_cases i <;> simp
  have hb : ∀ x y, br c x y = (x 0 * y 1 - x 1 * y 0) • w := fun x y => by
    conv_lhs => rw [hv x, hv y]
    simp only [br_add_left, br_add_right, br_smul_left, br_smul_right, hc.alt, smul_zero,
      add_zero, zero_add, br_swap hc (eb 0) (eb 1), ← hw, smul_smul]
    module
  have hk : ∀ x y, killing c x y = (x 0 * w 1 - x 1 * w 0) * (y 0 * w 1 - y 1 * w 0) :=
    fun x y => by
      have e : ∀ i, (ad c x * ad c y) i i =
          (y 0 * eb i 1 - y 1 * eb i 0) * (x 0 * w 1 - x 1 * w 0) * w i := fun i => by
        have := congrFun (show (ad c x * ad c y) *ᵥ eb i = _ by
          rw [← mulVec_mulVec, ad_mulVec, ad_mulVec, hb y, br_smul_right, hb x]) i
        rw [mulVec_single_one] at this
        simpa [mul_assoc] using this
      rw [killing, trace_fin_two, e, e]
      simp; ring
  by_cases h0 : w = 0
  · exact eb_ne_zero (0 : Fin 2) (eq_zero_of_killing hc fun y => by rw [hk, h0]; simp)
  · exact h0 (eq_zero_of_killing hc fun y => by rw [hk]; ring)

theorem dim_eq_three {D : ℕ} {c : Bracket D F} (h0 : 0 < D) (h3 : D ≤ 3)
    (hc : IsSemisimple c) : D = 3 := by
  interval_cases D
  · exact (not_semisimple_one hc).elim
  · exact (not_semisimple_two hc).elim
  · rfl

/-! ### Dimension three -/

variable {c : Bracket 3 F} (hc : IsSemisimple c)
include hc

/-- The invariant trilinear form is a multiple of the determinant. -/
theorem kil_br_eq (x y z : Vec 3 F) :
    killing c (br c x y) z = killing c (br c (eb 0) (eb 1)) (eb 2) * (crossProduct x y ⬝ᵥ z) := by
  set l := killing c (br c (eb 0) (eb 1)) (eb 2) with hl
  have cyc : ∀ x y z, killing c (br c x y) z = killing c (br c y z) x := fun x y z => by
    rw [killing_br hc, killing_comm]
  have sw : ∀ x y z, killing c (br c y x) z = -killing c (br c x y) z := fun x y z => by
    rw [br_swap hc x y, kil_neg_l]
  have h3 : ∀ x y, killing c (br c x y) x = 0 := fun x y => by
    rw [killing_comm, kil_self_br' hc]
  have key : ∀ i j m : Fin 3, killing c (br c (eb i) (eb j)) (eb m) =
      l * (crossProduct (eb i) (eb j) ⬝ᵥ eb m) := by
    have a1 : killing c (br c (eb 1) (eb 2)) (eb 0) = l := (cyc _ _ _).symm
    have a2 : killing c (br c (eb 2) (eb 0)) (eb 1) = l := cyc _ _ _
    have a3 : killing c (br c (eb 1) (eb 0)) (eb 2) = -l := sw _ _ _
    have a4 : killing c (br c (eb 2) (eb 1)) (eb 0) = -l := by rw [sw, a1]
    have a5 : killing c (br c (eb 0) (eb 2)) (eb 1) = -l := by rw [sw, a2]
    intro i j m
    fin_cases i <;> fin_cases j <;> fin_cases m <;>
      simp [cross_apply, hc.alt, kil_zero_l, kil_self_br hc, h3, ← hl,
        a1, a2, a3, a4, a5]
  have ex : ∀ v : Vec 3 F, v = v 0 • eb 0 + v 1 • eb 1 + v 2 • eb 2 := fun v => by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [ex x, ex y, ex z]
  conv_rhs => rw [ex x, ex y, ex z]
  simp only [br_add_left, br_add_right, br_smul_left, br_smul_right, kil_add_l, kil_add_r,
    kil_smul_l, kil_smul_r, key, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

omit hc in
theorem cross_mulVec (K : Mat 3 F) (hK : Kᵀ = K) (y z : Vec 3 F) :
    crossProduct (K *ᵥ y) (K *ᵥ z) = K.adjugate *ᵥ crossProduct y z := by
  have s : ∀ i j, K j i = K i j := fun i j => congrFun (congrFun hK i) j
  ext i
  fin_cases i <;>
  · simp [cross_apply, adjugate_fin_three, mulVec, dotProduct, Fin.sum_univ_three,
      s 0 1, s 0 2, s 1 2]
    ring

/-- The triple bracket identity. -/
theorem br_tri (x y z : Vec 3 F) :
    (2 : F) • br c x (br c y z) = killing c x y • z - killing c x z • y := by
  obtain ⟨l, hl⟩ : ∃ l, ∀ x y z, killing c (br c x y) z = l * (crossProduct x y ⬝ᵥ z) :=
    ⟨_, kil_br_eq hc⟩
  set K := killingMat c
  have hK : Kᵀ = K := by ext i j; exact killing_comm c _ _
  have hdet : K.det ≠ 0 := hc.nondeg.ne_zero
  have hbr : ∀ y z, K.det • br c y z = l • crossProduct (K *ᵥ y) (K *ᵥ z) := fun y z => by
    have e : K *ᵥ br c y z = l • crossProduct y z := by
      ext i
      have := hl y z (eb i)
      rw [killing_comm, killing_eb_left, dotProduct_single_one] at this
      exact this
    rw [cross_mulVec K hK, ← mulVec_smul, ← e, mulVec_mulVec, adjugate_mul, smul_mulVec,
      one_mulVec]
  set μ := l ^ 2 / K.det with hμ
  have gen : ∀ x y z, br c x (br c y z) = μ • (killing c x z • y - killing c x y • z) := by
    intro x y z
    refine eq_of_kil hc fun w => ?_
    have e1 : killing c w (br c x (br c y z)) = -killing c (br c x w) (br c y z) := by
      rw [← killing_br hc, br_swap hc x w, kil_neg_l]
    have e2 : K.det * killing c (br c x w) (br c y z) =
        l ^ 2 * (killing c x y * killing c w z - killing c x z * killing c w y) := by
      rw [← kil_smul_r, hbr, kil_smul_r, hl, cross_dot_cross]
      simp only [killing_eq_dot]; simp only [K]; ring
    rw [e1, kil_smul_r, kil_sub_r, kil_smul_r, kil_smul_r, hμ]
    apply mul_left_cancel₀ hdet
    rw [show K.det * (l ^ 2 / K.det * (killing c x z * killing c w y -
      killing c x y * killing c w z)) = -(l ^ 2 * (killing c x y * killing c w z -
      killing c x z * killing c w y)) by field_simp; ring, ← e2]; ring
  have htr : ∀ x y, killing c x y = -2 * μ * killing c x y := fun x y => by
    conv_lhs => rw [killing, trace_eq_cas hc]
    have : ∀ i, killing c (db c i) ((ad c x * ad c y) *ᵥ eb i) =
        μ * (killing c x (eb i) * killing c (db c i) y -
          killing c x y * killing c (db c i) (eb i)) := fun i => by
      rw [← mulVec_mulVec, ad_mulVec, ad_mulVec, gen, kil_smul_r, kil_sub_r, kil_smul_r,
        kil_smul_r]
    simp only [this, ← mul_sum, sum_sub_distrib]
    have e : ∑ i, killing c x (eb i) * killing c (db c i) y = killing c x y := by
      conv_rhs => rw [← sum_eb hc y]
      simp only [← killL_apply, map_sum, map_smul, smul_eq_mul, mul_comm]
    rw [e]; simp [killing_db hc]; ring
  have hμ' : μ = -1 / 2 := by
    by_contra hne
    refine eb_ne_zero (0 : Fin 3) (eq_zero_of_killing hc fun y => ?_)
    have : (1 + 2 * μ) * killing c (eb 0) y = 0 := by linear_combination htr (eb 0) y
    exact (mul_eq_zero.1 this).resolve_left fun h => hne (by linear_combination h / 2)
  rw [gen, hμ']; module

end GapTheory
