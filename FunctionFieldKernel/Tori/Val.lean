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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.Tori.Loc
public import FunctionFieldKernel.Quadratic.QE

/-! From depth above a place to depth of coordinates. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false

namespace Tori

open ClassField Inputs.Quadratic

noncomputable section

variable {F K : Type} [Field F] [Field K] [_root_.Algebra F K] [FF F K] [NeZero (2 : K)]
  {d : Kˣ} [Fact (¬ IsSquare (d : K))]

/-- Conjugation. -/
abbrev cj : Gal(QE (d : K)/K) := QuadraticAlgebra.starAlgEquiv

/-- `γ` vanishes to order at least `a` at every place above `v`. -/
def DeepAb (v : Pl F K) (a : ℤ) (γ : QE (d : K)) : Prop :=
  ∀ w : Pl F (QE (d : K)), dn K w = v → Deep w a γ

variable {v : Pl F K} {a : ℤ} {γ : QE (d : K)}

theorem DeepAb.cj (h : DeepAb v a γ) : DeepAb v a (star γ) := fun w hw =>
  (deep_gal (σ := Tori.cj)).2 (h _ ((dn_smul _ w).trans hw))

theorem DeepAb.down {x : K} {a : ℕ} (h : DeepAb (d := d) v (2 * a) (algebraMap K _ x)) :
    Deep v a x := by
  set w := abv (QE (d : K)) v
  have hw : dn K w = v := dn_abv v
  have hr : (ram K w : ℤ) ≤ 2 := by exact_mod_cast rank_QE (f := (d : K)) ▸ ram_le (K := K) w
  rw [← hw]
  exact deep_alg.1 ((h w hw).mono (mul_le_mul_of_nonneg_right hr (Int.natCast_nonneg a)))

theorem deep_of_two_mul {x : K} (h : Deep v a (2 * x)) : Deep v a x := by
  by_cases hx : x = 0
  · rw [hx]; exact deep_zero
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have := h.le (mul_ne_zero h2 hx)
  rw [v.ord_mul h2 hx, ord_ofNat, zero_add] at this
  exact deep_of_le_ord this

theorem DeepAb.re {a : ℕ} (h : DeepAb v (2 * a) γ) : Deep v a γ.re := by
  refine deep_of_two_mul (DeepAb.down (d := d) fun w hw => ?_)
  have e : algebraMap K (QE (d : K)) (2 * γ.re) = γ + star γ := by ext <;> simp; ring
  rw [e]; exact (h w hw).add (h.cj w hw)

theorem DeepAb.im {a : ℕ} (h : DeepAb v (2 * a) γ) : Deep v (a - (v.ord d).natAbs) γ.im := by
  have h1 : Deep v (a + a : ℕ) (d * (γ.im * γ.im)) := by
    refine deep_of_two_mul (deep_of_two_mul (DeepAb.down (d := d) fun w hw => ?_))
    have e : algebraMap K (QE (d : K)) (2 * (2 * (d * (γ.im * γ.im)))) =
        (γ - star γ) * (γ - star γ) := by ext <;> simp; ring
    rw [e]
    have h2 := (h w hw).sub (h.cj w hw)
    exact (h2.mul h2).mono (by push_cast; omega)
  by_cases hy : γ.im = 0
  · rw [hy]; exact deep_zero
  have h3 := h1.le (mul_ne_zero d.ne_zero (mul_ne_zero hy hy))
  rw [v.ord_mul d.ne_zero (mul_ne_zero hy hy), v.ord_mul hy hy] at h3
  push_cast at h3
  refine deep_of_le_ord ?_
  omega

theorem norm_ne_zero' (x : (QE (d : K))ˣ) : (x : QE (d : K)).norm ≠ 0 := fun h =>
  (nrm K (QE (d : K)) x).ne_zero (by
    rw [coe_nrm, _root_.Algebra.norm_quadraticAlgebra_apply, h])

/-- The order of `x / x̄`. -/
theorem ord_qq (x : (QE (d : K))ˣ) {w : Pl F (QE (d : K))}
    (h : ∀ w' : Pl F (QE (d : K)), dn K w' = dn K w → w'.ord x = 0) :
    Deep w 0 (qq (x : QE (d : K))) := by
  have e : qq (x : QE (d : K)) = ((x / gal cj x : (QE (d : K))ˣ) : QE (d : K)) := by
    rw [Units.val_div_eq_div_val, coe_gal, QuadraticAlgebra.starAlgEquiv_apply,
      eq_div_iff (star_ne_zero.2 x.ne_zero), qq, smul_mul_assoc, mul_assoc,
      ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, mul_comm _ (algebraMap K _ _),
      ← _root_.Algebra.smul_def, smul_smul, inv_mul_cancel₀ (norm_ne_zero' x), one_smul]
  rw [e]
  refine deep_of_ord0 ?_
  rw [ord_divU, coe_gal, ord_gal, h w rfl, h _ (dn_smul _ w), sub_self]

end

end Tori
