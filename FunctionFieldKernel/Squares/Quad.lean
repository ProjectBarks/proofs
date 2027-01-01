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

public import FunctionFieldKernel.Squares.Res

/-!
# The quadratic extension `K(√F)` and its norm-one `S`-units
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped QuadraticAlgebra

set_option autoImplicit false
set_option linter.all false

namespace SquareClasses

open KernelCore

open IsDedekindDomain

/-- The extension `K(√F)`. -/
abbrev QF {K : Type} [Field K] (F : K) := QuadraticAlgebra K F 0

variable {K : Type} [Field K] [FFld K] [RatF K] {F : K}

/-- The norm. -/
def nm (α : QF F) : K := α.re * α.re - F * (α.im * α.im)

theorem nm_eq (α : QF F) : nm α = α.norm := by rw [nm, QuadraticAlgebra.norm_def]; ring

theorem nm_mul (α β : QF F) : nm (α * β) = nm α * nm β := by simp only [nm_eq, map_mul]
@[simp] theorem nm_one : nm (1 : QF F) = 1 := by simp [nm_eq]
@[simp] theorem nm_zero : nm (0 : QF F) = 0 := by simp [nm_eq]
@[simp] theorem nm_star (α : QF F) : nm (star α) = nm α := by simp [nm_eq]
@[simp] theorem nm_neg (α : QF F) : nm (-α) = nm α := by simp [nm_eq]

/-- Scalars. -/
abbrev sc (c : K) : QF F := algebraMap K (QF F) c

@[simp] theorem nm_sc (c : K) : nm (sc c : QF F) = c * c := by simp [nm]
@[simp] theorem star_sc (c : K) : star (sc c : QF F) = sc c := by ext <;> simp

theorem mul_star_self (α : QF F) : α * star α = sc (nm α) := by
  rw [nm_eq]; exact (QuadraticAlgebra.algebraMap_norm_eq_mul_star α).symm

theorem add_star_self (α : QF F) : α + star α = sc (2 * α.re) := by ext <;> simp; ring

theorem tr_eq (α : QF F) : α.trace = 2 * α.re := by rw [QuadraticAlgebra.trace_def]; ring

theorem ne_zero_of_nm {α : QF F} (h : nm α ≠ 0) : α ≠ 0 := by rintro rfl; exact h nm_zero

/-- `α / ᾱ`. -/
noncomputable def quo (α : QF F) : QF F := (nm α)⁻¹ • (α * α)

/-- The trace of `α / ᾱ`. -/
noncomputable def trq (α : QF F) : K := 2 * (quo α).re

theorem quo_re (α : QF F) : (quo α).re = (α.re * α.re + F * (α.im * α.im)) / nm α := by
  simp only [quo, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_mul, smul_eq_mul]; ring

theorem quo_im (α : QF F) : (quo α).im = 2 * α.re * α.im / nm α := by
  simp only [quo, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_mul, smul_eq_mul]; ring

theorem nm_smul (c : K) (α : QF F) : nm (c • α) = c * c * nm α := by
  simp only [nm, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul]; ring

theorem nm_quo {α : QF F} (h : nm α ≠ 0) : nm (quo α) = 1 := by
  rw [quo, nm_smul, nm_mul]; field_simp

theorem quo_mul_star {α : QF F} (h : nm α ≠ 0) : quo α * star α = α := by
  rw [quo, smul_mul_assoc, mul_assoc, mul_star_self, mul_comm, _root_.Algebra.smul_def, ← mul_assoc,
    ← map_mul, inv_mul_cancel₀ h, map_one, one_mul]

theorem quo_mul (α β : QF F) : quo (α * β) = quo α * quo β := by
  simp only [quo, nm_mul, mul_inv, smul_mul_smul_comm]; congr 1; ring

theorem quo_star (α : QF F) : quo (star α) = star (quo α) := by
  ext <;> simp [quo_re, quo_im]; ring

theorem quo_sc {c : K} (hc : c ≠ 0) : quo (sc c : QF F) = 1 := by
  ext
  · rw [quo_re]; simp [hc]
  · rw [quo_im]; simp

theorem trq_add_two {α : QF F} (h : nm α ≠ 0) : trq α + 2 = 4 * (α.re * α.re) / nm α := by
  rw [trq, quo_re]; field_simp; rw [nm]; ring

theorem trq_sub_two {α : QF F} (h : nm α ≠ 0) : trq α - 2 = 4 * (F * (α.im * α.im)) / nm α := by
  rw [trq, quo_re]; field_simp; rw [nm]; ring

theorem trq_sq_sub_four {α : QF F} (h : nm α ≠ 0) :
    trq α * trq α - 4 = F * ((4 * α.re * α.im / nm α) * (4 * α.re * α.im / nm α)) := by
  rw [show trq α * trq α - 4 = (trq α + 2) * (trq α - 2) by ring, trq_add_two h, trq_sub_two h]
  ring

theorem trq_star (α : QF F) : trq (star α) = trq α := by simp [trq, quo_re]

/-! ### Local integrality -/

variable (v : Pl K)

/-- The trace of a product of norm-one elements with integral traces is integral. -/
theorem intAt_tr_mul {s u : QF F} (hs : nm s = 1) (hu : nm u = 1) (hts : IntAt v (2 * s.re))
    (htu : IntAt v (2 * u.re)) : IntAt v (2 * (s * u).re) := by
  refine intAt_of_quad v (t := (2 * s.re) * (2 * u.re))
    (n := (2 * s.re) * (2 * s.re) + (2 * u.re) * (2 * u.re) - 4) (hts.mul v htu)
    (((hts.mul v hts).add v (htu.mul v htu)).sub v (intAt_ofNat v 4)) ?_
  simp only [QuadraticAlgebra.re_mul]
  rw [nm] at hs hu
  linear_combination (-4 * F * u.im * u.im) * hs + (4 - 4 * s.re * s.re) * hu

/-- `S`-integrality. -/
def SInt (S : Finset (Pl K)) (x : K) : Prop := ∀ v ∉ S, IntAt v x

/-- `α / ᾱ` is an `S`-unit. -/
def Good (S : Finset (Pl K)) (α : QF F) : Prop := nm α ≠ 0 ∧ SInt S (trq α)

variable {v} {S : Finset (Pl K)} {α β : QF F}

theorem Good.mul (hα : Good S α) (hβ : Good S β) : Good S (α * β) :=
  ⟨by rw [nm_mul]; exact mul_ne_zero hα.1 hβ.1, fun v hv => by
    rw [trq, quo_mul]; exact intAt_tr_mul v (nm_quo hα.1) (nm_quo hβ.1) (hα.2 v hv) (hβ.2 v hv)⟩

theorem Good.conj (hα : Good S α) : Good S (star α) :=
  ⟨by rw [nm_star]; exact hα.1, by rw [trq_star]; exact hα.2⟩

theorem good_sc {c : K} (hc : c ≠ 0) : Good S (sc c : QF F) :=
  ⟨by rw [nm_sc]; exact mul_ne_zero hc hc, fun v _ => by
    rw [trq, quo_sc hc]; change IntAt v (2 * 1); rw [mul_one]; exact intAt_ofNat v 2⟩

theorem good_one : Good S (1 : QF F) := by
  simpa using good_sc (S := S) (F := F) (one_ne_zero (α := K))

/-- The generator `√F`. -/
abbrev rt (F : K) : QF F := ⟨0, 1⟩

@[simp] theorem nm_rt : nm (rt F) = -F := by simp [nm]

theorem trq_rt (hF : F ≠ 0) : trq (rt F) = -2 := by
  rw [trq, quo_re, nm_rt]; simp; field_simp

theorem good_rt (hF : F ≠ 0) : Good S (rt F) :=
  ⟨by rw [nm_rt]; exact neg_ne_zero.2 hF, fun v _ => by
    rw [trq_rt hF]; exact (intAt_ofNat v 2).neg v⟩

/-! ### Halving -/

/-- If the norm of a good element is a square, then up to a scalar it is a square of a good
element. -/
theorem Good.half (hα : Good S α) {n : K} (hn : nm α = n * n) :
    ∃ (δ : QF F) (c : K), Good S δ ∧ c ≠ 0 ∧ δ * δ = sc c * α := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hα.1 (by simpa using hn)
  obtain ⟨m, hm, hne⟩ : ∃ m : K, m * m = n * n ∧ α.re + m ≠ 0 := by
    by_cases h : α.re + n = 0
    · exact ⟨-n, by ring, fun h' => hn0 ((mul_eq_zero.1 (show (2 : K) * n = 0 by linear_combination h - h')).resolve_left (KernelCore.two_ne_zero' K))⟩
    · exact ⟨n, rfl, h⟩
  rw [← hm] at hn
  have hm0 : m ≠ 0 := by rintro rfl; exact hα.1 (by simpa using hn)
  set δ : QF F := ⟨α.re + m, α.im⟩ with hδ
  have hnm : nm δ = 2 * (α.re + m) * m := by
    rw [nm] at hn; simp only [hδ, nm]; linear_combination hn
  have hc : 2 * (α.re + m) ≠ 0 := mul_ne_zero (KernelCore.two_ne_zero' K) hne
  have hδ0 : nm δ ≠ 0 := by rw [hnm]; exact mul_ne_zero hc hm0
  refine ⟨δ, _, ⟨hδ0, fun v hv => ?_⟩, hc, ?_⟩
  · apply intAt_of_sq
    have e : trq δ = 2 * α.re / m := by
      rw [trq, quo_re, hnm]
      simp only [hδ]; rw [nm] at hn
      rw [show (α.re + m) * (α.re + m) + F * (α.im * α.im) = 2 * (α.re + m) * α.re by
        linear_combination -hn]
      field_simp
    have : trq δ * trq δ = trq α + 2 := by
      rw [trq_add_two hα.1, hn, e]; ring
    rw [this]; exact (hα.2 v hv).add v (intAt_ofNat v 2)
  · rw [nm] at hn
    ext
    · simp only [hδ, QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re,
        QuadraticAlgebra.algebraMap_im]; linear_combination -hn
    · simp [hδ]; ring

/-! ### Parity at odd places -/

theorem ord_two (h2 : (2 : OInt K) ∉ v.asIdeal) : ord v (2 : K) = 0 := by
  have := (ord_coe_eq_zero v (ne_zero_of_notMem v h2)).2 h2
  rwa [up, map_ofNat] at this

theorem intAt_div_four (h2 : (2 : OInt K) ∉ v.asIdeal) {x : K} (hx : IntAt v x) : IntAt v (x / 4) := by
  by_cases h0 : x = 0
  · rw [h0, zero_div]; exact intAt_zero v
  apply intAt_of_nonneg
  rw [ord_div v h0 four_ne, show (4 : K) = 2 * 2 by norm_num, ord_mul v (KernelCore.two_ne_zero' K) (KernelCore.two_ne_zero' K),
    ord_two h2]
  simpa using ord_nonneg v hx

theorem intAt_re_sq (h2 : (2 : OInt K) ∉ v.asIdeal) (hα : nm α ≠ 0) (h : IntAt v (trq α)) :
    IntAt v (α.re * α.re / nm α) := by
  have := intAt_div_four h2 (h.add v (intAt_ofNat v 2))
  rwa [trq_add_two hα, mul_div_assoc, mul_div_cancel_left₀ _ four_ne] at this

theorem intAt_im_sq (h2 : (2 : OInt K) ∉ v.asIdeal) (hα : nm α ≠ 0) (h : IntAt v (trq α)) :
    IntAt v (F * (α.im * α.im) / nm α) := by
  have := intAt_div_four h2 (h.sub v (intAt_ofNat v 2))
  rwa [trq_sub_two hα, mul_div_assoc, mul_div_cancel_left₀ _ four_ne] at this

/-- One of `a²/N` and `F b²/N` is a unit. -/
theorem exists_unit_part (h2 : (2 : OInt K) ∉ v.asIdeal) (hα : nm α ≠ 0) (h : IntAt v (trq α)) :
    (α.re ≠ 0 ∧ ord v (nm α) = 2 * ord v α.re) ∨
      (α.im ≠ 0 ∧ F ≠ 0 ∧ ord v (nm α) = ord v F + 2 * ord v α.im) := by
  have h1 := intAt_re_sq h2 hα h
  have h2' := intAt_im_sq h2 hα h
  have hsum : α.re * α.re / nm α - F * (α.im * α.im) / nm α = 1 := by
    field_simp; rw [nm]; ring
  by_cases hr : res v (α.re * α.re / nm α) = 0
  · right
    have hr' : res v (F * (α.im * α.im) / nm α) ≠ 0 := by
      intro e
      have := congrArg (res v) hsum
      rw [res_sub v h1 h2', hr, e, res_one] at this; simp at this
    obtain ⟨hne, ho⟩ := ord_eq_zero_of_res v h2' hr'
    have hne' := div_ne_zero_iff.1 hne |>.1
    have hF := left_ne_zero_of_mul hne'
    have hb := left_ne_zero_of_mul (right_ne_zero_of_mul hne')
    rw [ord_div v hne' hα, ord_mul v hF (mul_ne_zero hb hb), ord_mul v hb hb] at ho
    exact ⟨hb, hF, by omega⟩
  · left
    obtain ⟨hne, ho⟩ := ord_eq_zero_of_res v h1 hr
    have ha := left_ne_zero_of_mul (div_ne_zero_iff.1 hne).1
    rw [ord_div v (mul_ne_zero ha ha) hα, ord_mul v ha ha] at ho
    exact ⟨ha, by omega⟩

theorem even_ord_nm (h2 : (2 : OInt K) ∉ v.asIdeal) (hα : nm α ≠ 0) (h : IntAt v (trq α))
    (hF : ord v F = 0) : Even (ord v (nm α)) := by
  rcases exists_unit_part h2 hα h with ⟨-, e⟩ | ⟨-, -, e⟩
  · exact ⟨ord v α.re, by omega⟩
  · exact ⟨ord v α.im, by omega⟩

/-! ### `-1` is not a norm -/

theorem resSq_of_sqAt_neg_one (h : SqAt v (-1 : K)) : ResSq v (-1) := by
  rw [← sqAt_coe_iff v (a := -1) (by simpa using (Ideal.ne_top_iff_one _).1 v.isPrime.ne_top)]
  simpa using h

/-- At a place where `F` has odd valuation, every norm of even valuation is a square. -/
theorem sqAt_nm_of_odd (hF : F ≠ 0) (hodd : Odd (ord v F)) (hα : nm α ≠ 0)
    (he : Even (ord v (nm α))) : SqAt v (nm α) := by
  have hne : α.re ≠ 0 := by
    intro h0
    have : nm α = -(F * (α.im * α.im)) := by rw [nm, h0]; ring
    rw [this] at hα he
    have hb := left_ne_zero_of_mul (right_ne_zero_of_mul (neg_ne_zero.1 hα))
    rw [ord_neg, ord_mul v hF (mul_ne_zero hb hb), ord_mul v hb hb] at he
    obtain ⟨i, hi⟩ := he; obtain ⟨j, hj⟩ := hodd; omega
  have haa := mul_ne_zero hne hne
  -- `F b²` has smaller absolute value than `a²`
  have hlt : v.valuation K (F * (α.im * α.im)) < v.valuation K (α.re * α.re) := by
    by_cases hb : α.im = 0
    · rw [hb]; simpa using zero_lt_iff.2 (val_ne_zero v haa)
    have hbb := mul_ne_zero hb hb
    have hfb := mul_ne_zero hF hbb
    rw [← ord_lt_ord v haa hfb, ord_mul v hF hbb, ord_mul v hb hb, ord_mul v hne hne]
    have hfb' : ord v (F * (α.im * α.im)) = ord v F + (ord v α.im + ord v α.im) := by
      rw [ord_mul v hF hbb, ord_mul v hb hb]
    obtain ⟨i, hi⟩ := he; obtain ⟨j, hj⟩ := hodd
    by_contra hcon
    have : ord v (nm α) = ord v (F * (α.im * α.im)) := by
      rw [show nm α = -(F * (α.im * α.im)) + α.re * α.re by rw [nm]; ring,
        ord_add_eq_left v (neg_ne_zero.2 hfb) (Or.inr ?_), ord_neg]
      rw [ord_neg, hfb', ord_mul v hne hne]; omega
    omega
  have hu : ord v (nm α * (α.re⁻¹ * α.re⁻¹)) = 0 := by
    rw [ord_mul v hα (mul_ne_zero (inv_ne_zero hne) (inv_ne_zero hne)),
      ord_mul v (inv_ne_zero hne) (inv_ne_zero hne), ord_inv]
    have : ord v (nm α) = ord v (α.re * α.re) := by
      rw [show nm α = α.re * α.re + -(F * (α.im * α.im)) by rw [nm]; ring, ord,
        Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg]), ord]
    rw [this, ord_mul v hne hne]; ring
  refine ⟨α.re⁻¹, inv_ne_zero hne, mul_ne_zero hα (by simpa using hne), hu, ?_⟩
  have e : nm α * (α.re⁻¹ * α.re⁻¹) - 1 = -(F * (α.im * α.im) / (α.re * α.re)) := by
    rw [nm]; field_simp; ring
  have hlt' : v.valuation K (nm α * (α.re⁻¹ * α.re⁻¹) - 1) < 1 := by
    rw [e, Valuation.map_neg, map_div₀, div_lt_one₀ (zero_lt_iff.2 (val_ne_zero v haa))]
    exact hlt
  have := (res_eq_zero_iff v hlt'.le).2 hlt'
  rw [res_sub v (intAt_of_nonneg v hu.ge) (intAt_one v), res_one, sub_eq_zero] at this
  rw [this]; exact IsSquare.one

end SquareClasses
