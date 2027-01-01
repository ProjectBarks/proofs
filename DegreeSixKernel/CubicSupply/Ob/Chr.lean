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
public import DegreeSixKernel.CubicSupply.Ob.Loc
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The centre k0 and the characters at an auxiliary prime -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Ob

open NumberField Module Finset Polynomial DegreeSixKernel KernelCore CubicSupply.Ar
open CubicSupply.Sup KernelCore.Ord KernelCore.Ap KernelCore.Ob

noncomputable section
variable {Z : Setup} {v : Place} {I : Invol Z}

/-! ## Characters of a quadratic algebra -/

section
variable {r : ℤ} {K K' : Type} [Field K] [Field K']

/-- `x + y √r ↦ φ x + φ y σ`. -/
def chq (φ : K →+* K') (σ : K') (hσ : σ ^ 2 = r) : QE r K →+* K' where
  toFun z := φ z.re + φ z.im * σ
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by simp
  map_add' z u := by simp; ring
  map_mul' z u := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, map_intCast,
      map_zero]
    linear_combination -(φ z.im * φ u.im) * hσ

variable (φ : K →+* K') {σ : K'} (hσ : σ ^ 2 = r)

theorem chq_apply (z : QE r K) : chq φ σ hσ z = φ z.re + φ z.im * σ := rfl
theorem chq_ofq (x : K) : chq φ σ hσ (ofq x) = φ x := by simp [chq_apply, ofq_re, ofq_im]
theorem chq_omq : chq φ σ hσ omq = σ := by simp [chq_apply, omq]
theorem chq_cjq (z : QE r K) : chq φ σ hσ (cjq z) = φ z.re - φ z.im * σ := by
  simp [chq_apply, cjq]; ring
theorem chq_mul_cjq (z : QE r K) : chq φ σ hσ z * chq φ σ hσ (cjq z) = φ (nmq z) := by
  rw [← map_mul, mul_cjq, chq_ofq]
theorem chq_ivq {z : QE r K} (h : nmq z ≠ 0) : chq φ σ hσ (ivq z) = (chq φ σ hσ z)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← map_mul, mul_ivq h, map_one])
theorem chq_cjq_ivq {z : QE r K} (h : nmq z ≠ 0) :
    chq φ σ hσ (cjq (ivq z)) = (chq φ σ hσ (cjq z))⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← map_mul, ← cjq_mul, mul_ivq h, cjq_one, map_one])

end

/-- Inclusion of `k0`. -/
def upq (r : ℤ) (K : Type) [Field K] [CharZero K] : QE r ℚ →+* QE r K where
  toFun z := ⟨z.re, z.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by ext <;> simp
  map_add' z u := by ext <;> simp
  map_mul' z u := by ext <;> simp

theorem upq_cjq {r : ℤ} {K : Type} [Field K] [CharZero K] (z : QE r ℚ) :
    upq r K (cjq z) = cjq (upq r K z) := by ext <;> simp [upq, cjq]

/-! ## The centre -/

theorem kq_eq (z : K0 I) : kq I z = algebraMap ℚ Z.D z.re + algebraMap ℚ Z.D z.im * I.s := by
  rw [kq, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem star_eq (z : K0 I) : star z = cjq z := by ext <;> simp [cjq]

theorem norm_eq (z : K0 I) : QuadraticAlgebra.norm z = nmq z := by
  rw [QuadraticAlgebra.norm_def, nmq]; ring

theorem trd_s : trd I.s = 0 := by
  obtain ⟨κ, hκ, ha⟩ := exists_anti I
  have : κ * I.s * κ⁻¹ = -I.s := by rw [ha, neg_mul, mul_inv_cancel_right₀ hκ]
  have h := trd_comm (κ * I.s) κ⁻¹
  rw [this, inv_mul_cancel_left₀ hκ, map_neg] at h
  linarith

theorem trd_kq (z : K0 I) : trd (kq I z) = 6 * z.re := by
  rw [kq, map_add, map_smul, map_smul, trd_s, trd_one, Z.six]; simp [mul_comm]

theorem trd_s_kq (z : K0 I) : trd (I.s * kq I z) = 6 * I.r * z.im := by
  rw [kq, mul_add, mul_smul_comm, mul_smul_comm, mul_one, s_sq, smul_smul, map_add, map_smul,
    map_smul, trd_s, trd_one, Z.six]
  simp; ring

theorem gq_of_kq (G : GoodPl I v) (hr : ¬ (v.prime : ℤ) ∣ I.r) {z : K0 I}
    (h : GD v 0 (kq I z)) : GQ v 0 z.re ∧ GQ v 0 z.im := by
  have h6 : ¬ v.prime ∣ 6 := fun h => G.n60 (h.trans (by norm_num))
  have h1 := h.trd
  have h2 := (gd_mul0 G.s.2.1 h).trd
  rw [trd_kq] at h1
  rw [trd_s_kq, mul_assoc] at h2
  refine ⟨gq_of_mul_nat h6 (by simpa using h1), gq_of_mul_nat (not_dvd_r hr) ?_⟩
  have h3 : GQ v 0 (I.r * z.im) := gq_of_mul_nat h6 (by simpa using h2)
  have : (I.r.natAbs : ℚ) = -I.r := by rw [Nat.cast_natAbs, abs_of_neg I.neg, Int.cast_neg]
  rw [this, neg_mul]; exact gq_neg h3

theorem gd_kq {z : K0 I} (h1 : GQ v 0 z.re) (h2 : GQ v 0 z.im) : GD v 0 (kq I z) :=
  (GQ.smul1 h1).add (gd_smul0 h2 (gd_of_mem I.mem))

/-- The character of `k0` at `σ`. -/
def chk (σ : Kv v) (hσ : σ ^ 2 = I.r) : K0 I →+* Kv v := chq (Rat.castHom (Kv v)) σ hσ

theorem chk_apply {σ : Kv v} (hσ : σ ^ 2 = I.r) (z : K0 I) :
    chk σ hσ z = (z.re : Kv v) + z.im * σ := rfl

theorem chk_cjq {σ : Kv v} (hσ : σ ^ 2 = I.r) (z : K0 I) :
    chk σ hσ (cjq z) = (z.re : Kv v) - z.im * σ := chq_cjq _ _ z

theorem chk_mul_cjq {σ : Kv v} (hσ : σ ^ 2 = I.r) (z : K0 I) :
    chk σ hσ z * chk σ hσ (cjq z) = ((nmq z : ℚ) : Kv v) := chq_mul_cjq _ _ z

theorem gq_of_chk (G : GoodPl I v) {σ : Kv v} (hσ : σ ^ 2 = I.r) (hσ' : Ex v 0 σ) {z : K0 I}
    (h1 : VDeep v 0 (chk σ hσ z)) (h2 : VDeep v 0 (chk σ hσ (cjq z))) :
    GQ v 0 z.re ∧ GQ v 0 z.im := by
  rw [chk_cjq] at h2; rw [chk_apply] at h1
  have h22 := ex_two G.two
  constructor
  · refine h22.of_mul0 ?_
    rw [show 2 * (z.re : Kv v) = z.re + z.im * σ + (z.re - z.im * σ) by ring]
    exact vd_add h1 h2
  · refine (h22.mul hσ').of_mul0 ?_
    rw [show 2 * σ * (z.im : Kv v) = z.re + z.im * σ - (z.re - z.im * σ) by ring]
    exact vd_sub h1 h2

theorem chk_vd {σ : Kv v} (hσ : σ ^ 2 = I.r) (hσ' : Ex v 0 σ) {z : K0 I}
    (h : GQ v 0 z.re ∧ GQ v 0 z.im) :
    VDeep v 0 (chk σ hσ z) ∧ VDeep v 0 (chk σ hσ (cjq z)) := by
  rw [chk_cjq, chk_apply]
  exact ⟨vd_add h.1 (vd_mul' h.2 hσ'.vd0), vd_sub h.1 (vd_mul' h.2 hσ'.vd0)⟩

theorem chk_ivq {σ : Kv v} (hσ : σ ^ 2 = I.r) {z : K0 I} (h : nmq z ≠ 0) :
    chk σ hσ (ivq z) = (chk σ hσ z)⁻¹ := chq_ivq _ _ h
theorem chk_cjq_ivq {σ : Kv v} (hσ : σ ^ 2 = I.r) {z : K0 I} (h : nmq z ≠ 0) :
    chk σ hσ (cjq (ivq z)) = (chk σ hσ (cjq z))⁻¹ := chq_cjq_ivq _ _ h

theorem nmq_ne {r : ℤ} (hr : r < 0) {z : QE r ℚ} (hz : z ≠ 0) : nmq z ≠ 0 := fun h => by
  have hr' : (r : ℚ) < 0 := Int.cast_lt_zero.2 hr
  unfold nmq at h
  have h1 : z.im = 0 := by
    by_contra h1
    nlinarith [mul_self_pos.2 h1, mul_self_nonneg z.re]
  have h2 : z.re = 0 := by rw [h1] at h; simpa using h
  exact hz (QuadraticAlgebra.ext h2 h1)

theorem kq_mul (z u : K0 I) : kq I (z * u) = kq I z * kq I u := by
  simp only [kq, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero, add_smul,
    mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, s_sq, smul_smul]
  module

theorem kq_one : kq I 1 = 1 := by
  simp [kq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

theorem kq_ivq {z : K0 I} (h : nmq z ≠ 0) : kq I (ivq z) = (kq I z)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (by rw [← kq_mul, mul_ivq h, kq_one])).symm

/-- `c'` differs from `c` by a local unit of `k0`. -/
theorem cn_congr' {V : Finset Place} {k : ℕ} (E : Eich I V k) (hv : v ∈ E.Aux)
    (G : GoodPl I v) {σ : Kv v} (hσ : σ ^ 2 = I.r) (hσ' : Ex v 0 σ) {c c' : K0 I} {m n : ℕ}
    (h1 : Ex v m (chk σ hσ c)) (h2 : Ex v n (chk σ hσ (cjq c)))
    (h1' : Ex v m (chk σ hσ c')) (h2' : Ex v n (chk σ hσ (cjq c'))) : E.cn v c' = E.cn v c := by
  have hc : c ≠ 0 := fun h => h1.ne (by rw [h, map_zero])
  have hc' : c' ≠ 0 := fun h => h1'.ne (by rw [h, map_zero])
  have hn := nmq_ne I.neg hc
  let u := c' * ivq c
  have hu : u * c = c' := by simp only [u]; rw [mul_assoc, mul_comm (ivq c), mul_ivq hn, mul_one]
  have hu0 : u ≠ 0 := fun h => hc' (by rw [← hu, h, zero_mul])
  have hnu := nmq_ne I.neg hu0
  have q : ∀ {m : ℕ} {x y : Kv v}, Ex v m x → Ex v m y → Ex v 0 (x * y⁻¹) := fun hx hy => by
    refine ex_of ?_ fun h => hx.not ?_
    · rw [mul_comm]; exact hy.div hx.vd
    · have := vd_mul hy.vd h
      rwa [mul_comm _ _⁻¹, mul_inv_cancel_left₀ hy.ne] at this
  have e1 : Ex v 0 (chk σ hσ u) := by
    simp only [u]; rw [map_mul, chk_ivq hσ hn]; exact q h1' h1
  have e2 : Ex v 0 (chk σ hσ (cjq u)) := by
    simp only [u]; rw [cjq_mul, map_mul, chk_cjq_ivq hσ hn]; exact q h2' h2
  obtain ⟨a1, a2⟩ := gq_of_chk G hσ hσ' e1.vd0 e2.vd0
  obtain ⟨b1, b2⟩ := gq_of_chk G hσ hσ' (z := ivq u) (by rw [chk_ivq hσ hnu]; exact e1.inv)
    (by rw [chk_cjq_ivq hσ hnu]; exact e2.inv)
  rw [← hu]
  exact E.cn_congr v hv c u hc hu0 (gd_kq a1 a2) (kq_ivq hnu ▸ gd_kq b1 b2)

/-- A square root of `r` at which `π` is a uniformizer. -/
theorem exists_sigma {V : Finset Place} {k : ℕ} (E : Eich I V k) (hv : v ∈ E.Aux)
    (G : GoodPl I v) : ∃ (σ : Kv v) (hσ : σ ^ 2 = I.r), Ex v 0 σ ∧
      Ex v 1 (chk σ hσ (E.π v)) ∧ Ex v 0 (chk σ hσ (cjq (E.π v))) := by
  obtain ⟨-, -, h7, -, -, hr, t, ht⟩ := E.aux v hv
  obtain ⟨g1, -, g3, g4⟩ := E.gen v hv
  rw [norm_eq] at g3 g4
  obtain ⟨σ, hσ, hσ'⟩ := exists_sqrt h7 hr ht
  have hN : Ex v 1 ((nmq (E.π v) : ℚ) : Kv v) := ex_of' g3 (by norm_num; exact g4)
  have split : ∀ {x y : Kv v}, VDeep v 0 x → VDeep v 0 y → Ex v 1 (x * y) → VDeep v 1 x →
      Ex v 1 x ∧ Ex v 0 y := fun {x y} hx hy h hx1 => by
    refine ⟨ex_of' hx1 fun h2 => h.not ?_, ex_of hy fun h2 => h.not ?_⟩
    · exact vd_mul0' h2 hy
    · have := vd_mul hx1 h2; norm_num at this ⊢; exact this
  obtain ⟨a1, a2⟩ := chk_vd hσ hσ' (gq_of_kq G hr g1)
  rw [← chk_mul_cjq hσ] at hN
  by_cases h : VDeep v 1 (chk σ hσ (E.π v))
  · exact ⟨σ, hσ, hσ', split a1 a2 hN h⟩
  have h' : VDeep v 1 (chk σ hσ (cjq (E.π v))) := (ex_of a1 h).of_mul0 hN.vd
  have hσ2 : (-σ) ^ 2 = I.r := by rw [neg_sq, hσ]
  refine ⟨-σ, hσ2, hσ'.neg, ?_⟩
  rw [chk_cjq, chk_apply, show (E.π v).re + (E.π v).im * -σ = chk σ hσ (cjq (E.π v)) by
    rw [chk_cjq]; ring, show ((E.π v).re : Kv v) - (E.π v).im * -σ = chk σ hσ (E.π v) by
    rw [chk_apply]; ring]
  exact split a2 a1 (by rwa [mul_comm]) h'

end

end CubicSupply.Ob
end
