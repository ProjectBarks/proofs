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

public import FunctionFieldKernel.Squares.Quad

/-!
# The core of Lemma 5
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

variable {K : Type} [Field K] [FFld K] [RatF K]

/-- The Selmer group `B₀`, as a set of elements. -/
def InB (T : Finset (Pl K)) (b : K) : Prop := b ≠ 0 ∧ ∀ q ∉ T, Even (ord q b)

/-- The characters at the places of `Q` separate `B₀ / ⟨-1⟩`. -/
def Separates (T Q : Finset (Pl K)) : Prop :=
  ∀ b, InB T b → ¬ IsSquare b → ¬ IsSquare (-b) → ∃ v ∈ Q, ¬ SqAt v b

/-- `x` and `y` have the same parities outside `T`. -/
def SamePar (T : Finset (Pl K)) (x y : K) : Prop := ∀ q ∉ T, Even (ord q x - ord q y)

/-- Cleanness in terms of elements: an element whose odd places outside `T` divide `z h` and
which is a square at every place of `Q` has the parities of `1`, `z`, `h` or `z h`. -/
def CleanEl (T Q : Finset (Pl K)) (z h : K) : Prop :=
  ∀ b : K, b ≠ 0 → (∀ q ∉ T, Odd (ord q b) → Odd (ord q (z * h))) → (∀ v ∈ Q, SqAt v b) →
    SamePar T b 1 ∨ SamePar T b z ∨ SamePar T b h ∨ SamePar T b (z * h)

/-- The trace `t` is shallow at `v`. -/
def ShallowTr (v : Pl K) (t : K) : Prop := UnitSq v (t * t - 4)

/-- `x + y √F` is a norm-one `S`-unit. -/
def SUnit (S : Finset (Pl K)) (F x y : K) : Prop := x * x - F * (y * y) = 1 ∧ SInt S (2 * x)

theorem isSquare_mul_iff {x y : K} (hy : y ≠ 0) : IsSquare (x * (y * y)) ↔ IsSquare x := by
  constructor
  · rintro ⟨r, hr⟩; exact ⟨r / y, by field_simp; linear_combination hr⟩
  · rintro ⟨r, rfl⟩; exact ⟨r * y, by ring⟩

theorem isSquare_neg_one_or {x : K} (h : IsSquare (-x)) (h' : IsSquare (-1 : K)) : IsSquare x := by
  simpa using h.mul h'

/-- The element `τ = h + c √F`, with `τ / τ̄ = t`. -/
def tau (z h c : K) : QF (z * h) := ⟨h, c⟩

variable {T Q S : Finset (Pl K)} {A c z h : K}

theorem nm_tau (hh : h = A + c * c * z) : nm (tau z h c) = h * A := by
  simp only [nm, tau]; rw [hh]; ring

theorem trq_tau (hA : A ≠ 0) (hh0 : h ≠ 0) (hh : h = A + c * c * z) :
    trq (tau z h c) = 2 * ((A + 2 * (c * c) * z) / A) := by
  rw [trq, quo_re, nm_tau hh]; simp only [tau]
  rw [show h * h + z * h * (c * c) = h * (A + 2 * (c * c) * z) by rw [hh]; ring]; field_simp

theorem good_tau (hA : A ≠ 0) (hh0 : h ≠ 0) (hh : h = A + c * c * z)
    (hint : SInt S (c * c * z / A)) : Good S (tau z h c) := by
  refine ⟨by rw [nm_tau hh]; exact mul_ne_zero hh0 hA, fun v hv => ?_⟩
  rw [trq_tau hA hh0 hh, show 2 * ((A + 2 * (c * c) * z) / A) = 2 + 4 * (c * c * z / A) by
    field_simp; ring]
  exact (intAt_ofNat v 2).add v ((intAt_ofNat v 4).mul v (hint v hv))

/-- Adding a smaller term does not change the square class. -/
theorem sqAt_add_of_lt {v : Pl K} {x y : K} (hx : SqAt v x)
    (hlt : v.valuation K y < v.valuation K x) : SqAt v (x + y) := by
  obtain ⟨c, hc, hx0, ho, hs⟩ := hx
  have hcc := mul_ne_zero hc hc
  have hv1 : v.valuation K (x * (c * c)) = 1 := (ord_eq_zero_iff v hx0).1 ho
  have hlt' : v.valuation K (y * (c * c)) < 1 := by
    rw [← hv1, map_mul _ y, map_mul _ x]
    exact mul_lt_mul_of_pos_right hlt (zero_lt_iff.2 (val_ne_zero v hcc))
  have hr : res v ((x + y) * (c * c)) = res v (x * (c * c)) := by
    rw [add_mul, res_add v hv1.le hlt'.le, (res_eq_zero_iff v hlt'.le).2 hlt', add_zero]
  have hv2 : v.valuation K ((x + y) * (c * c)) = 1 := by
    rw [add_mul, Valuation.map_add_eq_of_lt_left _ (hv1 ▸ hlt'), hv1]
  have hne : (x + y) * (c * c) ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hv2]; exact one_ne_zero)
  exact ⟨c, hc, hne, (ord_eq_zero_iff v hne).2 hv2, hr ▸ hs⟩

theorem val_lt_of_ord_lt {v : Pl K} {x y : K} (hx : x ≠ 0) (h : y = 0 ∨ ord v x < ord v y) :
    v.valuation K y < v.valuation K x := by
  by_cases hy : y = 0
  · rw [hy, map_zero]; exact zero_lt_iff.2 (val_ne_zero v hx)
  exact (ord_lt_ord v hx hy).1 (h.resolve_left hy)

/-- Hypotheses of Lemma 5. -/
structure Fam (T Q S : Finset (Pl K)) (A c z h : K) : Prop where
  A0 : A ≠ 0
  c0 : c ≠ 0
  z0 : z ≠ 0
  h0 : h ≠ 0
  eq : h = A + c * c * z
  sub : S ⊆ T
  odd : ∀ q ∉ T, (2 : OInt K) ∉ q.asIdeal
  suppA : ∀ q ∉ T, ord q A = 0
  int : SInt S (c * c * z / A)
  out : ∀ v ∈ Q, v ∉ T
  negone : ∀ v ∈ Q, SqAt v (-1 : K)
  sqF : ∀ v ∈ Q, UnitSq v (z * h)
  small : ∀ v ∈ Q, 0 < ord v (c * c * z / A)
  sep : Separates T Q
  nonnorm : IsSquare (-1 : K) ∨ ∃ q : Pl K, Odd (ord q (z * h)) ∧ ¬ ResSq q (-1)
  clean : CleanEl T Q z h

variable (hf : Fam T Q S A c z h)
include hf

theorem Fam.F0 : z * h ≠ 0 := mul_ne_zero hf.z0 hf.h0

theorem Fam.good : Good S (tau z h c) := good_tau hf.A0 hf.h0 hf.eq hf.int

theorem Fam.not_sq_neg {α : QF (z * h)} (hα : nm α ≠ 0) (hs : IsSquare (-nm α)) :
    IsSquare (nm α) := by
  rcases hf.nonnorm with h1 | ⟨q, hq, hr⟩
  · exact isSquare_neg_one_or hs h1
  obtain ⟨r, hr'⟩ := hs
  have hr0 : r ≠ 0 := by rintro rfl; exact hα (by simpa using hr')
  have e : nm ((r⁻¹) • α) = -1 := by
    rw [nm_smul, show nm α = -(r * r) by rw [← hr', neg_neg]]; field_simp
  exact absurd (resSq_of_sqAt_neg_one (e ▸ sqAt_nm_of_odd hf.F0 hq (α := r⁻¹ • α)
    (by rw [e]; simp) (by rw [e]; simp))) hr

/-- A good element whose norm has the parities of the norm of `β` and is a square on `Q` has
the same square class as `β`. -/
theorem Fam.isSquare_of (α β : QF (z * h)) (hα : nm α ≠ 0) (hβ : nm β ≠ 0)
    (hpar : SamePar T (nm α) (nm β)) (hQ : ∀ v ∈ Q, SqAt v (nm α * nm β)) :
    IsSquare (nm (α * β)) := by
  rw [nm_mul]
  by_contra hn
  have hB : InB T (nm α * nm β) := ⟨mul_ne_zero hα hβ, fun q hq => by
    obtain ⟨i, hi⟩ := hpar q hq
    rw [ord_mul q hα hβ]; exact ⟨i + ord q (nm β), by omega⟩⟩
  by_cases hn' : IsSquare (-(nm α * nm β))
  · rw [← nm_mul] at hn' hn
    exact hn (hf.not_sq_neg (by rw [nm_mul]; exact mul_ne_zero hα hβ) hn')
  obtain ⟨v, hv, hns⟩ := hf.sep _ hB hn hn'
  exact hns (hQ v hv)

theorem Fam.sqAt_tau {v : Pl K} (hv : v ∈ Q) : SqAt v (nm (tau z h c)) := by
  rw [nm_tau hf.eq]
  have hA := hf.A0
  have h0 := hf.small v hv
  have hne : c * c * z / A ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hf.c0 hf.c0) hf.z0) hA
  have e : h * A * (A⁻¹ * A⁻¹) = 1 + c * c * z / A := by rw [hf.eq]; field_simp
  have hr : res v (h * A * (A⁻¹ * A⁻¹)) = 1 := by
    rw [e, res_add v (intAt_one v) (intAt_of_nonneg v h0.le), res_one,
      res_eq_zero_of_pos v hne h0, add_zero]
  have hi : IntAt v (h * A * (A⁻¹ * A⁻¹)) := by
    rw [e]; exact (intAt_one v).add v (intAt_of_nonneg v h0.le)
  obtain ⟨h1, h2⟩ := ord_eq_zero_of_res v hi (by rw [hr]; exact one_ne_zero)
  exact ⟨A⁻¹, inv_ne_zero hA, h1, h2, by rw [hr]; exact IsSquare.one⟩

theorem Fam.sqAt_rt {v : Pl K} (hv : v ∈ Q) : SqAt v (nm (rt (z * h))) := by
  rw [nm_rt, neg_eq_neg_one_mul]; exact (hf.negone v hv).mul v ((hf.sqF v hv).sqAt v)

/-- If `N α` is a nonsquare at `v`, the trace of `α / ᾱ` is shallow at `v`. -/
theorem Fam.shallow {α : QF (z * h)} (hα : Good S α) {v : Pl K} (hv : v ∈ Q)
    (hns : ¬ SqAt v (nm α)) : ShallowTr v (trq α) := by
  have hT := hf.out v hv
  have h2 := hf.odd v hT
  have ht := hα.2 v fun hs => hT (hf.sub hs)
  have hF := (hf.sqF v hv).2.1
  have hF0 := hf.F0
  set a := α.re * α.re with ha
  set b := -(z * h * (α.im * α.im)) with hb
  have e : nm α = a + b := by rw [nm, ha, hb]; ring
  have sa : a ≠ 0 → SqAt v a := fun h => sqAt_sq v (left_ne_zero_of_mul h)
  have sb : b ≠ 0 → SqAt v b := fun h => by
    rw [hb, ← neg_mul, ← nm_rt]
    exact (hf.sqAt_rt hv).mul v (sqAt_sq v (left_ne_zero_of_mul (right_ne_zero_of_mul (neg_ne_zero.1 h))))
  have heq : v.valuation K a = v.valuation K b := by
    rcases lt_trichotomy (v.valuation K a) (v.valuation K b) with hl | hl | hl
    · have hb0 : b ≠ 0 := (Valuation.ne_zero_iff _).1 (ne_zero_of_lt hl)
      exact absurd (by rw [e, add_comm]; exact sqAt_add_of_lt (sb hb0) hl) hns
    · exact hl
    · have ha0 : a ≠ 0 := (Valuation.ne_zero_iff _).1 (ne_zero_of_lt hl)
      exact absurd (e ▸ sqAt_add_of_lt (sa ha0) hl) hns
  have ha0 : a ≠ 0 := by
    intro h0
    have : b = 0 := (Valuation.zero_iff _).1 (by rw [← heq, h0, map_zero])
    exact hα.1 (by rw [e, h0, this, add_zero])
  have hb0 : b ≠ 0 := (Valuation.ne_zero_iff _).1 (heq ▸ val_ne_zero v ha0)
  have hre : α.re ≠ 0 := left_ne_zero_of_mul ha0
  have him : α.im ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul (neg_ne_zero.1 hb0))
  have oab : ord v a = ord v b := by rw [ord, ord, heq]
  rw [ha, hb, ord_neg, ord_mul v hre hre, ord_mul v hF0 (mul_ne_zero him him),
    ord_mul v him him, hF] at oab
  have e1 : ord v (nm α) = ord v α.re + ord v α.re := by
    rcases exists_unit_part h2 hα.1 ht with ⟨-, e⟩ | ⟨-, -, e⟩ <;> omega
  rw [ShallowTr, trq_sq_sub_four hα.1]
  set w := 4 * α.re * α.im / nm α with hw
  have h4 : (4 : K) ≠ 0 := four_ne
  have hw0 : w ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero h4 hre) him) hα.1
  have hwo : ord v w = 0 := by
    rw [hw, ord_div v (mul_ne_zero (mul_ne_zero h4 hre) him) hα.1,
      ord_mul v (mul_ne_zero h4 hre) him, ord_mul v h4 hre, show (4 : K) = 2 * 2 by norm_num,
      ord_mul v (KernelCore.two_ne_zero' K) (KernelCore.two_ne_zero' K), ord_two h2]; omega
  have hww := mul_ne_zero hw0 hw0
  rw [← sqAt_iff_unitSq v (mul_ne_zero hF0 hww)
    (by rw [ord_mul v hF0 hww, ord_mul v hw0 hw0, hwo, hF]; rfl), sqAt_mul_sq v hw0]
  exact (hf.sqF v hv).sqAt v

/-- The core of **Lemma 5**: the norm of a good element in a fresh class is a nonsquare at
some place of `Q`. -/
theorem Fam.exists_nonsq {α : QF (z * h)} (hα : Good S α) (h1 : ¬ IsSquare (nm α))
    (h2 : ¬ IsSquare (nm (α * tau z h c))) (h3 : ¬ IsSquare (nm (α * rt (z * h))))
    (h4 : ¬ IsSquare (nm (α * (tau z h c * rt (z * h))))) :
    ∃ v ∈ Q, ¬ SqAt v (nm α) := by
  by_contra! hQ
  have hpar : ∀ q ∉ T, Odd (ord q (nm α)) → Odd (ord q (z * h)) := by
    intro q hq ho
    by_contra he
    have ht := hα.2 q fun hs => hq (hf.sub hs)
    rw [Int.not_odd_iff_even] at he
    obtain ⟨i, hi⟩ := ho; obtain ⟨j, hj⟩ := he
    rcases exists_unit_part (hf.odd q hq) hα.1 ht with ⟨-, e⟩ | ⟨-, -, e⟩ <;> omega
  have hτ := hf.good.1
  have hr : nm (rt (z * h)) ≠ 0 := by rw [nm_rt]; exact neg_ne_zero.2 hf.F0
  rcases hf.clean _ hα.1 hpar hQ with hp | hp | hp | hp
  · have := hf.isSquare_of α 1 hα.1 (by simp) (by rwa [nm_one])
      (fun v hv => by rw [nm_one, mul_one]; exact hQ v hv)
    rw [mul_one] at this; exact h1 this
  · refine h4 (hf.isSquare_of α _ hα.1 (by rw [nm_mul]; exact mul_ne_zero hτ hr) (fun q hq => ?_)
      (fun v hv => ?_))
    · obtain ⟨i, hi⟩ := hp q hq
      rw [nm_mul, nm_tau hf.eq, nm_rt, ord_mul q (mul_ne_zero hf.h0 hf.A0) (neg_ne_zero.2 hf.F0),
        ord_mul q hf.h0 hf.A0, ord_neg, ord_mul q hf.z0 hf.h0, hf.suppA q hq]
      exact ⟨i - ord q h, by omega⟩
    · rw [nm_mul, ← mul_assoc]
      exact ((hQ v hv).mul v (hf.sqAt_tau hv)).mul v (hf.sqAt_rt hv)
  · refine h2 (hf.isSquare_of α _ hα.1 hτ (fun q hq => ?_)
      (fun v hv => (hQ v hv).mul v (hf.sqAt_tau hv)))
    rw [nm_tau hf.eq, ord_mul q hf.h0 hf.A0, hf.suppA q hq, add_zero]; exact hp q hq
  · refine h3 (hf.isSquare_of α _ hα.1 hr (fun q hq => ?_)
      (fun v hv => (hQ v hv).mul v (hf.sqAt_rt hv)))
    rw [nm_rt, ord_neg]; exact hp q hq

end SquareClasses
