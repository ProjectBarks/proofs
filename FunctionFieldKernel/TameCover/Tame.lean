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

public import FunctionFieldKernel.Local.Basic
public import FunctionFieldKernel.Local.Sqrt

/-!
# Tame Steinberg cocycles on a local field

A Steinberg cocycle `c : Fˣ → Fˣ → ZMod n` on a local field of odd residue characteristic
that vanishes on pairs of units is bimultiplicative and factors through the tame symbol.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace TameCover

open LocalGroup

variable {F : Type} [Field F] [LField F] {n : ℕ}

/-- `x` is a unit of the ring of integers. -/
def IsU (x : Fˣ) : Prop := vl (x : F) = 1

/-- `x` is a square. -/
def IsSq (x : Fˣ) : Prop := ∃ a : Fˣ, a * a = x

/-- The valuation of `x`. -/
abbrev od (x : Fˣ) : ℤ := ord (x : F)

theorem od_mul (x y : Fˣ) : od (x * y) = od x + od y := ord_mul x.ne_zero y.ne_zero
theorem od_inv (x : Fˣ) : od x⁻¹ = -od x := by simp [od, ord_inv]
theorem od_div (x y : Fˣ) : od (x / y) = od x - od y := by
  rw [div_eq_mul_inv, od_mul, od_inv]; ring
theorem od_neg (x : Fˣ) : od (-x) = od x := by simp [od]
theorem od_zpow (x : Fˣ) (k : ℤ) : od (x ^ k) = k * od x := by simp [od, ord_zpow]
theorem od_one : od (1 : Fˣ) = 0 := by simp [od]
theorem od_πu : od (πu : Fˣ) = 1 := ord_π

theorem isU_iff {x : Fˣ} : IsU x ↔ od x = 0 := by
  rw [IsU, vl_eq_one_iff]; simp

theorem IsU.mul {x y : Fˣ} (hx : IsU x) (hy : IsU y) : IsU (x * y) := unit_mul hx hy
theorem IsU.inv {x : Fˣ} (hx : IsU x) : IsU x⁻¹ := by rw [isU_iff, od_inv, isU_iff.1 hx]; rfl
theorem IsU.div {x y : Fˣ} (hx : IsU x) (hy : IsU y) : IsU (x / y) := by
  rw [div_eq_mul_inv]; exact hx.mul hy.inv
theorem isU_one : IsU (1 : Fˣ) := by simp [IsU]

/-- The unit part of `x`. -/
def upart (x : Fˣ) : Fˣ := x / πu ^ od x

theorem isU_upart (x : Fˣ) : IsU (upart x) := by
  rw [isU_iff, upart, od_div, od_zpow, od_πu]; ring

theorem eq_upart (x : Fˣ) : x = πu ^ od x * upart x := by rw [upart, mul_div_cancel]

theorem isSq_iff {x : Fˣ} : IsSq x ↔ ∃ z : F, z ^ 2 = x := by
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, by simp [sq]⟩
  · rintro ⟨z, hz⟩
    have : z ≠ 0 := by rintro rfl; exact x.ne_zero (by simpa using hz.symm)
    exact ⟨Units.mk0 z this, Units.ext (by simpa [sq] using hz)⟩

theorem isSq_of_red (hp : rc F ≠ 2) {x : Fˣ} (hx : IsU x) : IsSq x ↔ IsSquare (red (x : F)) :=
  isSq_iff.trans (exists_sqrt_iff hp hx)

theorem red_ne {x : Fˣ} (hx : IsU x) : red (x : F) ≠ 0 := (unit_iff_red (sm_of_unit hx)).1 hx

theorem isSq_mul_of_not (hp : rc F ≠ 2) {x y : Fˣ} (hx : IsU x) (hy : IsU y) (h1 : ¬ IsSq x)
    (h2 : ¬ IsSq y) : IsSq (x * y) := by
  classical
  rw [isSq_of_red hp hx, ← quadraticChar_neg_one_iff_not_isSquare] at h1
  rw [isSq_of_red hp hy, ← quadraticChar_neg_one_iff_not_isSquare] at h2
  rw [isSq_of_red hp (hx.mul hy), ← quadraticChar_one_iff_isSquare (red_ne (hx.mul hy)),
    Units.val_mul, red_mul (sm_of_unit hx) (sm_of_unit hy), map_mul, h1, h2]; rfl

/-- In a finite field of odd characteristic two nonsquares add up to one. -/
theorem exists_nonsq_pair {R : Type} [Field R] [Fintype R] (hR : ringChar R ≠ 2) :
    ∃ x : R, ¬ IsSquare x ∧ ¬ IsSquare (1 - x) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨g, hg⟩ := FiniteField.exists_nonsquare hR
  have hg0 : g ≠ 0 := fun h => hg (h ▸ IsSquare.zero)
  let N : Finset R := Finset.univ.filter fun x => ¬ IsSquare x
  let Q : Finset R := Finset.univ.filter fun x => IsSquare x ∧ x ≠ 0
  have h1 : Q.card ≤ N.card := by
    refine Finset.card_le_card_of_injOn (g * ·) (fun x hx => ?_) (mul_right_injective₀ hg0).injOn
    obtain ⟨⟨r, rfl⟩, hr⟩ := (Finset.mem_filter.1 hx).2
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun ⟨z, hz⟩ => hg ⟨z / r, ?_⟩⟩
    field_simp; linear_combination hz
  have h2 : N.card ≤ (Q.erase 1).card := by
    refine Finset.card_le_card_of_injOn (1 - ·) (fun x hx => ?_) (sub_right_injective).injOn
    have hx' : ¬ IsSquare x := (Finset.mem_filter.1 hx).2
    have hx0 : x ≠ 0 := fun h => hx' (h ▸ IsSquare.zero)
    have hx1 : x ≠ 1 := fun h => hx' (h ▸ IsSquare.one)
    exact Finset.mem_erase.2 ⟨by simpa using hx0,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hcon x hx', sub_ne_zero.2 hx1.symm⟩⟩
  have h3 : (Q.erase 1).card < Q.card :=
    Finset.card_erase_lt_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, IsSquare.one, one_ne_zero⟩)
  omega

theorem exists_nonsq_units (hp : rc F ≠ 2) :
    ∃ x y : Fˣ, IsU x ∧ IsU y ∧ ¬ IsSq x ∧ ¬ IsSq y ∧ (y : F) = 1 - x := by
  obtain ⟨r, hr, hr'⟩ := exists_nonsq_pair (R := Res F) hp
  have hx : vl (lift r) = 1 := (unit_iff_red (sm_lift r)).2 (by
    rw [red_lift]; exact fun h => hr (h ▸ IsSquare.zero))
  have hred : red (1 - lift r) = 1 - r := by rw [red_sub Sm.one (sm_lift r), red_one, red_lift]
  have hy : vl (1 - lift r) = 1 := (unit_iff_red (Sm.one.sub (sm_lift r))).2 (by
    rw [hred]; exact fun h => hr' (h ▸ IsSquare.zero))
  refine ⟨Units.mk0 _ (ne_zero_of_unit hx), Units.mk0 _ (ne_zero_of_unit hy), hx, hy, ?_, ?_, rfl⟩
  · rwa [isSq_iff, Units.val_mk0, exists_sqrt_iff hp hx, red_lift]
  · rwa [isSq_iff, Units.val_mk0, exists_sqrt_iff hp hy, hred]

/-- The relations satisfied by the cocycle of a central extension split over `SL₂(O)`. -/
structure Tame (c : Fˣ → Fˣ → ZMod n) : Prop where
  coc : ∀ s t u, c s t + c (s * t) u = c t u + c s (t * u)
  one_left : ∀ t, c 1 t = 0
  one_right : ∀ t, c t 1 = 0
  sq : ∀ t a, c t (a * a) = c t a - c a t
  neg : ∀ d r, c d (-(d * r)) = c d r
  st : ∀ d f : Fˣ, (f : F) = 1 - d → ∀ t, c d (f * t) = c d t
  unit : ∀ s t, IsU s → IsU t → c s t = 0

/-- The defect of multiplicativity. -/
def dft (c : Fˣ → Fˣ → ZMod n) (s t u : Fˣ) : ZMod n := c s (t * u) - c s t - c s u

namespace Tame

variable {c : Fˣ → Fˣ → ZMod n} (T : Tame c)
include T

theorem beta_mul (s t a : Fˣ) :
    c (s * t) a - c a (s * t) = (c s a - c a s) + (c t a - c a t) := by
  have h1 := T.coc s t a
  have h2 := T.coc s a t
  have h3 := T.coc a s t
  rw [mul_comm t a] at h1
  rw [mul_comm a s] at h3
  linear_combination h1 - h2 + h3

theorem right_sq (s t a : Fˣ) : c s (t * (a * a)) = c s t + (c s a - c a s) := by
  have := T.coc s t (a * a)
  rw [T.sq, T.sq] at this
  linear_combination -this + T.beta_mul s t a

theorem dft_left (s t u : Fˣ) : dft c s t u = c (s * t) u - c s u - c t u := by
  unfold dft; linear_combination -T.coc s t u

theorem dft_comm (s t u : Fˣ) : dft c s t u = dft c s u t := by
  unfold dft; rw [mul_comm]; ring

theorem dft_swap (s t u : Fˣ) : dft c s t u = dft c t s u := by
  rw [T.dft_left, T.dft_left, mul_comm]; ring

theorem dft_sq_right (s t u a : Fˣ) : dft c s t (u * (a * a)) = dft c s t u := by
  unfold dft; rw [← mul_assoc, T.right_sq, T.right_sq]; ring

theorem dft_sq_mid (s t u a : Fˣ) : dft c s (t * (a * a)) u = dft c s t u := by
  rw [T.dft_comm, T.dft_sq_right, T.dft_comm]

theorem dft_one (s t : Fˣ) : dft c s t 1 = 0 := by simp [dft, T.one_right]

theorem dft_of_isSq (s t : Fˣ) {u : Fˣ} (h : IsSq u) : dft c s t u = 0 := by
  obtain ⟨a, rfl⟩ := h
  have := T.dft_sq_right s t 1 a
  rwa [one_mul, T.dft_one] at this

theorem dft_congr (s t : Fˣ) {u v : Fˣ} (h : IsSq (u * v)) : dft c s t u = dft c s t v := by
  obtain ⟨a, ha⟩ := h
  rw [← T.dft_sq_right s t u v, ← T.dft_sq_right s t v a, ha, ← mul_assoc, mul_comm (u * v)]

theorem dft_neg (s t : Fˣ) : dft c s t (-s) = 0 := by
  have := T.neg s 1
  rw [mul_one, T.one_right] at this
  unfold dft; rw [mul_comm, neg_mul, T.neg, this]; ring

theorem dft_st {d f : Fˣ} (hf : (f : F) = 1 - d) (t : Fˣ) : dft c d t f = 0 := by
  have := T.st d f hf 1
  rw [mul_one, T.one_right] at this
  unfold dft; rw [mul_comm, T.st d f hf, this]; ring

/-- Two unit arguments. -/
theorem dft_uu (hp : rc F ≠ 2) (s : Fˣ) {v w : Fˣ} (hv : IsU v) (hw : IsU w) :
    dft c s v w = 0 := by
  by_cases h1 : IsSq v
  · rw [T.dft_comm]; exact T.dft_of_isSq _ _ h1
  by_cases h2 : IsSq w
  · exact T.dft_of_isSq _ _ h2
  obtain ⟨x, y, hx, hy, hx', hy', e⟩ := exists_nonsq_units hp
  rw [T.dft_congr s v (isSq_mul_of_not hp hw hy h2 hy'), T.dft_comm,
    T.dft_congr s y (isSq_mul_of_not hp hv hx h1 hx'), T.dft_comm, T.dft_swap]
  exact T.dft_st e s

theorem dft_even (hp : rc F ≠ 2) (s : Fˣ) {v w : Fˣ} (hv : Even (od v)) (hw : Even (od w)) :
    dft c s v w = 0 := by
  have key : ∀ x : Fˣ, Even (od x) → ∃ a, x = upart x * (a * a) := fun x ⟨k, hk⟩ =>
    ⟨πu ^ k, by rw [mul_comm, ← zpow_add, ← hk]; exact eq_upart x⟩
  obtain ⟨a, ha⟩ := key v hv
  obtain ⟨b, hb⟩ := key w hw
  rw [ha, hb, T.dft_sq_mid, T.dft_sq_right]
  exact T.dft_uu hp s (isU_upart v) (isU_upart w)

theorem dft_shift (s t w : Fˣ) : dft c s t (-s * w) = dft c s t w := by
  unfold dft
  rw [show t * (-s * w) = -(s * (t * w)) by rw [← neg_mul, mul_left_comm], neg_mul, T.neg, T.neg]

omit T in
theorem neg_mul_neg_mul (s t : Fˣ) : -s * (-s * t) = t * (s * s) := by
  rw [← mul_assoc, neg_mul_neg, mul_comm]

omit T in
theorem even_neg_mul {s t : Fˣ} (hs : ¬ Even (od s)) (ht : ¬ Even (od t)) :
    Even (od (-s * t)) := by
  rw [od_mul, od_neg]
  exact (Int.not_even_iff_odd.1 hs).add_odd (Int.not_even_iff_odd.1 ht)

/-- One argument of even valuation. -/
theorem dft_e (hp : rc F ≠ 2) (s t : Fˣ) {w : Fˣ} (hw : Even (od w)) : dft c s t w = 0 := by
  by_cases hs : Even (od s)
  · rw [T.dft_swap]; exact T.dft_even hp t hs hw
  by_cases ht : Even (od t)
  · exact T.dft_even hp s ht hw
  rw [T.dft_comm, ← T.dft_sq_right s w t s, ← neg_mul_neg_mul, T.dft_shift, T.dft_comm]
  exact T.dft_even hp s (even_neg_mul hs ht) hw

theorem dft_eq_zero (hp : rc F ≠ 2) (s t u : Fˣ) : dft c s t u = 0 := by
  by_cases hu : Even (od u)
  · exact T.dft_e hp s t hu
  by_cases hs : Even (od s)
  · rw [T.dft_swap, T.dft_comm]; exact T.dft_e hp t u hs
  rw [← T.dft_sq_right s t u s, ← neg_mul_neg_mul, T.dft_shift]
  exact T.dft_e hp s t (even_neg_mul hs hu)

/-! ### Consequences of bimultiplicativity -/

section Mul

variable (hp : rc F ≠ 2)
include hp

theorem mul_right (s t u : Fˣ) : c s (t * u) = c s t + c s u := by
  have := T.dft_eq_zero hp s t u
  unfold dft at this; linear_combination this

theorem mul_left (s t u : Fˣ) : c (s * t) u = c s u + c t u := by
  have := T.dft_eq_zero hp s t u
  rw [T.dft_left] at this; linear_combination this

/-- `c s` as a homomorphism. -/
def homR (s : Fˣ) : Fˣ →* Multiplicative (ZMod n) where
  toFun t := Multiplicative.ofAdd (c s t)
  map_one' := T.one_right s
  map_mul' := T.mul_right hp s

/-- `c · t` as a homomorphism. -/
def homL (t : Fˣ) : Fˣ →* Multiplicative (ZMod n) where
  toFun s := Multiplicative.ofAdd (c s t)
  map_one' := T.one_left t
  map_mul' s s' := T.mul_left hp s s' t

theorem zpow_right (s t : Fˣ) (k : ℤ) : c s (t ^ k) = k * c s t := by
  have := congrArg Multiplicative.toAdd (map_zpow (T.homR hp s) t k)
  rwa [toAdd_zpow, zsmul_eq_mul] at this

theorem zpow_left (s t : Fˣ) (k : ℤ) : c (s ^ k) t = k * c s t := by
  have := congrArg Multiplicative.toAdd (map_zpow (T.homL hp t) s k)
  rwa [toAdd_zpow, zsmul_eq_mul] at this

theorem pow_right (s t : Fˣ) (k : ℕ) : c s (t ^ k) = k * c s t := by
  rw [← zpow_natCast, T.zpow_right hp, Int.cast_natCast]

theorem pow_left (s t : Fˣ) (k : ℕ) : c (s ^ k) t = k * c s t := by
  rw [← zpow_natCast, T.zpow_left hp, Int.cast_natCast]

theorem inv_right (s t : Fˣ) : c s t⁻¹ = -c s t := by
  rw [← zpow_neg_one, T.zpow_right hp]; simp

theorem inv_left (s t : Fˣ) : c s⁻¹ t = -c s t := by
  rw [← zpow_neg_one, T.zpow_left hp]; simp

theorem neg_self (s : Fˣ) : c s (-s) = 0 := by
  have := T.neg s 1
  rwa [mul_one, T.one_right] at this

theorem skew (s t : Fˣ) : c t s = -c s t := by
  have := T.neg_self hp (s * t)
  rw [← neg_mul, T.mul_left hp, T.mul_right hp, T.mul_right hp, T.neg_self hp,
    ← neg_one_mul, T.mul_right hp t] at this
  have h2 := T.neg_self hp t
  rw [← neg_one_mul, T.mul_right hp] at h2
  linear_combination this - h2

/-- The explicit form of a tame cocycle. -/
theorem formula (s t : Fˣ) :
    c s t = od s * od t * c πu πu + od s * c πu (upart t) - od t * c πu (upart s) := by
  conv_lhs => rw [eq_upart s, eq_upart t]
  rw [T.mul_left hp, T.mul_right hp, T.mul_right hp, T.zpow_left hp, T.zpow_left hp,
    T.zpow_right hp, T.zpow_right hp, T.unit _ _ (isU_upart s) (isU_upart t),
    T.skew hp πu (upart s)]
  ring

theorem unit_left {v : Fˣ} (hv : IsU v) (s : Fˣ) : c v s = -(od s * c πu v) := by
  rw [T.formula hp, isU_iff.1 hv, show upart v = v by rw [upart, isU_iff.1 hv]; simp]; simp

theorem unit_right {v : Fˣ} (hv : IsU v) (s : Fˣ) : c s v = od s * c πu v := by
  rw [T.skew hp, T.unit_left hp hv, neg_neg]

theorem self_eq (s : Fˣ) : c s s = c s (-1) := by
  have := T.neg_self hp s
  rw [← neg_one_mul, T.mul_right hp] at this
  have h2 : c s (-1) + c s (-1) = 0 := by rw [← T.mul_right hp]; simp [T.one_right]
  linear_combination this - h2

theorem eq_zero_of_πu (h : ∀ v, IsU v → c πu v = 0) (s t : Fˣ) : c s t = 0 := by
  rw [T.formula hp, T.self_eq hp, h _ (by simp [IsU]), h _ (isU_upart s), h _ (isU_upart t)]
  simp

theorem st_self {d f : Fˣ} (hf : (f : F) = 1 - d) : c d f = 0 := by
  have := T.st d f hf 1
  rwa [mul_one, T.one_right] at this

theorem prin_aux {d f : Fˣ} (hd : od d = 1) (hf : (f : F) = 1 - d) : c πu f = 0 := by
  have hfU : IsU f := unit_of_sm_sub_one (by
    rw [hf, sub_sub_cancel_left]; exact ((sm_iff d.ne_zero).2 hd.ge).neg)
  have := T.st_self hp hf
  rwa [T.unit_right hp hfU, hd, Int.cast_one, one_mul] at this

/-- Principal units are in the kernel. -/
theorem prin_right {w : Fˣ} (hw : Sm 1 ((w : F) - 1)) (s : Fˣ) : c s w = 0 := by
  have hwU : IsU w := unit_of_sm_sub_one hw
  rw [T.unit_right hp hwU]
  suffices c πu w = 0 by rw [this, mul_zero]
  have hπ : Sm 1 (π F) := by simpa using sm_ord (π F)
  have hπ0 : Sm 0 (1 - π F) := Sm.one.sub (hπ.mono zero_le_one)
  have hπ1 : (1 : F) - π F ≠ 0 := ne_zero_of_unit (unit_of_sm_sub_one (by simpa using hπ.neg))
  let f : Fˣ := Units.mk0 _ hπ1
  have hf : c πu f = 0 := T.prin_aux hp od_πu rfl
  have key : ∀ w : Fˣ, Sm 1 (1 - (w : F)) → ¬ Sm 2 (1 - (w : F)) → c πu w = 0 := fun w h1 h2 =>
    T.prin_aux hp (d := Units.mk0 _ (ne_zero_of_not_sm h2)) (ord_eq_of_sm h1 h2) (by simp)
  by_cases h2 : Sm 2 (1 - (w : F))
  · have e : Sm 2 (1 - ((f * w : Fˣ) : F) - π F) := by
      rw [show 1 - ((f * w : Fˣ) : F) - π F = (1 - w) * (1 - π F) by simp [f]; ring]
      exact h2.mul' hπ0 (by norm_num)
    have h3 : c πu (f * w) = 0 := key _ ((sm_congr (e.mono (by norm_num))).2 hπ) (by
      rw [sm_congr e]; simpa using not_sm_ord_succ (π_ne_zero (F := F)))
    rwa [T.mul_right hp, hf, zero_add] at h3
  · exact key w (sm_symm hw) h2

theorem prin_left {w : Fˣ} (hw : Sm 1 ((w : F) - 1)) (s : Fˣ) : c w s = 0 := by
  rw [T.skew hp, T.prin_right hp hw, neg_zero]

theorem pow_card {v : Fˣ} (hv : IsU v) (s : Fˣ) : ((q F - 1 : ℕ) : ZMod n) * c s v = 0 := by
  rw [← T.pow_right hp]
  refine T.prin_right hp ?_ s
  have h0 : Sm 0 ((v : F) ^ (q F - 1)) := sm_of_unit (unit_pow hv _)
  rw [Units.val_pow_eq_pow_val, ← red_eq_iff h0 Sm.one, red_one]
  have : ∀ k : ℕ, red ((v : F) ^ k) = red (v : F) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, red_mul (sm_of_unit (unit_pow hv _)) (sm_of_unit hv), ih]
  rw [this, ← card_res]
  exact FiniteField.pow_card_sub_one_eq_one _ (red_ne hv)

/-- If `n` is a prime not dividing `|Res F| - 1`, the cocycle vanishes. -/
theorem eq_zero_of_not_dvd (hn : n.Prime) (h : ¬ n ∣ q F - 1) (s t : Fˣ) : c s t = 0 := by
  have := Fact.mk hn
  refine T.eq_zero_of_πu hp (fun v hv => ?_) s t
  exact (mul_eq_zero.1 (T.pow_card hp hv πu)).resolve_left
    (mt (ZMod.natCast_eq_zero_iff _ _).1 h)

end Mul

end Tame

end TameCover

end
