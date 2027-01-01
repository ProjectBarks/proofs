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

public import FunctionFieldKernel.ClassField.Idl
public import FunctionFieldKernel.Embed.Global
public import FunctionFieldKernel.Defs.Two

/-! Local powers at a place, read on global elements. -/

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

namespace Inputs.Quadratic

open ClassField
open KernelCore.Embed (IsNorm Rep nrms mem_nrms isNorm_sq isNorm_of_isSquare isNorm_neg_self)

noncomputable section

open Polynomial (C X)

/-! ### Groups of powers -/

section Grp
variable {G : Type} [CommGroup G]

/-- The `n`-th powers. -/
def pws (n : ℕ) (G : Type) [CommGroup G] : Subgroup G := (powMonoidHom n : G →* G).range

theorem pow_mem_pws (n : ℕ) (g : G) : g ^ n ∈ pws n G := ⟨g, rfl⟩

theorem mul_self_mem_pws (g : G) : g * g ∈ pws 2 G := ⟨g, sq g⟩

theorem mem_sup_iff' {A B : Subgroup G} {x : G} : x ∈ A ⊔ B ↔ ∃ a ∈ A, x / a ∈ B := by
  rw [Subgroup.mem_sup]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨a, ha, by rwa [← h, mul_div_cancel_left]⟩,
    fun ⟨a, ha, h⟩ => ⟨a, ha, _, h, mul_div_cancel a x⟩⟩

/-- In a group where `S` contains the squares, membership is unchanged by inverting. -/
theorem mul_mem_iff_div_mem {S : Subgroup G} (hS : pws 2 G ≤ S) (x y : G) :
    x * y ∈ S ↔ x / y ∈ S := by
  rw [div_eq_mul_inv]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · convert mul_mem h (inv_mem (hS (mul_self_mem_pws y))) using 1; group
  · convert mul_mem h (hS (mul_self_mem_pws y)) using 1; group

theorem mem_iff_of_mul_mem' {S : Subgroup G} {x y : G} (h : x * y ∈ S) : x ∈ S ↔ y ∈ S :=
  ⟨fun hx => (S.mul_mem_cancel_left hx).1 h, fun hy => (S.mul_mem_cancel_right hy).1 h⟩

/-- `S` has index at most two in `A`. -/
def Idx2 (S A : Subgroup G) : Prop := ∀ x ∈ A, ∀ y ∈ A, x ∉ S → y ∉ S → x * y ∈ S

theorem Idx2.or {S A : Subgroup G} (h : Idx2 S A) {x y : G} (hx : x ∈ A) (hy : y ∈ A) :
    x ∈ S ∨ y ∈ S ∨ x * y ∈ S := by
  by_cases h1 : x ∈ S
  · exact Or.inl h1
  by_cases h2 : y ∈ S
  · exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr (h x hx y hy h1 h2))

end Grp

theorem mem_pws_two {K : Type} [Field K] {x : Kˣ} : x ∈ pws 2 Kˣ ↔ IsSquare (x : K) :=
  ⟨fun ⟨y, hy⟩ => ⟨y, by rw [← hy, ← sq]; rfl⟩, fun ⟨y, hy⟩ =>
    ⟨Units.mk0 y (left_ne_zero_of_mul (hy ▸ x.ne_zero)), Units.ext (by simp [hy, sq])⟩⟩

variable {F K : Type} [Field F] [Field K] [_root_.Algebra F K]
attribute [local instance] algC

/-! ### Congruences at one place -/

theorem mem_cong1 {v : Pl F K} {e : ℕ} {x : Kˣ} :
    x ∈ cong {v} e ↔ Deep v (max e 1 : ℕ) ((x : K) - 1) := by simp [mem_cong]

theorem mem_cong11 {v : Pl F K} {x : Kˣ} : x ∈ cong {v} 1 ↔ Deep v 1 ((x : K) - 1) := by
  simp [mem_cong]

theorem ord_of_cong {v : Pl F K} {e : ℕ} {x : Kˣ} (h : x ∈ cong {v} e) : v.ord x = 0 :=
  ord_of_mem_cong h (Finset.mem_singleton_self v)

theorem ord_of_div_cong {v : Pl F K} {e : ℕ} {x y : Kˣ} (h : x / y ∈ cong {v} e) :
    v.ord x = v.ord y := by
  have := ord_of_cong h
  rwa [ord_divU, sub_eq_zero] at this

theorem div_cong {v : Pl F K} {e : ℕ} {x y : Kˣ}
    (h : Deep v (v.ord y + (max e 1 : ℕ)) ((x : K) - y)) : x / y ∈ cong {v} e :=
  div_mem_cong fun w hw => by rwa [Finset.mem_singleton.1 hw]

theorem div_cong1 {v : Pl F K} {x y : Kˣ} (h : Deep v (v.ord y + 1) ((x : K) - y)) :
    x / y ∈ cong {v} 1 := div_cong (by simpa using h)

theorem deep_of_div_cong {v : Pl F K} {e : ℕ} {x y : Kˣ} (h : x / y ∈ cong {v} e) :
    Deep v (v.ord y + (max e 1 : ℕ)) ((x : K) - y) := by
  have := (mem_cong1.1 h).mul (deep_ord (v := v) (y : K))
  rw [Units.val_div_eq_div_val, sub_mul, div_mul_cancel₀ _ y.ne_zero, one_mul] at this
  exact this.mono (by omega)

theorem ord_powU (v : Pl F K) (x : Kˣ) (n : ℕ) : v.ord ((x ^ n : Kˣ) : K) = n * v.ord x := by
  rw [Units.val_pow_eq_pow_val, v.ord_pow]

theorem ord_invU (v : Pl F K) (x : Kˣ) : v.ord ((x⁻¹ : Kˣ) : K) = -v.ord x := by
  rw [Units.val_inv_eq_inv_val, v.ord_inv]

theorem ord_oneU (v : Pl F K) : v.ord ((1 : Kˣ) : K) = 0 := v.ord_one

theorem ord_negU (v : Pl F K) (x : Kˣ) : v.ord ((-x : Kˣ) : K) = v.ord x := by
  rw [Units.val_neg, v.ord_neg]

theorem deep_of_ord0 {v : Pl F K} {x : K} (h : v.ord x = 0) : Deep v 0 x := deep_of_le_ord h.ge

theorem not_deep1 {v : Pl F K} {x : Kˣ} (h : v.ord x = 0) : ¬ Deep v 1 x := fun h' => by
  have := h'.le x.ne_zero; omega

theorem ord_nat (v : Pl F K) (n : ℕ) : v.ord (n : K) = 0 := by
  simpa using v.ord_algebraMap (n : F)

theorem ord_ofNat (v : Pl F K) (n : ℕ) [n.AtLeastTwo] : v.ord (OfNat.ofNat n : K) = 0 :=
  ord_nat v n

theorem dswap {v : Pl F K} {a : ℤ} {x y : K} (h : Deep v a (x - y)) : Deep v a (y - x) := by
  simpa using h.neg

/-! ### Local powers -/

/-- Elements that are `n`-th powers modulo the principal units at `v`. -/
def lpow (n : ℕ) (v : Pl F K) : Subgroup Kˣ := pws n Kˣ ⊔ cong {v} 1

/-- Local squares at `v`. -/
abbrev lsq (v : Pl F K) : Subgroup Kˣ := lpow 2 v

variable {v : Pl F K} {n : ℕ}

theorem mem_lpow {x : Kˣ} : x ∈ lpow n v ↔ ∃ r : Kˣ, x / r ^ n ∈ cong {v} 1 :=
  ⟨fun h => let ⟨_, ⟨r, rfl⟩, h⟩ := mem_sup_iff'.1 h; ⟨r, h⟩,
    fun ⟨r, h⟩ => mem_sup_iff'.2 ⟨_, ⟨r, rfl⟩, h⟩⟩

theorem pws_le_lpow : pws n Kˣ ≤ lpow n v := le_sup_left

theorem cong_le_lpow {e : ℕ} : cong {v} e ≤ lpow n v := fun _ h =>
  Subgroup.mem_sup_right (mem_cong11.2 ((mem_cong1.1 h).mono
    (by exact_mod_cast le_max_right e 1)))

theorem lpow_iff_of_div {e : ℕ} {x y : Kˣ} (h : x / y ∈ cong {v} e) :
    x ∈ lpow n v ↔ y ∈ lpow n v := by
  have := cong_le_lpow (n := n) h
  exact ⟨fun hx => by simpa using div_mem hx this, fun hy => by simpa using mul_mem this hy⟩

theorem mem_iff_of_div' {G : Type} [CommGroup G] {S : Subgroup G} {x y : G} (h : x / y ∈ S) :
    x ∈ S ↔ y ∈ S :=
  ⟨fun hx => by simpa using div_mem hx h, fun hy => by simpa using mul_mem h hy⟩

theorem dvd_ord_of_lpow {x : Kˣ} (h : x ∈ lpow n v) : (n : ℤ) ∣ v.ord x := by
  obtain ⟨r, hr⟩ := mem_lpow.1 h
  exact ⟨v.ord r, by rw [ord_of_div_cong hr, ord_powU]⟩

theorem lpow_of_deep {x r : Kˣ} (h : Deep v (v.ord x + 1) ((r : K) ^ n - x)) : x ∈ lpow n v := by
  refine mem_lpow.2 ⟨r, div_cong1 ?_⟩
  rw [Units.val_pow_eq_pow_val, (ord_eq_of_deep_sub x.ne_zero h).2]
  exact dswap h

theorem lpow_of_deep0 (hn : 0 < n) {x : Kˣ} {r : K} (hx : v.ord x = 0)
    (h : Deep v 1 (r ^ n - x)) : x ∈ lpow n v := by
  have h' : Deep v (v.ord x + 1) (r ^ n - x) := by rwa [hx, zero_add]
  have h0 := (ord_eq_of_deep_sub x.ne_zero h').1
  exact lpow_of_deep (r := Units.mk0 r fun hr => h0 (by rw [hr, zero_pow hn.ne'])) h'

theorem deep_of_lpow0 {x : Kˣ} (hx : v.ord x = 0) (h : x ∈ lpow n v) :
    ∃ r : K, Deep v 1 (r ^ n - x) := by
  obtain ⟨r, hr⟩ := mem_lpow.1 h
  have := deep_of_div_cong hr
  rw [← ord_of_div_cong hr, hx, Units.val_pow_eq_pow_val] at this
  exact ⟨r, dswap (by simpa using this)⟩

/-! ### Roots in the completion -/

theorem deepP_X_pow {E : Type} [Field E] [_root_.Algebra F E] (P : Pl F E) (n : ℕ) :
    Nw.DeepP P.valuation 0 (X ^ n) := fun i => by
  rw [Polynomial.coeff_X_pow]
  split_ifs
  · exact Nw.Deep.one
  · exact Nw.Deep.zero _

/-- A principal unit of the completion is an `n`-th power. -/
theorem cC_le_pws (hn : 0 < n) (hn0 : (n : K) ≠ 0) {e : ℕ} : cC v e ≤ pws n v.Completionˣ := by
  intro a ha
  have ha1 : Deep (cp v) 1 ((a : v.Completion) - 1) :=
    (mem_cC.1 ha).mono (by exact_mod_cast le_max_right e 1)
  have hA : Deep (cp v) 0 (a : v.Completion) := deep_of_ord0 (ord_of_cong ha)
  have hder : ((X ^ n - C (a : v.Completion) : Polynomial v.Completion)).derivative.eval 1 =
      algebraMap K _ (n : K) := by simp [Polynomial.derivative_X_pow]
  obtain ⟨x, hx, -⟩ := newtonC v (f := X ^ n - C (a : v.Completion)) (x₀ := 1)
    ((deepP_X_pow _ n).sub (Nw.DeepP.C hA)) (deep_one' _) (d := 0) (e := 1) le_rfl one_pos
    (by rw [hder, (cp v).valuation_eq_exp_neg_ord ((map_ne_zero _).2 hn0), ord_C, ord_nat])
    (by simpa using ha1.neg)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact a.ne_zero (by rw [← hx, zero_pow hn.ne'])
  exact ⟨Units.mk0 x hx0, Units.ext hx⟩

theorem lpow_C (hn : 0 < n) (hn0 : (n : K) ≠ 0) : lpow n (cp v) = pws n v.Completionˣ :=
  sup_eq_left.2 (cC_le_pws hn hn0)

theorem toC_mem_lpow {x : Kˣ} : toC v x ∈ lpow n (cp v) ↔ x ∈ lpow n v := by
  rw [mem_lpow, mem_lpow]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨s, hs⟩ := exists_near_mul v r 1
    refine ⟨s, toC_mem_cC.1 ?_⟩
    rw [map_div, map_pow, ← div_mul_div_cancel (toC v x) (r ^ n), ← div_pow]
    exact mul_mem hr (pow_mem hs n)
  · rintro ⟨r, hr⟩
    exact ⟨toC v r, by rw [← map_pow, ← map_div]; exact toC_mem_cC.2 hr⟩

theorem toC_mem_pws (hn : 0 < n) (hn0 : (n : K) ≠ 0) {x : Kˣ} :
    toC v x ∈ pws n v.Completionˣ ↔ x ∈ lpow n v := by rw [← lpow_C hn hn0, toC_mem_lpow]

theorem two_cast_ne [NeZero (2 : K)] : ((2 : ℕ) : K) ≠ 0 := by exact_mod_cast NeZero.ne (2 : K)

theorem isSquare_C [NeZero (2 : K)] (x : Kˣ) :
    IsSquare (algebraMap K v.Completion x) ↔ x ∈ lsq v := by
  rw [← coe_toC, ← mem_pws_two, toC_mem_pws two_pos two_cast_ne]

/-! ### Residues -/

theorem res_pow {x : K} (hx : Deep v 0 x) (m : ℕ) : Deep v 0 (x ^ m) ∧ res v (x ^ m) = res v x ^ m := by
  refine ⟨by simpa using hx.pow m, ?_⟩
  rw [res_eq hx, ← map_pow, ← res_coe]; rfl

theorem res_ne {x : Kˣ} (hx : v.ord x = 0) : res v x ≠ 0 :=
  (res_ne_zero (deep_of_ord0 hx)).2 (not_deep1 hx)

theorem lpow_iff_res (hn : 0 < n) {x : Kˣ} (hx : v.ord x = 0) :
    x ∈ lpow n v ↔ ∃ c : v.ResidueField, c ^ n = res v x := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := deep_of_lpow0 hx h
    have h1 := ord_eq_of_deep_sub x.ne_zero (by rwa [hx, zero_add])
    rw [v.ord_pow, hx] at h1
    have hr0 : Deep v 0 r := deep_of_ord0
      ((mul_eq_zero.1 h1.2).resolve_left (by exact_mod_cast hn.ne'))
    exact ⟨res v r, by rw [← (res_pow hr0 n).2]; exact (res_eq_iff (res_pow hr0 n).1
      (deep_of_ord0 hx)).2 hr⟩
  · rintro ⟨c, hc⟩
    obtain ⟨r, hr, rfl⟩ := exists_res v c
    exact lpow_of_deep0 hn hx ((res_eq_iff (res_pow hr n).1 (deep_of_ord0 hx)).1
      (by rw [(res_pow hr n).2, hc]))

/-! ### Elements of even order -/

/-- Elements of even order at `v`. -/
def evn (v : Pl F K) : Subgroup Kˣ where
  carrier := {x | Even (v.ord x)}
  one_mem' := by simp [ord_oneU]
  mul_mem' {x y} hx hy := by
    change Even (v.ord ((x * y : Kˣ) : K)); rw [ord_mulU]; exact Even.add hx hy
  inv_mem' {x} hx := by
    change Even (v.ord ((x⁻¹ : Kˣ) : K)); rw [ord_invU]; exact Even.neg hx

theorem mem_evn {x : Kˣ} : x ∈ evn v ↔ Even (v.ord x) := Iff.rfl

theorem mem_evn0 {x : Kˣ} (h : v.ord x = 0) : x ∈ evn v := by rw [mem_evn, h]; exact ⟨0, rfl⟩

theorem lsq_le_evn : lsq v ≤ evn v := fun _ h =>
  even_iff_two_dvd.2 (by exact_mod_cast dvd_ord_of_lpow h)

theorem idx2_evn : Idx2 (evn v) ⊤ := fun x _ y _ hx hy => by
  rw [mem_evn] at hx hy ⊢
  rw [ord_mulU]
  exact (Int.not_even_iff_odd.1 hx).add_odd (Int.not_even_iff_odd.1 hy)

/-- An element of even order differs from a unit by a square. -/
theorem exists_unit_of_evn {x : Kˣ} (h : x ∈ evn v) : ∃ r : Kˣ, v.ord ((x / r ^ 2 : Kˣ) : K) = 0 := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨r, hr⟩ := exists_ord_C v m
  exact ⟨r, by rw [ord_divU, ord_powU, hr, hm]; push_cast; ring⟩

theorem div_sq_mem_iff {S : Subgroup Kˣ} (hS : pws 2 Kˣ ≤ S) (x r : Kˣ) :
    x / r ^ 2 ∈ S ↔ x ∈ S := by rw [div_eq_mul_inv]; exact S.mul_mem_cancel_right (inv_mem (hS (pow_mem_pws 2 r)))

/-! ### Squares in finite fields -/

theorem isSquare_mul_fin {E : Type} [Field E] [Finite E] {a b : E} (ha : ¬ IsSquare a)
    (hb : ¬ IsSquare b) : IsSquare (a * b) := by
  classical
  have := Fintype.ofFinite E
  have ha' := quadraticChar_neg_one_iff_not_isSquare.2 ha
  have hb' := quadraticChar_neg_one_iff_not_isSquare.2 hb
  have h0 : a * b ≠ 0 := mul_ne_zero (KernelCore.Embed.ne_zero_of_not_isSquare ha)
    (KernelCore.Embed.ne_zero_of_not_isSquare hb)
  exact (quadraticChar_one_iff_isSquare h0).1 (by rw [map_mul, ha', hb']; rfl)

theorem lsq_iff_res {x : Kˣ} (hx : v.ord x = 0) : x ∈ lsq v ↔ IsSquare (res v x) := by
  rw [lsq, lpow_iff_res two_pos hx]
  exact ⟨fun ⟨c, h⟩ => ⟨c, by rw [← h, sq]⟩, fun ⟨c, h⟩ => ⟨c, by rw [h, sq]⟩⟩

theorem ringChar_res [NeZero (2 : K)] : ringChar v.ResidueField ≠ 2 := fun h => by
  have h2 : (2 : v.ResidueField) = 0 := by
    exact_mod_cast (ringChar.spec v.ResidueField 2).2 (h ▸ dvd_rfl)
  have hd : Deep v 0 (2 : K) := deep_of_ord0 (ord_ofNat v 2)
  have : res v 2 = 0 := by rw [res_eq hd, ← h2, ← map_ofNat (IsLocalRing.residue _) 2]; rfl
  have := ((not_not.1 ((res_ne_zero hd).not.1 (not_not.2 this)))).le (NeZero.ne 2)
  rw [ord_ofNat] at this; omega

variable [FF F K] [Finite F]

theorem lsq_mul_of_unit {x y : Kˣ} (hx : v.ord x = 0) (hy : v.ord y = 0) (hx' : x ∉ lsq v)
    (hy' : y ∉ lsq v) : x * y ∈ lsq v := by
  have := finite_res v
  rw [lsq_iff_res hx] at hx'
  rw [lsq_iff_res hy] at hy'
  rw [lsq_iff_res (by rw [ord_mulU, hx, hy, add_zero]), Units.val_mul,
    res_mul (deep_of_ord0 hx) (deep_of_ord0 hy)]
  exact isSquare_mul_fin hx' hy'

theorem idx2_lsq : Idx2 (lsq v) (evn v) := fun x hx y hy hx' hy' => by
  obtain ⟨r, hr⟩ := exists_unit_of_evn hx
  obtain ⟨s, hs⟩ := exists_unit_of_evn hy
  rw [← div_sq_mem_iff pws_le_lpow _ r] at hx'
  rw [← div_sq_mem_iff pws_le_lpow _ s] at hy'
  rw [← div_sq_mem_iff pws_le_lpow _ (r * s), mul_pow, ← div_mul_div_comm]
  exact lsq_mul_of_unit hr hs hx' hy'

theorem exists_nonsq_unit [NeZero (2 : K)] (v : Pl F K) : ∃ x : Kˣ, v.ord x = 0 ∧ x ∉ lsq v := by
  have := finite_res v
  have := Fintype.ofFinite v.ResidueField
  obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare (ringChar_res (v := v))
  obtain ⟨x, hx, rfl⟩ := exists_res v c
  obtain ⟨h0, ho⟩ := ord_zero_of_res hx (KernelCore.Embed.ne_zero_of_not_isSquare hc)
  exact ⟨Units.mk0 x h0, ho, fun h => hc ((lsq_iff_res ho).1 h)⟩

end

end Inputs.Quadratic
