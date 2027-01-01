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

public import FunctionFieldKernel.Quadratic.QE
public import FunctionFieldKernel.ClassField.Inj

/-! Tame symbols read on global elements. -/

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

/-! ### Bimultiplicative maps -/

section Bi
variable {G : Type} [CommGroup G] {q : ℕ}

/-- A skew-symmetric bimultiplicative map to `𝔽_q`. -/
structure BiM (c : G → G → ZMod q) : Prop where
  mr : ∀ x y z, c x (y * z) = c x y + c x z
  skew : ∀ x y, c y x = -c x y

namespace BiM
variable {c : G → G → ZMod q} (C : BiM c)
include C

theorem ml (x y z : G) : c (x * y) z = c x z + c y z := by
  rw [C.skew z, C.mr, C.skew z x, C.skew z y]; ring

theorem one_r (x : G) : c x 1 = 0 := by
  have := C.mr x 1 1; rw [mul_one] at this; linear_combination -this

theorem one_l (x : G) : c 1 x = 0 := by rw [C.skew, C.one_r, neg_zero]

theorem inv_r (x y : G) : c x y⁻¹ = -c x y := by
  have := C.mr x y y⁻¹; rw [mul_inv_cancel, C.one_r] at this; linear_combination -this

theorem div_r (x y z : G) : c x (y / z) = c x y - c x z := by
  rw [div_eq_mul_inv, C.mr, C.inv_r, sub_eq_add_neg]

theorem div_l (x y z : G) : c (x / y) z = c x z - c y z := by
  rw [C.skew z, C.div_r, C.skew z x, C.skew z y]; ring

theorem pow_r (x y : G) (n : ℕ) : c x (y ^ n) = n * c x y := by
  induction n with
  | zero => simp [C.one_r]
  | succ n ih => rw [pow_succ, C.mr, ih]; push_cast; ring

theorem zpow_r (x y : G) (n : ℤ) : c x (y ^ n) = n * c x y := by
  cases n with
  | ofNat n => simpa using C.pow_r x y n
  | negSucc n => rw [zpow_negSucc, C.inv_r, C.pow_r]; push_cast; ring

theorem zpow_l (x y : G) (n : ℤ) : c (x ^ n) y = n * c x y := by
  rw [C.skew y, C.zpow_r, C.skew y x]; ring

theorem pow_self_r (x y : G) : c x (y ^ q) = 0 := by rw [C.pow_r]; simp

theorem pow_self_l (x y : G) : c (x ^ q) y = 0 := by rw [C.skew, C.pow_self_r, neg_zero]

theorem inv_l (x y : G) : c x⁻¹ y = -c x y := by rw [C.skew, C.inv_r, C.skew y x]

theorem congr_r (x : G) {y z : G} (h : c x (y / z) = 0) : c x y = c x z := by
  rwa [C.div_r, sub_eq_zero] at h

end BiM

/-- In a finite cyclic group, if `u` is no `q`-th power then every element is a power of `u`
modulo `q`-th powers. -/
theorem cyc_gen [Finite G] [IsCyclic G] (hq : q.Prime) {u : G} (hu : u ∉ pws q G) (x : G) :
    ∃ j : ℕ, x / u ^ j ∈ pws q G := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hgen : ∀ x : G, ∃ m : ℕ, g ^ m = x := fun x =>
    (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 (hg x))
  obtain ⟨m, rfl⟩ := hgen u
  obtain ⟨l, rfl⟩ := hgen x
  have hm : ¬ (q : ℤ) ∣ m := fun h => by
    obtain ⟨j, rfl⟩ := Int.natCast_dvd_natCast.1 h
    exact hu ⟨g ^ j, by simp [← pow_mul, mul_comm]⟩
  obtain ⟨j, k, hk⟩ := exists_mult hq hm l
  refine ⟨j, g ^ k, ?_⟩
  change (g ^ k) ^ q = _
  rw [← pow_mul, ← zpow_natCast (g ^ k), ← zpow_mul, ← zpow_natCast g l, ← zpow_natCast g,
    div_eq_mul_inv, ← zpow_neg, ← zpow_add]
  congr 1
  push_cast; linarith

theorem cyc_exists_nonpow [Finite G] [IsCyclic G] (hq : q.Prime) (h : q ∣ Nat.card G) :
    ∃ u : G, u ∉ pws q G := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  refine ⟨g, fun ⟨y, hy⟩ => ?_⟩
  obtain ⟨m, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 (hg y))
  have ho : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
  have h1 : g ^ (m * q) = g ^ 1 := by rw [pow_mul, pow_one]; exact hy
  rw [pow_eq_pow_iff_modEq, ho] at h1
  have h2 : m * q ≡ 1 [MOD q] := h1.of_dvd h
  rw [Nat.ModEq, Nat.mul_mod_left, Nat.mod_eq_of_lt hq.one_lt] at h2
  exact zero_ne_one h2

end Bi

variable {F K : Type} [Field F] [Field K] [_root_.Algebra F K]

/-! ### Orders modulo `q` -/

/-- Elements whose order at `v` is divisible by `q`. -/
def odv (q : ℕ) (v : Pl F K) : Subgroup Kˣ where
  carrier := {x | (q : ℤ) ∣ v.ord x}
  one_mem' := by simp [ord_oneU]
  mul_mem' {x y} hx hy := by
    change (q : ℤ) ∣ v.ord ((x * y : Kˣ) : K); rw [ord_mulU]; exact dvd_add hx hy
  inv_mem' {x} hx := by
    change (q : ℤ) ∣ v.ord ((x⁻¹ : Kˣ) : K); rw [ord_invU]; exact dvd_neg.2 hx

variable {q : ℕ} {v : Pl F K}

theorem mem_odv {x : Kˣ} : x ∈ odv q v ↔ (q : ℤ) ∣ v.ord x := Iff.rfl

theorem lpow_le_odv : lpow q v ≤ odv q v := fun _ h => dvd_ord_of_lpow h

theorem odv_of_ord0 {x : Kˣ} (h : v.ord x = 0) : x ∈ odv q v := by rw [mem_odv, h]; simp

theorem exists_unit_of_odv {x : Kˣ} (h : x ∈ odv q v) :
    ∃ r : Kˣ, v.ord ((x / r ^ q : Kˣ) : K) = 0 := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨r, hr⟩ := exists_ord_C v m
  exact ⟨r, by rw [ord_divU, ord_powU, hr, hm, sub_self]⟩

theorem div_pow_mem_iff {G : Type} [CommGroup G] {S : Subgroup G} (hS : pws q G ≤ S) (x r : G) :
    x / r ^ q ∈ S ↔ x ∈ S := by
  rw [div_eq_mul_inv]; exact S.mul_mem_cancel_right (inv_mem (hS (pow_mem_pws q r)))

theorem not_dvd_one (hq : q.Prime) : ¬ (q : ℤ) ∣ 1 := fun h =>
  hq.not_dvd_one (by exact_mod_cast h)

theorem ord_zpowU (x : Kˣ) (n : ℤ) : v.ord ((x ^ n : Kˣ) : K) = n * v.ord x := by
  cases n with
  | ofNat n => simpa using ord_powU v x n
  | negSucc n => rw [zpow_negSucc, ord_invU, ord_powU, Int.negSucc_eq]; push_cast; ring

/-- `x` and `y` pair to zero under every tame symbol at `v`. -/
def Orth (q : ℕ) (v : Pl F K) (x y : Kˣ) : Prop :=
  x ∈ lpow q v ∨ y ∈ lpow q v ∨ (x ∈ odv q v ∧ y ∈ odv q v)

theorem Orth.mul {x y z : Kˣ} (h : Orth q v x y) (h' : Orth q v x z) : Orth q v x (y * z) := by
  rcases h with h | h | ⟨h1, h2⟩
  · exact .inl h
  · rcases h' with h' | h' | ⟨h1, h3⟩
    · exact .inl h'
    · exact .inr (.inl (mul_mem h h'))
    · exact .inr (.inr ⟨h1, mul_mem (lpow_le_odv h) h3⟩)
  · rcases h' with h' | h' | ⟨-, h3⟩
    · exact .inl h'
    · exact .inr (.inr ⟨h1, mul_mem h2 (lpow_le_odv h')⟩)
    · exact .inr (.inr ⟨h1, mul_mem h2 h3⟩)

theorem Orth.inv {x y : Kˣ} (h : Orth q v x y) : Orth q v x⁻¹ y⁻¹ := by
  simpa only [Orth, inv_mem_iff] using h

theorem orth_prod {ι : Type} {x : Kˣ} (s : Finset ι) (f : ι → Kˣ)
    (h : ∀ i ∈ s, Orth q v x (f i)) : Orth q v x (∏ i ∈ s, f i) :=
  Finset.prod_induction f (Orth q v x) (fun _ _ => Orth.mul) (.inr (.inl (one_mem _))) h

/-! ### Residues of units -/

/-- The residue of a unit. -/
def rU (v : Pl F K) (x : Kˣ) (hx : v.ord x = 0) : v.ResidueFieldˣ := Units.mk0 _ (res_ne hx)

theorem rU_mul {x y : Kˣ} (hx : v.ord x = 0) (hy : v.ord y = 0) (h : v.ord ((x * y : Kˣ) : K) = 0) :
    rU v (x * y) h = rU v x hx * rU v y hy :=
  Units.ext (res_mul (deep_of_ord0 hx) (deep_of_ord0 hy))

theorem rU_pow {x : Kˣ} (hx : v.ord x = 0) (n : ℕ) (h : v.ord ((x ^ n : Kˣ) : K) = 0) :
    rU v (x ^ n) h = rU v x hx ^ n :=
  Units.ext (by simp only [rU, Units.val_mk0, Units.val_pow_eq_pow_val]
                exact (res_pow (deep_of_ord0 hx) n).2)

theorem cong_of_rU {x y : Kˣ} (hx : v.ord x = 0) (hy : v.ord y = 0) (h : rU v x hx = rU v y hy) :
    x / y ∈ cong {v} 1 :=
  div_cong1 (by rw [hy, zero_add]
                exact (res_eq_iff (deep_of_ord0 hx) (deep_of_ord0 hy)).1 (congrArg Units.val h))

theorem exists_rU (c : v.ResidueFieldˣ) : ∃ (x : Kˣ) (hx : v.ord x = 0), rU v x hx = c := by
  obtain ⟨x, hx, hc⟩ := exists_res v c
  obtain ⟨h0, ho⟩ := ord_zero_of_res hx (hc ▸ c.ne_zero)
  exact ⟨Units.mk0 x h0, ho, Units.ext hc⟩

theorem ord0_pow {x : Kˣ} (hx : v.ord x = 0) (n : ℕ) : v.ord ((x ^ n : Kˣ) : K) = 0 := by
  rw [ord_powU, hx, mul_zero]

theorem ord0_div {x y : Kˣ} (hx : v.ord x = 0) (hy : v.ord y = 0) :
    v.ord ((x / y : Kˣ) : K) = 0 := by rw [ord_divU, hx, hy, sub_zero]

theorem lpow_iff_rU (hq : 0 < q) {x : Kˣ} (hx : v.ord x = 0) :
    x ∈ lpow q v ↔ rU v x hx ∈ pws q _ := by
  rw [lpow_iff_res hq hx]
  constructor
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := fun h => res_ne hx (by rw [← hc, h, zero_pow hq.ne'])
    exact ⟨Units.mk0 c hc0, Units.ext (by simpa [rU] using hc)⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by simpa [rU] using congrArg Units.val hc⟩

variable [FF F K] [Finite F]

theorem exists_nonpow_unit (hq : q.Prime) (h : q ∣ Nat.card v.ResidueField - 1) :
    ∃ x : Kˣ, v.ord x = 0 ∧ x ∉ lpow q v := by
  have := finite_res v
  obtain ⟨c, hc⟩ := cyc_exists_nonpow (G := v.ResidueFieldˣ) hq (by rwa [Nat.card_units])
  obtain ⟨x, hx, rfl⟩ := exists_rU c
  exact ⟨x, hx, fun h => hc ((lpow_iff_rU hq.pos hx).1 h)⟩

theorem exists_gen_unit (hq : q.Prime) {u x : Kˣ} (hu : v.ord u = 0) (hx : v.ord x = 0)
    (hnu : u ∉ lpow q v) : ∃ j : ℕ, x / u ^ j ∈ lpow q v := by
  have := finite_res v
  obtain ⟨j, c, hc⟩ := cyc_gen hq (fun h => hnu ((lpow_iff_rU hq.pos hu).2 h)) (rU v x hx)
  obtain ⟨r, hr, rfl⟩ := exists_rU c
  refine ⟨j, mem_lpow.2 ⟨r, ?_⟩⟩
  have h1 : x / (r ^ q * u ^ j) ∈ cong {v} 1 := by
    refine cong_of_rU hx (by rw [ord_mulU, ord0_pow hr, ord0_pow hu, add_zero]) ?_
    rw [rU_mul (ord0_pow hr q) (ord0_pow hu j), rU_pow hr, rU_pow hu]
    exact (eq_mul_of_div_eq hc.symm)
  rwa [div_div, mul_comm]

/-! ### Tame symbols -/

/-- A tame symbol at `v`. -/
structure TSym (q : ℕ) (v : Pl F K) (c : Kˣ → Kˣ → ZMod q) : Prop extends BiM c where
  stein : ∀ x y : Kˣ, (x : K) + y = 1 → c x y = 0
  units : ∀ x y : Kˣ, v.ord x = 0 → v.ord y = 0 → c x y = 0
  deep : ∀ x y : Kˣ, y ∈ cong {v} 1 → c x y = 0

namespace TSym
variable {c : Kˣ → Kˣ → ZMod q} (C : TSym q v c)
include C

theorem lpow_r (x : Kˣ) {y : Kˣ} (h : y ∈ lpow q v) : c x y = 0 := by
  obtain ⟨r, hr⟩ := mem_lpow.1 h
  rw [C.congr_r x (C.deep x _ hr), C.pow_self_r]

theorem lpow_l {x : Kˣ} (y : Kˣ) (h : x ∈ lpow q v) : c x y = 0 := by
  rw [C.skew, C.lpow_r y h, neg_zero]

theorem odv_both {x y : Kˣ} (hx : x ∈ odv q v) (hy : y ∈ odv q v) : c x y = 0 := by
  obtain ⟨r, hr⟩ := exists_unit_of_odv hx
  obtain ⟨s, hs⟩ := exists_unit_of_odv hy
  have := C.units _ _ hr hs
  rwa [C.div_r, C.pow_self_r, C.div_l, C.pow_self_l, sub_zero, sub_zero] at this

theorem orth {x y : Kˣ} (h : Orth q v x y) : c x y = 0 := by
  rcases h with h | h | ⟨h1, h2⟩
  · exact C.lpow_l y h
  · exact C.lpow_r x h
  · exact C.odv_both h1 h2

theorem neg_self (d : Kˣ) : c d (-d) = 0 := by
  by_cases hd : (d : K) = 1
  · rw [show d = 1 from Units.ext hd, C.one_l]
  have h1 : (1 : K) - d ≠ 0 := sub_ne_zero.2 (Ne.symm hd)
  let f : Kˣ := Units.mk0 _ h1
  have e1 : c d f = 0 := C.stein _ _ (by simp [f])
  have e2 : ((f * (-d)⁻¹ : Kˣ) : K) = 1 - (d⁻¹ : Kˣ) := by
    have := d.ne_zero
    simp only [f, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_neg, Units.val_mk0]
    field_simp; ring
  have e3 : c d⁻¹ (f * (-d)⁻¹) = 0 := C.stein _ _ (by rw [e2]; ring)
  rw [C.inv_l, C.mr, C.inv_r, e1] at e3
  linear_combination e3

/-- A tame symbol vanishing on a uniformizer and a unit that is no `q`-th power vanishes. -/
theorem zero_of (hq : q.Prime) {a u : Kˣ} (ha : v.ord a = 1) (hu : v.ord u = 0)
    (hnu : u ∉ lpow q v) (h0 : c a u = 0) (x y : Kˣ) : c x y = 0 := by
  have hU : ∀ w : Kˣ, v.ord w = 0 → c a w = 0 := fun w hw => by
    obtain ⟨j, hj⟩ := exists_gen_unit hq hu hw hnu
    rw [C.congr_r a (C.lpow_r a hj), C.pow_r, h0, mul_zero]
  have haa : c a a = 0 := by
    have := C.neg_self a
    rwa [show -a = a * -1 by simp, C.mr, hU (-1) (by rw [ord_negU, ord_oneU]), add_zero] at this
  have hdec : ∀ x : Kˣ, v.ord ((x / a ^ v.ord x : Kˣ) : K) = 0 := fun x => by
    rw [ord_divU, ord_zpowU, ha, mul_one, sub_self]
  have hA : ∀ y : Kˣ, c a y = 0 := fun y => by
    have := hU _ (hdec y)
    rwa [C.div_r, C.zpow_r, haa, mul_zero, sub_zero] at this
  have h1 := hA y
  have h2 : c (x / a ^ v.ord x) y = 0 := by
    have := C.units _ _ (hdec x) (hdec y)
    rwa [C.div_r, C.zpow_r, C.skew a, hU _ (hdec x), neg_zero, mul_zero, sub_zero] at this
  rwa [C.div_l, C.zpow_l, h1, mul_zero, sub_zero] at h2

end TSym

end

end Inputs.Quadratic
