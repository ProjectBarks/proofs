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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import Mathlib

@[expose] public section

set_option linter.all false

/-!
# Abstract nonarchimedean local fields

`LField F` equips a field `F` of characteristic zero with a normalized discrete valuation,
sequential completeness and a finite residue field. `Sm k x` means `x ∈ ϖ ^ k O`, where `ϖ`
is a uniformizer and `O` the ring of integers.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace GapTheory.QF.Local

open scoped WithZero
open WithZero (exp log)

/-- A nonarchimedean local field of characteristic zero. -/
class LField (F : Type) [Field F] where
  /-- The normalized multiplicative valuation. -/
  val : Valuation F ℤᵐ⁰
  /-- A uniformizer. -/
  unif : F
  val_unif : val unif = exp (-1)
  charZero : CharZero F
  /-- Sequential completeness. -/
  complete : ∀ f : ℕ → F, (∀ i : ℕ, val (f (i + 1) - f i) ≤ exp (-(i : ℤ))) →
    ∃ x, ∀ i : ℕ, val (x - f i) ≤ exp (-(i : ℤ))
  /-- Finitely many residues. -/
  finite_res : ∃ R : Finset F, ∀ x, val x ≤ 1 → ∃ r ∈ R, val (x - r) < 1

instance (priority := 50) LField.toCharZero {F : Type} [Field F] [LField F] : CharZero F :=
  LField.charZero

variable {F : Type} [Field F] [LField F]

/-- The multiplicative valuation. -/
abbrev vl : Valuation F ℤᵐ⁰ := LField.val

variable (F) in
/-- A uniformizer. -/
abbrev π : F := LField.unif

theorem vl_π : vl (π F) = exp (-1) := LField.val_unif

theorem vl_eq_zero {x : F} : vl x = 0 ↔ x = 0 := Valuation.zero_iff _

theorem vl_ne_zero {x : F} (hx : x ≠ 0) : vl x ≠ 0 := fun h => hx (vl_eq_zero.1 h)

theorem π_ne_zero : π F ≠ 0 := fun h => by
  have := vl_π (F := F); rw [h, map_zero] at this; exact WithZero.exp_ne_zero this.symm

theorem vl_π_zpow (k : ℤ) : vl (π F ^ k) = exp (-k) := by
  rw [map_zpow₀, vl_π, ← WithZero.exp_zsmul]; simp

theorem vl_π_pow (k : ℕ) : vl (π F ^ k) = exp (-(k : ℤ)) := by
  rw [← zpow_natCast, vl_π_zpow]

/-- `Sm k x` means `x ∈ ϖ ^ k O`. -/
def Sm (k : ℤ) (x : F) : Prop := vl x ≤ exp (-k)

/-- The additive valuation (`0` at `0`). -/
def ord (x : F) : ℤ := -log (vl x)

theorem vl_eq_exp {x : F} (hx : x ≠ 0) : vl x = exp (-ord x) := by
  rw [ord, neg_neg, WithZero.exp_log (vl_ne_zero hx)]

theorem sm_iff {k : ℤ} {x : F} (hx : x ≠ 0) : Sm k x ↔ k ≤ ord x := by
  rw [Sm, vl_eq_exp hx, WithZero.exp_le_exp, neg_le_neg_iff]

theorem sm_ord (x : F) : Sm (ord x) x := by
  rw [Sm, ord, neg_neg]; exact WithZero.le_exp_log

theorem exists_sm (x : F) : ∃ k, Sm k x := ⟨_, sm_ord x⟩

theorem ord_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : ord (x * y) = ord x + ord y := by
  rw [ord, ord, ord, map_mul, WithZero.log_mul (vl_ne_zero hx) (vl_ne_zero hy)]; ring

theorem ord_inv (x : F) : ord x⁻¹ = -ord x := by simp [ord]

@[simp] theorem ord_one : ord (1 : F) = 0 := by simp [ord]

@[simp] theorem ord_neg (x : F) : ord (-x) = ord x := by simp [ord]

theorem ord_pow (x : F) (n : ℕ) : ord (x ^ n) = n * ord x := by simp [ord]

theorem ord_zpow (x : F) (n : ℤ) : ord (x ^ n) = n * ord x := by simp [ord, WithZero.log_zpow]

@[simp] theorem ord_π : ord (π F) = 1 := by rw [ord, vl_π, WithZero.log_exp, neg_neg]

theorem vl_le_vl {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : vl x ≤ vl y ↔ ord y ≤ ord x := by
  rw [vl_eq_exp hx, vl_eq_exp hy, WithZero.exp_le_exp, neg_le_neg_iff]

namespace Sm

variable {k l : ℤ} {x y : F}

@[simp] theorem zero (k : ℤ) : Sm k (0 : F) := by simp [Sm]

theorem self (k : ℤ) : Sm k (π F ^ k) := (vl_π_zpow k).le

theorem mono (h : Sm l x) (hkl : k ≤ l) : Sm k x :=
  le_trans h (WithZero.exp_le_exp.2 (neg_le_neg hkl))

theorem add (hx : Sm k x) (hy : Sm k y) : Sm k (x + y) :=
  (Valuation.map_add _ x y).trans (max_le hx hy)

theorem neg (hx : Sm k x) : Sm k (-x) := by rwa [Sm, Valuation.map_neg]

theorem sub (hx : Sm k x) (hy : Sm k y) : Sm k (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem mul (hx : Sm k x) (hy : Sm l y) : Sm (k + l) (x * y) := by
  rw [Sm, map_mul, neg_add, WithZero.exp_add]
  exact mul_le_mul' hx hy

theorem mul' {m : ℤ} (hx : Sm k x) (hy : Sm l y) (h : m ≤ k + l) : Sm m (x * y) :=
  (hx.mul hy).mono h

theorem of_vl_le (hy : Sm k y) (h : vl x ≤ vl y) : Sm k x := le_trans h hy

theorem of_le_one (h : vl x ≤ 1) : Sm 0 x := by simpa [Sm] using h

theorem le_one (h : Sm 0 x) : vl x ≤ 1 := by simpa [Sm] using h

theorem one : Sm 0 (1 : F) := of_le_one (by simp)

theorem natCast (n : ℕ) : Sm 0 (n : F) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact ih.add one

theorem intCast (z : ℤ) : Sm 0 (z : F) := by
  cases z with
  | ofNat n => simpa using natCast (F := F) n
  | negSucc n => rw [Int.cast_negSucc]; exact (natCast _).neg

theorem two : Sm 0 (2 : F) := by simpa using natCast (F := F) 2

theorem pow (hx : Sm k x) (n : ℕ) : Sm (n * k) (x ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ]; exact ih.mul' hx (by push_cast; linarith)

theorem sum {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, Sm k (f i)) :
    Sm k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

end Sm

theorem sm_symm {k : ℤ} {x y : F} (h : Sm k (x - y)) : Sm k (y - x) := by
  simpa using h.neg

theorem sm_trans {k : ℤ} {x y z : F} (h : Sm k (x - y)) (h' : Sm k (y - z)) : Sm k (x - z) := by
  simpa using h.add h'

theorem sm_congr {k : ℤ} {x y : F} (h : Sm k (x - y)) : Sm k x ↔ Sm k y :=
  ⟨fun H => by simpa using H.sub h, fun H => by simpa using h.add H⟩

theorem ne_zero_of_not_sm {k : ℤ} {x : F} (h : ¬ Sm k x) : x ≠ 0 := by
  rintro rfl; exact h (Sm.zero _)

/-- An element outside `ϖ ^ k O` has inverse in `ϖ ^ (1 - k) O`. -/
theorem sm_inv_of_not {k : ℤ} {x : F} (h : ¬ Sm k x) : Sm (1 - k) x⁻¹ := by
  have hx := ne_zero_of_not_sm h
  rw [sm_iff hx] at h
  rw [sm_iff (inv_ne_zero hx), ord_inv]
  omega

theorem not_sm_ord_succ {x : F} (hx : x ≠ 0) : ¬ Sm (ord x + 1) x := by
  rw [sm_iff hx]; omega

theorem not_sm_π_zpow {k l : ℤ} (h : k < l) : ¬ Sm l (π F ^ k) := by
  rw [Sm, vl_π_zpow, WithZero.exp_le_exp]; omega

@[simp] theorem not_sm_one_one : ¬ Sm 1 (1 : F) := by simp [Sm]

theorem ord_eq_of_sm {k : ℤ} {x : F} (h : Sm k x) (h' : ¬ Sm (k + 1) x) : ord x = k := by
  have hx := ne_zero_of_not_sm h'
  rw [sm_iff hx] at h h'
  omega

theorem vl_eq_one_iff {x : F} : vl x = 1 ↔ x ≠ 0 ∧ ord x = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [vl_eq_exp hx, ← WithZero.exp_zero, WithZero.exp_inj]; simp [hx]

theorem vl_eq_one_of {x : F} (h : Sm 0 x) (h' : ¬ Sm 1 x) : vl x = 1 :=
  vl_eq_one_iff.2 ⟨ne_zero_of_not_sm h', ord_eq_of_sm h (by simpa using h')⟩

theorem not_sm_of_unit {x : F} (h : vl x = 1) : ¬ Sm 1 x := by simp [Sm, h]

theorem sm_of_unit {x : F} (h : vl x = 1) : Sm 0 x := Sm.of_le_one h.le

theorem ne_zero_of_unit {x : F} (h : vl x = 1) : x ≠ 0 := (vl_eq_one_iff.1 h).1

theorem sm_inv {x : F} (h' : ¬ Sm 1 x) : Sm 0 x⁻¹ := by
  simpa using sm_inv_of_not h'

theorem unit_inv {x : F} (h : vl x = 1) : vl x⁻¹ = 1 := by rw [map_inv₀, h, inv_one]

theorem unit_mul {x y : F} (hx : vl x = 1) (hy : vl y = 1) : vl (x * y) = 1 := by
  rw [map_mul, hx, hy, one_mul]

theorem unit_pow {x : F} (hx : vl x = 1) (n : ℕ) : vl (x ^ n) = 1 := by
  rw [map_pow, hx, one_pow]

theorem unit_of_sq {x : F} (h : vl (x ^ 2) = 1) : vl x = 1 := by
  obtain ⟨hx, ho⟩ := vl_eq_one_iff.1 h
  rw [ord_pow] at ho
  exact vl_eq_one_iff.2 ⟨fun e => hx (by simp [e]), by omega⟩

/-- Multiplying by a nonzero element shifts the filtration. -/
theorem sm_mul_iff' {k : ℤ} {x y : F} (hy : y ≠ 0) : Sm (k + ord y) (x * y) ↔ Sm k x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [sm_iff hx, sm_iff (mul_ne_zero hx hy), ord_mul hx hy]; omega

/-- Multiplying by an element of exact valuation `l`. -/
theorem sm_mul_iff {k l : ℤ} {x y : F} (h : Sm l y) (h' : ¬ Sm (l + 1) y) :
    Sm (k + l) (x * y) ↔ Sm k x := by
  rw [← ord_eq_of_sm h h']; exact sm_mul_iff' (ne_zero_of_not_sm h')

theorem sm_π_zpow_mul_iff {k l : ℤ} {x : F} : Sm (k + l) (x * π F ^ l) ↔ Sm k x :=
  sm_mul_iff (Sm.self l) (not_sm_π_zpow (by omega))

theorem sm_unit_mul_iff {k : ℤ} {x y : F} (h : vl y = 1) : Sm k (x * y) ↔ Sm k x := by
  simp [Sm, h]

theorem sm_one_iff {x : F} : Sm 1 x ↔ vl x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [sm_iff hx, vl_eq_exp hx, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

theorem one_lt_vl_iff {x : F} : 1 < vl x ↔ ¬ Sm 0 x := by simp [Sm]

theorem eq_zero_of_forall_sm {x : F} (h : ∀ k : ℕ, Sm k x) : x = 0 := by
  by_contra hx
  have := (sm_iff hx).1 (h ((ord x).toNat + 1))
  omega

theorem unit_of_sm_sub_one {x : F} (h : Sm 1 (x - 1)) : vl x = 1 := by
  have h1 : Sm 0 x := by simpa using (h.mono zero_le_one).add Sm.one
  exact vl_eq_one_of h1 fun h2 => not_sm_one_one (F := F) ((sm_congr h).1 h2)

theorem unit_of_sm_sub {x y : F} (hy : vl y = 1) (h : Sm 1 (x - y)) : vl x = 1 := by
  have h1 : Sm 0 x := (sm_congr (h.mono zero_le_one)).2 (sm_of_unit hy)
  exact vl_eq_one_of h1 fun h2 => not_sm_of_unit hy ((sm_congr h).1 h2)

theorem sm_div_of_vl_le {x y : F} (h : vl x ≤ vl y) : Sm 0 (x / y) := by
  apply Sm.of_le_one
  rw [map_div₀]
  exact div_le_one_of_le₀ h zero_le

/-! ### Limits -/

theorem sm_seq {c : ℤ} {f : ℕ → F} (hf : ∀ i : ℕ, Sm (c + i) (f (i + 1) - f i)) {i j : ℕ}
    (hij : i ≤ j) : Sm (c + i) (f j - f i) := by
  induction hij with
  | refl => simp
  | @step j hij ih =>
    have : i ≤ j := hij
    exact sm_trans ((hf j).mono (by omega)) ih

/-- A sequence whose `i`-th step lies in `ϖ ^ (c + i) O` converges. -/
theorem exists_limit {c : ℤ} (f : ℕ → F) (hf : ∀ i : ℕ, Sm (c + i) (f (i + 1) - f i)) :
    ∃ x, ∀ i : ℕ, Sm (c + i) (x - f i) := by
  have key : ∀ (i : ℤ) (x : F), Sm i (x * π F ^ (-c)) ↔ Sm (c + i) x := fun i x => by
    rw [← sm_π_zpow_mul_iff (k := c + i) (l := -c) (x := x),
      show c + i + -c = i by ring]
  obtain ⟨x, hx⟩ := LField.complete (fun i => f i * π F ^ (-c)) fun i => by
    rw [← sub_mul]; exact (key i _).2 (hf i)
  refine ⟨x * π F ^ c, fun i => (key i _).1 ?_⟩
  rw [sub_mul, mul_assoc, ← zpow_add₀ π_ne_zero, add_neg_cancel, zpow_zero, mul_one]
  exact hx i

/-! ### Residues -/

variable (F) in
/-- The ring of integers. -/
abbrev Int' : ValuationSubring F := (LField.val (F := F)).valuationSubring

variable (F) in
/-- The residue field. -/
abbrev Res : Type := IsLocalRing.ResidueField (Int' F)

/-- The residue of an integral element (`0` outside `O`). -/
def red (x : F) : Res F :=
  open Classical in if h : vl x ≤ 1 then IsLocalRing.residue (Int' F) ⟨x, h⟩ else 0

theorem red_coe (x : Int' F) : red (x : F) = IsLocalRing.residue _ x := by
  have h : vl (x : F) ≤ 1 := x.2
  simp only [red, h, ↓reduceDIte]

theorem red_zero_iff_coe (x : Int' F) : IsLocalRing.residue _ x = 0 ↔ Sm 1 (x : F) := by
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, sm_one_iff]

theorem red_eq_zero {x : F} (hx : Sm 0 x) : red x = 0 ↔ Sm 1 x :=
  (congrArg (· = 0) (red_coe (⟨x, hx.le_one⟩ : Int' F))).to_iff.trans (red_zero_iff_coe _)

theorem sm_coe (x : Int' F) : Sm 0 (x : F) := Sm.of_le_one x.2

@[simp] theorem red_zero : red (0 : F) = 0 := (red_eq_zero (Sm.zero _)).2 (Sm.zero _)

@[simp] theorem red_one : red (1 : F) = 1 := (red_coe (1 : Int' F)).trans (map_one _)

theorem red_add {x y : F} (hx : Sm 0 x) (hy : Sm 0 y) : red (x + y) = red x + red y :=
  (red_coe ((⟨x, hx.le_one⟩ : Int' F) + ⟨y, hy.le_one⟩)).trans
    ((map_add _ _ _).trans (congrArg₂ (· + ·) (red_coe _).symm (red_coe _).symm))

theorem red_mul {x y : F} (hx : Sm 0 x) (hy : Sm 0 y) : red (x * y) = red x * red y :=
  (red_coe ((⟨x, hx.le_one⟩ : Int' F) * ⟨y, hy.le_one⟩)).trans
    ((map_mul _ _ _).trans (congrArg₂ (· * ·) (red_coe _).symm (red_coe _).symm))

theorem red_sub {x y : F} (hx : Sm 0 x) (hy : Sm 0 y) : red (x - y) = red x - red y :=
  (red_coe ((⟨x, hx.le_one⟩ : Int' F) - ⟨y, hy.le_one⟩)).trans
    ((map_sub _ _ _).trans (congrArg₂ (· - ·) (red_coe _).symm (red_coe _).symm))

theorem red_neg {x : F} (hx : Sm 0 x) : red (-x) = -red x :=
  (red_coe (-(⟨x, hx.le_one⟩ : Int' F))).trans
    ((map_neg _ _).trans (congrArg (- ·) (red_coe _).symm))

theorem red_natCast (n : ℕ) : red (n : F) = n := by
  have := (red_coe (n : Int' F)).trans (map_natCast _ n)
  simpa using this

theorem red_eq_iff {x y : F} (hx : Sm 0 x) (hy : Sm 0 y) : red x = red y ↔ Sm 1 (x - y) := by
  rw [← sub_eq_zero, ← red_sub hx hy, red_eq_zero (hx.sub hy)]

theorem unit_iff_red {x : F} (hx : Sm 0 x) : vl x = 1 ↔ red x ≠ 0 := by
  rw [Ne, red_eq_zero hx]; exact ⟨not_sm_of_unit, vl_eq_one_of hx⟩

/-- A chosen lift of a residue. -/
def lift (r : Res F) : F := ((IsLocalRing.residue_surjective r).choose : Int' F)

theorem sm_lift (r : Res F) : Sm 0 (lift r) := sm_coe _

@[simp] theorem red_lift (r : Res F) : red (lift r) = r :=
  (red_coe _).trans (IsLocalRing.residue_surjective r).choose_spec

instance : Finite (Res F) := by
  obtain ⟨R, hR⟩ := LField.finite_res (F := F)
  refine Finite.of_surjective (fun r : R => red (r : F)) fun s => ?_
  obtain ⟨r, hr, h⟩ := hR _ (sm_lift s).le_one
  have h' := sm_one_iff.2 h
  refine ⟨⟨r, hr⟩, ?_⟩
  have := (red_eq_iff (sm_lift s) ((sm_congr (h'.mono zero_le_one)).1 (sm_lift s))).2 h'
  rw [red_lift] at this
  exact this.symm

instance : Fintype (Res F) := Fintype.ofFinite _

variable (F) in
/-- The number of elements of the residue field. -/
def q : ℕ := Nat.card (Res F)

theorem card_res : Fintype.card (Res F) = q F := Nat.card_eq_fintype_card.symm

theorem one_lt_q : 1 < q F := Finite.one_lt_card

theorem two_le_q : 2 ≤ q F := one_lt_q

variable (F) in
/-- The residue characteristic. -/
def rc : ℕ := ringChar (Res F)

instance : Fact (rc F).Prime := ⟨CharP.char_is_prime (Res F) _⟩

theorem sm_one_natCast {n : ℕ} : Sm 1 (n : F) ↔ rc F ∣ n := by
  rw [← red_eq_zero (Sm.natCast n), red_natCast, rc, ringChar.spec]

theorem sm_rc : Sm 1 (rc F : F) := sm_one_natCast.2 dvd_rfl

theorem unit_natCast {n : ℕ} (h : ¬ rc F ∣ n) : vl (n : F) = 1 :=
  vl_eq_one_of (Sm.natCast n) (mt sm_one_natCast.1 h)

theorem unit_two (h : rc F ≠ 2) : vl (2 : F) = 1 := by
  have := unit_natCast (F := F) (n := 2) fun hd =>
    h ((Nat.prime_dvd_prime_iff_eq (Fact.out : (rc F).Prime) Nat.prime_two).1 hd)
  exact_mod_cast this

theorem rc_dvd_q : rc F ∣ q F := by
  have : CharP (Res F) (rc F) := ringChar.charP _
  obtain ⟨n, -, hn⟩ := FiniteField.card (Res F) (rc F)
  rw [← card_res, hn]
  exact dvd_pow_self _ n.ne_zero

/-! ### Residues modulo `ϖ ^ n` -/

/-- The residue modulo `ϖ ^ n`, as a sequence of digits. -/
def res : (n : ℕ) → F → Fin n → Res F
  | 0, _ => Fin.elim0
  | n + 1, x => Fin.cons (red x) (res n ((x - lift (red x)) * π F ^ (-1 : ℤ)))

theorem sm_shift_one {k : ℤ} {x : F} : Sm k (x * π F ^ (-1 : ℤ)) ↔ Sm (k + 1) x := by
  rw [← sm_π_zpow_mul_iff (k := k + 1) (l := -1) (x := x), add_neg_cancel_right]

theorem sm_sub_lift {x : F} (hx : Sm 0 x) : Sm 0 ((x - lift (red x)) * π F ^ (-1 : ℤ)) := by
  rw [sm_shift_one, zero_add, ← red_eq_iff hx (sm_lift _), red_lift]

theorem res_eq_iff {n : ℕ} {x y : F} (hx : Sm 0 x) (hy : Sm 0 y) :
    res n x = res n y ↔ Sm n (x - y) := by
  induction n generalizing x y with
  | zero => simpa using ⟨fun _ => hx.sub hy, fun _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    rw [res, res, Fin.cons_inj, ih (sm_sub_lift hx) (sm_sub_lift hy)]
    constructor
    · rintro ⟨e, h⟩
      rw [e, ← sub_mul, sm_shift_one] at h
      convert h using 1 <;> push_cast <;> ring
    · intro h
      have e : red x = red y := (red_eq_iff hx hy).2 (h.mono (by omega))
      refine ⟨e, ?_⟩
      rw [e, ← sub_mul, sm_shift_one]
      convert h using 1 <;> push_cast <;> ring

/-- A representative of a residue class modulo `ϖ ^ n`. -/
def rep : (n : ℕ) → (Fin n → Res F) → F
  | 0, _ => 0
  | n + 1, c => lift (c 0) + rep n (Fin.tail c) * π F ^ (1 : ℤ)

theorem sm_rep (n : ℕ) (c : Fin n → Res F) : Sm 0 (rep n c) := by
  induction n with
  | zero => exact Sm.zero _
  | succ n ih => exact (sm_lift _).add ((ih _).mul' (Sm.self 1) (by omega))

theorem res_rep (n : ℕ) (c : Fin n → Res F) : res n (rep n c) = c := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have h1 : Sm 1 (rep n (Fin.tail c) * π F ^ (1 : ℤ)) := (sm_rep n _).mul' (Sm.self 1) le_rfl
    have e : red (rep (n + 1) c) = c 0 := by
      rw [rep, red_add (sm_lift _) (h1.mono zero_le_one), red_lift,
        (red_eq_zero (h1.mono zero_le_one)).2 h1, add_zero]
    rw [res, e]
    have : (rep (n + 1) c - lift (c 0)) * π F ^ (-1 : ℤ) = rep n (Fin.tail c) := by
      rw [rep, add_sub_cancel_left, mul_assoc, ← zpow_add₀ π_ne_zero]; simp
    rw [this, ih, Fin.cons_self_tail]

theorem card_resn (n : ℕ) : Nat.card (Fin n → Res F) = q F ^ n := by
  rw [Nat.card_fun, Nat.card_fin]; rfl

/-- Residue of `x ∈ ϖ ^ m O` modulo `ϖ ^ (m + n)`. -/
def resAt (m n : ℕ) (x : F) : Fin n → Res F := res n (x * π F ^ (-(m : ℤ)))

theorem sm_shift {m k : ℕ} {x : F} :
    Sm k (x * π F ^ (-(m : ℤ))) ↔ Sm (m + k) x := by
  rw [← sm_π_zpow_mul_iff (k := m + k) (l := -(m : ℤ)) (x := x)]
  rw [show (m + k + -(m : ℤ) : ℤ) = k by ring]

theorem resAt_eq_iff {m n : ℕ} {x y : F} (hx : Sm m x) (hy : Sm m y) :
    resAt m n x = resAt m n y ↔ Sm (m + n) (x - y) := by
  have h : ∀ {z : F}, Sm m z → Sm 0 (z * π F ^ (-(m : ℤ))) := fun hz =>
    (Sm.mul' hz (Sm.self _) (by omega))
  rw [resAt, resAt, res_eq_iff (h hx) (h hy), ← sub_mul, sm_shift]

end GapTheory.QF.Local

end
