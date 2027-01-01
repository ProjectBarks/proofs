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

public import Mathlib
public import QuaternionKernel.Mass.Box

/-!
# Arithmetic at finite places for Proposition 19

Orders, products of prime powers, principal generators, the Chinese remainder theorem and
a congruence depth that determines square classes of units, dyadic places included.
-/

@[expose] public section

namespace QuaternionKernel.Mass

set_option linter.unusedSectionVars false

open NumberField IsDedekindDomain HeightOneSpectrum Ideal

/-- Finite places. -/
abbrev Pl (K : Type*) [Field K] := HeightOneSpectrum (𝓞 K)

variable {K : Type} [Field K] [NumberField K]

/-! ### Orders -/

theorem exists_ord (v : Pl K) {x : 𝓞 K} (hx : x ≠ 0) :
    ∃ n : ℕ, v.intValuation x = WithZero.exp (-(n : ℤ)) := by
  have h0 : v.intValuation x ≠ 0 := v.intValuation_ne_zero x hx
  have h1 := v.intValuation_le_one x
  rw [← WithZero.exp_log h0] at h1 ⊢
  rw [← WithZero.exp_zero, WithZero.exp_le_exp] at h1
  exact ⟨(-WithZero.log (v.intValuation x)).toNat, by rw [Int.toNat_of_nonneg (by omega), neg_neg]⟩

/-- The order of `x` at `v` (`0` for `x = 0`). -/
noncomputable def ord (v : Pl K) (x : 𝓞 K) : ℕ := (-WithZero.log (v.intValuation x)).toNat

theorem val_eq_ord (v : Pl K) {x : 𝓞 K} (hx : x ≠ 0) :
    v.intValuation x = WithZero.exp (-(ord v x : ℤ)) := by
  obtain ⟨n, hn⟩ := exists_ord v hx
  rw [ord, hn, WithZero.log_exp]; simp

theorem mem_pow_iff_ord {v : Pl K} {x : 𝓞 K} (hx : x ≠ 0) (n : ℕ) :
    x ∈ v.asIdeal ^ n ↔ n ≤ ord v x := by
  rw [← intValuation_le_pow_iff_mem, val_eq_ord v hx, WithZero.exp_le_exp]; omega

theorem ord_eq_iff {v : Pl K} {x : 𝓞 K} {n : ℕ} :
    (x ≠ 0 ∧ ord v x = n) ↔ x ∈ v.asIdeal ^ n ∧ x ∉ v.asIdeal ^ (n + 1) := by
  constructor
  · rintro ⟨hx, rfl⟩
    rw [mem_pow_iff_ord hx, mem_pow_iff_ord hx]; omega
  · rintro ⟨h1, h2⟩
    have hx : x ≠ 0 := by rintro rfl; exact h2 (zero_mem _)
    rw [mem_pow_iff_ord hx] at h1 h2
    exact ⟨hx, by omega⟩

theorem ord_eq_zero_iff {v : Pl K} {x : 𝓞 K} (hx : x ≠ 0) : ord v x = 0 ↔ x ∉ v.asIdeal := by
  rw [← pow_one v.asIdeal, mem_pow_iff_ord hx]; omega

theorem ord_mul (v : Pl K) {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ord v (x * y) = ord v x + ord v y := by
  have := val_eq_ord v (mul_ne_zero hx hy)
  rw [map_mul, val_eq_ord v hx, val_eq_ord v hy, ← WithZero.exp_add, WithZero.exp_inj] at this
  omega

/-- `x` has order exactly one at `v`. -/
def OrdOne (v : Pl K) (x : 𝓞 K) : Prop := x ∈ v.asIdeal ∧ x ∉ v.asIdeal ^ 2

theorem OrdOne.val {v : Pl K} {x : 𝓞 K} (h : OrdOne v x) :
    v.intValuation x = WithZero.exp (-1 : ℤ) := by
  obtain ⟨hx, h1⟩ := (ord_eq_iff (v := v) (x := x) (n := 1)).2 ⟨by simpa using h.1, h.2⟩
  rw [val_eq_ord v hx, h1]; rfl

theorem ordOne_of_val {v : Pl K} {x : 𝓞 K} (h : v.intValuation x = WithZero.exp (-1 : ℤ)) :
    OrdOne v x := by
  rw [OrdOne, ← intValuation_lt_one_iff_mem, ← intValuation_le_pow_iff_mem, h,
    ← WithZero.exp_zero, WithZero.exp_lt_exp, WithZero.exp_le_exp]
  norm_num

theorem OrdOne.of_sub_mem {v : Pl K} {x y : 𝓞 K} (h : OrdOne v x)
    (hy : y - x ∈ v.asIdeal ^ 2) : OrdOne v y := by
  refine ⟨?_, fun h2 => h.2 ?_⟩
  · simpa using add_mem (pow_le_self two_ne_zero hy) h.1
  · simpa using sub_mem h2 hy

theorem OrdOne.mul {v : Pl K} {x y : 𝓞 K} (h : OrdOne v x) (hy : y ∉ v.asIdeal) :
    OrdOne v (x * y) :=
  ⟨mul_mem_right _ _ h.1, fun h2 => (IsPrime.mem_pow_mul _ h2).elim h.2 hy⟩

theorem notMem_of_sub_mem {v : Pl K} {x y : 𝓞 K} (hx : x ∉ v.asIdeal)
    (h : y - x ∈ v.asIdeal) : y ∉ v.asIdeal := fun hy => hx (by simpa using sub_mem hy h)

theorem mul_notMem {v : Pl K} {x y : 𝓞 K} (hx : x ∉ v.asIdeal) (hy : y ∉ v.asIdeal) :
    x * y ∉ v.asIdeal := fun h => (v.isPrime.mem_or_mem h).elim hx hy

theorem pow_notMem {v : Pl K} {x : 𝓞 K} (hx : x ∉ v.asIdeal) (n : ℕ) :
    x ^ n ∉ v.asIdeal := fun h => hx (v.isPrime.mem_of_pow_mem n h)

theorem one_notMem (v : Pl K) : (1 : 𝓞 K) ∉ v.asIdeal :=
  (Ideal.ne_top_iff_one _).1 v.isPrime.ne_top

/-! ### Products of prime powers -/

/-- `∏_{v ∈ s} v ^ e v`. -/
noncomputable def ppow (s : Finset (Pl K)) (e : Pl K → ℕ) : Ideal (𝓞 K) :=
  ∏ v ∈ s, v.asIdeal ^ e v

theorem ppow_ne_bot (s : Finset (Pl K)) (e : Pl K → ℕ) : ppow s e ≠ ⊥ :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ v.ne_bot

theorem mem_ppow {s : Finset (Pl K)} {e : Pl K → ℕ} {x : 𝓞 K} :
    x ∈ ppow s e ↔ ∀ v ∈ s, x ∈ v.asIdeal ^ e v := by
  have := inf_pow_eq_prod s e (fun v => v) fun _ _ _ _ h => h
  rw [ppow, ← this]
  simp [Submodule.mem_finsetInf]

theorem ppow_le_iff {s : Finset (Pl K)} {e : Pl K → ℕ} {v : Pl K} :
    ppow s e ≤ v.asIdeal ↔ v ∈ s ∧ e v ≠ 0 := by
  rw [ppow, ← dvd_iff_le, v.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨w, hw, hd⟩
    have hne : e w ≠ 0 := by
      rintro h0; rw [h0, pow_zero] at hd; exact v.prime.not_dvd_one hd
    have := v.prime.dvd_of_dvd_pow hd
    obtain rfl : v = w := HeightOneSpectrum.ext
      (w.isMaximal.eq_of_le v.isPrime.ne_top (le_of_dvd this)).symm
    exact ⟨hw, hne⟩
  · rintro ⟨hv, hne⟩
    exact ⟨v, hv, dvd_pow_self _ hne⟩

/-- `v ^ n` divides `ppow s e` iff `n ≤ e v` (for `v ∈ s`). -/
theorem pow_dvd_ppow_iff [DecidableEq (Pl K)] {s : Finset (Pl K)} {e : Pl K → ℕ} {v : Pl K}
    (hv : v ∈ s) (n : ℕ) : v.asIdeal ^ n ∣ ppow s e ↔ n ≤ e v := by
  rw [ppow, ← Finset.mul_prod_erase s _ hv]
  have hnd : ¬ v.asIdeal ∣ ∏ w ∈ s.erase v, w.asIdeal ^ e w := fun h =>
    Finset.notMem_erase v s (ppow_le_iff.1 (le_of_dvd h)).1
  constructor
  · intro h
    by_contra hlt
    have h2 := (pow_dvd_pow _ (Nat.succ_le_of_lt (not_le.1 hlt))).trans h
    rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ v.ne_bot)] at h2
    exact hnd h2
  · intro h
    exact (pow_dvd_pow _ h).trans (dvd_mul_right _ _)

theorem ord_of_span_eq {s : Finset (Pl K)} {e : Pl K → ℕ} {x : 𝓞 K}
    (h : span {x} = ppow s e) {v : Pl K} (hv : v ∈ s) : ord v x = e v := by
  classical
  have hx : x ≠ 0 := by rintro rfl; exact ppow_ne_bot s e (by simpa using h.symm)
  refine ((ord_eq_iff (n := e v)).2 ⟨?_, ?_⟩).2
  · rw [← dvd_span_singleton, h, pow_dvd_ppow_iff hv]
  · rw [← dvd_span_singleton, h, pow_dvd_ppow_iff hv]; omega

theorem notMem_of_span_eq {s : Finset (Pl K)} {e : Pl K → ℕ} {x : 𝓞 K}
    (h : span {x} = ppow s e) {v : Pl K} (hv : v ∉ s) : x ∉ v.asIdeal := by
  rw [← dvd_span_singleton, h, dvd_iff_le, ppow_le_iff]; exact fun h => hv h.1

theorem absNorm_ppow (s : Finset (Pl K)) (e : Pl K → ℕ) :
    absNorm (ppow s e) = ∏ v ∈ s, absNorm v.asIdeal ^ e v := by
  simp [ppow, map_prod]

theorem two_le_absNorm (v : Pl K) : 2 ≤ absNorm v.asIdeal := by
  have h0 : absNorm v.asIdeal ≠ 0 := mt absNorm_eq_zero_iff.1 v.ne_bot
  have h1 : absNorm v.asIdeal ≠ 1 := mt absNorm_eq_one_iff.1 v.isPrime.ne_top
  omega

theorem one_le_absNorm {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : (1 : ℝ) ≤ absNorm I := by
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (mt absNorm_eq_zero_iff.1 hI)

theorem nm_coe (x : 𝓞 K) : nm (x : K) = absNorm (span {x}) := by
  rw [nm_eq, absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, ← _root_.Algebra.coe_norm_int]
  simp

theorem one_le_nm {x : 𝓞 K} (hx : x ≠ 0) : 1 ≤ nm (x : K) := by
  rw [nm_coe]; exact one_le_absNorm (by simpa using hx)

/-! ### Generators -/

theorem exists_gen_pow {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) {n : ℕ} (hn : classNumber K ∣ n) :
    ∃ x : 𝓞 K, x ≠ 0 ∧ span {x} = I ^ n := by
  have hI' : I ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero hI
  obtain ⟨m, rfl⟩ := hn
  have : ClassGroup.mk0 (⟨I, hI'⟩ ^ (classNumber K * m) : nonZeroDivisors (Ideal (𝓞 K))) = 1 := by
    rw [map_pow, pow_mul, classNumber, pow_card_eq_one, one_pow]
  obtain ⟨x, hx⟩ := (ClassGroup.mk0_eq_one_iff _).1 this
  have hx' : span {x} = I ^ (classNumber K * m) := hx.symm
  refine ⟨x, ?_, hx'⟩
  rintro rfl
  exact pow_ne_zero _ hI (by simpa using hx'.symm)

/-! ### Congruences -/

theorem exists_crt (s : Finset (Pl K)) (e : Pl K → ℕ) (x : Pl K → 𝓞 K) :
    ∃ y : 𝓞 K, ∀ v ∈ s, y - x v ∈ v.asIdeal ^ e v :=
  exists_forall_sub_mem_ideal (s := s) (·.asIdeal) e (fun v _ => v.prime)
    (fun _ _ _ _ h h' => h (HeightOneSpectrum.ext h')) fun v => x v

/-- An element outside `v` is invertible modulo `v ^ n`. -/
theorem exists_inv_mod {v : Pl K} {a : 𝓞 K} (ha : a ∉ v.asIdeal) (n : ℕ) :
    ∃ b : 𝓞 K, b * a - 1 ∈ v.asIdeal ^ n := by
  obtain ⟨b, i, hi, hb⟩ := v.isMaximal.exists_inv ha
  refine ⟨b * ∑ i ∈ Finset.range n, (1 - b * a) ^ i, ?_⟩
  have h1 : 1 - b * a ∈ v.asIdeal := by rw [← hb]; simpa using hi
  have h2 := geom_sum_mul_neg (1 - b * a) n

  rw [show b * (∑ i ∈ Finset.range n, (1 - b * a) ^ i) * a - 1 = -((1 - b * a) ^ n) by
    linear_combination h2]
  exact neg_mem (pow_mem_pow h1 n)

/-! ### Congruence depth -/

/-- A depth at which congruences determine square classes of units. -/
noncomputable def depth (v : Pl K) : ℕ := 2 * ord v 2 + 2

theorem two_ne_zero' : (2 : 𝓞 K) ≠ 0 := two_ne_zero

theorem val_four (v : Pl K) :
    v.intValuation 4 = WithZero.exp (-((2 * ord v 2 : ℕ) : ℤ)) := by
  rw [show (4 : 𝓞 K) = 2 * 2 by norm_num, val_eq_ord v (by norm_num),
    ord_mul v two_ne_zero' two_ne_zero', two_mul]

theorem val_lt_four {v : Pl K} {x : 𝓞 K} (h : x ∈ v.asIdeal ^ depth v) :
    v.intValuation x < v.intValuation 4 := by
  refine lt_of_le_of_lt ((v.intValuation_le_pow_iff_mem x _).2 h) ?_
  rw [val_four, WithZero.exp_lt_exp, depth]; omega

theorem mem_of_mem_depth {v : Pl K} {x : 𝓞 K} (h : x ∈ v.asIdeal ^ depth v) :
    x ∈ v.asIdeal := pow_le_self (by simp [depth]) h

/-- `x` is a square in `k_v`. -/
def LocSq (v : Pl K) (x : K) : Prop := IsSquare (algebraMap K (v.adicCompletion K) x)

theorem val_loc (v : Pl K) (x : K) :
    Valued.v (algebraMap K (v.adicCompletion K) x) = v.valuation K x :=
  valuedAdicCompletion_eq_valuation' v x

theorem val_loc_int (v : Pl K) (x : 𝓞 K) :
    Valued.v (algebraMap K (v.adicCompletion K) (x : K)) = v.intValuation x := by
  rw [val_loc]; exact v.valuation_of_algebraMap x

/-- Elements of order one are not squares in `k_v`. -/
theorem OrdOne.not_locSq {v : Pl K} {x : 𝓞 K} (h : OrdOne v x) : ¬ LocSq v x := by
  rintro ⟨r, hr⟩
  have := congrArg Valued.v hr
  rw [val_loc_int, h.val, map_mul] at this
  have h0 : Valued.v r ≠ 0 := fun h0 => by rw [h0, mul_zero] at this; exact WithZero.exp_ne_zero this
  rw [← WithZero.exp_log h0, ← WithZero.exp_add, WithZero.exp_inj] at this
  omega

theorem LocSq.isSquare {v : Pl K} {x : K} (h : IsSquare x) : LocSq v x :=
  h.map (algebraMap K (v.adicCompletion K))

end QuaternionKernel.Mass
