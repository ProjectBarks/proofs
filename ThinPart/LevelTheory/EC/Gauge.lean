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

-- Taken from an earlier Lean development on super-approximation from the same proof search.

public import ThinPart.LevelTheory.EC.BCH

@[expose] public section

set_option linter.all false

/-!
# Filtrations with controlled denominators

A `Filt A` is a decreasing multiplicative filtration of a `ℚ`-algebra by additive subgroups
in which division by `n!` lowers the level by at most `n - 1`; the model is `p^i M_d(ℤ_p)`
inside `M_d(ℚ_p)` or `M_d(ℚ)`.

On truncated series, `V.G c m` consists of the series of order at least `m` whose `n`-th
coefficient lies in `F (c + 1 + n)`. A product of `k` factors gains `k - 1` levels, which pays
for one division by `k !`. So the gauge absorbs all denominators of the exponential and
logarithm, and we prove the standard first-order expansions in it.
-/

namespace LevelTheory.EC

open Finset Ser

noncomputable section

/-- The `i`-th term of the logarithm of `1 + u`. -/
def lterm {B : Type*} [Ring B] [Algebra ℚ B] (u : B) (i : ℕ) : B :=
  ((-1 : ℚ) ^ (i + 1) / i) • u ^ i

/-- A filtration in which dividing by `n !` costs less than `n` levels. -/
structure Filt (A : Type*) [Ring A] [Algebra ℚ A] where
  F : ℤ → AddSubgroup A
  anti : Antitone F
  one_mem : (1 : A) ∈ F 0
  mul_mem : ∀ {i j : ℤ} {x y : A}, x ∈ F i → y ∈ F j → x * y ∈ F (i + j)
  div_mem : ∀ {i : ℤ} {x : A} (n : ℕ), 1 ≤ n → x ∈ F i →
    (n.factorial : ℚ)⁻¹ • x ∈ F (i - n + 1)

namespace Filt
variable {A : Type*} [Ring A] [Algebra ℚ A] (V : Filt A)

theorem le {i j : ℤ} {x : A} (h : x ∈ V.F i) (hij : j ≤ i) : x ∈ V.F j := V.anti hij h

theorem mul' {i j k : ℤ} {x y : A} (hx : x ∈ V.F i) (hy : y ∈ V.F j) (hk : k ≤ i + j) :
    x * y ∈ V.F k := V.le (V.mul_mem hx hy) hk

theorem pow_mem {i : ℤ} {x : A} (hx : x ∈ V.F i) (n : ℕ) : x ^ n ∈ V.F (n * i) := by
  induction n with
  | zero => simpa using V.one_mem
  | succ n ih => rw [pow_succ]; exact V.mul' ih hx (by push_cast; linarith)

/-- Dividing by a divisor of `n !`. -/
theorem div_dvd {i : ℤ} {x : A} {n k : ℕ} (hn : 1 ≤ n) (hk : k ∣ n.factorial) (hx : x ∈ V.F i) :
    (k : ℚ)⁻¹ • x ∈ V.F (i - n + 1) := by
  obtain ⟨r, hr⟩ := hk
  have hk0 : k ≠ 0 := by rintro rfl; simp at hr; exact n.factorial_ne_zero hr
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact n.factorial_ne_zero hr
  have := (V.F _).nsmul_mem (V.div_mem n hn hx) r
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, hr] at this
  convert this using 2
  push_cast
  field_simp

variable {K : ℕ}

/-- The gauge on truncated series. -/
def G (c : ℤ) (m : ℕ) : AddSubgroup (Ser K A) where
  carrier := {u | Ord m u ∧ ∀ n : ℕ, cf n u ∈ V.F (c + 1 + n)}
  add_mem' ha hb := ⟨ha.1.add hb.1, fun n => by rw [cf_add]; exact add_mem (ha.2 n) (hb.2 n)⟩
  zero_mem' := ⟨Ord.zero m, fun n => by rw [cf_zero]; exact zero_mem _⟩
  neg_mem' ha := ⟨ha.1.neg, fun n => by rw [cf_neg]; exact neg_mem (ha.2 n)⟩

variable {V} {c d e : ℤ} {m m' k : ℕ} {u v w g g' : Ser K A}

theorem G_ord (h : u ∈ V.G c m) : Ord m u := h.1
theorem G_cf (h : u ∈ V.G c m) (n : ℕ) : cf n u ∈ V.F (c + 1 + n) := h.2 n

theorem G_le (h : u ∈ V.G c m) (hc : d ≤ c) (hm : k ≤ m) : u ∈ V.G d k :=
  ⟨h.1.mono' hm, fun n => V.le (h.2 n) (by omega)⟩

theorem G_mul (hu : u ∈ V.G c m) (hv : v ∈ V.G d m') : u * v ∈ V.G (c + d + 1) (m + m') := by
  refine ⟨hu.1.mul hv.1, fun n => ?_⟩
  by_cases hn : n < K
  · rw [cf_mul hn]
    refine sum_mem fun i hi => ?_
    have := mem_range.1 hi
    exact V.mul' (hu.2 i) (hv.2 (n - i)) (by omega)
  · rw [cf_of_le (not_lt.1 hn)]; exact zero_mem _

theorem G_mul' {f : ℤ} (hu : u ∈ V.G c m) (hv : v ∈ V.G d m') (hc : f ≤ c + d + 1)
    (hm : k ≤ m + m') : u * v ∈ V.G f k := G_le (G_mul hu hv) hc hm

theorem G_pow (hu : u ∈ V.G c 1) (i : ℕ) : u ^ (i + 1) ∈ V.G ((i + 1) * c + i) (i + 1) := by
  induction i with
  | zero => simpa using hu
  | succ i ih => rw [pow_succ]; exact G_mul' ih hu (by push_cast; linarith) le_rfl

theorem G_mono1 {x : A} (hx : x ∈ V.F (c + 2)) : (Ser.mono 1 x : Ser K A) ∈ V.G c 1 := by
  refine ⟨ord_mono x, fun n => ?_⟩
  rw [cf_mono]
  split_ifs with h
  · obtain ⟨rfl, -⟩ := h; exact V.le hx (by push_cast; omega)
  · exact zero_mem _

/-- Division by a divisor of `(k+1) !` costs `k` levels. -/
theorem G_div (hu : u ∈ V.G (c + k) m) {r : ℕ} (hr : r ∣ (k + 1).factorial) :
    (r : ℚ)⁻¹ • u ∈ V.G c m := by
  refine ⟨hu.1.smul _, fun n => ?_⟩
  rw [cf_smul]
  exact V.le (V.div_dvd (Nat.le_add_left 1 k) hr (hu.2 n)) (by push_cast; omega)

theorem G_dpow (hu : u ∈ V.G c 1) (i : ℕ) : dpow u (i + 1) ∈ V.G ((i + 1) * c) (i + 1) :=
  G_div (G_pow hu i) dvd_rfl

theorem G_dpow' (hc : 0 ≤ c) (hu : u ∈ V.G c 1) {i j : ℕ} (hj : j ≤ i + 1) :
    dpow u (i + 1) ∈ V.G (j * c) j :=
  G_le (G_dpow hu i) (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hc) hj

/-- The tail of the exponential from degree `j + 1` on. -/
theorem G_ex_tail (hc : 0 ≤ c) (hu : u ∈ V.G c 1) (j : ℕ) :
    ex u - ∑ i ∈ range (j + 1), dpow u i ∈ V.G ((j + 1) * c) (j + 1) := by
  have e1 : ex u = ∑ i ∈ range (j + 1 + (K + 1)), dpow u i :=
    IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (by omega) hu.1.pow_eq_zero)
  rw [e1, sum_range_add, add_sub_cancel_left]
  refine sum_mem fun i _ => ?_
  rw [Nat.add_right_comm]
  exact G_le (G_dpow' hc hu (i := j + i) (j := j + 1) (by omega)) (by push_cast; rfl) le_rfl

theorem G_ex_sub_one (hc : 0 ≤ c) (hu : u ∈ V.G c 1) : ex u - 1 ∈ V.G c 1 := by
  have := G_ex_tail hc hu 0
  simpa [dpow] using this

theorem dpow_zero (u : Ser K A) : dpow u 0 = 1 := by simp [dpow]
theorem dpow_one (u : Ser K A) : dpow u 1 = u := by simp [dpow]

theorem G_ex_rem (hc : 0 ≤ c) (hu : u ∈ V.G c 1) : ex u - 1 - u ∈ V.G (c + c) 2 := by
  have := G_ex_tail hc hu 1
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, dpow_zero, dpow_one] at this
  rw [sub_sub]
  exact G_le this (by push_cast; linarith) le_rfl


theorem lg_eq_lterm (hg : Ord 1 (g - 1)) (j : ℕ) :
    lg g = ∑ i ∈ range (j + (K + 1)), lterm (g - 1) i :=
  IsNilpotent.log_eq_sum (pow_eq_zero_of_le (by omega) hg.pow_eq_zero)

theorem G_lterm {i : ℕ} (h : u ∈ V.G (c + i) m) :
    ((-1 : ℚ) ^ (i + 1 + 1) / (i + 1 : ℕ)) • u ∈ V.G c m := by
  have := G_div h (Nat.dvd_factorial i.succ_pos le_rfl)
  rw [div_eq_inv_mul, mul_smul]
  rcases neg_one_pow_eq_or ℚ (i + 1 + 1) with h1 | h1 <;> rw [h1]
  · rwa [one_smul]
  · rwa [neg_one_smul, smul_neg, neg_mem_iff]

theorem G_lterm' (hc : 0 ≤ c) (hu : u ∈ V.G c 1) {i j : ℕ} (hj : j ≤ i + 1) :
    lterm u (i + 1) ∈ V.G (j * c) j :=
  G_le (G_lterm (G_pow hu i)) (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hc) hj

theorem G_lg (hc : 0 ≤ c) (hg : g - 1 ∈ V.G c 1) : lg g ∈ V.G c 1 := by
  rw [lg_eq_lterm hg.1 1, sum_range_add]
  simp only [range_one, sum_singleton, add_comm 1]
  have : lterm (g - 1) 0 = 0 := by simp [lterm]
  rw [this, zero_add]
  exact sum_mem fun i _ => by simpa using G_lterm' hc hg (i := i) (j := 1) (by omega)

theorem G_lg_rem (hc : 0 ≤ c) (hg : g - 1 ∈ V.G c 1) : lg g - (g - 1) ∈ V.G (c + c) 2 := by
  rw [lg_eq_lterm hg.1 2, sum_range_add]
  have : ∑ i ∈ range 2, lterm (g - 1) i = g - 1 := by norm_num [lterm, sum_range_succ]
  rw [this, add_sub_cancel_left]
  simp only [add_comm 2]
  exact sum_mem fun i _ => G_le (G_lterm' hc hg (i := i + 1) (j := 2) (by omega)) (by push_cast; linarith)
    le_rfl

theorem G_mul_sub_one (hc : 0 ≤ c) (hg : g - 1 ∈ V.G c 1) (hg' : g' - 1 ∈ V.G c 1) :
    g * g' - 1 ∈ V.G c 1 := by
  have : g * g' - 1 = (g - 1) * (g' - 1) + (g - 1) + (g' - 1) := by noncomm_ring
  rw [this]
  exact add_mem (add_mem (G_mul' hg hg' (by omega) (by omega)) hg) hg'

/-! ### Differences -/

theorem G_pow_sub (hu : u ∈ V.G c 1) (hv : v ∈ V.G c 1) (h : u - v ∈ V.G d 1) (i : ℕ) :
    u ^ (i + 1) - v ^ (i + 1) ∈ V.G (d + i * c + i) (i + 1) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have : u ^ (i + 1 + 1) - v ^ (i + 1 + 1) =
        (u ^ (i + 1) - v ^ (i + 1)) * u + v ^ (i + 1) * (u - v) := by
      rw [pow_succ u (i + 1), pow_succ v (i + 1)]; noncomm_ring
    rw [this]
    exact add_mem (G_mul' ih hu (by push_cast; linarith) le_rfl)
      (G_mul' (G_pow hv i) h (by push_cast; linarith) le_rfl)

theorem G_dpow_sub (hc : 0 ≤ c) (hu : u ∈ V.G c 1) (hv : v ∈ V.G c 1) (h : u - v ∈ V.G d 1)
    {i j : ℕ} (hj : j ≤ i) :
    dpow u (i + 1) - dpow v (i + 1) ∈ V.G (d + j * c) (j + 1) := by
  rw [dpow, dpow, ← smul_sub]
  exact G_le (G_div (G_pow_sub hu hv h i) dvd_rfl)
    (by gcongr) (by omega)

theorem G_ex_sub (hc : 0 ≤ c) (hu : u ∈ V.G c 1) (hv : v ∈ V.G c 1) (h : u - v ∈ V.G d 1) :
    ex u - ex v ∈ V.G d 1 := by
  rw [ex_eq_dpow hu.1, ex_eq_dpow hv.1, ← sum_sub_distrib, sum_range_succ', dpow_zero,
    dpow_zero, sub_self, add_zero]
  exact sum_mem fun i _ => by simpa using G_dpow_sub hc hu hv h (i := i) (Nat.zero_le _)

theorem G_ex_sub_rem (hc : 0 ≤ c) (hu : u ∈ V.G c 1) (hv : v ∈ V.G c 1)
    (h : u - v ∈ V.G d 1) : ex u - ex v - (u - v) ∈ V.G (d + c) 2 := by
  have e1 : ∀ {w : Ser K A}, Ord 1 w → ex w = ∑ i ∈ range (K + 2), dpow w i := fun hw =>
    IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (by omega) hw.pow_eq_zero)
  have : ex u - ex v - (u - v) = ∑ i ∈ range K, (dpow u (i + 2) - dpow v (i + 2)) := by
    rw [e1 hu.1, e1 hv.1, ← sum_sub_distrib, sum_range_succ', sum_range_succ']
    simp [dpow_zero, dpow_one]
  rw [this]
  exact sum_mem fun i _ => by simpa using G_dpow_sub hc hu hv h (i := i + 1) (j := 1) (by omega)

theorem G_lg_sub (hc : 0 ≤ c) (hg : g - 1 ∈ V.G c 1) (hg' : g' - 1 ∈ V.G c 1)
    (h : g - g' ∈ V.G d 1) : lg g - lg g' ∈ V.G d 1 := by
  rw [lg_eq_lterm hg.1 0, lg_eq_lterm hg'.1 0, ← sum_sub_distrib, zero_add, sum_range_succ']
  have h0 : lterm (g - 1) 0 - lterm (g' - 1) 0 = 0 := by simp [lterm]
  rw [h0, add_zero]
  refine sum_mem fun i _ => ?_
  have h' : g - 1 - (g' - 1) ∈ V.G d 1 := by rwa [sub_sub_sub_cancel_right]
  rw [lterm, lterm, ← smul_sub]
  exact G_le (G_lterm (G_pow_sub hg hg' h' i)) (by nlinarith [(Nat.cast_nonneg i : (0 : ℤ) ≤ i)])
    (by omega)

/-! ### Products and commutators -/

theorem G_pow_add_sub (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : u ∈ V.G c 1) (hv : v ∈ V.G d 1) (i : ℕ) :
    (u + v) ^ (i + 1) - u ^ (i + 1) - v ^ (i + 1) ∈ V.G (c + d + i) (i + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have : (u + v) ^ (i + 1 + 1) - u ^ (i + 1 + 1) - v ^ (i + 1 + 1) =
        ((u + v) ^ (i + 1) - u ^ (i + 1) - v ^ (i + 1)) * (u + v) + u ^ (i + 1) * v +
          v ^ (i + 1) * u := by
      rw [pow_succ (u + v) (i + 1), pow_succ u (i + 1), pow_succ v (i + 1)]; noncomm_ring
    rw [this, mul_add]
    have hi : (0 : ℤ) ≤ i := Nat.cast_nonneg i
    push_cast
    exact add_mem (add_mem (add_mem (G_mul' ih hu (by omega) le_rfl)
      (G_mul' ih hv (by omega) le_rfl))
      (G_mul' (G_pow hu i) hv (by nlinarith) le_rfl))
      (G_mul' (G_pow hv i) hu (by nlinarith) le_rfl)

/-- `log (exp u exp v) ≡ u + v`. -/
theorem G_lg_mul (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : u ∈ V.G c 1) (hv : v ∈ V.G d 1) :
    lg (ex u * ex v) - (u + v) ∈ V.G (c + d) 1 := by
  have hu0 := G_le hu hc le_rfl
  have hv0 := G_le hv hd le_rfl
  have huv := add_mem hu0 hv0
  have h1 : ex (u + v) - ex u - ex v + 1 ∈ V.G (c + d) 1 := by
    have : ex (u + v) - ex u - ex v + 1 =
        ∑ i ∈ range K, (dpow (u + v) (i + 1) - dpow u (i + 1) - dpow v (i + 1)) := by
      rw [ex_eq_dpow huv.1, ex_eq_dpow hu.1, ex_eq_dpow hv.1, sum_range_succ', sum_range_succ',
        sum_range_succ']
      simp only [dpow_zero, sum_sub_distrib]
      abel
    rw [this]
    refine sum_mem fun i _ => ?_
    simp only [dpow, ← smul_sub]
    exact G_le (G_div (G_pow_add_sub hc hd hu hv i) dvd_rfl) le_rfl (by omega)
  have h2 : ex u * ex v - ex (u + v) ∈ V.G (c + d) 1 := by
    have := sub_mem (G_mul' (G_ex_sub_one hc hu) (G_ex_sub_one hd hv) (by omega) (k := 1)
      (by omega)) h1
    convert this using 1
    noncomm_ring
  have := G_lg_sub le_rfl (G_mul_sub_one le_rfl (G_ex_sub_one le_rfl hu0)
    (G_ex_sub_one le_rfl hv0)) (G_ex_sub_one le_rfl huv) h2
  rwa [lg_ex huv.1] at this

/-- `log (exp (u + w) exp (-u)) ≡ w`. -/
theorem G_lg_mul_neg (hc : 0 ≤ c) (hcd : c ≤ d) (hu : u ∈ V.G c 1) (hw : w ∈ V.G d 1) :
    lg (ex (u + w) * ex (-u)) - w ∈ V.G (d + c) 1 := by
  have hw' := G_le hw hcd le_rfl
  have huw := add_mem hu hw'
  have hdiff : u + w - u ∈ V.G d 1 := by rwa [add_sub_cancel_left]
  have hnu := neg_mem hu
  have e1 : ex (u + w) * ex (-u) - 1 = (ex (u + w) - ex u) * ex (-u) := by
    rw [sub_mul, ex_mul_neg hu.1]
  have hP := G_ex_sub hc huw hu hdiff
  have hg : ex (u + w) * ex (-u) - 1 ∈ V.G d 1 := by
    rw [e1, show (ex (u + w) - ex u) * ex (-u) =
      (ex (u + w) - ex u) * (ex (-u) - 1) + (ex (u + w) - ex u) by noncomm_ring]
    exact add_mem (G_mul' hP (G_ex_sub_one hc hnu) (by omega) (by omega)) hP
  have h2 : ex (u + w) * ex (-u) - ex w ∈ V.G (d + c) 1 := by
    have a1 := G_ex_sub_rem hc huw hu hdiff
    rw [add_sub_cancel_left] at a1
    have a2 := G_le (G_mul hP (G_ex_sub_one hc hnu)) (d := d + c) (by omega) le_rfl
    have a3 := G_ex_rem (hc.trans hcd) hw
    have := sub_mem (add_mem a1 a2) (G_le a3 (by omega) le_rfl)
    have e2 : ex (u + w) * ex (-u) - ex w = ex (u + w) - ex u - w +
        (ex (u + w) - ex u) * (ex (-u) - 1) - (ex w - 1 - w) := by
      rw [← sub_sub_sub_cancel_right _ _ 1, e1]; noncomm_ring
    rw [e2]; exact G_le this le_rfl (by omega)
  have := G_lg_sub hc (G_le hg hcd le_rfl) (G_ex_sub_one hc hw') h2
  rwa [lg_ex hw.1] at this

theorem G_rad (hu : u ∈ V.G c 1) (hw : w ∈ V.G d 1) (j : ℕ) :
    rad u j w ∈ V.G (d + j * c + j) (j + 1) := by
  induction j with
  | zero => simpa [rad] using hw
  | succ j ih =>
    rw [rad]
    exact sub_mem (G_mul' ih hu (by push_cast; linarith) le_rfl)
      (G_mul' hu ih (by push_cast; linarith) (by omega))

theorem G_radp (hc : 0 ≤ c) (hu : u ∈ V.G c 1) (hw : w ∈ V.G d 1) {i j : ℕ} (hj : j ≤ i) :
    radp u i w ∈ V.G (d + j * c) (j + 1) :=
  G_le (G_div (G_rad hu hw i) (Nat.factorial_dvd_factorial (Nat.le_succ i))) (by gcongr)
    (by omega)

theorem G_conj (hc : 0 ≤ c) (hu : u ∈ V.G c 1) (hw : w ∈ V.G d 1) : conj u w ∈ V.G d 1 :=
  sum_mem fun i _ => by simpa using G_radp hc hu hw (i := i) (Nat.zero_le _)

theorem G_conj_sub (hc : 0 ≤ c) (hu : u ∈ V.G c 1) (hw : w ∈ V.G d 1) :
    conj u w - w ∈ V.G (d + c) 1 := by
  rw [conj, sum_range_succ']
  have : radp u 0 w = w := by simp [radp, rad]
  rw [this, add_sub_cancel_right]
  exact sum_mem fun i _ => G_le (by simpa using G_radp hc hu hw (i := i + 1) (j := 1) (by omega))
    le_rfl (by omega)

theorem G_conj_rem (hc : 0 ≤ c) (hu : u ∈ V.G c 1) (hw : w ∈ V.G d 1) :
    conj u w - w - (w * u - u * w) ∈ V.G (d + c + c) 1 := by
  have : conj u w - w - (w * u - u * w) = ∑ i ∈ range K, radp u (i + 2) w := by
    have h0 : radp u (K + 1) w = 0 :=
      ((ord_rad hu.1 hw.1 (K + 1)).mono' (by omega)).eq_zero |> fun h => by rw [radp, h, smul_zero]
    have := sum_range_succ (fun j => radp u j w) (K + 1)
    rw [h0, add_zero, sum_range_succ', sum_range_succ'] at this
    rw [conj, ← this]
    simp [radp, rad]
  rw [this]
  exact sum_mem fun i _ => G_le (G_radp hc hu hw (i := i + 2) (j := 2) (by omega))
    (by push_cast; linarith) (by omega)

theorem ex_conj (hu : Ord 1 u) (hw : Ord 1 w) : ex (conj u w) = ex (-u) * ex w * ex u := by
  have hcj : Ord 1 (conj u w) := Ord.sum fun j _ => ((ord_rad hu hw j).mono' (by omega)).smul _
  rw [ex_eq hcj, ex_eq hw, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  have hp : ∀ i : ℕ, conj u w ^ i = ex (-u) * w ^ i * ex u := fun i => by
    induction i with
    | zero => rw [pow_zero, pow_zero, mul_one, ex_neg_mul hu]
    | succ i ih =>
      rw [pow_succ, ih, pow_succ]
      calc ex (-u) * w ^ i * ex u * conj u w = ex (-u) * w ^ i * (ex u * conj u w) := by
            rw [mul_assoc]
        _ = _ := by rw [← mul_ex hu, ← mul_assoc, mul_assoc (ex (-u))]
  exact hp i

/-- `log [exp u, exp v] ≡ [u, v]`. -/
theorem G_lg_comm (hc : 0 ≤ c) (hd : 0 ≤ d) (he1 : e ≤ c + d + c) (he2 : e ≤ c + d + d)
    (hu : u ∈ V.G c 1) (hv : v ∈ V.G d 1) :
    lg (ex u * ex v * ex (-u) * ex (-v)) - (u * v - v * u) ∈ V.G e 1 := by
  have hnu := neg_mem hu
  have h1 : ex u * ex v * ex (-u) = ex (v + (conj (-u) v - v)) := by
    rw [add_sub_cancel, ex_conj hnu.1 hv.1, neg_neg]
  have hw : conj (-u) v - v ∈ V.G (d + c) 1 := G_conj_sub hc hnu hv
  have h2 := G_lg_mul_neg hd (by omega) hv hw
  have h3 := G_conj_rem hc hnu hv
  have : v * -u - -u * v = u * v - v * u := by noncomm_ring
  rw [this] at h3
  rw [h1]
  have := add_mem (G_le h2 (d := e) (by omega) le_rfl) (G_le h3 (d := e) (by omega) le_rfl)
  rwa [sub_add_sub_cancel] at this

end Filt

end

end LevelTheory.EC
