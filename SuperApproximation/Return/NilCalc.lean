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

public import SuperApproximation.Tools.Combinatorics
public import SuperApproximation.Calculus.ExpCalc
public import TauCeti.RingTheory.Nilpotent.Log

/-!
# The exponential calculus of a nilpotent Lie algebra inside an associative algebra

`R` is a Lie subalgebra of a `ℚ`-algebra `A` generating a nilpotent associative algebra.
`lcs R i` is its lower central series. The exponential identifies `lcs R i` with a group; the
logarithm is additive on `lcs R i` modulo `lcs R (i + 1)` and turns commutators of `lcs R i`
with `R` into brackets modulo `lcs R (i + 2)`. The proofs run in truncated power series, with
elements of `lcs R i` placed in degree `i + 1`.
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Ret

open Finset
open Calculus (Ser Filt texp tlog texp_eq tlog_eq)
open Calculus.Ser (cf mono Ord ev)
open IsNilpotent (exp log)

noncomputable section

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-! ### Filtrations -/

/-- The bracket. -/
def brk (x y : A) : A := x * y - y * x

/-- The span of brackets. -/
def brkS (X Y : Submodule ℚ A) : Submodule ℚ A :=
  Submodule.span ℚ {z | ∃ x ∈ X, ∃ y ∈ Y, z = brk x y}

theorem brk_mem {X Y : Submodule ℚ A} {x y : A} (hx : x ∈ X) (hy : y ∈ Y) : brk x y ∈ brkS X Y :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

theorem brkS_le {X Y Z : Submodule ℚ A} (h : ∀ x ∈ X, ∀ y ∈ Y, brk x y ∈ Z) : brkS X Y ≤ Z :=
  Submodule.span_le.2 (by rintro _ ⟨x, hx, y, hy, rfl⟩; exact h x hx y hy)

omit [Algebra ℚ A] in
theorem brk_swap (x y : A) : brk x y = -brk y x := (neg_sub _ _).symm

/-- The lower central series. -/
def lcs (R : Submodule ℚ A) : ℕ → Submodule ℚ A
  | 0 => R
  | i + 1 => brkS (lcs R i) R

/-- The span of products of at least `k` elements of `R`. -/
def acs (R : Submodule ℚ A) (k : ℕ) : Submodule ℚ A :=
  Submodule.span ℚ {z | ∃ l : List A, k ≤ l.length ∧ (∀ x ∈ l, x ∈ R) ∧ l.prod = z}

/-- A Lie subalgebra generating a nilpotent associative algebra of index `r`. -/
structure NilLie (R : Submodule ℚ A) (r : ℕ) : Prop where
  lie : ∀ x ∈ R, ∀ y ∈ R, brk x y ∈ R
  nil : ∀ l : List A, r ≤ l.length → (∀ x ∈ l, x ∈ R) → l.prod = 0

variable {R : Submodule ℚ A} {r : ℕ}

theorem acs_anti : Antitone (acs R) := fun i j h =>
  Submodule.span_mono (by rintro _ ⟨l, hl, h'⟩; exact ⟨l, h.trans hl, h'⟩)

theorem mem_acs {x : A} (hx : x ∈ R) : x ∈ acs R 1 :=
  Submodule.subset_span ⟨[x], le_rfl, by simpa using hx, by simp⟩

theorem one_acs : (1 : A) ∈ acs R 0 := Submodule.subset_span ⟨[], le_rfl, by simp, rfl⟩

theorem mul_acs {i j : ℕ} {x y : A} (hx : x ∈ acs R i) (hy : y ∈ acs R j) : x * y ∈ acs R (i + j) := by
  have : acs R i * acs R j ≤ acs R (i + j) := by
    rw [acs, acs, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨l, hl, hl', rfl⟩, _, ⟨m, hm, hm', rfl⟩, rfl⟩
    exact ⟨l ++ m, by simp; omega, by simp only [List.mem_append]; rintro z (h | h); exacts [hl' z h, hm' z h],
      List.prod_append⟩
  exact this (Submodule.mul_mem_mul hx hy)

theorem brk_acs {i j k : ℕ} {x y : A} (hx : x ∈ acs R i) (hy : y ∈ acs R j) (h : k ≤ i + j) :
    brk x y ∈ acs R k :=
  sub_mem (acs_anti h (mul_acs hx hy)) (acs_anti (by omega) (mul_acs hy hx))

theorem lcs_le_acs (i : ℕ) : lcs R i ≤ acs R (i + 1) := by
  induction i with
  | zero => exact fun x hx => mem_acs hx
  | succ i ih => exact brkS_le fun x hx y hy => brk_acs (ih hx) (mem_acs hy) le_rfl

/-- Induction on brackets. -/
theorem brkS_ind {X Y : Submodule ℚ A} {P : A → Prop} (h : ∀ x ∈ X, ∀ y ∈ Y, P (brk x y))
    (h0 : P 0) (ha : ∀ x y, P x → P y → P (x + y)) (hs : ∀ (c : ℚ) x, P x → P (c • x)) {z : A}
    (hz : z ∈ brkS X Y) : P z := by
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨x, hx, y, hy, rfl⟩ := hz; exact h x hx y hy
  | zero => exact h0
  | add x y _ _ hx hy => exact ha x y hx hy
  | smul c x _ hx => exact hs c x hx

namespace NilLie
variable (h : NilLie R r)
include h

theorem acs_bot {k : ℕ} (hk : r ≤ k) : acs R k = ⊥ :=
  eq_bot_iff.2 (Submodule.span_le.2 (by rintro _ ⟨l, hl, hl', rfl⟩; exact h.nil l (hk.trans hl) hl'))

theorem lcs_bot {i : ℕ} (hi : r ≤ i) : lcs R i = ⊥ :=
  eq_bot_iff.2 ((lcs_le_acs i).trans (h.acs_bot (by omega)).le)

theorem lcs_succ_le (i : ℕ) : lcs R (i + 1) ≤ lcs R i := by
  induction i with
  | zero => exact brkS_le h.lie
  | succ i ih => exact brkS_le fun x hx y hy => brk_mem (ih hx) hy

theorem lcs_anti : Antitone (lcs R) := antitone_nat_of_succ_le h.lcs_succ_le

theorem lcs_le (i : ℕ) : lcs R i ≤ R := h.lcs_anti (Nat.zero_le i)

theorem brk_lcs (j : ℕ) : ∀ i, ∀ x ∈ lcs R i, ∀ y ∈ lcs R j, brk x y ∈ lcs R (i + j + 1) := by
  induction j with
  | zero => exact fun i x hx y hy => brk_mem hx hy
  | succ j ih =>
    intro i x hx y hy
    refine brkS_ind (P := fun y => brk x y ∈ lcs R (i + (j + 1) + 1)) (fun a ha b hb => ?_) ?_
      (fun y z hy hz => ?_) (fun c y hy => ?_) hy
    · have e : brk x (brk a b) = brk (brk x a) b + brk a (brk x b) := by unfold brk; noncomm_ring
      rw [e]
      refine add_mem (brk_mem (ih i x hx a ha) hb) ?_
      rw [brk_swap, show i + (j + 1) + 1 = i + 1 + j + 1 by omega]
      exact neg_mem (ih (i + 1) _ (brk_mem hx hb) a ha)
    · simp [brk]
    · rw [show brk x (y + z) = brk x y + brk x z by unfold brk; noncomm_ring]; exact add_mem hy hz
    · rw [show brk x (c • y) = c • brk x y by unfold brk; rw [mul_smul_comm, smul_mul_assoc, smul_sub]]
      exact Submodule.smul_mem _ c hy

theorem pow_eq {x : A} (hx : x ∈ acs R 1) {n : ℕ} (hn : r ≤ n) : x ^ n = 0 := by
  have : ∀ n, x ^ n ∈ acs R n := fun n => by
    induction n with
    | zero => rw [pow_zero]; exact one_acs
    | succ n ih => rw [pow_succ]; exact mul_acs ih hx
  have := this n
  rwa [h.acs_bot hn, Submodule.mem_bot] at this

end NilLie

/-! ### The calculus in truncated series -/

section Series
variable {K : ℕ}

/-- Series of order at least `k`. -/
def ordS (K : ℕ) (A : Type*) [Ring A] [Algebra ℚ A] (k : ℕ) : Submodule ℚ (Ser K A) where
  carrier := {u | Ord k u}
  add_mem' := Ord.add
  zero_mem' := Ord.zero k
  smul_mem' c _ h := Ord.smul h c

/-- The order filtration, stretched by the factor `8`. -/
def ordF (K : ℕ) (A : Type*) [Ring A] [Algebra ℚ A] : Filt (Ser K A) where
  F j := (ordS K A ((j + 7) / 8).toNat).toAddSubgroup
  anti i j h u hu := Ord.mono' (m := ((j + 7) / 8).toNat) hu (by omega)
  one_mem := Ord.of_zero _
  mul_mem {i j x y} hx hy := Ord.mono' (Ord.mul (m := ((i + 7) / 8).toNat)
    (m' := ((j + 7) / 8).toNat) hx hy) (by omega)
  div_mem {i x} n _ hx := Ord.mono' (Ord.smul (m := ((i + 7) / 8).toNat) hx _) (by omega)

theorem mem_ordF {a : ℕ} {u : Ser K A} (hu : Ord a u) : u ∈ (ordF K A).F (8 * a) :=
  Ord.mono' hu (by omega)

theorem ord_of_ordF {a : ℕ} {j : ℤ} {u : Ser K A} (hu : u ∈ (ordF K A).F j) (hj : 8 * a - 7 ≤ j) :
    Ord a u := Ord.mono' (m := ((j + 7) / 8).toNat) hu (by omega)

theorem eq_of_ordF {u v : Ser K A} (h : u - v ∈ (ordF K A).F ((8 * K + 8 : ℕ) : ℤ)) : u = v :=
  sub_eq_zero.1 (ord_of_ordF (a := K) h (by omega)).eq_zero

theorem texp_eq_exp {B : Type*} [Ring B] [Algebra ℚ B] {n : ℕ} {x : B} (hx : x ^ (n + 1) = 0) :
    texp n x = exp x := (IsNilpotent.exp_eq_sum hx).symm

theorem tlog_eq_log {B : Type*} [Ring B] [Algebra ℚ B] {n : ℕ} {x : B}
    (hx : (x - 1) ^ (n + 1) = 0) : tlog n x = log x := (IsNilpotent.log_eq_sum hx).symm

theorem texp_ser {u : Ser K A} (hu : Ord 1 u) : texp (8 * K + 8) u = exp u :=
  texp_eq_exp (pow_eq_zero_of_le (by omega) hu.pow_eq_zero)

theorem tlog_ser {g : Ser K A} (hg : Ord 1 (g - 1)) : tlog (8 * K + 8) g = log g :=
  tlog_eq_log (pow_eq_zero_of_le (by omega) hg.pow_eq_zero)

theorem ord_log_mul {u v : Ser K A} (hu : Ord 1 u) (hv : Ord 1 v) : Ord 1 (log (exp u * exp v)) :=
  Calculus.Ser.ord_lg (Calculus.Ser.ord_mul_sub_one (Calculus.Ser.ord_ex hu hu)
    (Calculus.Ser.ord_ex hv hv)) (Calculus.Ser.ord_mul_sub_one (Calculus.Ser.ord_ex hu hu)
    (Calculus.Ser.ord_ex hv hv))

theorem exp_log_mul {u v : Ser K A} (hu : Ord 1 u) (hv : Ord 1 v) :
    exp (log (exp u * exp v)) = exp u * exp v :=
  Calculus.Ser.ex_lg (Calculus.Ser.ord_mul_sub_one (Calculus.Ser.ord_ex hu hu)
    (Calculus.Ser.ord_ex hv hv))

theorem log_mul_mem {L : Submodule ℚ (Ser K A)} (hL : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L)
    {u v : Ser K A} (hu : Ord 1 u) (hv : Ord 1 v) (hu' : u ∈ L) (hv' : v ∈ L) :
    log (exp u * exp v) ∈ L := by
  obtain ⟨z, hz, e⟩ := Filt.tlog_mul_mem_lie (V := ordF K A) (K := 8 * K + 8) (a := 8) hL
    (by omega) (by omega) (mem_ordF hu) (mem_ordF hv) hu' hv'
  rw [texp_ser hu, texp_ser hv, tlog_ser (Calculus.Ser.ord_mul_sub_one (Calculus.Ser.ord_ex hu hu)
    (Calculus.Ser.ord_ex hv hv))] at e
  rwa [eq_of_ordF e]

theorem ord_log_mul_sub {a : ℕ} (ha : 1 ≤ a) (haK : 2 * a ≤ K) {u v : Ser K A} (hu : Ord a u)
    (hv : Ord a v) : Ord (2 * a) (log (exp u * exp v) - (u + v)) := by
  have hu1 := hu.mono' ha
  have hv1 := hv.mono' ha
  have e := Filt.tlog_texp_mul (V := ordF K A) (K := 8 * K + 8) (j := 8 * (2 * a : ℕ) - 2)
    (by omega) (by omega) (by omega) (mem_ordF hu) (mem_ordF hv) (by omega) (by omega)
  rw [texp_ser hu1, texp_ser hv1, tlog_ser (Calculus.Ser.ord_mul_sub_one
    (Calculus.Ser.ord_ex hu1 hu1) (Calculus.Ser.ord_ex hv1 hv1))] at e
  exact ord_of_ordF e (by omega)

theorem ord_log_comm_sub {a : ℕ} (ha : 1 ≤ a) (haK : a + 2 ≤ K) {u v : Ser K A} (hu : Ord a u)
    (hv : Ord 1 v) :
    Ord (a + 2) (log (exp u * exp v * exp (-u) * exp (-v)) - (u * v - v * u)) := by
  have hu1 := hu.mono' ha
  have o := fun {w : Ser K A} (hw : Ord 1 w) => Calculus.Ser.ord_ex hw hw
  have := Filt.tlog_comm (V := ordF K A) (K := 8 * K + 8) (j := 8 * (a + 2 : ℕ) - 4)
    (by omega) (by omega) (by omega) (mem_ordF hu) (mem_ordF hv) (by omega) (by omega) (by omega)
  rw [texp_ser hu1, texp_ser hv, texp_ser hu1.neg, texp_ser hv.neg,
    tlog_ser (Calculus.Ser.ord_mul_sub_one (Calculus.Ser.ord_mul_sub_one
      (Calculus.Ser.ord_mul_sub_one (o hu1) (o hv)) (o hu1.neg)) (o hv.neg))] at this
  exact ord_of_ordF this (by omega)

/-! ### Filtered series -/

/-- Series whose coefficient of degree `n + 1` lies in `lcs R n`. -/
def fls (R : Submodule ℚ A) (K : ℕ) : Submodule ℚ (Ser K A) where
  carrier := {u | cf 0 u = 0 ∧ ∀ n, cf (n + 1) u ∈ lcs R n}
  add_mem' hu hv := ⟨by simp [hu.1, hv.1], fun n => by rw [Calculus.Ser.cf_add]; exact add_mem (hu.2 n) (hv.2 n)⟩
  zero_mem' := ⟨by simp, fun n => by simp⟩
  smul_mem' c u hu := ⟨by simp [hu.1], fun n => by
    rw [Calculus.Ser.cf_smul]; exact Submodule.smul_mem _ c (hu.2 n)⟩

theorem fls_ord {u : Ser K A} (hu : u ∈ fls R K) : Ord 1 u := Calculus.Ser.ord_one_iff.2 hu.1

theorem NilLie.fls_lie (h : NilLie R r) : ∀ x ∈ fls R K, ∀ y ∈ fls R K, x * y - y * x ∈ fls R K := by
  intro x hx y hy
  refine ⟨by
    by_cases hK : 0 < K
    · rw [Calculus.Ser.cf_sub, Calculus.Ser.cf_mul hK, Calculus.Ser.cf_mul hK]; simp [hx.1, hy.1]
    · exact Calculus.Ser.cf_of_le (by omega) _, fun n => ?_⟩
  by_cases hn : n + 1 < K
  · rw [Calculus.Ser.cf_sub, Calculus.Ser.cf_mul hn, Calculus.Ser.cf_mul hn,
      ← sum_range_reflect (fun i => cf i y * cf (n + 1 - i) x), ← sum_sub_distrib]
    refine Submodule.sum_mem _ fun i hi => ?_
    have := mem_range.1 hi
    simp only [Nat.add_sub_cancel]
    rw [Nat.sub_sub_self (by omega)]
    rcases i with _ | i
    · simp [hx.1]
    rcases e : n + 1 - (i + 1) with _ | j
    · simp [hy.1]
    rw [show n = i + j + 1 by omega]
    exact h.brk_lcs j i _ (hx.2 i) _ (hy.2 j)
  · rw [Calculus.Ser.cf_of_le (not_lt.1 hn)]; exact zero_mem _

theorem mono_fl {i : ℕ} {x : A} (hx : x ∈ lcs R i) : (mono (i + 1) x : Ser K A) ∈ fls R K :=
  ⟨by simp, fun n => by
    rw [Calculus.Ser.cf_mono]; split_ifs with e
    · rwa [Nat.succ_injective e.1]
    · exact zero_mem _⟩

theorem NilLie.ev_fl (h : NilLie R r) {i : ℕ} {u : Ser K A} (hu : u ∈ fls R K) (ho : Ord (i + 1) u) :
    ev u ∈ lcs R i := by
  refine Submodule.sum_mem _ fun n _ => ?_
  by_cases hn : n < i + 1
  · rw [ho n hn]; exact zero_mem _
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact h.lcs_anti (by omega) (hu.2 n)

/-- Series whose coefficient of degree `n` lies in `acs R n`. -/
def Gd (R : Submodule ℚ A) (u : Ser K A) : Prop := ∀ n, cf n u ∈ acs R n

theorem fls_gd {u : Ser K A} (hu : u ∈ fls R K) : Gd R u
  | 0 => by rw [hu.1]; exact zero_mem _
  | n + 1 => lcs_le_acs n (hu.2 n)

namespace Gd
variable {u v : Ser K A}

theorem add (hu : Gd R u) (hv : Gd R v) : Gd R (u + v) := fun n => by
  rw [Calculus.Ser.cf_add]; exact add_mem (hu n) (hv n)
theorem sub (hu : Gd R u) (hv : Gd R v) : Gd R (u - v) := fun n => by
  rw [Calculus.Ser.cf_sub]; exact sub_mem (hu n) (hv n)
theorem neg (hu : Gd R u) : Gd R (-u) := fun n => by rw [Calculus.Ser.cf_neg]; exact neg_mem (hu n)
theorem smul (hu : Gd R u) (c : ℚ) : Gd R (c • u) := fun n => by
  rw [Calculus.Ser.cf_smul]; exact Submodule.smul_mem _ c (hu n)
theorem one : Gd R (1 : Ser K A) := fun n => by
  rw [Calculus.Ser.cf_one]; split_ifs with e
  · rw [e.1]; exact one_acs
  · exact zero_mem _
theorem mul (hu : Gd R u) (hv : Gd R v) : Gd R (u * v) := fun n => by
  by_cases hn : n < K
  · rw [Calculus.Ser.cf_mul hn]
    refine Submodule.sum_mem _ fun i hi => ?_
    have := mul_acs (hu i) (hv (n - i))
    rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hi))] at this
  · rw [Calculus.Ser.cf_of_le (not_lt.1 hn)]; exact zero_mem _
theorem pow (hu : Gd R u) (k : ℕ) : Gd R (u ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact one
  | succ k ih => rw [pow_succ]; exact ih.mul hu
theorem sum {f : ℕ → Ser K A} {s : Finset ℕ} (h : ∀ i ∈ s, Gd R (f i)) : Gd R (∑ i ∈ s, f i) :=
  fun n => by rw [Calculus.Ser.cf_sum]; exact Submodule.sum_mem _ fun i hi => h i hi n
theorem mono' {k : ℕ} {x : A} (hx : x ∈ acs R k) : Gd R (mono k x : Ser K A) := fun n => by
  rw [Calculus.Ser.cf_mono]; split_ifs with e
  · rwa [e.1]
  · exact zero_mem _
theorem mem (hu : Gd R u) (ho : Ord 1 u) : ev u ∈ acs R 1 :=
  Submodule.sum_mem _ fun n _ => by
    rcases n with _ | n
    · rw [ho 0 one_pos]; exact zero_mem _
    · exact acs_anti (Nat.le_add_left 1 n) (hu _)
theorem exp' (hu : Gd R u) (ho : Ord 1 u) : Gd R (exp u) := by
  rw [show exp u = _ from Calculus.Ser.ex_eq ho]; exact sum fun i _ => (hu.pow i).smul _

variable (h : NilLie R r) (hK : r ≤ K) (hK0 : 0 < K)
include h hK

theorem ev_mul (hu : Gd R u) (hv : Gd R v) : ev (u * v) = ev u * ev v := by
  have e1 : ev (u * v) = ∑ i ∈ range K, ∑ j ∈ range (K - i), cf i u * cf j v := by
    rw [ev, sum_congr rfl fun n hn => Calculus.Ser.cf_mul (mem_range.1 hn) u v]
    rw [sum_comm' (t' := range K) (s' := fun i => Ico i K)]
    · exact sum_congr rfl fun i _ => by rw [sum_Ico_eq_sum_range]; simp
    · intro n i; simp only [mem_range, mem_Ico]; omega
  rw [e1, ev, ev, sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_subset (range_subset_range.2 (Nat.sub_le _ _)) fun j _ hj => ?_
  have := mul_acs (hu i) (hv j)
  rw [mem_range] at hj
  rwa [h.acs_bot (by omega), Submodule.mem_bot] at this

include hK0 in
theorem ev_pow (hu : Gd R u) (k : ℕ) : ev (u ^ k) = ev u ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Calculus.Ser.ev_one hK0]
  | succ k ih => rw [pow_succ, pow_succ, ev_mul h hK (hu.pow k) hu, ih]

include hK0 in
theorem ev_exp (hu : Gd R u) (ho : Ord 1 u) : ev (exp u) = exp (ev u) := by
  rw [show exp u = _ from Calculus.Ser.ex_eq ho, IsNilpotent.exp_eq_sum
    (h.pow_eq (hu.mem ho) (n := K + 1) (by omega)), Calculus.Ser.ev_sum]
  exact sum_congr rfl fun i _ => by rw [Calculus.Ser.ev_smul, ev_pow h hK hK0 hu]

include hK0 in
theorem ev_log (hu : Gd R u) (ho : Ord 1 (u - 1)) : ev (log u) = log (ev u) := by
  have e : ev u - 1 = ev (u - 1) := by rw [Calculus.Ser.ev_sub, Calculus.Ser.ev_one hK0]
  have hu' := hu.sub one
  rw [show log u = _ from Calculus.Ser.lg_eq ho, IsNilpotent.log_eq_sum (n := K + 1)
    (by rw [e]; exact h.pow_eq (hu'.mem ho) (by omega)), Calculus.Ser.ev_sum, e]
  exact sum_congr rfl fun i _ => by rw [Calculus.Ser.ev_smul, ev_pow h hK hK0 hu']

end Gd

omit [Algebra ℚ A] in
theorem mono_mul (a b : ℕ) (x y : A) : (mono a x : Ser K A) * mono b y = mono (a + b) (x * y) := by
  ext n hn
  rw [Calculus.Ser.cf_mul hn, Calculus.Ser.cf_mono]
  simp only [Calculus.Ser.cf_mono, ite_mul, mul_ite, zero_mul, mul_zero]
  by_cases e : n = a + b
  · subst e
    rw [sum_eq_single a]
    · simp [hn, show a < K by omega, show b < K by omega]
    · intro i _ hi; simp [hi]
    · intro ha; exact absurd (mem_range.2 (by omega)) ha
  · rw [if_neg (by omega)]
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    split_ifs <;> first | rfl | omega

end Series

/-! ### The calculus in `A` -/

namespace NilLie
variable (h : NilLie R r) {i : ℕ} {x y : A}
include h

theorem nilp (hx : x ∈ R) : IsNilpotent x := ⟨r, h.pow_eq (mem_acs hx) le_rfl⟩

theorem log_exp (hx : x ∈ R) : log (exp x) = x := IsNilpotent.log_exp (h.nilp hx)

theorem exp_mul_neg (hx : x ∈ R) : exp x * exp (-x) = 1 :=
  IsNilpotent.exp_mul_exp_neg_self (h.nilp hx)

theorem exp_neg_mul (hx : x ∈ R) : exp (-x) * exp x = 1 :=
  IsNilpotent.exp_neg_mul_exp_self (h.nilp hx)

theorem exp_nsmul (hx : x ∈ R) (n : ℕ) : exp (n • x) = exp x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, pow_succ, ← ih]
    exact IsNilpotent.exp_add_of_commute ((Commute.refl x).smul_left n) ((h.nilp hx).smul n)
      (h.nilp hx)

/-- The product of two exponentials. -/
theorem mul_aux (hx : x ∈ lcs R i) (hy : y ∈ lcs R i) :
    log (exp x * exp y) - (x + y) ∈ lcs R (i + 1) ∧ exp (log (exp x * exp y)) = exp x * exp y := by
  set K := r + 2 * i + 4
  have hK : r ≤ K := by omega
  have hK0 : 0 < K := by omega
  set u : Ser K A := mono (i + 1) x
  set v : Ser K A := mono (i + 1) y
  have hu : u ∈ fls R K := mono_fl hx
  have hv : v ∈ fls R K := mono_fl hy
  have ou := fls_ord hu
  have ov := fls_ord hv
  have eu : ev u = x := Calculus.Ser.ev_mono (by omega) x
  have ev' : ev v = y := Calculus.Ser.ev_mono (by omega) y
  have gu := (fls_gd hu).exp' ou
  have gv := (fls_gd hv).exp' ov
  have og := Calculus.Ser.ord_mul_sub_one (Calculus.Ser.ord_ex ou ou) (Calculus.Ser.ord_ex ov ov)
  have eg : ev (exp u * exp v) = exp x * exp y := by
    rw [Gd.ev_mul h hK gu gv, Gd.ev_exp h hK hK0 (fls_gd hu) ou, Gd.ev_exp h hK hK0 (fls_gd hv) ov,
      eu, ev']
  have el : ev (log (exp u * exp v)) = log (exp x * exp y) := by
    rw [Gd.ev_log h hK hK0 (gu.mul gv) og, eg]
  have hz := log_mul_mem h.fls_lie ou ov hu hv
  rw [← el, ← eg]
  constructor
  · have := h.ev_fl (sub_mem hz (add_mem hu hv))
      ((ord_log_mul_sub (a := i + 1) (by omega) (by omega) (Calculus.Ser.ord_mono x)
        (Calculus.Ser.ord_mono y)).mono' (m' := i + 1 + 1) (by omega))
    rwa [Calculus.Ser.ev_sub, Calculus.Ser.ev_add, eu, ev'] at this
  · rw [← Gd.ev_exp h hK hK0 (fls_gd hz) (fls_ord hz), exp_log_mul ou ov]

theorem log_mul_sub (hx : x ∈ lcs R i) (hy : y ∈ lcs R i) :
    log (exp x * exp y) - (x + y) ∈ lcs R (i + 1) := (h.mul_aux hx hy).1

theorem log_mul_mem' (hx : x ∈ lcs R i) (hy : y ∈ lcs R i) : log (exp x * exp y) ∈ lcs R i := by
  simpa using add_mem (h.lcs_succ_le i (h.log_mul_sub hx hy)) (add_mem hx hy)

theorem exp_log_mul' (hx : x ∈ lcs R i) (hy : y ∈ lcs R i) :
    exp (log (exp x * exp y)) = exp x * exp y := (h.mul_aux hx hy).2

/-- The commutator of two exponentials. -/
theorem comm_aux (hx : x ∈ lcs R i) (hy : y ∈ R) :
    log (exp x * exp y * exp (-x) * exp (-y)) - brk x y ∈ lcs R (i + 2) ∧
      exp (log (exp x * exp y * exp (-x) * exp (-y))) = exp x * exp y * exp (-x) * exp (-y) := by
  set K := r + i + 4
  have hK : r ≤ K := by omega
  have hK0 : 0 < K := by omega
  set u : Ser K A := mono (i + 1) x
  set v : Ser K A := mono (0 + 1) y
  have hu : u ∈ fls R K := mono_fl hx
  have hv : v ∈ fls R K := mono_fl (i := 0) hy
  have ou := fls_ord hu
  have ov := fls_ord hv
  have eu : ev u = x := Calculus.Ser.ev_mono (by omega) x
  have ev' : ev v = y := Calculus.Ser.ev_mono (by omega) y
  have E := fun {w : Ser K A} (hw : w ∈ fls R K) => Gd.ev_exp h hK hK0 (fls_gd hw) (fls_ord hw)
  have G := fun {w : Ser K A} (hw : w ∈ fls R K) => (fls_gd hw).exp' (fls_ord hw)
  have h1 := log_mul_mem h.fls_lie ou ov hu hv
  have h2 := log_mul_mem h.fls_lie (fls_ord h1) ou.neg h1 (neg_mem hu)
  have h3 := log_mul_mem h.fls_lie (fls_ord h2) ov.neg h2 (neg_mem hv)
  have e1 := exp_log_mul ou ov
  have e2 := exp_log_mul (fls_ord h1) ou.neg
  have e3 := exp_log_mul (fls_ord h2) ov.neg
  have eg : ev (exp u * exp v * exp (-u) * exp (-v)) = exp x * exp y * exp (-x) * exp (-y) := by
    rw [Gd.ev_mul h hK (((G hu).mul (G hv)).mul (G (neg_mem hu))) (G (neg_mem hv)),
      Gd.ev_mul h hK ((G hu).mul (G hv)) (G (neg_mem hu)), Gd.ev_mul h hK (G hu) (G hv),
      E hu, E hv, E (neg_mem hu), E (neg_mem hv), Calculus.Ser.ev_neg, Calculus.Ser.ev_neg, eu, ev']
  have e3' := e3
  rw [e2, e1] at e3'
  rw [e2, e1] at h3
  have el : ev (log (exp u * exp v * exp (-u) * exp (-v))) =
      log (exp x * exp y * exp (-x) * exp (-y)) := by
    rw [← eg]
    conv_rhs => rw [← e3', E h3, IsNilpotent.log_exp ⟨_, h.pow_eq ((fls_gd h3).mem (fls_ord h3)) le_rfl⟩]
  rw [← el, ← eg]
  constructor
  · have eb : ev (u * v - v * u) = brk x y := by
      simp only [u, v, mono_mul, Calculus.Ser.ev_sub, add_comm (0 + 1)]
      rw [Calculus.Ser.ev_mono (by omega), Calculus.Ser.ev_mono (by omega)]; rfl
    have := h.ev_fl (i := i + 2) (sub_mem h3 (h.fls_lie _ hu _ hv))
      (ord_log_comm_sub (a := i + 1) (by omega) (by omega) (Calculus.Ser.ord_mono x) ov)
    rwa [Calculus.Ser.ev_sub, eb] at this
  · rw [← E h3, e3']

theorem log_comm_sub (hx : x ∈ lcs R i) (hy : y ∈ R) :
    log (exp x * exp y * exp (-x) * exp (-y)) - brk x y ∈ lcs R (i + 2) := (h.comm_aux hx hy).1

theorem log_comm_mem (hx : x ∈ lcs R i) (hy : y ∈ R) :
    log (exp x * exp y * exp (-x) * exp (-y)) ∈ lcs R (i + 1) := by
  simpa using add_mem (h.lcs_succ_le (i + 1) (h.log_comm_sub hx hy))
    (brk_mem hx hy : brk x y ∈ lcs R (i + 1))

theorem exp_log_comm (hx : x ∈ lcs R i) (hy : y ∈ R) :
    exp (log (exp x * exp y * exp (-x) * exp (-y))) = exp x * exp y * exp (-x) * exp (-y) :=
  (h.comm_aux hx hy).2

end NilLie

end

end ProductTheory.Ret
