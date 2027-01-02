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

public import ThinPart.LevelTheory.EC.Gauge

@[expose] public section

set_option linter.all false

/-!
# From truncated series to the filtered algebra

`texp K` and `tlog K` are the truncated exponential and logarithm in `A`. The relation
`V.Rel u a` says that the series `u` represents `a` modulo `F K`.
-/

namespace LevelTheory.EC

open Finset Ser Polynomial

noncomputable section

section Defs
variable {B C : Type*} [Ring B] [Algebra ℚ B] [Ring C] [Algebra ℚ C]

/-- The exponential truncated after degree `K`. -/
def texp (K : ℕ) (x : B) : B := ∑ i ∈ range (K + 1), dpow x i

/-- The logarithm truncated after degree `K`. -/
def tlog (K : ℕ) (g : B) : B := ∑ i ∈ range (K + 1), lterm (g - 1) i

theorem map_texp (f : B →+* C) (K : ℕ) (x : B) : f (texp K x) = texp K (f x) := by
  simp [texp, dpow, map_rat_smul]

theorem map_tlog (f : B →+* C) (K : ℕ) (x : B) : f (tlog K x) = tlog K (f x) := by
  simp [tlog, lterm, map_rat_smul]

theorem texp_eq (K : ℕ) (x : B) :
    texp K x = 1 + ∑ i ∈ range K, ((i + 1).factorial : ℚ)⁻¹ • x ^ (i + 1) := by
  rw [texp, sum_range_succ', add_comm]; simp [dpow]

theorem tlog_eq (K : ℕ) (x : B) :
    tlog K x = ∑ i ∈ range K, ((-1 : ℚ) ^ (i + 1 + 1) / (i + 1 : ℕ)) • (x - 1) ^ (i + 1) := by
  rw [tlog, sum_range_succ']; simp [lterm]

end Defs

/-- Evaluation of a polynomial at `1`. -/
def ev1 {A : Type*} [Ring A] : A[X] →+* A := eval₂RingHom' (RingHom.id A) 1 fun _ => Commute.one_right _

theorem ev1_eq {A : Type*} [Ring A] (p : A[X]) (N : ℕ) (h : p.natDegree < N) :
    ev1 p = ∑ n ∈ range N, p.coeff n := by
  change eval₂ _ _ p = _
  rw [eval₂_eq_sum_range' _ h]; simp

namespace Ser
variable {A : Type*} [Ring A] {K : ℕ}

/-- The sum of the coefficients. -/
def ev (u : Ser K A) : A := ∑ n ∈ range K, cf n u

/-- The representative of degree less than `K`. -/
def rep (u : Ser K A) : A[X] := ∑ n ∈ range K, monomial n (cf n u)

theorem coeff_rep (u : Ser K A) (n : ℕ) : (rep u).coeff n = cf n u := by
  rw [rep, finsetSum_coeff]
  simp only [coeff_monomial_apply, sum_ite_eq', mem_range]
  split_ifs with h
  · rfl
  · exact (cf_of_le (not_lt.1 h) u).symm

@[simp] theorem ofP_rep (u : Ser K A) : ofP (rep u) = u := ext fun n hn => by
  rw [cf_ofP, ite_eq_left hn, coeff_rep]

theorem ev1_rep (u : Ser K A) : ev1 (rep u) = ev u := by
  rw [ev1_eq _ (K + 1), sum_range_succ, coeff_rep, cf_of_le le_rfl, add_zero]
  · simp [ev, coeff_rep]
  · rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_rep, cf_of_le hn.le]

@[simp] theorem ev_add (u v : Ser K A) : ev (u + v) = ev u + ev v := by simp [ev, sum_add_distrib]
@[simp] theorem ev_sub (u v : Ser K A) : ev (u - v) = ev u - ev v := by simp [ev, sum_sub_distrib]
@[simp] theorem ev_neg (u : Ser K A) : ev (-u) = -ev u := by simp [ev]
@[simp] theorem ev_zero : ev (0 : Ser K A) = 0 := by simp [ev]
theorem ev_sum {ι : Type*} (s : Finset ι) (f : ι → Ser K A) : ev (∑ i ∈ s, f i) = ∑ i ∈ s, ev (f i) := by
  simp only [ev, cf_sum]; exact sum_comm
theorem ev_smul [Algebra ℚ A] (r : ℚ) (u : Ser K A) : ev (r • u) = r • ev u := by
  simp [ev, smul_sum]
theorem ev_zsmul (r : ℤ) (u : Ser K A) : ev (r • u) = r • ev u := by
  simp only [ev, cf_zsmul, smul_sum]

theorem ev_mono {n : ℕ} (hn : n < K) (x : A) : ev (mono n x : Ser K A) = x := by
  simp [ev, hn]

theorem ev_one (hK : 0 < K) : ev (1 : Ser K A) = 1 := by simp [ev, hK]

end Ser

namespace Filt
variable {A : Type*} [Ring A] [Algebra ℚ A] {V : Filt A} {K : ℕ} {c d : ℤ} {m : ℕ}

/-! ### Continuity in `A` -/

theorem pow_sub_mem {x y : A} (hx : x ∈ V.F c) (hy : y ∈ V.F c) (h : x - y ∈ V.F d) (i : ℕ) :
    x ^ (i + 1) - y ^ (i + 1) ∈ V.F (d + i * c) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have : x ^ (i + 1 + 1) - y ^ (i + 1 + 1) =
        (x ^ (i + 1) - y ^ (i + 1)) * x + y ^ (i + 1) * (x - y) := by
      rw [pow_succ x (i + 1), pow_succ y (i + 1)]; noncomm_ring
    rw [this]
    exact add_mem (V.mul' ih hx (by push_cast; linarith))
      (V.mul' (V.pow_mem hy (i + 1)) h (by push_cast; linarith))

theorem sign_div_mem {x : A} {i : ℕ} {j : ℤ} (h : x ∈ V.F (j + i)) :
    ((-1 : ℚ) ^ (i + 1 + 1) / (i + 1 : ℕ)) • x ∈ V.F j := by
  have := V.le (V.div_dvd (Nat.le_add_left 1 i) (Nat.dvd_factorial i.succ_pos le_rfl) h)
    (j := j) (by push_cast; omega)
  rw [div_eq_inv_mul, mul_smul]
  rcases neg_one_pow_eq_or ℚ (i + 1 + 1) with h1 | h1 <;> rw [h1]
  · rwa [one_smul]
  · rwa [neg_one_smul, smul_neg, neg_mem_iff]

theorem fact_div_mem {x : A} {i : ℕ} {j : ℤ} (h : x ∈ V.F (j + i)) :
    ((i + 1).factorial : ℚ)⁻¹ • x ∈ V.F j :=
  V.le (V.div_mem (i + 1) (by omega) h) (by push_cast; omega)

/-- A generic expansion `∑ i < K, q i • x^(i+1)` whose coefficients cost at most `i` levels. -/
structure Tame (q : ℕ → ℚ) : Prop where
  zero : q 0 = 1
  mem : ∀ {x : A} {i : ℕ} {j : ℤ}, x ∈ V.F (j + i) → q i • x ∈ V.F j

/-- `∑ i < K, q i • x ^ (i+1)`. -/
def tsum' (q : ℕ → ℚ) (K : ℕ) (x : A) : A := ∑ i ∈ range K, q i • x ^ (i + 1)

theorem tame_exp : Tame (V := V) fun i => ((i + 1).factorial : ℚ)⁻¹ :=
  ⟨by simp, fun h => fact_div_mem h⟩

theorem tame_log : Tame (V := V) fun i => ((-1 : ℚ) ^ (i + 1 + 1) / (i + 1 : ℕ)) :=
  ⟨by norm_num, fun h => sign_div_mem h⟩

theorem texp_eq' (K : ℕ) (x : A) :
    texp K x = 1 + tsum' (fun i => ((i + 1).factorial : ℚ)⁻¹) K x := texp_eq K x

theorem tlog_eq' (K : ℕ) (x : A) :
    tlog K x = tsum' (fun i => ((-1 : ℚ) ^ (i + 1 + 1) / (i + 1 : ℕ))) K (x - 1) := tlog_eq K x

namespace Tame
variable {q : ℕ → ℚ} (hq : Tame (V := V) q) {x y : A}
include hq

theorem sub_rem (hK : 1 ≤ K) (hc : 1 ≤ c) (hx : x ∈ V.F c) (hy : y ∈ V.F c)
    (h : x - y ∈ V.F d) : tsum' q K x - tsum' q K y - (x - y) ∈ V.F (d + c - 1) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hK
  rw [tsum', tsum', ← sum_sub_distrib, sum_range_succ']
  simp only [hq.zero, zero_add, pow_one, one_smul, add_sub_cancel_right, ← smul_sub]
  refine sum_mem fun i _ => hq.mem (V.le (pow_sub_mem hx hy h (i + 1)) ?_)
  push_cast
  nlinarith [(Nat.cast_nonneg i : (0 : ℤ) ≤ i)]

theorem sub_mem' (hc : 1 ≤ c) (hx : x ∈ V.F c) (hy : y ∈ V.F c) (h : x - y ∈ V.F d) :
    tsum' q K x - tsum' q K y ∈ V.F d := by
  rw [tsum', tsum', ← sum_sub_distrib]
  refine sum_mem fun i _ => ?_
  rw [← smul_sub]
  refine hq.mem (V.le (pow_sub_mem hx hy h i) ?_)
  nlinarith [(Nat.cast_nonneg i : (0 : ℤ) ≤ i)]

theorem mem' (hc : 1 ≤ c) (hx : x ∈ V.F c) : tsum' q K x ∈ V.F c := by
  simpa [tsum'] using hq.sub_mem' (K := K) hc hx (zero_mem _) (by rwa [sub_zero])

theorem rem (hK : 1 ≤ K) (hc : 1 ≤ c) (hx : x ∈ V.F c) : tsum' q K x - x ∈ V.F (c + c - 1) := by
  simpa [tsum'] using hq.sub_rem hK hc hx (zero_mem _) (d := c) (by rwa [sub_zero])

end Tame

/-! ### The bridge -/

variable (V) in
/-- Polynomials whose `n`-th coefficient lies in `F (c + n)`. -/
def P (c : ℤ) : AddSubgroup A[X] where
  carrier := {p | ∀ n : ℕ, p.coeff n ∈ V.F (c + n)}
  add_mem' ha hb n := by rw [coeff_add]; exact add_mem (ha n) (hb n)
  zero_mem' n := by rw [coeff_zero]; exact zero_mem _
  neg_mem' ha n := by rw [coeff_neg]; exact neg_mem (ha n)

theorem P_mul {p r : A[X]} (hp : p ∈ V.P c) (hr : r ∈ V.P d) : p * r ∈ V.P (c + d) := fun n => by
  rw [coeff_mul]
  refine sum_mem fun ij hij => ?_
  have := mem_antidiagonal.1 hij
  exact V.mul' (hp ij.1) (hr ij.2) (by omega)

theorem P_le {p : A[X]} (hp : p ∈ V.P c) (h : d ≤ c) : p ∈ V.P d := fun n =>
  V.le (hp n) (by omega)

theorem P_one : (1 : A[X]) ∈ V.P 0 := fun n => by
  rw [coeff_one]; split_ifs with h
  · subst h; simpa using V.one_mem
  · exact zero_mem _

theorem P_pow {p : A[X]} (hp : p ∈ V.P c) (i : ℕ) : p ^ i ∈ V.P (i * c) := by
  induction i with
  | zero => simpa using P_one
  | succ i ih => rw [pow_succ]; exact P_le (P_mul ih hp) (by push_cast; linarith)

theorem ev1_sub_ev {p : A[X]} (hp : p ∈ V.P c) : ev1 p - ev (ofP p : Ser K A) ∈ V.F (c + K) := by
  rw [ev1_eq p (K + (p.natDegree + 1)) (by omega), sum_range_add, ev]
  have : ∑ n ∈ range K, cf n (ofP p : Ser K A) = ∑ n ∈ range K, p.coeff n :=
    sum_congr rfl fun n hn => by rw [cf_ofP, ite_eq_left (mem_range.1 hn)]
  rw [this, add_sub_cancel_left]
  exact sum_mem fun n _ => V.le (hp (K + n)) (by push_cast; omega)

theorem ev_mem_P {p : A[X]} (hp : p ∈ V.P c) : ev (ofP p : Ser K A) ∈ V.F c :=
  sum_mem fun n _ => by
    rw [cf_ofP]; split_ifs
    · exact V.le (hp n) (by omega)
    · exact zero_mem _

theorem ev_mem {u : Ser K A} (hu : u ∈ V.G c m) : ev u ∈ V.F (c + 1 + m) :=
  sum_mem fun n _ => by
    by_cases hn : n < m
    · rw [hu.1 n hn]; exact zero_mem _
    · exact V.le (hu.2 n) (by omega)

theorem P_rep {u : Ser K A} (hu : u ∈ V.G c m) : rep u ∈ V.P (c + 1) := fun n => by
  rw [coeff_rep]; exact hu.2 n

theorem P_rep_one_add {u : Ser K A} (hu : u - 1 ∈ V.G 0 1) (hK : 0 < K) : rep u ∈ V.P 0 := by
  have : rep u = rep (u - 1) + 1 := by
    ext n
    rw [coeff_add, coeff_rep, coeff_rep, cf_sub, cf_one, coeff_one]
    simp [hK]
  rw [this]
  exact add_mem (P_le (P_rep hu) (by omega)) P_one

variable (V) in
/-- The series `u` represents `a` modulo `F K`. -/
def Rel (u : Ser K A) (a : A) : Prop := rep u ∈ V.P 0 ∧ ev u - a ∈ V.F K

theorem ev_mul_sub {u v : Ser K A} (hu : rep u ∈ V.P c) (hv : rep v ∈ V.P d) :
    ev (u * v) - ev u * ev v ∈ V.F (c + d + K) := by
  have := neg_mem (ev1_sub_ev (K := K) (P_mul hu hv))
  have e : (ofP (rep u * rep v) : Ser K A) = u * v := by
    change ofP (rep u) * ofP (rep v) = _; rw [ofP_rep, ofP_rep]
  rwa [e, map_mul, ev1_rep, ev1_rep, neg_sub] at this

namespace Rel
variable {u v : Ser K A} {a b : A}

theorem mem (h : V.Rel u a) : a ∈ V.F 0 := by
  have h1 := ev_mem_P (K := K) h.1
  rw [ofP_rep] at h1
  simpa using sub_mem h1 (V.le h.2 (j := 0) (by omega))

theorem congr (h : V.Rel u a) (hab : a - b ∈ V.F K) : V.Rel u b :=
  ⟨h.1, by simpa using add_mem h.2 hab⟩

theorem diff (h : V.Rel u a) (h' : V.Rel u b) : a - b ∈ V.F K := by
  simpa using sub_mem h'.2 h.2

theorem one (hK : 0 < K) : V.Rel (1 : Ser K A) 1 := by
  refine ⟨?_, by simp [ev_one hK]⟩
  simpa using P_rep_one_add (V := V) (u := (1 : Ser K A)) (by simp) hK

theorem mul (h : V.Rel u a) (h' : V.Rel v b) : V.Rel (u * v) (a * b) := by
  refine ⟨fun n => ?_, ?_⟩
  · rw [coeff_rep]
    by_cases hn : n < K
    · have := P_mul h.1 h'.1 n
      have e : cf n (u * v) = (rep u * rep v).coeff n := by
        conv_lhs => rw [← ofP_rep u, ← ofP_rep v]
        change cf n (ofP (rep u * rep v) : Ser K A) = _
        rw [cf_ofP, ite_eq_left hn]
      rw [e]; simpa using this
    · rw [cf_of_le (not_lt.1 hn)]; exact zero_mem _
  · have h1 := ev_mul_sub h.1 h'.1
    have h2 : ev v ∈ V.F 0 := by simpa using ev_mem_P (K := K) h'.1
    have : ev (u * v) - a * b = ev (u * v) - ev u * ev v + (ev u - a) * ev v + a * (ev v - b) := by
      noncomm_ring
    rw [this]
    exact add_mem (add_mem (by simpa using h1) (V.mul' h.2 h2 (by omega)))
      (V.mul' h.mem h'.2 (by omega))

theorem add (h : V.Rel u a) (h' : V.Rel v b) : V.Rel (u + v) (a + b) := by
  refine ⟨fun n => ?_, ?_⟩
  · rw [coeff_rep, cf_add, ← coeff_rep, ← coeff_rep]; exact add_mem (h.1 n) (h'.1 n)
  · rw [ev_add, add_sub_add_comm]; exact add_mem h.2 h'.2

theorem sub (h : V.Rel u a) (h' : V.Rel v b) : V.Rel (u - v) (a - b) := by
  refine ⟨fun n => ?_, ?_⟩
  · rw [coeff_rep, cf_sub, ← coeff_rep, ← coeff_rep]; exact sub_mem (h.1 n) (h'.1 n)
  · rw [ev_sub, sub_sub_sub_comm]; exact sub_mem h.2 h'.2

end Rel

theorem rel_of_G {u : Ser K A} (hu : u ∈ V.G 0 1) : V.Rel u (ev u) :=
  ⟨P_le (P_rep hu) (by omega), by simp⟩

/-- Transfer of a tame expansion. -/
theorem Tame.transfer {q : ℕ → ℚ} (hq : Tame (V := V) q) {u : Ser K A} {a : A}
    (hu : u ∈ V.G 0 1) (ha : a ∈ V.F 1) (h : ev u - a ∈ V.F K) :
    ev (∑ i ∈ range K, q i • u ^ (i + 1)) - tsum' q K a ∈ V.F K := by
  have hev : ev u ∈ V.F 1 := V.le (ev_mem hu) (by omega)
  refine (fun h1 => ?_) (hq.sub_mem' (K := K) le_rfl hev ha h)
  rw [← sub_add_sub_cancel _ (tsum' q K (ev u))]
  refine add_mem ?_ h1
  rw [ev_sum, tsum', ← sum_sub_distrib]
  refine sum_mem fun i _ => ?_
  rw [ev_smul, ← smul_sub]
  apply hq.mem
  have hp : rep u ^ (i + 1) ∈ V.P (i + 1) := by simpa using P_pow (P_rep hu) (i + 1)
  have := neg_mem (ev1_sub_ev (K := K) hp)
  have e : (ofP (rep u ^ (i + 1)) : Ser K A) = u ^ (i + 1) := by
    conv_rhs => rw [← ofP_rep u]
    exact map_pow (Ideal.Quotient.mk _) _ _
  rw [e, map_pow, ev1_rep, neg_sub] at this
  exact V.le this (by omega)

theorem rel_texp {u : Ser K A} {a : A} (hK : 0 < K) (hu : u ∈ V.G 0 1) (ha : a ∈ V.F 1)
    (h : ev u - a ∈ V.F K) : V.Rel (ex u) (texp K a) := by
  refine ⟨P_rep_one_add (G_ex_sub_one le_rfl hu) hK, ?_⟩
  have := tame_exp.transfer hu ha h
  rw [texp_eq', ← sub_sub, ← ev_one hK, ← ev_sub, ex_eq' hu.1]
  exact this

theorem ev_lg_sub {u : Ser K A} {a : A} (hK : 0 < K) (hu : u - 1 ∈ V.G 0 1)
    (ha : a - 1 ∈ V.F 1) (h : V.Rel u a) : ev (lg u) - tlog K a ∈ V.F K := by
  rw [tlog_eq', lg_eq hu.1, sum_range_succ']
  simpa using tame_log.transfer hu ha (a := a - 1) (by
    rw [ev_sub, ev_one hK, sub_sub_sub_cancel_right]; exact h.2)

end Filt

end

end LevelTheory.EC
