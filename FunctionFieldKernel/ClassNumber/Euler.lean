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

public import FunctionFieldKernel.ClassNumber.Char
public import FunctionFieldKernel.ClassNumber.LBound

/-! The L-polynomial of `g ↦ (F / g)` and the logarithmic derivative identity relating it to
character sums over the extensions of `k`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

set_option autoImplicit false

namespace ClassNumber

open Polynomial Finset

noncomputable section

/-- The characteristic is odd. -/
class OddChar (k : Type) [Field k] : Prop where
  ne : ringChar k ≠ 2

variable {k : Type} [Field k] [Fintype k] [DecidableEq k] [OddChar k]
variable {Ω : Type} [Field Ω] [DecidableEq Ω] [Algebra k Ω] [IsAlgClosed Ω]

variable (k) in
/-- `q = #k`. -/
abbrev qq : ℕ := Fintype.card k

theorem odd_q : Odd (qq k) := Nat.odd_iff.2 (FiniteField.odd_card_of_char_ne_two OddChar.ne)
theorem one_lt_q : 1 < qq k := Fintype.one_lt_card
theorem one_lt_qn {n : ℕ} (hn : n ≠ 0) : 1 < qq k ^ n := Nat.one_lt_pow hn one_lt_q

include k in
theorem two_ne : (2 : Ω) ≠ 0 := by
  have : (2 : k) ≠ 0 := Ring.two_ne_zero OddChar.ne
  have h := (_root_.map_ne_zero (algebraMap k Ω)).2 this
  rwa [map_ofNat] at h

theorem sgnq_mul {y z : Ω} (hy : y ^ qq k = y) (hz : z ^ qq k = z) :
    sgn (qq k) (y * z) = sgn (qq k) y * sgn (qq k) z := sgn_mul odd_q one_lt_q (two_ne (k := k)) hy hz

theorem sgnq_pow {y : Ω} (hy : y ^ qq k = y) (n : ℕ) :
    sgn (qq k) (y ^ n) = sgn (qq k) y ^ n := sgn_pow odd_q one_lt_q (two_ne (k := k)) hy n

/-! ### Frobenius -/

theorem ev_pow (g : k[X]) (x : Ω) (n : ℕ) : aeval (x ^ qq k ^ n) g = aeval x g ^ qq k ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, pow_mul, ← ih]
    exact aeval_algHom_apply (FiniteField.frobeniusAlgHom k Ω) _ g

theorem fix_alg (c : k) : algebraMap k Ω c ^ qq k = algebraMap k Ω c := by
  rw [← map_pow, FiniteField.pow_card]

theorem fix_mul {y z : Ω} (hy : y ^ qq k = y) (hz : z ^ qq k = z) : (y * z) ^ qq k = y * z := by
  rw [mul_pow, hy, hz]

theorem fix_pow {y : Ω} (hy : y ^ qq k = y) (n : ℕ) : (y ^ n) ^ qq k = y ^ n := by
  rw [← pow_mul, mul_comm, pow_mul, hy]

theorem card_rts (g : k[X]) : (g.aroots Ω).card = g.natDegree := IsAlgClosed.card_aroots_eq_natDegree

theorem rts_map_frob (g : k[X]) : (g.aroots Ω).map (· ^ qq k) = g.aroots Ω := by
  have h := roots_map_of_injective_of_card_eq_natDegree (p := g.map (algebraMap k Ω))
    (f := (FiniteField.frobeniusAlgHom k Ω).toRingHom) (RingHom.injective _)
    (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
  have e : (g.map (algebraMap k Ω)).map (FiniteField.frobeniusAlgHom k Ω).toRingHom =
      g.map (algebraMap k Ω) := by
    rw [Polynomial.map_map]; congr 1; ext c; exact (FiniteField.frobeniusAlgHom k Ω).commutes c
  rw [e] at h
  exact h

variable (Ω) in
/-- `∏_{g(x)=0} F(x)`. -/
def nrm (g F : k[X]) : Ω := ((g.aroots Ω).map fun x => aeval x F).prod

theorem fix_nrm (g F : k[X]) : nrm Ω g F ^ qq k = nrm Ω g F := by
  conv_rhs => rw [nrm, ← rts_map_frob g, Multiset.map_map]
  rw [nrm, ← Multiset.prod_map_pow]
  congr 1
  exact Multiset.map_congr rfl fun x _ => by simpa using (ev_pow F x 1).symm

theorem nrm_mul_left {g h : k[X]} (hg : g ≠ 0) (hh : h ≠ 0) (F : k[X]) :
    nrm Ω (g * h) F = nrm Ω g F * nrm Ω h F := by
  simp [nrm, aroots_mul (mul_ne_zero hg hh)]

theorem nrm_mul_right (g F G : k[X]) : nrm Ω g (F * G) = nrm Ω g F * nrm Ω g G := by
  simp [nrm, Multiset.prod_map_mul]

theorem nrm_pow_left (g F : k[X]) (i : ℕ) : nrm Ω (g ^ i) F = nrm Ω g F ^ i := by
  simp [nrm, Multiset.map_nsmul, Multiset.prod_nsmul]

/-! ### The character -/

variable (Ω) in
/-- The Jacobi symbol `(F / g)` for monic `g`. -/
def chi (F g : k[X]) : ℤ := sgn (qq k) (nrm Ω g F)

theorem chi_mul (F : k[X]) {g h : k[X]} (hg : g ≠ 0) (hh : h ≠ 0) :
    chi Ω F (g * h) = chi Ω F g * chi Ω F h := by
  rw [chi, nrm_mul_left hg hh, sgnq_mul (fix_nrm _ _) (fix_nrm _ _)]; rfl

theorem chi_pow (F g : k[X]) (i : ℕ) : chi Ω F (g ^ i) = chi Ω F g ^ i := by
  rw [chi, nrm_pow_left, sgnq_pow (fix_nrm _ _)]; rfl

variable (Ω) in
/-- Coefficients of the L-polynomial. -/
def lco (F : k[X]) (n : ℕ) : ℝ := ∑ g ∈ monics k n, (chi Ω F g : ℝ)

theorem lco_zero (F : k[X]) : lco Ω F 0 = 1 := by
  have : monics k 0 = {1} := by
    ext g
    rw [mem_monics, mem_singleton]
    exact ⟨fun h => eq_one_of_monic_natDegree_zero h.1 h.2, by rintro rfl; simp⟩
  simp [lco, this, chi, nrm]

/-! ### Points over extensions -/

variable (k) in
/-- `X^(q^n) - X`. -/
def gal (n : ℕ) : k[X] := X ^ qq k ^ n - X

variable (k Ω) in
/-- The subfield of `Ω` with `q^n` elements. -/
def pts (n : ℕ) : Finset Ω := ((gal k n).aroots Ω).toFinset

theorem gal_ne {n : ℕ} (hn : n ≠ 0) : gal k n ≠ 0 := X_pow_sub_X_ne_zero (one_lt_qn hn)

theorem mem_pts {n : ℕ} (hn : n ≠ 0) {x : Ω} : x ∈ pts k Ω n ↔ x ^ qq k ^ n = x := by
  rw [pts, Multiset.mem_toFinset, mem_aroots, and_iff_right (gal_ne hn)]
  simp [gal, sub_eq_zero]

theorem gal_sep {n : ℕ} (hn : n ≠ 0) : (gal k n).Separable := by
  refine galois_poly_separable (ringChar k) _ ?_
  rw [← CharP.cast_eq_zero_iff k, Nat.cast_pow, FiniteField.cast_card_eq_zero, zero_pow hn]

theorem card_pts {n : ℕ} (hn : n ≠ 0) : (pts k Ω n).card = qq k ^ n := by
  rw [pts, Multiset.toFinset_card_of_nodup (nodup_roots (gal_sep hn).map), card_rts, gal,
    natDegree_X_pow_sub_X (one_lt_qn hn)]

variable (Ω) in
/-- The character sum over the extension of degree `n`. -/
def csum (F : k[X]) (n : ℕ) : ℝ := ∑ x ∈ pts k Ω n, (sgn (qq k ^ n) (aeval x F) : ℝ)

theorem abs_csum_le (F : k[X]) {n : ℕ} (hn : n ≠ 0) : |csum Ω F n| ≤ (qq k : ℝ) ^ n := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ x ∈ pts k Ω n, (1 : ℝ) := sum_le_sum fun x _ => by exact_mod_cast abs_sgn_le (qq k ^ n) (aeval x F)
    _ = _ := by simp [card_pts hn]

/-! ### Minimal polynomials -/

theorem isInt {n : ℕ} (hn : n ≠ 0) {x : Ω} (hx : x ∈ pts k Ω n) : IsIntegral k x :=
  (show IsAlgebraic k x from ⟨gal k n, gal_ne hn, (mem_aroots.1 (Multiset.mem_toFinset.1 hx)).2⟩).isIntegral

theorem isInt' {g : k[X]} {x : Ω} (hx : x ∈ g.aroots Ω) : IsIntegral k x :=
  (show IsAlgebraic k x from ⟨g, mem_aroots.1 hx⟩).isIntegral

theorem mem_pts_iff {x : Ω} (hx : IsIntegral k x) {n : ℕ} (hn : n ≠ 0) :
    x ∈ pts k Ω n ↔ (minpoly k x).natDegree ∣ n := by
  rw [(minpoly.irreducible hx).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, minpoly.dvd_iff,
    mem_pts hn]
  simp [sub_eq_zero]

theorem fix_deg {x : Ω} (hx : IsIntegral k x) : x ^ qq k ^ (minpoly k x).natDegree = x :=
  (mem_pts (minpoly.natDegree_pos hx).ne').1 ((mem_pts_iff hx (minpoly.natDegree_pos hx).ne').2 dvd_rfl)

theorem rts_minpoly {x : Ω} (hx : IsIntegral k x) :
    (minpoly k x).aroots Ω = (Multiset.range (minpoly k x).natDegree).map fun i => x ^ qq k ^ i := by
  set m := (minpoly k x).natDegree with hm
  have key : ∀ i j, i < j → j < m → x ^ qq k ^ i ≠ x ^ qq k ^ j := by
    intro i j hij hj e
    have h1 : x ^ qq k ^ (j - i) = x := by
      have := congrArg (· ^ qq k ^ (m - i)) e
      simp only [← pow_mul, ← pow_add] at this
      rw [show i + (m - i) = m by omega, show j + (m - i) = m + (j - i) by omega, fix_deg hx,
        pow_add, pow_mul, fix_deg hx] at this
      exact this.symm
    have hne : j - i ≠ 0 := by omega
    have := Nat.le_of_dvd (by omega) ((mem_pts_iff hx hne).1 ((mem_pts hne).2 h1))
    omega
  symm
  refine Multiset.eq_of_le_of_card_le ?_ (by rw [card_rts]; simp [hm])
  rw [Multiset.le_iff_subset]
  · intro y hy
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hy
    rw [mem_aroots, ev_pow, minpoly.aeval, zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]
    exact ⟨minpoly.ne_zero hx, rfl⟩
  · exact (Multiset.nodup_range m).map_on fun i hi j hj e => by
      rw [Multiset.mem_range] at hi hj
      rcases lt_trichotomy i j with h | h | h
      · exact absurd e (key i j h hj)
      · exact h
      · exact absurd e.symm (key j i h hi)

theorem geom_mul (m : ℕ) : (∑ i ∈ range m, qq k ^ i) * (qq k / 2) = qq k ^ m / 2 := by
  have h := geom_sum_mul_of_one_le (one_lt_q (k := k)).le m
  have h1 := half_spec (odd_q (k := k))
  have h2 := half_spec ((odd_q (k := k)).pow (n := m))
  rw [← h1] at h
  rw [← h] at h2
  nlinarith

theorem chi_minpoly (F : k[X]) {x : Ω} (hx : IsIntegral k x) {i : ℕ} (hi : i ≠ 0) :
    chi Ω F (minpoly k x ^ i) =
      sgn (qq k ^ ((minpoly k x).natDegree * i)) (aeval x F) := by
  set m := (minpoly k x).natDegree with hm
  have hm0 : m ≠ 0 := (minpoly.natDegree_pos hx).ne'
  have hfix : aeval x F ^ qq k ^ m = aeval x F := by rw [← ev_pow, fix_deg hx]
  have hn : nrm Ω (minpoly k x) F = aeval x F ^ ∑ l ∈ range m, qq k ^ l := by
    rw [nrm, rts_minpoly hx, Multiset.map_map, ← prod_pow_eq_pow_sum, prod_eq_multiset_prod]
    simp [ev_pow, hm]
  rw [chi_pow]
  rw [show chi Ω F (minpoly k x) = sgn (qq k ^ m) (aeval x F) by
    refine (sgn_eq_of_pow_eq odd_q.pow (one_lt_qn hm0) odd_q one_lt_q (two_ne (k := k)) hfix
      (fix_nrm _ _) 1 ?_).trans (pow_one _)
    rw [pow_one, hn, ← pow_mul, geom_mul]]
  refine (sgn_eq_of_pow_eq odd_q.pow (one_lt_qn hm0) odd_q.pow (one_lt_qn (mul_ne_zero hm0 hi))
    (two_ne (k := k)) hfix ?_ i ?_).symm
  · exact (mem_pts (mul_ne_zero hm0 hi)).1 ((mem_pts_iff hx (mul_ne_zero hm0 hi)).2
      (dvd_mul_right _ _)) |> fun h => by rw [← ev_pow, h]
  · -- (q^(m i) - 1)/2 = ((q^m - 1)/2) * ∑_{l<i} q^(m l)
    have h1 := half_spec ((odd_q (k := k)).pow (n := m))
    have h2 := half_spec ((odd_q (k := k)).pow (n := m * i))
    have h3 := geom_sum_mul_of_one_le (one_lt_qn (k := k) hm0).le i
    have e : qq k ^ (m * i) / 2 = qq k ^ m / 2 * ∑ l ∈ range i, (qq k ^ m) ^ l := by
      rw [← pow_mul] at h3
      rw [← h1] at h3
      nlinarith
    rw [e, pow_mul]
    have hfix2 : (aeval x F ^ (qq k ^ m / 2)) ^ qq k ^ m = aeval x F ^ (qq k ^ m / 2) := by
      rw [← pow_mul, mul_comm, pow_mul, hfix]
    have : ∀ l, (aeval x F ^ (qq k ^ m / 2)) ^ (qq k ^ m) ^ l = aeval x F ^ (qq k ^ m / 2) := by
      intro l
      induction l with
      | zero => simp
      | succ l ih => rw [pow_succ, pow_mul, ih, hfix2]
    rw [← prod_pow_eq_pow_sum]
    simp [this]

/-! ### The logarithmic derivative -/

open Classical in

variable (k) in
/-- The power of `minpoly k x` of degree `j`. -/
def pw (x : Ω) (j : ℕ) : k[X] := minpoly k x ^ (j / (minpoly k x).natDegree)

theorem pw_monic {x : Ω} (hx : IsIntegral k x) (j : ℕ) : (pw k x j).Monic := (minpoly.monic hx).pow _

theorem pw_deg {x : Ω} {j : ℕ} (hj : j ≠ 0) (hx : x ∈ pts k Ω j) : (pw k x j).natDegree = j := by
  rw [pw, natDegree_pow, Nat.div_mul_cancel ((mem_pts_iff (isInt hj hx) hj).1 hx)]

theorem pow_minpoly_dvd_iff {x : Ω} (hx : IsIntegral k x) (i : ℕ) {g : k[X]} (hg : g ≠ 0) :
    minpoly k x ^ i ∣ g ↔ i ≤ (g.aroots Ω).count x := by
  have hP := minpoly.ne_zero hx
  have hc : ((minpoly k x).aroots Ω).count x = 1 :=
    Multiset.count_eq_one_of_mem (nodup_roots (PerfectField.separable_of_irreducible
      (minpoly.irreducible hx)).map) (mem_aroots.2 ⟨hP, minpoly.aeval _ _⟩)
  induction i generalizing g with
  | zero => simp
  | succ i ih =>
    by_cases hd : minpoly k x ∣ g
    · obtain ⟨g', rfl⟩ := hd
      rw [pow_succ', mul_dvd_mul_iff_left hP, aroots_mul hg, Multiset.count_add, hc]
      have := ih (right_ne_zero_of_mul hg)
      rw [add_comm 1 (Multiset.count x _), Nat.add_le_add_iff_right]; exact this
    · have : (g.aroots Ω).count x = 0 :=
        Multiset.count_eq_zero.2 fun h => hd (minpoly.dvd _ _ (mem_aroots.1 h).2)
      rw [this]
      exact iff_of_false (fun h => hd ((dvd_pow_self _ i.succ_ne_zero).trans h)) (by omega)

theorem card_mult (m e n : ℕ) (hm : 0 < m) (he : m * e ≤ n) :
    ((range n).filter fun j => m ∣ j + 1 ∧ (j + 1) / m ≤ e).card = e := by
  have : ((range n).filter fun j => m ∣ j + 1 ∧ (j + 1) / m ≤ e) =
      (range e).image fun i => m * (i + 1) - 1 := by
    ext j
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨-, ⟨i, hi⟩, hle⟩
      rw [hi, Nat.mul_div_cancel_left _ hm] at hle
      rcases i with _ | i
      · simp at hi
      · exact ⟨i, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      have h1 : m * (i + 1) ≤ m * e := Nat.mul_le_mul_left _ hi
      have h2 : 0 < m * (i + 1) := by positivity
      rw [Nat.sub_add_cancel h2, Nat.mul_div_cancel_left _ hm]
      exact ⟨by omega, dvd_mul_right _ _, hi⟩
  rw [this, card_image_of_injective, card_range]
  intro a b h
  have h1 : 0 < m * (a + 1) := by positivity
  have h2 : 0 < m * (b + 1) := by positivity
  have : m * (a + 1) = m * (b + 1) := by simp only at h; omega
  simpa using Nat.eq_of_mul_eq_mul_left hm this

open Classical in
theorem count_pw {g : k[X]} (hg : g ≠ 0) :
    ∑ j ∈ range g.natDegree, (((pts k Ω (j + 1)).filter fun x => pw k x (j + 1) ∣ g).card : ℝ) =
      g.natDegree := by
  have : ∑ j ∈ range g.natDegree, ((pts k Ω (j + 1)).filter fun x => pw k x (j + 1) ∣ g).card =
      g.natDegree := by
    have hsub : ∀ j, ((pts k Ω (j + 1)).filter fun x => pw k x (j + 1) ∣ g) =
        (g.aroots Ω).toFinset.filter fun x => x ∈ pts k Ω (j + 1) ∧ pw k x (j + 1) ∣ g := by
      intro j
      ext x
      simp only [mem_filter, Multiset.mem_toFinset]
      refine ⟨fun ⟨h1, h2⟩ => ⟨?_, h1, h2⟩, fun h => h.2⟩
      have hd := (mem_pts_iff (isInt j.succ_ne_zero h1) j.succ_ne_zero).1 h1
      have hpos : 0 < (j + 1) / (minpoly k x).natDegree :=
        Nat.div_pos (Nat.le_of_dvd j.succ_pos hd) (minpoly.natDegree_pos (isInt j.succ_ne_zero h1))
      exact mem_aroots.2 ⟨hg, minpoly.dvd_iff.1 ((dvd_pow_self _ hpos.ne').trans h2)⟩
    simp_rw [hsub, card_filter]
    rw [sum_comm]
    conv_rhs => rw [← card_rts (Ω := Ω) g, ← Multiset.toFinset_sum_count_eq]
    refine sum_congr rfl fun x hx => ?_
    have hx' := isInt' (Multiset.mem_toFinset.1 hx)
    rw [← card_filter]
    have hle : (minpoly k x).natDegree * (g.aroots Ω).count x ≤ g.natDegree := by
      have := natDegree_le_of_dvd ((pow_minpoly_dvd_iff hx' _ hg).2 le_rfl) hg
      rwa [natDegree_pow, mul_comm] at this
    rw [← card_mult _ _ _ (minpoly.natDegree_pos hx') hle]
    congr 1
    refine filter_congr fun j _ => ?_
    rw [mem_pts_iff hx' j.succ_ne_zero, pw, pow_minpoly_dvd_iff hx' _ hg]
  exact_mod_cast this

open Classical in
theorem logRec (F : k[X]) : LogRec (lco Ω F) (csum Ω F) := by
  intro n
  have e1 : ((n : ℝ) + 1) * lco Ω F (n + 1) = ∑ j ∈ range (n + 1), csum Ω F (j + 1) * lco Ω F (n - j) := by
    calc _ = ∑ g ∈ monics k (n + 1), ∑ j ∈ range (n + 1),
          ∑ x ∈ (pts k Ω (j + 1)).filter (fun x => pw k x (j + 1) ∣ g), (chi Ω F g : ℝ) := by
          rw [lco, mul_sum]
          refine sum_congr rfl fun g hg => ?_
          obtain ⟨hg1, hg2⟩ := mem_monics.1 hg
          simp only [sum_const, nsmul_eq_mul]
          have := count_pw (Ω := Ω) hg1.ne_zero
          rw [hg2] at this
          rw [← sum_mul, this]; simp
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun j hj => ?_
          have hj' : j + 1 ≤ n + 1 := mem_range.1 hj
          simp_rw [sum_filter]
          rw [sum_comm, csum, sum_mul]
          refine sum_congr rfl fun x hx => ?_
          rw [← sum_filter, sum_monics_dvd (pw_monic (isInt j.succ_ne_zero hx) _)
            (by rwa [pw_deg j.succ_ne_zero hx]), pw_deg j.succ_ne_zero hx, lco, mul_sum,
            Nat.add_sub_add_right]
          refine sum_congr rfl fun g hg => ?_
          have hx' := isInt j.succ_ne_zero hx
          have hd := (mem_pts_iff hx' j.succ_ne_zero).1 hx
          have hpos : 0 < (j + 1) / (minpoly k x).natDegree :=
            Nat.div_pos (Nat.le_of_dvd j.succ_pos hd) (minpoly.natDegree_pos hx')
          rw [chi_mul F (pw_monic hx' _).ne_zero (mem_monics.1 hg).1.ne_zero, pw,
            chi_minpoly F hx' hpos.ne', Nat.mul_div_cancel' hd]
          simp
  rw [e1, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [show n + 1 - 1 - i + 1 = n - i + 1 by omega, show n - (n + 1 - 1 - i) = i by omega]

/-! ### Vanishing in degree `≥ deg F` -/

variable (Ω) in
/-- The same character read on the roots of `F`. -/
def psi (F g : k[X]) : ℤ := sgn (qq k) (nrm Ω F g)

theorem psi_mul (F g h : k[X]) : psi Ω F (g * h) = psi Ω F g * psi Ω F h := by
  rw [psi, nrm_mul_right, sgnq_mul (fix_nrm _ _) (fix_nrm _ _)]; rfl

theorem psi_congr {F g h : k[X]} (e : F ∣ g - h) : psi Ω F g = psi Ω F h := by
  obtain ⟨u, hu⟩ := e
  rw [sub_eq_iff_eq_add.1 hu, psi, psi, nrm, nrm]
  congr 2
  exact Multiset.map_congr rfl fun x hx => by simp [(mem_aroots.1 hx).2]

theorem prod_swap (s t : Multiset Ω) :
    (s.map fun a => (t.map fun b => a - b).prod).prod =
      (t.map fun b => (s.map fun a => a - b).prod).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, Multiset.prod_map_mul]

theorem nrm_recip {g : k[X]} (hg : g.Monic) (F : k[X]) :
    nrm Ω g F = (algebraMap k Ω F.leadingCoeff * (-1) ^ F.natDegree) ^ g.natDegree * nrm Ω F g := by
  have h1 : nrm Ω g F = ((g.aroots Ω).map fun a => algebraMap k Ω F.leadingCoeff *
      ((F.aroots Ω).map fun b => a - b).prod).prod := by
    rw [nrm]; congr 1
    exact Multiset.map_congr rfl fun a _ => (IsAlgClosed.splits _).aeval_eq_prod_aroots a
  have h2 : ∀ b : Ω, ((g.aroots Ω).map fun a => a - b).prod = (-1) ^ g.natDegree * aeval b g := by
    intro b
    rw [(IsAlgClosed.splits _).aeval_eq_prod_aroots_of_monic hg, ← card_rts (Ω := Ω) g]
    induction g.aroots Ω using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, pow_succ]; ring
  rw [h1, Multiset.prod_map_mul, prod_swap]
  simp only [h2, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, card_rts]
  rw [nrm, mul_pow, ← pow_mul, ← pow_mul, mul_comm F.natDegree, mul_assoc]

theorem chi_eq_psi {g : k[X]} (hg : g.Monic) (F : k[X]) :
    chi Ω F g = sgn (qq k) (algebraMap k Ω F.leadingCoeff * (-1) ^ F.natDegree) ^ g.natDegree *
      psi Ω F g := by
  have : ((-1 : Ω) ^ F.natDegree) ^ qq k = (-1) ^ F.natDegree := by
    rw [← pow_mul, mul_comm, pow_mul, odd_q.neg_one_pow]
  rw [chi, nrm_recip hg, sgnq_mul (fix_pow (fix_mul (fix_alg _) this) _) (fix_nrm _ _),
    sgnq_pow (fix_mul (fix_alg _) this)]
  rfl

theorem coprime_of_psi {F r : k[X]} (hF : F ≠ 0) (hr : psi Ω F r ≠ 0) : IsCoprime r F := by
  refine isCoprime_of_irreducible_dvd (fun h => hF h.2) fun P hP hPr hPF => hr ?_
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero Ω P
    (degree_pos_of_irreducible hP).ne'
  rw [psi, sgn_eq_zero, nrm, Multiset.prod_eq_zero_iff]
  refine Multiset.mem_map.2 ⟨x, mem_aroots.2 ⟨hF, aeval_eq_zero_of_dvd_aeval_eq_zero hPF hx⟩,
    aeval_eq_zero_of_dvd_aeval_eq_zero hPr hx⟩

theorem dvd_sub_mod (g F : k[X]) : F ∣ g % F - g := ⟨-(g / F), by
  linear_combination EuclideanDomain.mod_add_div g F⟩

theorem mod_congr {g h F : k[X]} (hF : F ≠ 0) (e : F ∣ g - h) : g % F = h % F := by
  rw [← sub_eq_zero]
  refine eq_zero_of_dvd_of_degree_lt (p := F) ?_ ?_
  · convert dvd_add (dvd_sub (dvd_sub_mod g F) (dvd_sub_mod h F)) e using 1; ring
  · exact (degree_sub_le _ _).trans_lt (max_lt (degree_mod_lt g hF) (degree_mod_lt h hF))

theorem sum_psi_eq_zero {F r : k[X]} (hF : F ≠ 0) (hr : psi Ω F r = -1) {n : ℕ}
    (hn : F.natDegree ≤ n) : ∑ g ∈ monics k n, (psi Ω F g : ℝ) = 0 := by
  obtain ⟨u, v, huv⟩ := coprime_of_psi hF (show psi Ω F r ≠ 0 by simp [hr])
  let φ : k[X] → k[X] := fun g => g + ((r * g) % F - g % F)
  have hmod : ∀ g : k[X], (g % F).degree < n := fun g =>
    (degree_mod_lt g hF).trans_le (by rw [degree_eq_natDegree hF]; exact_mod_cast hn)
  have hφ : ∀ g, F ∣ φ g - r * g := fun g => by
    have := dvd_sub (dvd_sub_mod (r * g) F) (dvd_sub_mod g F)
    convert this using 1; simp only [φ]; ring
  have hmem : ∀ g ∈ monics k n, φ g ∈ monics k n := fun g hg => by
    obtain ⟨h1, h2⟩ := mem_monics.1 hg
    exact mem_monics.2 (add_low h1 h2 ((degree_sub_le _ _).trans_lt (max_lt (hmod _) (hmod _))))
  have hinj : Set.InjOn φ (monics k n) := by
    intro g _ g' _ e
    have h1 : F ∣ r * (g - g') := by
      have := dvd_sub (hφ g') (hφ g)
      rw [e] at this; convert this using 1; ring
    have h2 : F ∣ g - g' := by
      have : g - g' = u * (r * (g - g')) + F * (v * (g - g')) := by linear_combination (g' - g) * huv
      rw [this]; exact dvd_add (h1.mul_left _) (dvd_mul_right _ _)
    have h3 : g % F = g' % F := mod_congr hF h2
    have h4 : (r * g) % F = (r * g') % F := mod_congr hF (by rwa [← mul_sub])
    simpa [φ, h3, h4] using e
  have himg : (monics k n).image φ = monics k n :=
    eq_of_subset_of_card_le (image_subset_iff.2 hmem) (card_image_of_injOn hinj).ge
  have : ∑ g ∈ monics k n, (psi Ω F g : ℝ) = -∑ g ∈ monics k n, (psi Ω F g : ℝ) := by
    conv_lhs => rw [← himg, sum_image hinj]
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun g _ => by rw [psi_congr (hφ g), psi_mul, hr]; simp
  linarith

/-- If the character sums are eventually smaller than `q^n - deg F`, the L-series is a
polynomial of degree `< deg F`. -/
theorem lco_eq_zero {F : k[X]} (hF : F ≠ 0) {j : ℕ} (hj : j ≠ 0) (hje : Even j)
    (hs : csum Ω F j < (qq k : ℝ) ^ j - F.natDegree) {n : ℕ} (hn : F.natDegree ≤ n) :
    lco Ω F n = 0 := by
  set ε := sgn (qq k) (algebraMap k Ω F.leadingCoeff * (-1) ^ F.natDegree) with hε
  have hε0 : ε ≠ 0 := by
    rw [hε, Ne, sgn_eq_zero]
    exact mul_ne_zero ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hF)) (by simp)
  rw [lco, sum_congr rfl fun g hg => by
    rw [chi_eq_psi (mem_monics.1 hg).1, (mem_monics.1 hg).2, Int.cast_mul], ← mul_sum]
  by_cases h : ∃ r, psi Ω F r = -1
  · obtain ⟨r, hr⟩ := h
    rw [sum_psi_eq_zero hF hr hn, mul_zero]
  exfalso
  push Not at h
  have hall : ∀ x ∈ pts k Ω j, (sgn (qq k ^ j) (aeval x F) : ℝ) = if ¬aeval x F = 0 then 1 else 0 := by
    intro x hx
    have hx' := isInt hj hx
    have hd := (mem_pts_iff hx' hj).1 hx
    have hpos : 0 < j / (minpoly k x).natDegree :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hj) hd) (minpoly.natDegree_pos hx')
    have e := chi_minpoly F hx' hpos.ne'
    rw [Nat.mul_div_cancel' hd] at e
    change chi Ω F (pw k x j) = _ at e
    rw [chi_eq_psi (pw_monic hx' j), pw_deg hj hx, ← hε] at e
    have hεj : ε ^ j = 1 := by
      have hc : ε = 0 ∨ ε = 1 ∨ ε = -1 := sgn_cases _ _
      rcases hc with h | h | h
      · exact absurd h hε0
      · simp [h]
      · rw [h, hje.neg_one_pow]
    rw [hεj, one_mul] at e
    by_cases h0 : aeval x F = 0
    · simp [h0, sgn]
    rw [if_pos h0]
    · have hc : psi Ω F (pw k x j) = 0 ∨ psi Ω F (pw k x j) = 1 ∨ psi Ω F (pw k x j) = -1 :=
        sgn_cases _ _
      rw [e] at hc
      rcases hc with h' | h' | h'
      · exact absurd (sgn_eq_zero.1 h') h0
      · simp [h']
      · exact absurd (e.trans h') (h _)
  rw [csum, sum_congr rfl hall, ← sum_filter, sum_const, nsmul_one] at hs
  have h1 := card_filter_add_card_filter_not (s := pts k Ω j) fun x => aeval x F = 0
  have h2 : ((pts k Ω j).filter fun x => aeval x F = 0).card ≤ F.natDegree :=
    (card_le_card fun x hx => Multiset.mem_toFinset.2 (mem_aroots.2 ⟨hF, (mem_filter.1 hx).2⟩)).trans
      ((Multiset.toFinset_card_le _).trans (card_rts F).le)
  rw [card_pts hj] at h1
  have : qq k ^ j ≤ ((pts k Ω j).filter fun x => ¬aeval x F = 0).card + F.natDegree := by omega
  have : (qq k : ℝ) ^ j ≤ ((pts k Ω j).filter fun x => ¬aeval x F = 0).card + F.natDegree := by
    exact_mod_cast this
  linarith

end

end ClassNumber
