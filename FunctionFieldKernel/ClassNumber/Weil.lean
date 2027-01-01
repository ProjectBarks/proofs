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

public import FunctionFieldKernel.ClassNumber.Euler
public import FunctionFieldKernel.Stepanov.PlaneCurvePointUpperBound

/-! Weil's bound for quadratic character sums with a constant polynomial in the degree, and
the resulting lower bound for `L(1/q, χ_F)`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

set_option autoImplicit false

namespace ClassNumber

open Polynomial Finset
open Polynomial.Bivariate (stepBound stepConst stepSigma stepA stepB stepC WeightedDegreeLE exists_card_le_add_mul_sqrt)

noncomputable section

/-- The constant in the character sum bound for polynomials of degree `d`. -/
def weilK (d : ℕ) : ℝ := 2000 * ((d : ℝ) + 1) ^ 2

theorem stepBound_le (d : ℕ) : stepBound 2 d d + d ≤ weilK d := by
  have h1 : stepConst 2 d ≤ 100 * (d + 1) ^ 2 := by
    simp only [stepConst, stepC, stepA]; nlinarith
  have h2 : stepSigma 2 d d ≤ 1600 * (d + 1) ^ 2 := by
    have e1 : stepA 2 d = 2 * d + 2 := by simp only [stepA]; ring
    have e2 : stepC 2 d = 6 * d + 3 := by simp only [stepC, e1]; ring
    have e3 : stepB 2 d d = 10 * d + 5 := by simp only [stepB, e2]; ring
    simp only [stepSigma, e1, e2, e3]; apply max_le <;> nlinarith
  have h1' : (stepConst 2 d : ℝ) ≤ 100 * ((d : ℝ) + 1) ^ 2 := by exact_mod_cast h1
  have h2' : (stepSigma 2 d d : ℝ) ≤ 1600 * ((d : ℝ) + 1) ^ 2 := by exact_mod_cast h2
  have : stepBound 2 d d ≤ 1600 * ((d : ℝ) + 1) ^ 2 := by
    unfold stepBound; apply max_le <;> push_cast <;> linarith
  have hd : (0 : ℝ) ≤ d := by positivity
  unfold weilK; nlinarith

variable {k : Type} [Field k] [Fintype k] [DecidableEq k] [OddChar k]
variable {Ω : Type} [Field Ω] [DecidableEq Ω] [Algebra k Ω] [IsAlgClosed Ω]

variable (Ω) in
/-- `F` is not a square over the algebraic closure. -/
def NonSq (F : k[X]) : Prop := ∀ g : (Polynomial Ω), g ^ 2 ≠ F.map (algebraMap k Ω)

theorem NonSq.ne_zero {F : k[X]} (h : NonSq Ω F) : F ≠ 0 := by
  rintro rfl; exact h 0 (by simp)

/-- A chosen square root. -/
def rt (y : Ω) : Ω := (IsAlgClosed.exists_pow_nat_eq y two_pos).choose

theorem rt_sq (y : Ω) : rt y ^ 2 = y := (IsAlgClosed.exists_pow_nat_eq y two_pos).choose_spec

/-- Upper bound for the number of `x` with a given nonzero sign. -/
theorem card_sign_le {F : k[X]} (hF : NonSq Ω F) {n : ℕ} (hn : n ≠ 0) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    2 * (((pts k Ω n).filter fun x => sgn (qq k ^ n) (aeval x F) = ε).card : ℝ) ≤
      (qq k : ℝ) ^ n + stepBound 2 F.natDegree F.natDegree * √((qq k : ℝ) ^ n) := by
  obtain ⟨p, _, e, hp, hcard⟩ := FiniteField.card' k
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hQ : qq k ^ n = p ^ ((e : ℕ) * n) := by rw [pow_mul, ← hcard]
  have h2 : (2 : Ω) ≠ 0 := two_ne (k := k)
  set f : (Polynomial Ω) := F.map (algebraMap k Ω) with hf
  have hfd : f.natDegree = F.natDegree := natDegree_map _
  set Ψc : Polynomial (Polynomial Ω) := X ^ 2 - C f with hΨc
  have hmon : Ψc.Monic := monic_X_pow_sub_C f two_ne_zero
  have hdeg : Ψc.natDegree = 2 := natDegree_X_pow_sub_C f
  have hirr : Irreducible Ψc := by
    rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three hdeg.ge (by omega)]
    refine Multiset.eq_zero_of_forall_notMem fun g hg => hF g ?_
    simpa [hΨc, sub_eq_zero] using (mem_roots hmon.ne_zero).1 hg
  have hder : derivative Ψc = C (C 2) * X := by
    rw [hΨc, derivative_sub, derivative_X_pow, derivative_C]; simp [map_ofNat]
  have hder0 : derivative Ψc ≠ 0 := by
    rw [hder]; exact mul_ne_zero (by simpa using h2) X_ne_zero
  have hΨcw : WeightedDegreeLE F.natDegree (F.natDegree * 2) Ψc := by
    refine WeightedDegreeLE.sub ?_ (WeightedDegreeLE.C (by omega))
    simpa using WeightedDegreeLE.C_mul_X_pow (w := F.natDegree) (n := F.natDegree * 2)
      (a := (1 : (Polynomial Ω))) (j := 2) (by simp)
  let T := (pts k Ω n).filter fun x => sgn (qq k ^ n) (aeval x F) = ε
  let y : Ω → Ω := fun x => rt (aeval x F)
  let S : Finset (Ω × Ω) := T.image (fun x => (x, y x)) ∪ T.image fun x => (x, -y x)
  have hy : ∀ x ∈ T, y x ^ 2 = aeval x F ∧ y x ≠ 0 ∧ x ^ qq k ^ n = x ∧
      aeval x F ^ (qq k ^ n / 2) = ε := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    have hfix := (mem_pts hn).1 hx1
    refine ⟨rt_sq _, fun h0 => ?_, hfix, ?_⟩
    · have : aeval x F = 0 := by rw [← rt_sq (aeval x F)]; simp [show rt (aeval x F) = 0 from h0]
      rw [this] at hx2; rcases hε with rfl | rfl <;> simp [sgn] at hx2
    · rw [← cast_sgn odd_q.pow (one_lt_qn hn) (by rw [← ev_pow, hfix]), hx2]
  have hS : S.card = 2 * T.card := by
    rw [card_union_of_disjoint, card_image_of_injective _ fun a b h => congrArg Prod.fst h,
      card_image_of_injective _ fun a b h => congrArg Prod.fst h, two_mul]
    rw [disjoint_left]
    intro P hP hP'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hP
    obtain ⟨x', -, e'⟩ := mem_image.1 hP'
    simp only [Prod.mk.injEq] at e'
    obtain ⟨rfl, e'⟩ := e'
    exact mul_ne_zero h2 (hy _ hx).2.1 (by linear_combination -e')
  have hR : WeightedDegreeLE F.natDegree F.natDegree (C (C (ε : Ω)) * X : Polynomial (Polynomial Ω)) := by
    simpa using WeightedDegreeLE.C_mul_X_pow (w := F.natDegree) (n := F.natDegree)
      (a := C (ε : Ω)) (j := 1) (by simp)
  have := exists_card_le_add_mul_sqrt 2 F.natDegree F.natDegree _ rfl Ω p ((e : ℕ) * n)
    (Nat.mul_pos e.pos (Nat.pos_of_ne_zero hn)) Ψc (C (C (ε : Ω)) * X) 1 hmon hirr hder0 hdeg hΨcw
    hR WeightedDegreeLE.one S ?_
  · rw [hS] at this
    have e2 : (p : ℝ) ^ ((e : ℕ) * n) = (qq k : ℝ) ^ n := by exact_mod_cast hQ.symm
    rw [e2] at this
    exact_mod_cast this
  · intro P hP
    obtain ⟨x, b, hx, rfl, hb⟩ : ∃ x b, x ∈ T ∧ P = (x, b) ∧ b ^ 2 = y x ^ 2 ∧ b ≠ 0 := by
      rcases mem_union.1 hP with hP | hP
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hP
        exact ⟨x, y x, hx, rfl, rfl, (hy x hx).2.1⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hP
        exact ⟨x, -y x, hx, rfl, by ring, neg_ne_zero.2 (hy x hx).2.1⟩
    obtain ⟨h1, -, h3, h4⟩ := hy x hx
    rw [h1] at hb
    have hb' : b ^ qq k ^ n = ε * b := by
      rw [← h4, ← hb.1, ← pow_mul, ← pow_succ, half_spec odd_q.pow,
        Nat.sub_add_cancel (one_lt_qn hn).le]
    rw [hder]
    simp only [hΨc, evalEval_sub, evalEval_pow, evalEval_X, evalEval_C, evalEval_mul,
      evalEval_one, ← hQ, hb', one_mul, hb.1]
    refine ⟨by simp [hf], mul_ne_zero (by simpa using h2) hb.2, h3, one_ne_zero, by simp⟩

/-- **Weil's bound** for quadratic character sums, with constant `2000 (d+1)^2`. -/
theorem abs_csum_le_weil {F : k[X]} (hF : NonSq Ω F) {n : ℕ} (hn : n ≠ 0) :
    |csum Ω F n| ≤ weilK F.natDegree * √((qq k : ℝ) ^ n) := by
  have hp := card_sign_le hF hn (Or.inl rfl)
  have hm := card_sign_le hF hn (Or.inr rfl)
  set P := ((pts k Ω n).filter fun x => sgn (qq k ^ n) (aeval x F) = 1).card
  set M := ((pts k Ω n).filter fun x => sgn (qq k ^ n) (aeval x F) = -1).card
  have hsum : csum Ω F n = (P : ℝ) - M := by
    have : csum Ω F n = ∑ x ∈ pts k Ω n, ((if sgn (qq k ^ n) (aeval x F) = 1 then (1 : ℝ) else 0) -
        if sgn (qq k ^ n) (aeval x F) = -1 then 1 else 0) := by
      refine sum_congr rfl fun x _ => ?_
      rcases sgn_cases (qq k ^ n) (aeval x F) with h | h | h <;> simp [h]
    rw [this, sum_sub_distrib]; simp [P, M]
  have htot : qq k ^ n ≤ P + M + F.natDegree := by
    rw [← card_pts (Ω := Ω) hn]
    have h2 : ((pts k Ω n).filter fun x => aeval x F = 0).card ≤ F.natDegree :=
      (card_le_card fun x hx => Multiset.mem_toFinset.2
        (mem_aroots.2 ⟨hF.ne_zero, (mem_filter.1 hx).2⟩)).trans
        ((Multiset.toFinset_card_le _).trans (card_rts F).le)
    refine le_trans ?_ (Nat.add_le_add_left h2 _)
    simp only [P, M, card_filter, ← sum_add_distrib]
    rw [card_eq_sum_ones]
    refine sum_le_sum fun x _ => ?_
    by_cases h0 : aeval x F = 0
    · simp [h0, sgn]
    · rcases sgn_cases (qq k ^ n) (aeval x F) with h | h | h
      · exact absurd (sgn_eq_zero.1 h) h0
      all_goals simp [h, h0]
  have htot' : (qq k : ℝ) ^ n ≤ P + M + F.natDegree := by exact_mod_cast htot
  have hs1 : 1 ≤ √((qq k : ℝ) ^ n) :=
    Real.one_le_sqrt.2 (one_le_pow₀ (by exact_mod_cast (one_lt_q (k := k)).le))
  have hK := mul_le_mul_of_nonneg_right (stepBound_le F.natDegree) (Real.sqrt_nonneg ((qq k : ℝ) ^ n))
  have hd : (F.natDegree : ℝ) ≤ F.natDegree * √((qq k : ℝ) ^ n) :=
    le_mul_of_one_le_right (by positivity) hs1
  rw [hsum, abs_le]
  constructor <;> linarith

variable (Ω) in
/-- `L(1/q, χ_F)`. -/
def lval (F : k[X]) : ℝ := ∑ n ∈ range F.natDegree, lco Ω F n / (qq k : ℝ) ^ n

theorem sqrt_pow' (a : ℝ) (ha : 0 ≤ a) (n : ℕ) : √(a ^ n) = √a ^ n := by
  rw [eq_comm, ← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg a) n), ← pow_mul, mul_comm, pow_mul,
    Real.sq_sqrt ha]

theorem lco_vanish {F : k[X]} (hF : NonSq Ω F) {n : ℕ} (hn : F.natDegree ≤ n) : lco Ω F n = 0 := by
  have hq : (1 : ℝ) < √(qq k : ℝ) := by
    rw [Real.lt_sqrt zero_le_one]; simpa using (one_lt_q (k := k))
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (weilK F.natDegree + F.natDegree) hq
  have hj : 2 * (m + 1) ≠ 0 := by omega
  refine lco_eq_zero hF.ne_zero hj (even_two_mul _) ?_ hn
  refine (le_abs_self _).trans_lt ((abs_csum_le_weil hF hj).trans_lt ?_)
  rw [sqrt_pow' _ (by positivity)]
  set s := √(qq k : ℝ)
  have hs : (qq k : ℝ) ^ (2 * (m + 1)) = s ^ (2 * (m + 1)) * s ^ (2 * (m + 1)) := by
    rw [← mul_pow, Real.mul_self_sqrt (by positivity)]
  rw [hs]
  have h1 : s ^ m ≤ s ^ (2 * (m + 1)) := pow_le_pow_right₀ hq.le (by omega)
  have h2 : 1 ≤ s ^ (2 * (m + 1)) := one_le_pow₀ hq.le
  have hd : (0 : ℝ) ≤ F.natDegree := by positivity
  nlinarith

variable (k Ω) in
/-- **Lower bound for `L(1/q, χ_F)`.** -/
theorem exists_le_lval : ∃ c : ℝ, 0 < c ∧ ∀ F : k[X], NonSq Ω F →
    c / (1 + Real.log (F.natDegree + 1)) ≤ lval Ω F := by
  have hq : (1 : ℝ) < qq k := by exact_mod_cast (one_lt_q (k := k))
  have hq0 : (0 : ℝ) < qq k := by linarith
  have hs : (1 : ℝ) < √(qq k : ℝ) := by rwa [Real.lt_sqrt zero_le_one, one_pow]
  obtain ⟨c, hc, H⟩ := exists_le_sum_of_logRec (r := (√(qq k : ℝ))⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ hs)
  have hl : 0 ≤ Real.log 2000 := Real.log_nonneg (by norm_num)
  refine ⟨c / (2 + Real.log 2000), by positivity, fun F hF => ?_⟩
  set d := F.natDegree
  have hld : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by simp)
  have hK : 1 ≤ weilK d := by unfold weilK; nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have main := H (fun n => lco Ω F n / (qq k : ℝ) ^ n) (fun j => csum Ω F j / (qq k : ℝ) ^ j) d
    (weilK d) hK (by simp [lco_zero]) (fun n hn => by simp [lco_vanish hF hn]) ?_ ?_ ?_
  · refine le_trans ?_ main
    have hlog : Real.log (weilK d) = Real.log 2000 + 2 * Real.log ((d : ℝ) + 1) := by
      rw [weilK, Real.log_mul (by norm_num) (by positivity), Real.log_pow]; simp
    have : 0 ≤ Real.log (weilK d) := Real.log_nonneg hK
    rw [div_div]
    refine div_le_div_of_nonneg_left hc.le (by positivity) ?_
    rw [hlog]; nlinarith
  · intro n
    rw [← mul_div_assoc, logRec (Ω := Ω) F n, sum_div]
    refine sum_congr rfl fun i hi => ?_
    rw [div_mul_div_comm, ← pow_add]
    congr 2
    have := mem_range.1 hi; omega
  · intro j
    rw [abs_div, abs_of_pos (pow_pos hq0 _), div_le_one (pow_pos hq0 _)]
    exact abs_csum_le F j.succ_ne_zero
  · intro j
    rw [abs_div, abs_of_pos (pow_pos hq0 _), div_le_iff₀ (pow_pos hq0 _)]
    refine (abs_csum_le_weil hF j.succ_ne_zero).trans_eq ?_
    rw [sqrt_pow' _ hq0.le, mul_assoc, ← mul_pow]
    congr 2
    rw [inv_mul_eq_div, eq_div_iff (by positivity), Real.mul_self_sqrt hq0.le]

end

end ClassNumber
