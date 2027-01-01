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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.CubicSupply.Pr.Selberg
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # An upper bound for primes in an arithmetic progression

The number of primes among `a + q i`, `i < N`, is at most `2 N (q / φ q) / log (z + 1) + z⁶`. -/

set_option autoImplicit false
set_option linter.style.openClassical false

namespace CubicSupply.Pr

open Finset Real
open scoped Finset Classical

noncomputable section
/-- `1 / p`. -/
def gp (p : ℕ) : ℝ := 1 / p

theorem gp_bounds {p : ℕ} (hp : p.Prime) : 0 < gp p ∧ gp p ≤ 1 / 2 :=
  ⟨one_div_pos.2 (by exact_mod_cast hp.pos),
    one_div_le_one_div_of_le two_pos (by exact_mod_cast hp.two_le)⟩

theorem gp_le_hw {p : ℕ} (hp : p.Prime) : gp p ≤ hw gp p := by
  obtain ⟨h1, h2⟩ := gp_bounds hp
  rw [hw, le_div_iff₀ (by linarith)]; nlinarith

/-- Sets of primes not dividing `q` with product at most `z`. -/
def supp (q z : ℕ) : Finset (Finset ℕ) :=
  ((z.primesLE.filter fun p => ¬ p ∣ q).powerset).filter fun L => ∏ p ∈ L, p ≤ z

theorem prod_pos' {L : Finset ℕ} (h : ∀ p ∈ L, p.Prime) : 0 < ∏ p ∈ L, p :=
  prod_pos fun p hp => (h p hp).pos

theorem mem_supp {q z : ℕ} {L : Finset ℕ} :
    L ∈ supp q z ↔ (∀ p ∈ L, p.Prime ∧ ¬ p ∣ q) ∧ ∏ p ∈ L, p ≤ z := by
  simp only [supp, mem_filter, mem_powerset, subset_iff, Nat.mem_primesLE]
  refine ⟨fun h => ⟨fun p hp => ⟨(h.1 hp).1.2, (h.1 hp).2⟩, h.2⟩, fun h => ⟨fun p hp => ?_, h.2⟩⟩
  exact ⟨⟨(Nat.le_of_dvd (prod_pos' fun r hr => (h.1 r hr).1) (dvd_prod_of_mem _ hp)).trans h.2,
    (h.1 p hp).1⟩, (h.1 p hp).2⟩

theorem prod_dvd_iff {L : Finset ℕ} (hL : ∀ p ∈ L, p.Prime) (n : ℕ) :
    (∏ p ∈ L, p) ∣ n ↔ ∀ p ∈ L, p ∣ n :=
  ⟨fun h _ hp => (dvd_prod_of_mem _ hp).trans h,
    fun h => prod_primes_dvd n (fun p hp => (hL p hp).prime) h⟩

theorem coprime_prod {q : ℕ} {L : Finset ℕ} (hL : ∀ p ∈ L, p.Prime ∧ ¬ p ∣ q) :
    Nat.Coprime q (∏ p ∈ L, p) :=
  Nat.Coprime.prod_right fun p hp => ((hL p hp).1.coprime_iff_not_dvd.2 (hL p hp).2).symm

/-- Counting one residue class below `N`. -/
theorem abs_count_sub_le {d : ℕ} (hd : 0 < d) (v N : ℕ) :
    |((#{i ∈ range N | i ≡ v [MOD d]} : ℕ) : ℝ) - N / d| ≤ 1 := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hd]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ((N / d : ℕ) : ℝ) ≤ N / d := Nat.cast_div_le
  have h2 : (N : ℝ) / d < (N / d : ℕ) + 1 := by
    rw [div_lt_iff₀ hd']
    exact_mod_cast (by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hd : N < (N / d + 1) * d)
  rw [abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith

theorem exists_class {q d : ℕ} (hd : 0 < d) (hc : Nat.Coprime q d) (a : ℕ) :
    ∃ v : ℕ, ∀ i, d ∣ a + q * i ↔ i ≡ v [MOD d] := by
  have : NeZero d := ⟨hd.ne'⟩
  let u := ZMod.unitOfCoprime q hc
  refine ⟨((-(a : ZMod d)) * (u⁻¹ : (ZMod d)ˣ)).val, fun i => ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  push_cast
  have hu : (u : ZMod d) = q := ZMod.coe_unitOfCoprime q hc
  rw [← hu]
  constructor
  · intro h
    rw [show -(a : ZMod d) = u * i by linear_combination -h, mul_comm (u : ZMod d), mul_assoc,
      Units.mul_inv, mul_one]
  · intro h
    rw [h, mul_left_comm, Units.mul_inv, mul_one, add_neg_cancel]

theorem cnt_le {q : ℕ} (a N : ℕ) {J : Finset ℕ} (hJ : ∀ p ∈ J, p.Prime ∧ ¬ p ∣ q) :
    |cnt (range N) (fun p i => p ∣ a + q * i) J - N * ∏ p ∈ J, gp p| ≤ 1 := by
  have hP : ∀ p ∈ J, p.Prime := fun p hp => (hJ p hp).1
  obtain ⟨v, hv⟩ := exists_class (prod_pos' hP) (coprime_prod hJ) a
  have e : cnt (range N) (fun p i => p ∣ a + q * i) J =
      ((#{i ∈ range N | i ≡ v [MOD ∏ p ∈ J, p]} : ℕ) : ℝ) := by
    unfold cnt; congr 2; ext i; simp only [mem_filter, ← hv, prod_dvd_iff hP]
  rw [e, show ∏ p ∈ J, gp p = 1 / ((∏ p ∈ J, p : ℕ) : ℝ) by simp [gp], mul_one_div]
  exact abs_count_sub_le (prod_pos' hP) v N

/-- `G(z)`. -/
def gsum (q z : ℕ) : ℝ := ∑ L ∈ supp q z, ∏ p ∈ L, hw gp p

theorem inv_prod_le {L : Finset ℕ} (hL : ∀ p ∈ L, p.Prime) :
    1 / ((∏ p ∈ L, p : ℕ) : ℝ) ≤ ∏ p ∈ L, hw gp p := by
  rw [show 1 / ((∏ p ∈ L, p : ℕ) : ℝ) = ∏ p ∈ L, gp p by simp [gp]]
  exact prod_le_prod₀ (fun p hp => (gp_bounds (hL p hp)).1.le) fun p hp => gp_le_hw (hL p hp)

theorem euler_eq {q : ℕ} (hq : 0 < q) :
    ∑ L ∈ q.primeFactors.powerset, ∏ p ∈ L, hw gp p = q / q.totient := by
  have e : ∀ p ∈ q.primeFactors, 1 + hw gp p = p / ((p - 1 : ℕ) : ℝ) := by
    intro p hp
    have hp := Nat.prime_of_mem_primeFactors hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [Nat.cast_sub hp.one_le, Nat.cast_one, hw, gp]
    have : (p : ℝ) - 1 ≠ 0 := by intro h; linarith
    field_simp; ring
  rw [← prod_one_add, prod_congr rfl e, prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod]
  have h1 : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  have h2 : (0 : ℝ) < ((∏ p ∈ q.primeFactors, (p - 1) : ℕ) : ℝ) := by
    exact_mod_cast prod_pos fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  rw [div_eq_div_iff h2.ne' h1.ne', mul_comm]
  exact_mod_cast Nat.totient_mul_prod_primeFactors q

theorem sum_inv_sq_le {z : ℕ} (hz : 1 ≤ z) : ∑ d ∈ Icc 1 z, 1 / (d : ℝ) ^ 2 ≤ 2 := by
  have := sum_Ioc_inv_sq_le_sub (α := ℝ) one_ne_zero hz
  rw [← add_sum_Ioc_eq_sum_Icc hz]
  simp only [one_div, Nat.cast_one, one_pow, inv_one] at this ⊢
  have : (0 : ℝ) ≤ (z : ℝ)⁻¹ := by positivity
  linarith

theorem log_le_gsum {q z : ℕ} (hq : 0 < q) (hz : 1 ≤ z) :
    log (z + 1) ≤ 2 * (q / q.totient) * gsum q z := by
  set T := (Icc 1 z ×ˢ q.primeFactors.powerset) ×ˢ supp q z with hT
  let f : (ℕ × Finset ℕ) × Finset ℕ → ℕ := fun t => t.1.1 ^ 2 * ((∏ p ∈ t.1.2, p) * ∏ p ∈ t.2, p)
  have hcov : Icc 1 z ⊆ T.image f := by
    intro n hn
    obtain ⟨hn0, hnz⟩ := mem_Icc.1 hn
    obtain ⟨s, d, hs0, hd0, rfl, hs⟩ := Nat.sq_mul_squarefree_of_pos (n := n) hn0
    have hsplit : (∏ p ∈ s.primeFactors.filter (· ∣ q), p) *
        ∏ p ∈ s.primeFactors.filter (fun p => ¬ p ∣ q), p = s := by
      rw [prod_filter_mul_prod_filter_not, Nat.prod_primeFactors_of_squarefree hs]
    refine mem_image.2 ⟨((d, s.primeFactors.filter (· ∣ q)),
      s.primeFactors.filter (fun p => ¬ p ∣ q)), ?_, by simp only [f, hsplit]⟩
    have hsz : s ≤ z := (Nat.le_mul_of_pos_left _ (by positivity)).trans hnz
    have hdz : d ≤ z := ((Nat.le_self_pow two_ne_zero d).trans
      (Nat.le_mul_of_pos_right _ hs0)).trans hnz
    simp only [hT, mem_product, mem_Icc, mem_powerset]
    refine ⟨⟨⟨hd0, hdz⟩, fun p hp => ?_⟩, mem_supp.2 ⟨fun p hp => ?_, ?_⟩⟩
    · rw [mem_filter] at hp
      exact Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hp.1, hp.2, hq.ne'⟩
    · rw [mem_filter] at hp
      exact ⟨Nat.prime_of_mem_primeFactors hp.1, hp.2⟩
    · exact (Nat.le_of_dvd hs0 (Dvd.intro_left _ hsplit)).trans hsz
  have hA : ∀ L ∈ q.primeFactors.powerset, ∀ p ∈ L, p.Prime := fun L hL p hp =>
    Nat.prime_of_mem_primeFactors (mem_powerset.1 hL hp)
  have hB : ∀ L ∈ supp q z, ∀ p ∈ L, p.Prime := fun L hL p hp => ((mem_supp.1 hL).1 p hp).1
  have hw0 : ∀ L : Finset ℕ, (∀ p ∈ L, p.Prime) → 0 ≤ ∏ p ∈ L, hw gp p := fun L hL =>
    le_trans (by positivity) (inv_prod_le hL)
  calc log (z + 1) ≤ ∑ n ∈ Icc 1 z, 1 / (n : ℝ) := by
        simpa [harmonic_eq_sum_Icc] using log_add_one_le_harmonic z
    _ ≤ ∑ n ∈ T.image f, 1 / (n : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
    _ ≤ ∑ t ∈ T, 1 / (f t : ℝ) := sum_image_le_of_nonneg fun _ _ => by positivity
    _ ≤ ∑ t ∈ T, 1 / (t.1.1 : ℝ) ^ 2 * (∏ p ∈ t.1.2, hw gp p) * ∏ p ∈ t.2, hw gp p := by
        refine sum_le_sum fun t ht => ?_
        simp only [hT, mem_product] at ht
        simp only [f]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, ← one_div_mul_one_div,
          ← one_div_mul_one_div, ← mul_assoc]
        have := hw0 _ (hA _ ht.1.2)
        gcongr
        · exact inv_prod_le (hA _ ht.1.2)
        · exact inv_prod_le (hB _ ht.2)
    _ = (∑ d ∈ Icc 1 z, 1 / (d : ℝ) ^ 2) * ((q / q.totient) * gsum q z) := by
        rw [← euler_eq hq, gsum, hT, sum_mul_sum]
        simp only [sum_product]
        rw [sum_mul]
        refine sum_congr rfl fun d _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun L _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => mul_assoc _ _ _
    _ ≤ _ := by
        have : 0 ≤ gsum q z := sum_nonneg fun L hL => hw0 L (hB L hL)
        rw [mul_assoc]
        gcongr
        exact sum_inv_sq_le hz

theorem three_pow_le {L : Finset ℕ} (hL : ∀ p ∈ L, p.Prime) :
    (3 : ℝ) ^ #L ≤ ((∏ p ∈ L, p : ℕ) : ℝ) ^ 2 := by
  rw [← prod_const, Nat.cast_prod, ← prod_pow]
  refine prod_le_prod₀ (fun _ _ => by norm_num) fun p hp => ?_
  have : (2 : ℝ) ≤ p := by exact_mod_cast (hL p hp).two_le
  nlinarith

theorem card_supp_le (q z : ℕ) : #(supp q z) ≤ z := by
  have hP : ∀ L ∈ supp q z, ∀ p ∈ L, p.Prime := fun L hL p hp => ((mem_supp.1 hL).1 p hp).1
  refine (card_le_card_of_injOn (t := Icc 1 z) (fun L => ∏ p ∈ L, p) (fun L hL => ?_)
    fun L hL L' hL' e => ?_).trans (by simp)
  · exact mem_Icc.2 ⟨prod_pos' (hP L hL), (mem_supp.1 hL).2⟩
  · simp only at e
    rw [← Nat.primeFactors_prod (hP L hL), e, Nat.primeFactors_prod (hP L' hL')]

theorem union_bounds {q z : ℕ} {L L' J : Finset ℕ} (hL : L ∈ supp q z)
    (hL' : L' ∈ supp q z) (hJ : ∀ p ∈ J, p ∈ L ∨ p ∈ L') :
    (∀ p ∈ J, p.Prime ∧ ¬ p ∣ q) ∧ (3 : ℝ) ^ #J ≤ (z : ℝ) ^ 4 := by
  obtain ⟨hA, h1⟩ := mem_supp.1 hL
  obtain ⟨hB, h2⟩ := mem_supp.1 hL'
  have hU : ∀ p ∈ J, p.Prime ∧ ¬ p ∣ q := fun p hp => (hJ p hp).elim (hA p) (hB p)
  have h3 : ∏ p ∈ J, p ≤ z ^ 2 := by
    rw [sq]
    refine le_trans (prod_le_prod_of_subset_of_one_le (s := J) (t := L ∪ L') (f := fun p => p)
      (fun p hp => mem_union.2 (hJ p hp)) fun p hp _ => ?_) (le_trans ?_ (Nat.mul_le_mul h1 h2))
    · exact ((mem_union.1 hp).elim (hA p) (hB p)).1.one_le
    rw [← prod_union_inter]
    exact Nat.le_mul_of_pos_right _ (prod_pos' fun p hp => (hA p (mem_inter.1 hp).1).1)
  refine ⟨hU, (three_pow_le fun p hp => (hU p hp).1).trans ?_⟩
  have : ((∏ p ∈ J, p : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by exact_mod_cast h3
  calc _ ≤ ((z : ℝ) ^ 2) ^ 2 := by gcongr
    _ = _ := by ring

/-- The number of `i < N` for which `a + q i` is a prime larger than `z`. -/
theorem card_primes_gt_le {q z : ℕ} (hq : 0 < q) (hz : 1 ≤ z) (a N : ℕ) :
    (#{i ∈ range N | (a + q * i).Prime ∧ z < a + q * i} : ℝ) ≤
      2 * N * (q / q.totient) / log (z + 1) + (z : ℝ) ^ 6 := by
  have hP : ∀ L ∈ supp q z, ∀ p ∈ L, p.Prime ∧ ¬ p ∣ q := fun L hL => (mem_supp.1 hL).1
  have h0 : ∅ ∈ supp q z := mem_supp.2 ⟨by simp, by simpa using hz⟩
  have key := selberg (range N) (fun p i => p ∣ a + q * i) gp (supp q z) h0 N 1 ((z : ℝ) ^ 4)
    zero_le_one (by positivity) (fun L hL p hp => gp_bounds (hP L hL p hp).1)
    (fun L hL L' hL' J hJ => cnt_le a N fun p hp => (union_bounds hL hL' fun _ h => @mem_union _ (_) _ _ _ |>.1 h).1 p (hJ hp))
    fun L hL L' hL' => (union_bounds hL hL' fun _ h => @mem_union _ (_) _ _ _ |>.1 h).2
  have hsub : #{i ∈ range N | (a + q * i).Prime ∧ z < a + q * i} ≤
      #{i ∈ range N | ∀ L ∈ supp q z, ∀ p ∈ L, ¬ p ∣ a + q * i} := by
    refine card_le_card fun i hi => ?_
    simp only [mem_filter] at hi ⊢
    refine ⟨hi.1, fun L hL p hp hd => ?_⟩
    have := (Nat.prime_dvd_prime_iff_eq (hP L hL p hp).1 hi.2.1).1 hd
    have := (Nat.le_of_dvd (prod_pos' fun r hr => (hP L hL r hr).1)
      (dvd_prod_of_mem (fun r => r) hp)).trans (mem_supp.1 hL).2
    omega
  refine (Nat.cast_le.2 hsub).trans (le_trans (le_of_eq ?_) (key.trans (add_le_add ?_ ?_)))
  · congr 2
    ext; simp
  · have hl : 0 < log ((z : ℝ) + 1) := log_pos (by
      have : (1 : ℝ) ≤ z := by exact_mod_cast hz
      linarith)
    have hG := log_le_gsum hq hz
    have hφ : (0 : ℝ) < q / q.totient :=
      div_pos (by exact_mod_cast hq) (by exact_mod_cast Nat.totient_pos.2 hq)
    have hG0 : 0 < gsum q z := pos_of_mul_pos_right (hl.trans_le hG) (by positivity)
    change (N : ℝ) / gsum q z ≤ _
    rw [div_le_div_iff₀ hG0 hl]
    calc (N : ℝ) * log (z + 1) ≤ N * (2 * (q / q.totient) * gsum q z) := by gcongr
      _ = _ := by ring
  · have : (#(supp q z) : ℝ) ≤ z := by exact_mod_cast card_supp_le q z
    calc 1 * (z : ℝ) ^ 4 * #(supp q z) ^ 2 ≤ 1 * (z : ℝ) ^ 4 * (z : ℝ) ^ 2 := by gcongr
      _ = _ := by ring

end

end CubicSupply.Pr
end
