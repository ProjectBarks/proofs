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

public import ThinPart.Shared.Residue
public import ThinPart.LieArith.Primes

@[expose] public section

set_option linter.all false

/-!
# Class number times regulator of intermediate fields
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tm

open Module Finset Real NumberField NumberField.Units NumberField.InfinitePlace
open LieArith (classNumber_mul_regulator_le dsc dsc_pos log_dsc_eq one_le_dsc one_le_relDisc relDisc)
open IntermediateField (fixedField)
open scoped Classical

noncomputable section

/-- `n ≤ φ(n)²` for odd `n` and `n ≤ 2 φ(n)²` in general. -/
theorem le_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 ∧ (Odd n → n ≤ n.totient ^ 2) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p k hp hk =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.totient_prime_pow_succ hp]
    have hq : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.pos
    rw [pow_succ]
    generalize p ^ k = q at hq ⊢
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hp.two_le
    rw [show j + 2 - 1 = j + 1 by omega]
    have hqq : q ≤ q ^ 2 := by nlinarith
    rcases j with _ | j
    · refine ⟨by nlinarith, fun h => ?_⟩
      exact absurd (Nat.odd_mul.1 h).2 (by decide)
    · have : q * (j + 1 + 2) ≤ (q * (j + 1 + 1)) ^ 2 := by
        have : j + 1 + 2 ≤ (j + 1 + 1) ^ 2 := by nlinarith
        rw [mul_pow]; exact Nat.mul_le_mul hqq this
      exact ⟨by omega, fun _ => this⟩
  | coprime a b _ _ hab ha hb =>
    rw [Nat.totient_mul hab, mul_pow]
    refine ⟨?_, fun h => Nat.mul_le_mul (ha.2 (Nat.odd_mul.1 h).1) (hb.2 (Nat.odd_mul.1 h).2)⟩
    rcases Nat.even_or_odd a with he | ho
    · have hob : Odd b := by
        rw [← Nat.not_even_iff_odd]; intro hb'
        have := Nat.dvd_gcd he.two_dvd hb'.two_dvd
        rw [hab] at this; omega
      rw [← mul_assoc]; exact Nat.mul_le_mul ha.1 (hb.2 hob)
    · rw [mul_left_comm]; exact Nat.mul_le_mul (ha.2 ho) hb.1

section
variable (K : Type) [Field K] [NumberField K]

/-- `log (h R)`. -/
def lhr : ℝ := log (classNumber K * regulator K)

/-- `log κ`. -/
def lres : ℝ := log (dedekindZeta_residue K)

theorem hr_pos : (0 : ℝ) < classNumber K * regulator K :=
  mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (classNumber_ne_zero K))) (regulator_pos K)

theorem log_torsion_le : log (torsionOrder K) ≤ 2 * finrank ℚ K + 2 := by
  obtain ⟨μ, hμ⟩ : ∃ μ : torsion K, orderOf μ = torsionOrder K :=
    IsCyclic.exists_ofOrder_eq_natCard
  rw [← IsPrimitiveRoot.iff_orderOf, ← IsPrimitiveRoot.coe_submonoidClass_iff,
    ← IsPrimitiveRoot.coe_units_iff] at hμ
  have hζ := hμ.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have h1 : (torsionOrder K).totient ≤ finrank ℚ K := by
    simpa using hζ.lcm_totient_le_finrank hζ
      (Polynomial.cyclotomic.irreducible_rat (by simp [torsionOrder_pos]))
  have h2 : torsionOrder K ≤ 2 * finrank ℚ K ^ 2 :=
    (le_totient_sq _).1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _))
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have h3 := log_le_log (Nat.cast_pos.2 (torsionOrder_pos K))
    (show (torsionOrder K : ℝ) ≤ 2 * (finrank ℚ K : ℝ) ^ 2 by exact_mod_cast h2)
  rw [log_mul two_ne_zero (by positivity), log_pow] at h3
  have := log_le_self hd.le
  have := log_le_self (zero_le_two (α := ℝ))
  push_cast at h3
  linarith

/-- The class number formula up to a bounded multiple of the degree. -/
theorem abs_lhr_sub_le : |lhr K - (log (dsc K) / 2 + lres K)| ≤ 10 * finrank ℚ K := by
  have hD := dsc_pos (K := K)
  have hw : (0 : ℝ) < torsionOrder K := Nat.cast_pos.2 (torsionOrder_pos K)
  have hpi : (1 : ℝ) ≤ 2 * π := by linarith [pi_gt_three]
  have hpi0 : (0 : ℝ) < 2 * π := by linarith
  have hhr := hr_pos K
  have e : dedekindZeta_residue K = 2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K *
      (classNumber K * regulator K) / (torsionOrder K * √(dsc K)) := by
    rw [dedekindZeta_residue_def, dsc]; ring
  rw [lres, e, log_div (by positivity) (by positivity), log_mul (by positivity) hhr.ne',
    log_mul (by positivity) (by positivity), log_mul hw.ne' (by positivity), log_pow, log_pow,
    log_sqrt hD.le, ← lhr]
  have c1 := log_torsion_le K
  have c2 : 0 ≤ log (torsionOrder K) := log_natCast_nonneg _
  have c3 : (nrRealPlaces K + 2 * nrComplexPlaces K : ℝ) = finrank ℚ K := by
    exact_mod_cast card_add_two_mul_card_eq_rank K
  have c4 : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have r0 : (0 : ℝ) ≤ nrRealPlaces K := Nat.cast_nonneg _
  have s0 : (0 : ℝ) ≤ nrComplexPlaces K := Nat.cast_nonneg _
  have a1 := mul_le_mul_of_nonneg_left (log_le_self (zero_le_two (α := ℝ))) r0
  have a2 := mul_nonneg r0 (log_nonneg one_le_two)
  have a3 := mul_le_mul_of_nonneg_left (show log (2 * π) ≤ 8 by
    linarith [log_le_self hpi0.le, pi_lt_four]) s0
  have a4 := mul_nonneg s0 (log_nonneg hpi)
  rw [abs_le]; constructor <;> linarith

end

theorem log_dsc_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ log (dsc K) :=
  log_nonneg one_le_dsc

theorem exists_lhr_le {ε : ℝ} (hε : 0 < ε) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (K : Type) [Field K] [NumberField K],
      lhr K ≤ B * finrank ℚ K + (1 / 2 + ε) * log (dsc K) := by
  obtain ⟨C, hC, h⟩ := classNumber_mul_regulator_le hε
  refine ⟨max (log C) 0, le_max_right _ _, fun K _ _ => ?_⟩
  have hD := dsc_pos (K := K)
  have h' : (classNumber K : ℝ) * regulator K ≤ C ^ finrank ℚ K * dsc K ^ (1 / 2 + ε) := h K
  refine (log_le_log (hr_pos K) h').trans ?_
  rw [log_mul (by positivity) (by positivity), log_pow, log_rpow hD, mul_comm (finrank ℚ K : ℝ)]
  gcongr
  exact le_max_left _ _

section
variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]

variable (k L) in
/-- `log ρ`. -/
abbrev lrho : ℝ := log (relDisc k L)

theorem lrho_nonneg : 0 ≤ lrho k L := log_nonneg one_le_relDisc

theorem finrank_le_mul {n : ℕ} (hn : finrank k L ≤ n) :
    (finrank ℚ L : ℝ) ≤ n * finrank ℚ k := by
  rw [← finrank_mul_finrank ℚ k L, mul_comm (finrank ℚ k)]
  exact_mod_cast Nat.mul_le_mul_right _ hn

theorem log_dsc_le_mul {n : ℕ} (hn : finrank k L ≤ n) :
    log (dsc L) ≤ lrho k L + n * log (dsc k) := by
  rw [log_dsc_eq (k := k)]
  gcongr
  exact log_dsc_nonneg k

variable [IsGalois k L] (H : Subgroup (L ≃ₐ[k] L))

theorem finrank_ff : finrank k (fixedField H) = H.index := by
  have h1 := finrank_mul_finrank k (fixedField H) L
  rw [IntermediateField.finrank_fixedField_eq_card, ← IsGalois.card_aut_eq_finrank k L,
    ← H.index_mul_card] at h1
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1

theorem finrank_ff_le : (finrank ℚ (fixedField H) : ℝ) ≤ finrank ℚ L :=
  Nat.cast_le.2 (finrank_mul_finrank ℚ (fixedField H) L ▸ Nat.le_mul_of_pos_right _ finrank_pos)

theorem log_dsc_ff : H.index * log (dsc k) ≤ log (dsc (fixedField H)) ∧
    log (dsc (fixedField H)) ≤ H.index * log (dsc k) + lrho k L := by
  have h1 := log_dsc_eq (k := k) (L := fixedField H)
  have h2 := log_dsc_eq (k := fixedField H) (L := L)
  have h3 := log_dsc_eq (k := k) (L := L)
  have h4 : (finrank k L : ℝ) = H.index * finrank (fixedField H) L := by
    rw [← finrank_ff H]; exact_mod_cast (finrank_mul_finrank k (fixedField H) L).symm
  rw [finrank_ff] at h1
  rw [h4] at h3
  have a1 := lrho_nonneg (k := k) (L := fixedField H)
  have a2 := lrho_nonneg (k := fixedField H) (L := L)
  have a3 : (1 : ℝ) ≤ finrank (fixedField H) L := Nat.one_le_cast.2 finrank_pos
  simp only [lrho] at *
  refine ⟨by linarith, ?_⟩
  have := le_mul_of_one_le_left a1 a3
  nlinarith

end

section
variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [IsGalois k L]

/-- `ResidueC` in logarithmic form. -/
theorem exists_sum_lres (hR : ResidueC) (n : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
      [IsGalois k L], finrank k L ≤ n → ∀ H H' : Subgroup (L ≃ₐ[k] L),
      lres (fixedField H) - lres (fixedField H') ≤ C * finrank ℚ k + ε * log (dsc L) := by
  obtain ⟨C, hC, h⟩ := hR n 2 ε hε
  refine ⟨C, hC, fun k L _ _ _ _ _ _ hn H H' => ?_⟩
  let c : Subgroup (L ≃ₐ[k] L) → ℤ := fun J => (if J = H' then 1 else 0) - (if J = H then 1 else 0)
  have key := h k L hn c (by simp [c, sum_sub_distrib]) (by
    refine (sum_le_sum (g := fun J => ((if J = H' then 1 else 0) + (if J = H then 1 else 0) : ℤ))
      fun J _ => ?_).trans (by simp [sum_add_distrib])
    simp only [c]; split_ifs <;> simp)
  have hpos : ∀ J : Subgroup (L ≃ₐ[k] L), 0 < dedekindZeta_residue (fixedField J) := fun _ =>
    dedekindZeta_residue_pos _
  have hprod : 0 < ∏ J, dedekindZeta_residue (fixedField J) ^ c J :=
    prod_pos fun J _ => zpow_pos (hpos J) _
  have hD : 0 < |(discr L : ℝ)| := dsc_pos
  rw [← log_le_log_iff (by positivity) hprod, log_prod fun J _ => (zpow_pos (hpos J) _).ne',
    log_mul (exp_pos _).ne' (by positivity), log_exp, log_rpow hD] at key
  simp only [log_zpow, c, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul,
    ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq', mem_univ, if_true] at key
  simp only [lres, dsc]
  linarith

end

/-- **Class number times regulator of the intermediate fields.** -/
theorem exists_lhr_cmp (hR : ResidueC) (n : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
      [IsGalois k L], finrank k L ≤ n →
      lres (fixedField (⊥ : Subgroup (L ≃ₐ[k] L))) ≤
          C * (finrank ℚ k + lrho k L) + ε * log (dsc k) ∧
        ∀ H : Subgroup (L ≃ₐ[k] L), |lhr (fixedField H) -
          (log (dsc k) / 2 * H.index + lres (fixedField (⊥ : Subgroup (L ≃ₐ[k] L))))| ≤
            C * (finrank ℚ k + lrho k L) + ε * log (dsc k) := by
  set v := min 1 (ε / (n + 1)) with hv
  have hv0 : 0 < v := lt_min one_pos (by positivity)
  have hv1 : v ≤ 1 := min_le_left _ _
  have hvn : v * n ≤ ε := by
    have : v * (n + 1) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    linarith
  obtain ⟨C, hC, h⟩ := exists_sum_lres hR n hv0
  obtain ⟨B, hB, hb⟩ := exists_lhr_le hv0
  refine ⟨C + (B + 10) * n + 2, by positivity, fun k L _ _ _ _ _ _ hn => ?_⟩
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have r0 := lrho_nonneg (k := k) (L := L)
  have l0 := log_dsc_nonneg k
  have e1 : (finrank ℚ L : ℝ) ≤ n * finrank ℚ k := finrank_le_mul hn
  have e2 := mul_le_mul_of_nonneg_left (log_dsc_le_mul (k := k) (L := L) hn) hv0.le
  have e3 := mul_le_mul_of_nonneg_right hvn l0
  have e4 := mul_le_mul_of_nonneg_right hv1 r0
  have e5 := mul_le_mul_of_nonneg_left e1 (show 0 ≤ B + 10 by positivity)
  have e6 : 0 ≤ (C + (B + 10) * n) * lrho k L := by positivity
  have e6' : (C + (B + 10) * n + 2) * (finrank ℚ k + lrho k L) = C * finrank ℚ k +
      (B + 10) * (n * finrank ℚ k) + 2 * finrank ℚ k + (C + (B + 10) * n) * lrho k L +
        2 * lrho k L := by ring
  have e7 : 0 ≤ (B + 10) * finrank ℚ L := by positivity
  have e8 : 0 ≤ C * finrank ℚ k := by positivity
  have e9 : 0 ≤ B * finrank ℚ L := by positivity
  have main : ∀ x : ℝ, x ≤ C * finrank ℚ k + (B + 10) * finrank ℚ L + lrho k L +
      v * log (dsc L) → x ≤ (C + (B + 10) * n + 2) * (finrank ℚ k + lrho k L) +
        ε * log (dsc k) := fun x hx => by rw [e6']; linarith
  refine ⟨main _ ?_, fun H => main _ ?_⟩
  · set F := fixedField (⊥ : Subgroup (L ≃ₐ[k] L))
    have a1 := (abs_le.1 (abs_lhr_sub_le F)).1
    have a2 := hb F
    have a3 := mul_le_mul_of_nonneg_left (finrank_ff_le (⊥ : Subgroup (L ≃ₐ[k] L)))
      (show 0 ≤ B + 10 by positivity)
    have a4 : log (dsc F) ≤ log (dsc L) := by
      rw [log_dsc_eq (k := F) (L := L)]
      have : (1 : ℝ) ≤ finrank F L := Nat.one_le_cast.2 finrank_pos
      linarith [lrho_nonneg (k := F) (L := L), le_mul_of_one_le_left (log_dsc_nonneg F) this]
    have a5 := mul_le_mul_of_nonneg_left a4 hv0.le
    linarith
  · obtain ⟨a1, a2⟩ := abs_le.1 (abs_lhr_sub_le (fixedField H))
    obtain ⟨a3, a4⟩ := log_dsc_ff H
    have a5 := h k L hn H ⊥
    have a6 := h k L hn ⊥ H
    have a7 := finrank_ff_le H
    rw [abs_le]; constructor <;> linarith

end

end Shared.Tm
