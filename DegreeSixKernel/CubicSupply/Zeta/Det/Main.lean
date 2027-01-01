/-
Original code: Peter W. Murphy, The Boundaries of Class (2026),
https://github.com/DrMurphyIsIn/boundaries-of-class, commit d7d82c36, Apache License 2.0.
Copyright 2026 Brandon Barker (modifications).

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
public import DegreeSixKernel.CubicSupply.Zeta.Det.Count
public import DegreeSixKernel.CubicSupply.Zeta.Det.Hermite
public import DegreeSixKernel.CubicSupply.Zeta.Det.Minor
public import DegreeSixKernel.CubicSupply.Zeta.Det.Mertens
public import DegreeSixKernel.CubicSupply.Zeta.Det.Size
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
-- Adapted from github.com/DrMurphyIsIn/boundaries-of-class (commit d7d82c36, Apache-2.0), files
-- ELEM/Divisibility/Main.lean and ELEM/Nonvanishing/Main.lean. Changes: parameters and constants,
-- and the final comparison of the two bounds.
-- This file was also given a `module` header and its declarations were made public.

/-!
# The determinant method bounds the Mertens mass of inert primes
-/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Zeta.Det

open Finset Real

open Divisibility

/-- Van Dijk's nonvanishing: mod the inert prime `R` the matrix has full row rank. -/
theorem exists_minor_ne_zero (q : ℕ) {R : ℕ} (hR : R.Prime) (hi : IsInert q R) :
    ∃ f : Row R → Col q R, minor q R f ≠ 0 := by
  have := Fact.mk hR
  have := Fact.mk hi
  have hmap : (M q R).map (redHom q R) =
      derivMatrix R (Sof R) (Jof R) (fun n => redHom q R (node q R n))
        (fun n => redHom q R (node q R n) ^ R) := by
    refine Matrix.ext fun rs zk => ?_
    simp only [Matrix.map_apply, M, derivMatrix, map_mul, map_pow, map_natCast, redHom_star,
      pow_char_eq_star]
  have hG : Gof R ≤ R := Nat.succ_le_of_lt (Nat.sqrt_lt_self hR.one_lt)
  have hinj : ∀ i j : Fin (Gof R), (((i : ℕ) : ℤ) : ZMod R) = ((j : ℕ) : ℤ) → i = j := by
    intro i j h
    rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (i.isLt.trans_le hG), Nat.mod_eq_of_lt (j.isLt.trans_le hG)] at h
    exact Fin.ext h
  have hcard : R * Sof R ≤ Fintype.card (Node q R) * Jof R := by
    refine Nat.mul_le_mul_right _ ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    exact (Nat.lt_succ_sqrt R).le
  have hLI : LinearIndependent (Fp2 q R) ((M q R).map (redHom q R)).row := by
    rw [hmap]
    exact derivMatrix_rows_linearIndependent R (Nat.div_le_self _ _) hcard _
      fun n n' h => Prod.ext (hinj _ _ (congrArg QuadraticAlgebra.re h))
        (hinj _ _ (congrArg QuadraticAlgebra.im h))
  obtain ⟨f, -, hf⟩ := exists_det_submatrix_ne_zero_of_map (redHom q R) (M q R) hLI
  exact ⟨f, hf⟩

variable (q R : ℕ)

/-- Green's divisibility bound. -/
theorem divisibility_of_subset (hq : 0 < q) (hR : 256 ≤ R)
    (f : Row R → Col q R) (hf : minor q R f ≠ 0) (P : Finset ℕ) (hPR : P ⊆ Nat.primesLE R)
    (hPi : ∀ p ∈ P, IsInert (cq q) p) :
    (∑ p ∈ P, Real.log p / p) - (∑ p ∈ P, Real.log p / p) / (2 * Sof R) - 6 ≤
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) := by
  classical
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hPR hp)
  have hS0 : 0 < Sof R := by unfold Sof; omega
  have hS17 : R ≤ 17 * Sof R := by unfold Sof; omega
  set S := Sof R with hSdef
  set H : ℕ → ℕ := fun p => ∑ i : Row R, hgt p (Sof R) i.1 i.2 with hH
  -- `Δ` is a positive integer divisible by `∏_{p ∈ P} p^{2 H_p}`
  set N := QuadraticAlgebra.norm (minor q R f) with hN
  have hNpos : 0 < N := norm_pos' hq hf
  have hdvd : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ∣ N := by
    refine Finset.prod_dvd_of_coprime ?_ fun p hp => pow_two_mul_dvd_norm_minor q R (hPp p hp)
      (hPi p hp) f
    intro p hp p' hp' hne
    exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hPp p hp) (hPp p' hp')).mpr hne)).pow
  have hle : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ≤ N := Int.le_of_dvd hNpos hdvd
  have hpow : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) ^ (2 * H p) := fun p hp =>
    pow_pos (by exact_mod_cast (hPp p hp).pos) _
  have hlog : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p ≤ Real.log (Delta q R f) := by
    have e : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p = Real.log (∏ p ∈ P, (p : ℝ) ^ (2 * H p)) := by
      rw [Real.log_prod (fun p hp => (hpow p hp).ne')]
      refine sum_congr rfl fun p _ => ?_
      rw [Real.log_pow]
      push_cast
      ring
    rw [e, Delta]
    refine Real.log_le_log (prod_pos hpow) ?_
    rw [← hN]
    exact_mod_cast hle
  -- The count for each `p ∈ P`, weighted by `log p`
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS0
  have hterm : ∀ p ∈ P,
      (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p - (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2)
        - (R : ℝ) ^ 2 / 2 * (Real.log p / p) ≤ 2 * (H p : ℝ) * Real.log p := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPp p hp).pos
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)
    have h13 := two_mul_sum_hgt_ge p R S (hPp p hp).pos
    have hHc : (H p : ℝ) = ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
      rw [hH]
      push_cast
      rfl
    rw [← hHc] at h13
    have e : (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p -
        (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2) - (R : ℝ) ^ 2 / 2 * (Real.log p / p) =
        ((S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p)) *
          Real.log p := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h13 hlogp
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← mul_sum] at hsum
  have hθ : ∑ p ∈ P, Real.log p < 3 / 2 * R :=
    Primes.sum_log_lt_three_halves_mul hPR (by omega)
  have hB : ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2 < 2 / 3 :=
    Primes.sum_log_div_sq_lt_two_thirds hPp
  have hI : 0 ≤ ∑ p ∈ P, Real.log p / p := sum_nonneg fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)) (Nat.cast_nonneg _)
  set I := ∑ p ∈ P, Real.log p / p
  set θ := ∑ p ∈ P, Real.log p
  set B := ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2
  have t1 : (S : ℝ) * R * θ ≤ S * R * (3 / 2 * R) :=
    mul_le_mul_of_nonneg_left hθ.le (by positivity)
  have t2 : (R : ℝ) ^ 3 / 3 * B ≤ (R : ℝ) ^ 3 / 3 * (2 / 3) :=
    mul_le_mul_of_nonneg_left hB.le (by positivity)
  have t3 : (R : ℝ) ^ 3 ≤ (R : ℝ) ^ 2 * (17 * S) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS17) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have e : (I - I / (2 * S) - 6) * ((R : ℝ) ^ 2 * S) =
      S * R ^ 2 * I - (R : ℝ) ^ 2 / 2 * I - 6 * R ^ 2 * S := by
    field_simp
  rw [e]
  nlinarith

variable {q R}

/-- Pure arithmetic for the comparison. -/
theorem arith {r s I L U D : ℝ} (hr : 1600 ≤ r) (hs : 100 ≤ s) (hsr : 16 * s ≤ r) (hI : 0 ≤ I)
    (hL : 0 ≤ L) (hU : 0 ≤ U)
    (h1 : I - I / (2 * s) - 6 ≤ D / (r ^ 2 * s))
    (h2 : D ≤ r * s * ((4 + 2 * s) * L + (r + s) / 2 * U)) :
    I ≤ 1 / 6 * L + 3 / 5 * U + 7 := by
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have h3 : D / (r ^ 2 * s) ≤ 1 / 8 * L + 1 / 50 * L + 17 / 32 * U := by
    rw [div_le_iff₀ (by positivity)]
    refine h2.trans ?_
    have : (4 + 2 * s) * L + (r + s) / 2 * U ≤ r * (1 / 8 * L + 1 / 50 * L + 17 / 32 * U) := by
      nlinarith [mul_le_mul_of_nonneg_right hsr hL, mul_le_mul_of_nonneg_right hsr hU,
        mul_le_mul_of_nonneg_right hr hL]
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hr0.le hs0.le)]
  have h4 : I / (2 * s) ≤ I / 200 := div_le_div_of_nonneg_left hI (by norm_num) (by linarith)
  linarith

/-- **Inert mass bound.** If `R` is an inert prime, every set of inert primes `≤ R` has Mertens
mass at most `(1/6) log R + (3/5) log ((q+1) R) + 7`. -/
theorem inert_mass_le (hq : 0 < q) (hR : R.Prime) (hi : IsInert q R) (hR' : 1600 ≤ R)
    (P : Finset ℕ) (hPR : P ⊆ Nat.primesLE R) (hPi : ∀ p ∈ P, IsInert q p) :
    ∑ p ∈ P, Real.log p / p ≤ 1 / 6 * Real.log R + 3 / 5 * Real.log (Uof q R) + 7 := by
  obtain ⟨f, hf⟩ := exists_minor_ne_zero q hR hi
  have h1 := divisibility_of_subset q R hq (by omega) f hf P hPR hPi
  have h2 := log_Delta_le (by omega) f
  have hs : 100 ≤ Sof R := by unfold Sof; omega
  have hsr : 16 * Sof R ≤ R := Nat.mul_div_le R 16
  exact arith (by exact_mod_cast hR') (by exact_mod_cast hs) (by exact_mod_cast hsr)
    (sum_nonneg fun p _ => div_nonneg (log_natCast_nonneg p) p.cast_nonneg)
    (log_natCast_nonneg _) (log_natCast_nonneg _) h1 h2

end CubicSupply.Zeta.Det
end
