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

/-!
# Numerics for the supply of good elements
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace MassSupply

open Real Filter

/-- Constants of the estimate. -/
structure Num where
  q : ℝ
  a : ℝ
  η : ℝ
  X₀ : ℝ
  k₀ : ℕ
  m : ℕ
  d : ℕ
  c₉ : ℝ
  e₉ : ℕ
  cw : ℝ
  ew : ℕ
  κ : ℝ
  c₅ : ℝ
  e₅ : ℕ

namespace Num

variable (N : Num)

/-- The total displacement in degrees. -/
def s (i j : ℕ) : ℕ := i + j * N.d

/-- The size of the cell in degrees. -/
def n (i j l : ℕ) : ℕ := N.s i j - (N.m + 2 * (N.k₀ + l))

/-- The lower bound for the mass of one member. -/
noncomputable def one (i j l : ℕ) (dens : ℝ) : ℝ :=
  N.κ * dens * (N.c₅ * √(N.q ^ (2 * (N.s i j - (N.k₀ + l)))) /
    (((2 * (N.s i j - (N.k₀ + l)) : ℕ) : ℝ) + 1) ^ N.e₅)

structure Pos : Prop where
  q : 2 ≤ N.q
  a : 0 < N.a
  η : 0 < N.η
  c₉ : 0 < N.c₉
  cw : 0 < N.cw
  κ : 0 < N.κ
  c₅ : 0 < N.c₅

variable {N}

theorem sqrt_pow (hq : 0 ≤ N.q) (t : ℕ) : √(N.q ^ (2 * t)) = N.q ^ t := by
  rw [pow_mul', sqrt_sq (pow_nonneg hq _)]

/-- The choice of the cell size. -/
theorem exists_n (P : N.Pos) : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ᶠ T : ℕ in atTop, ∀ i j l : ℕ,
    N.a * (12 / 11 : ℝ) ^ T ≤ N.q ^ i → (l : ℝ) * log N.q ≤ ε₁ * T →
    N.n i j l + N.m + 2 * (N.k₀ + l) = N.s i j ∧ 1 ≤ N.n i j l ∧ N.X₀ ≤ N.q ^ N.n i j l ∧
      (N.s i j : ℝ) ≤ N.n i j l * (1 + N.η) := by
  have hq : 0 < N.q := by linarith [P.q]
  have hL : 0 < log N.q := log_pos (by linarith [P.q])
  have hg : 0 < log (12 / 11) := log_pos (by norm_num)
  set ρ := min N.η 1 / 4 with hρ
  have hρ0 : 0 < ρ := by have := P.η; positivity
  have hρ1 : ρ ≤ 1 / 4 := by rw [hρ]; gcongr; exact min_le_right _ _
  have hρη : 2 * ρ ≤ N.η := by have := min_le_left N.η 1; have := P.η; rw [hρ]; linarith
  set g := log (12 / 11) / log N.q with hgdef
  have hg0 : 0 < g := div_pos hg hL
  set o : ℝ := N.m + 2 * N.k₀ with ho
  have ho0 : 0 ≤ o := by positivity
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt N.X₀ (show 1 < N.q by linarith [P.q])
  refine ⟨ρ * g * log N.q / 8, by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    ((|log N.a| / log N.q + 2 * o / ρ + 2 * (n₀ + 1)) * 2 / g)] with T hT i j l hi hl
  rw [div_le_iff₀ hg0] at hT
  have hi' : log N.a / log N.q + g * T ≤ i := by
    have := log_le_log (mul_pos P.a (by positivity)) hi
    rw [log_mul P.a.ne' (by positivity), log_pow, log_pow] at this
    rw [hgdef, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hL]; linarith
  have h1 : -(|log N.a| / log N.q) ≤ log N.a / log N.q := by
    rw [← neg_div]; gcongr; exact neg_abs_le _
  have h2 : 0 ≤ |log N.a| / log N.q := by positivity
  have h3 : 0 ≤ 2 * o / ρ := by positivity
  have h4 : (0 : ℝ) ≤ n₀ := by positivity
  have hs : (i : ℝ) ≤ N.s i j := by exact_mod_cast Nat.le_add_right _ _
  have hgs : g * T / 2 ≤ N.s i j := by linarith
  have hos : o ≤ ρ * N.s i j / 2 := by
    have : 2 * o / ρ ≤ N.s i j := by linarith
    rw [div_le_iff₀ hρ0] at this; linarith
  have hls : (l : ℝ) ≤ ρ * N.s i j / 4 := by
    have : (l : ℝ) ≤ ρ * g / 8 * T := le_of_mul_le_mul_right (by linarith) hL
    nlinarith
  have hn0 : 2 * ((n₀ : ℝ) + 1) ≤ N.s i j := by linarith
  have hov : ((N.m + 2 * (N.k₀ + l) : ℕ) : ℝ) ≤ ρ * N.s i j := by push_cast; linarith
  have hov' : ((N.m + 2 * (N.k₀ + l) : ℕ) : ℝ) ≤ N.s i j / 4 := by nlinarith
  have hle : N.m + 2 * (N.k₀ + l) ≤ N.s i j := by
    exact_mod_cast (show ((N.m + 2 * (N.k₀ + l) : ℕ) : ℝ) ≤ N.s i j by linarith)
  have hn : (N.n i j l : ℝ) = N.s i j - ((N.m + 2 * (N.k₀ + l) : ℕ) : ℝ) := by
    rw [n, Nat.cast_sub hle]
  have hnn : n₀ + 1 ≤ N.n i j l := by
    exact_mod_cast (show (n₀ : ℝ) + 1 ≤ N.n i j l by linarith)
  refine ⟨by rw [n]; omega, by omega, hn₀.le.trans (pow_le_pow_right₀ (by linarith [P.q])
    (by omega)), ?_⟩
  have h5 : (0 : ℝ) ≤ N.n i j l := by positivity
  have h6 : ρ * N.s i j ≤ N.n i j l * N.η := by nlinarith
  linarith

/-- The bound on the mass. -/
theorem exists_C (P : N.Pos) : ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ᶠ T : ℕ in atTop, ∀ (i j l : ℕ) (U dens : ℝ),
    i ≤ T → j ≤ T → N.n i j l + N.m + 2 * (N.k₀ + l) = N.s i j → 1 ≤ N.n i j l →
    N.c₉ * N.q ^ N.n i j l / log (N.q ^ N.n i j l) ^ N.e₉ ≤ U →
    N.cw / ((T : ℝ) + 1) ^ N.ew / (N.q ^ N.s i j) ^ 2 ≤ dens →
    exp (-C₃ * (l * log N.q + log T)) ≤ U * N.one i j l dens := by
  have hq : 0 < N.q := by linarith [P.q]
  have hL : 0 < log N.q := log_pos (by linarith [P.q])
  obtain ⟨-, -, -, P9, Pw, Pκ, P5⟩ := P
  set E := N.e₉ + N.ew + N.e₅ with hE
  set D : ℝ := (2 * (1 + N.d) + 1) * (log N.q + 1) with hD
  have hD0 : 0 < D := by positivity
  set K : ℝ := N.c₉ * N.cw * N.κ * N.c₅ / N.q ^ (N.m + 3 * N.k₀) / D ^ E with hK
  have hK0 : 0 < K := by positivity
  refine ⟨E + 3, by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / K),
    eventually_ge_atTop 1] with T hT hT1 i j l U dens hi hj hn hn1 hU hd
  have hT1' : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hT0 : (0 : ℝ) < T := by linarith
  set s := N.s i j with hsdef
  set n := N.n i j l with hndef
  set k := N.k₀ + l with hkdef
  have hsT : s ≤ (1 + N.d) * T := by
    rw [hsdef, Num.s, add_mul, one_mul, mul_comm N.d]
    exact Nat.add_le_add hi (Nat.mul_le_mul_right _ hj)
  have hsT' : (s : ℝ) ≤ (1 + N.d) * T := by exact_mod_cast hsT
  have hR : (0 : ℝ) ≤ (2 * (1 + N.d) + 1) * T := by positivity
  have hDT : (2 * (1 + (N.d : ℝ)) + 1) * T ≤ D * T := by
    have := mul_nonneg hR hL.le
    rw [hD]; linarith
  have hDT' : (2 * (1 + (N.d : ℝ)) + 1) * T * log N.q ≤ D * T := by
    rw [hD]; linarith
  have hd0 : (0 : ℝ) ≤ N.d * T := by positivity
  have b1 : log (N.q ^ n) ≤ D * T := by
    rw [log_pow]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hL.le) hDT'
    have : (n : ℝ) ≤ s := by exact_mod_cast (show n ≤ s by omega)
    linarith
  have b1' : 0 < log (N.q ^ n) := by rw [log_pow]; have : (0 : ℝ) < n := by exact_mod_cast hn1
                                     positivity
  have b2 : (T : ℝ) + 1 ≤ D * T := by linarith
  have hk : k ≤ s := by omega
  have b3 : ((2 * (s - k) : ℕ) : ℝ) + 1 ≤ D * T := by
    have : ((2 * (s - k) : ℕ) : ℝ) ≤ 2 * s := by exact_mod_cast (show 2 * (s - k) ≤ 2 * s by omega)
    linarith
  have e : N.q ^ n * N.q ^ (s - k) * (N.q ^ (N.m + 3 * N.k₀) * N.q ^ (3 * l)) = (N.q ^ s) ^ 2 := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_mul]; congr 1; omega
  have hU' : N.c₉ * N.q ^ n / (D * T) ^ N.e₉ ≤ U := le_trans (by gcongr) hU
  have hd' : N.cw / (D * T) ^ N.ew / (N.q ^ s) ^ 2 ≤ dens := le_trans (by gcongr) hd
  have hd0' : 0 ≤ dens := le_trans (by positivity) hd'
  have hone : N.κ * (N.cw / (D * T) ^ N.ew / (N.q ^ s) ^ 2) *
      (N.c₅ * N.q ^ (s - k) / (D * T) ^ N.e₅) ≤ N.one i j l dens := by
    rw [one, sqrt_pow hq.le]; gcongr
  refine le_trans ?_ (mul_le_mul hU' hone (by positivity) (le_trans (by positivity) hU'))
  have e2 : N.c₉ * N.q ^ n / (D * T) ^ N.e₉ * (N.κ * (N.cw / (D * T) ^ N.ew / (N.q ^ s) ^ 2) *
      (N.c₅ * N.q ^ (s - k) / (D * T) ^ N.e₅)) = K / (N.q ^ (3 * l) * (T : ℝ) ^ E) := by
    rw [← e, hK, hE, pow_add D, pow_add D, pow_add (T : ℝ), pow_add (T : ℝ)]
    simp only [mul_pow]
    field_simp
  rw [e2]
  have hl0 : (0 : ℝ) ≤ l * log N.q := by positivity
  have hlt : 0 ≤ log T := log_nonneg hT1'
  calc exp (-(E + 3) * (l * log N.q + log T)) ≤ exp (-(3 * (l * log N.q)) + -((E + 1) * log T)) := by
        apply exp_le_exp.2
        have : (0 : ℝ) ≤ E := by positivity
        nlinarith
    _ = (T : ℝ)⁻¹ / (N.q ^ (3 * l) * (T : ℝ) ^ E) := by
        rw [show (3 : ℝ) * (l * log N.q) = ((3 * l : ℕ) : ℝ) * log N.q by push_cast; ring,
          show ((E : ℝ) + 1) * log T = ((E + 1 : ℕ) : ℝ) * log T by push_cast; ring,
          exp_add, exp_neg, exp_neg, exp_nat_mul, exp_nat_mul, exp_log hq, exp_log hT0, pow_succ]
        field_simp
    _ ≤ _ := by
        gcongr
        rwa [inv_le_iff_one_le_mul₀' hT0, ← div_le_iff₀ hK0]

end Num

end MassSupply
