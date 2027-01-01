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
public import DegreeSixKernel.CubicSupply.Box
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Deficient cubics at one prime

`Def p A B C`: the cubic `z³ - A z² + B z - C` has a multiple root `r` modulo `p` that is a
root modulo `p²`. -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Sv

open Finset CubicSupply.Box

/-- The derivative `3 z² - 2 A z + B`. -/
def dcub {R : Type*} [CommRing R] (A B z : R) : R := 3 * z ^ 2 - 2 * A * z + B

/-- `r` witnesses deficiency at `p`. -/
def DefAt (p : ℕ) (A B C r : ℤ) : Prop := (p : ℤ) ^ 2 ∣ cub A B C r ∧ (p : ℤ) ∣ dcub A B r

/-- The cubic is deficient at `p`. -/
def Def (p : ℕ) (A B C : ℤ) : Prop := ∃ r : ℤ, DefAt p A B C r

theorem zmod_zero {p : ℕ} {n : ℤ} : (n : ZMod p) = 0 ↔ (p : ℤ) ∣ n :=
  ZMod.intCast_zmod_eq_zero_iff_dvd n p

theorem zmod_eq {p : ℕ} {m n : ℤ} : (m : ZMod p) = n ↔ (p : ℤ) ∣ n - m :=
  ZMod.intCast_eq_intCast_iff_dvd_sub m n p

theorem cast_cub {R : Type*} [CommRing R] (A B C z : ℤ) :
    ((cub A B C z : ℤ) : R) = cub (A : R) B C z := by simp [cub]

theorem cast_dcub {R : Type*} [CommRing R] (A B z : ℤ) :
    ((dcub A B z : ℤ) : R) = dcub (A : R) B z := by simp [dcub]

variable {p : ℕ} {A B C r A' B' C' r' : ℤ}

theorem DefAt.dvd (h : DefAt p A B C r) : (p : ℤ) ∣ cub A B C r :=
  (dvd_pow_self _ two_ne_zero).trans h.1

theorem DefAt.eqs (h : DefAt p A B C r) :
    cub (A : ZMod p) B C r = 0 ∧ dcub (A : ZMod p) B r = 0 :=
  ⟨by rw [← cast_cub]; exact zmod_zero.2 h.dvd, by rw [← cast_dcub]; exact zmod_zero.2 h.2⟩

/-- `2 r³ - A r² + C ≡ 0`. -/
theorem DefAt.rel (h : DefAt p A B C r) : 2 * (r : ZMod p) ^ 3 - A * r ^ 2 + C = 0 := by
  obtain ⟨h1, h2⟩ := h.eqs
  unfold cub at h1; unfold dcub at h2
  linear_combination (r : ZMod p) * h2 - h1

theorem DefAt.not_dvd (h : DefAt p A B C r) (hC : ¬ (p : ℤ) ^ 2 ∣ C) : ¬ (p : ℤ) ∣ r := by
  intro hr
  apply hC
  have hB : (p : ℤ) ∣ B := by
    have := dvd_sub h.2 (hr.mul_left (3 * r - 2 * A))
    convert this using 1; unfold dcub; ring
  have : (p : ℤ) ^ 2 ∣ r * (r ^ 2 - A * r + B) := by
    rw [pow_two]
    exact mul_dvd_mul hr (dvd_add (dvd_sub (hr.trans (dvd_pow_self r two_ne_zero)) (hr.mul_left A)) hB)
  have := dvd_sub this h.1
  convert this using 1; unfold cub; ring

theorem DefAt.shift (h : DefAt p A B C r) (hr : (p : ℤ) ∣ r' - r) :
    (p : ℤ) ^ 2 ∣ cub A B C r' := by
  have : cub A B C r' = cub A B C r + dcub A B r * (r' - r) + (r' - r) ^ 2 * (r' + 2 * r - A) := by
    unfold cub dcub; ring
  rw [this]
  refine dvd_add (dvd_add h.1 ?_) ((pow_dvd_pow_of_dvd hr 2).mul_right _)
  rw [pow_two]; exact mul_dvd_mul h.2 hr

theorem coprime_sq (hp : p.Prime) {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) : IsCoprime ((p : ℤ) ^ 2) n :=
  ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hn).pow_left

/-- Same `C` and same root modulo `p` give the same `A` modulo `p`. -/
theorem DefAt.dvd_A (hp : p.Prime) (h : DefAt p A B C r) (h' : DefAt p A' B' C r')
    (hn : ¬ (p : ℤ) ∣ r) (hr : (p : ℤ) ∣ r' - r) : (p : ℤ) ∣ A' - A := by
  have : Fact p.Prime := ⟨hp⟩
  have e := (zmod_eq.2 hr).symm
  have h1 := h.rel
  have h2 := h'.rel
  rw [e] at h2
  have : ((A' : ZMod p) - A) * (r : ZMod p) ^ 2 = 0 := by linear_combination h1 - h2
  have := (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ (mt zmod_zero.1 hn))
  exact zmod_eq.1 (sub_eq_zero.1 this).symm

/-- Same `A`, `C` and root modulo `p` give the same `B` modulo `p²`. -/
theorem DefAt.dvd_B (hp : p.Prime) (h : DefAt p A B C r) (h' : DefAt p A B' C r')
    (hn : ¬ (p : ℤ) ∣ r') (hr : (p : ℤ) ∣ r' - r) : (p : ℤ) ^ 2 ∣ B' - B := by
  have : (p : ℤ) ^ 2 ∣ (B' - B) * r' := by
    convert dvd_sub h'.1 (h.shift hr) using 1; unfold cub; ring
  exact (coprime_sq hp hn).dvd_of_dvd_mul_right this

/-- Same `A` and root modulo `p` give the same `C` modulo `p`. -/
theorem DefAt.dvd_C (h : DefAt p A B C r) (h' : DefAt p A B' C' r') (hr : (p : ℤ) ∣ r' - r) :
    (p : ℤ) ∣ C' - C := by
  have e := (zmod_eq.2 hr).symm
  have h1 := h.rel
  have h2 := h'.rel
  rw [e] at h2
  exact zmod_eq.1 (by linear_combination h1 - h2)

/-- A deficient cubic has vanishing discriminant modulo `p`. -/
theorem Def.dvd_disc (h : Def p A B C) : (p : ℤ) ∣ disc A B C := by
  obtain ⟨r, h⟩ := h
  set a := 3 * r - A
  set b := dcub A B r
  set c := cub A B C r
  have : disc A B C = b ^ 2 * (a ^ 2 - 4 * b) + c * (18 * a * b - 4 * a ^ 3 - 27 * c) := by
    simp only [disc, a, b, c, cub, dcub]; ring
  rw [this]
  exact dvd_add ((h.2.trans (dvd_pow_self b two_ne_zero)).mul_right _) (h.dvd.mul_right _)

/-- In an interval of length `J`, one class modulo `m` has at most `J / m + 1` elements. -/
theorem card_class_le {lo hi m : ℕ} (hm : 0 < m) (T : Finset ℕ)
    (hT : ∀ i ∈ T, lo < i ∧ i ≤ hi) (hc : ∀ i ∈ T, ∀ j ∈ T, (m : ℤ) ∣ (i : ℤ) - j) :
    #T ≤ (hi - lo) / m + 1 := by
  have := card_le_card_of_injOn (s := T) (t := range ((hi - lo) / m + 1))
    (fun j => (j - lo) / m) (fun j hj => mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.sub_le_sub_right (hT j hj).2 _)))) ?_
  · simpa using this
  intro i hi' j hj (e : (i - lo) / m = (j - lo) / m)
  have h1 := (hT i hi').1
  have h2 := (hT j hj).1
  have hmod : (i - lo) ≡ (j - lo) [MOD m] := Nat.modEq_iff_dvd.2 (by
    rw [Nat.cast_sub h1.le, Nat.cast_sub h2.le]; convert hc j hj i hi' using 1; ring)
  have : i - lo = j - lo := by
    rw [← Nat.div_add_mod (i - lo) m, ← Nat.div_add_mod (j - lo) m, e, hmod]
  omega

/-- `∑_{K ≤ m < M} 1/m² ≤ 1/(K-1)`. -/
theorem sum_inv_sq_le {K : ℕ} (hK : 2 ≤ K) (M : ℕ) :
    ∑ m ∈ Ico K M, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((K : ℝ) - 1) := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have key : ∀ M, K ≤ M → ∑ m ∈ Ico K M, (1 : ℝ) / (m : ℝ) ^ 2 ≤
      1 / ((K : ℝ) - 1) - 1 / ((M : ℝ) - 1) := fun M hM => by
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      rw [sum_Ico_succ_top hM]
      have hM' : (K : ℝ) ≤ M := by exact_mod_cast hM
      have : (1 : ℝ) / (M : ℝ) ^ 2 ≤ 1 / ((M : ℝ) - 1) - 1 / M := by
        have a : (0 : ℝ) < M - 1 := by linarith
        have b : (0 : ℝ) < M := by linarith
        rw [div_sub_div _ _ a.ne' b.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast; rw [add_sub_cancel_right]; linarith
  rcases le_total K M with h | h
  · refine (key M h).trans ?_
    have hM' : (K : ℝ) ≤ M := by exact_mod_cast h
    have : (0 : ℝ) ≤ 1 / ((M : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    linarith
  · rw [Ico_eq_empty_of_le h, sum_empty]; exact div_nonneg zero_le_one (by linarith)

end CubicSupply.Sv
end
