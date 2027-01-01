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
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # A total multiplicative monoid in Q that is almost additive -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option autoImplicit false
namespace KernelCore.MP

noncomputable section

/-- A total multiplicative monoid `A ⊆ ℚ` with `e (A + A) ⊆ A` and `e⁻¹ ∉ A`. -/
structure Sc where
  A : Submonoid ℚ
  e : ℚ
  zero : (0 : ℚ) ∈ A
  neg : (-1 : ℚ) ∈ A
  tot : ∀ x, x ∉ A → x⁻¹ ∈ A
  he : e ∈ A
  he0 : e ≠ 0
  hinv : e⁻¹ ∉ A
  add : ∀ x ∈ A, ∀ y ∈ A, e * (x + y) ∈ A

namespace Sc

variable (S : Sc)

/-- `x ∈ e^{-k} A`. -/
def L (k : ℕ) (x : ℚ) : Prop := S.e ^ k * x ∈ S.A

variable {S}

theorem mem_congr {x y : ℚ} (h : x ∈ S.A) (e : y = x) : y ∈ S.A := e ▸ h

theorem L_zero {x : ℚ} : S.L 0 x ↔ x ∈ S.A := by simp [L]

theorem l_zero (k : ℕ) : S.L k 0 := by simpa [L] using S.zero

theorem L.succ {k : ℕ} {x : ℚ} (h : S.L k x) : S.L (k + 1) x := by
  unfold L at *; rw [pow_succ', mul_assoc]; exact mul_mem S.he h

theorem L.mono {j k : ℕ} {x : ℚ} (h : S.L j x) (hjk : j ≤ k) : S.L k x := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem L.mul {j k : ℕ} {x y : ℚ} (hx : S.L j x) (hy : S.L k y) : S.L (j + k) (x * y) := by
  unfold L at *
  convert mul_mem hx hy using 1; ring

theorem L.add {k : ℕ} {x y : ℚ} (hx : S.L k x) (hy : S.L k y) : S.L (k + 1) (x + y) := by
  unfold L at *
  convert S.add _ hx _ hy using 1; ring

theorem L.neg {k : ℕ} {x : ℚ} (hx : S.L k x) : S.L k (-x) := by
  unfold L at *
  convert mul_mem S.neg hx using 1; ring

theorem neg_mem' {x : ℚ} (hx : x ∈ S.A) : -x ∈ S.A := by simpa using mul_mem S.neg hx

theorem L_sum {c : ℕ} (k : ℕ) : ∀ f : ℕ → ℚ, (∀ i < 2 ^ k, S.L c (f i)) →
    S.L (c + k) (∑ i ∈ Finset.range (2 ^ k), f i) := by
  induction k with
  | zero => intro f hf; simpa using hf 0 (by simp)
  | succ k ih =>
    intro f hf
    rw [pow_succ, mul_two, Finset.sum_range_add]
    exact (ih f fun i hi ↦ hf i (by rw [pow_succ]; omega)).add
      (ih _ fun i hi ↦ hf _ (by rw [pow_succ]; omega))

theorem exists_L_lt (h : ∀ x, ∃ k, S.L k x) (b : ℕ) : ∃ c, ∀ r < b, S.L c (r : ℚ) := by
  induction b with
  | zero => exact ⟨0, by simp⟩
  | succ b ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨k, hk⟩ := h b
    refine ⟨max c k, fun r hr ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
    · exact (hc r hr).mono (le_max_left _ _)
    · exact hk.mono (le_max_right _ _)

variable (S) in
/-- `x^{-m} ∈ e A`. -/
def Big (x : ℚ) (m : ℕ) : Prop := x ≠ 0 ∧ (S.e * x ^ m)⁻¹ ∈ S.A

theorem Big.le {x : ℚ} {m k l : ℕ} (h : S.Big x m) (hk : S.L k (x ^ (m * l))) : l ≤ k := by
  by_contra hlt
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 hlt)
  have := mul_mem (mul_mem hk (pow_mem S.he d)) (pow_mem h.2 (k + d + 1))
  refine S.hinv ?_
  convert this using 1
  have := S.he0; have := h.1
  rw [inv_pow, mul_pow, ← pow_mul]
  field_simp
  ring

theorem big_of_not {x : ℚ} {m : ℕ} (h : ¬ S.L 1 (x ^ m)) : S.Big x m := by
  refine ⟨?_, S.tot _ (by simpa [L] using h)⟩
  rintro rfl
  rcases m with _ | m
  · exact h ((L_zero.2 (one_mem _)).succ)
  · exact h (by simpa using l_zero 1)

variable (S) in
/-- The powers of `x` are bounded. -/
def PB (x : ℚ) : Prop := ∃ c, ∀ n : ℕ, S.L c (x ^ n)

theorem PB.one {x : ℚ} (h : S.PB x) (n : ℕ) : S.L 1 (x ^ n) := by
  by_contra hn
  obtain ⟨c, hc⟩ := h
  have := (big_of_not hn).le (hc (n * (c + 1)))
  omega

theorem exists_big {x : ℚ} (h : ¬ S.PB x) : ∃ m, S.Big x m := by
  by_contra! hn
  exact h ⟨1, fun n ↦ by_contra fun h' ↦ hn n (big_of_not h')⟩

theorem pb_of_mem {x : ℚ} (h : x ∈ S.A) : S.PB x := ⟨0, fun n ↦ L_zero.2 (pow_mem h n)⟩

theorem PB.mul {x y : ℚ} (hx : S.PB x) (hy : S.PB y) : S.PB (x * y) :=
  ⟨2, fun n ↦ by rw [mul_pow]; exact (hx.one n).mul (hy.one n)⟩

theorem not_pb_inv : ¬ S.PB S.e⁻¹ := fun h ↦ S.hinv (by
  have := h.one 2
  have := S.he0
  unfold L at *
  convert ‹S.e ^ 1 * S.e⁻¹ ^ 2 ∈ S.A› using 1
  field_simp)

theorem le_two_pow (s : ℕ) : 16 * s + 32 ≤ 4 ^ (s + 4) := by
  induction s with
  | zero => norm_num
  | succ s ih => rw [show s + 1 + 4 = s + 4 + 1 by ring, pow_succ]; omega

/-- Logarithmic growth of the cost gives boundedness. -/
theorem pb_of_slow {x : ℚ} (c : ℕ) (h : ∀ k n : ℕ, n ≤ 2 ^ k → S.L (c + 2 * k) (x ^ n)) :
    S.PB x := by
  by_contra hn
  obtain ⟨m, hm⟩ := exists_big hn
  have h3 := le_two_pow (c + m)
  have h1 : m * 4 ^ (c + m + 4) ≤ 2 ^ (m + 2 * (c + m + 4)) := by
    rw [pow_add 2, pow_mul 2 2]; exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have h2 := hm.le (h _ _ h1)
  omega

/-- If the naturals are bounded, sums of bounded elements are bounded. -/
theorem PB.add {c : ℕ} (hc : ∀ n : ℕ, S.L c n) {x y : ℚ} (hx : S.PB x) (hy : S.PB y) :
    S.PB (x + y) := by
  refine pb_of_slow (c + 3) fun k n hn ↦ ?_
  rw [add_pow]
  have hlt : n + 1 ≤ 2 ^ (k + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega
  have := L_sum (S := S) (c := c + 2) (k + 1)
    (fun i ↦ if i < n + 1 then x ^ i * y ^ (n - i) * n.choose i else 0) fun i _ ↦ by
      split_ifs
      · exact (((hx.one i).mul (hy.one _)).mul (hc _)).mono (by omega)
      · exact l_zero _
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hlt) (fun i _ hi ↦ by
    rw [Finset.mem_range] at hi; simp [hi])] at this
  rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_range.1 hi)] at this
  exact this.mono (by omega)

/-- Base `b` expansion. -/
theorem L_expand {b c : ℕ} (hb : 0 < b) (hpb : S.PB b) (hc : ∀ r < b, S.L c (r : ℚ)) (k : ℕ) :
    ∀ n < b ^ 2 ^ k, S.L (c + 2 * k) (n : ℚ) := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    intro n hn
    have hpos : 0 < b ^ 2 ^ k := pow_pos hb _
    have h1 := ih (n % b ^ 2 ^ k) (Nat.mod_lt _ hpos)
    have h2 := ih (n / b ^ 2 ^ k) ((Nat.div_lt_iff_lt_mul hpos).2 (by
      rwa [← pow_add, ← mul_two, ← pow_succ]))
    have := (h1.mono (Nat.le_succ _)).add ((hpb.one (2 ^ k)).mul h2 |>.mono (by omega))
    convert this using 1
    conv_lhs => rw [← Nat.mod_add_div n (b ^ 2 ^ k)]
    push_cast; ring

theorem pb_of_pb {a b : ℕ} (h : ∀ x, ∃ k, S.L k x) (hb : 2 ≤ b) (hpb : S.PB b) : S.PB a := by
  obtain ⟨c, hc⟩ := exists_L_lt h b
  refine pb_of_slow (c + 2 * (a + 1)) fun k n hn ↦ ?_
  have hlt : a ^ n < b ^ 2 ^ (a + 1 + k) := by
    calc a ^ n ≤ (2 ^ a) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
      _ = 2 ^ (a * n) := (pow_mul _ _ _).symm
      _ < 2 ^ 2 ^ (a + 1 + k) := Nat.pow_lt_pow_right (by norm_num) (by
          rw [pow_add, pow_succ]
          have := Nat.lt_two_pow_self (n := a)
          have := Nat.one_le_two_pow (n := k)
          nlinarith)
      _ ≤ _ := Nat.pow_le_pow_left hb _
  have := L_expand (by omega) hpb hc _ _ hlt
  push_cast at this
  exact this.mono (by omega)

/-- Fractional expansion in base `B`. -/
theorem L_frac {B c : ℕ} (hB : 0 < B) (hU : (S.e * B)⁻¹ ∈ S.A) (hc : ∀ r < B, S.L c (r : ℚ))
    (l : ℕ) : ∀ n < B ^ l, S.L (c + 1) ((n : ℚ) / (B : ℚ) ^ l) := by
  have hB0 : (B : ℚ) ≠ 0 := by positivity
  have he0 := S.he0
  have hA : (B : ℚ)⁻¹ ∈ S.A := by
    convert mul_mem S.he hU using 1; field_simp
  induction l with
  | zero => intro n hn; obtain rfl : n = 0 := by simpa using hn
            simpa using l_zero (S := S) _
  | succ l ih =>
    intro n hn
    have hpos : 0 < B ^ l := pow_pos hB _
    have h1 := ih (n % B ^ l) (Nat.mod_lt _ hpos)
    have h1' : S.L c ((B : ℚ)⁻¹ * (((n % B ^ l : ℕ) : ℚ) / (B : ℚ) ^ l)) := by
      refine mem_congr (mul_mem hU h1) ?_
      field_simp; ring
    have h2 : S.L c (((n / B ^ l : ℕ) : ℚ) * (B : ℚ)⁻¹) :=
      (hc _ ((Nat.div_lt_iff_lt_mul hpos).2 (by rwa [← pow_succ']))).mul (L_zero.2 hA)
    have en : (n : ℚ) = (B : ℚ) ^ l * ((n / B ^ l : ℕ) : ℚ) + ((n % B ^ l : ℕ) : ℚ) := by
      exact_mod_cast (Nat.div_add_mod n (B ^ l)).symm
    rw [en]
    convert h1'.add h2 using 1
    field_simp; ring

theorem pb_of_lt_one (h : ∀ x, ∃ k, S.L k x) (hb : ∀ b : ℕ, 2 ≤ b → ¬ S.PB b) {x : ℚ}
    (hx0 : 0 ≤ x) (hx : x < 1) : S.PB x := by
  set p := x.num.natAbs
  set q := x.den
  have hq : (0 : ℚ) < q := by exact_mod_cast x.den_pos
  have ex : x = p / q := by
    have : ((p : ℕ) : ℤ) = x.num := Int.natAbs_of_nonneg (Rat.num_nonneg.2 hx0)
    rw [← Rat.num_div_den x, ← this]; simp [q]
  have hpq : p < q := by
    rw [ex, div_lt_one hq] at hx; exact_mod_cast hx
  rcases Nat.lt_or_ge q 2 with hq2 | hq2
  · have : p = 0 := by omega
    rw [ex, this]; simpa using pb_of_mem S.zero
  obtain ⟨m, hm⟩ := exists_big (hb q hq2)
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
    rcases m with _ | m
    · exact absurd (by simpa using hm.2) S.hinv
    · exact ⟨m, rfl⟩
  set B := q ^ (m + 1)
  set P := p * q ^ m
  have hB : 0 < B := pow_pos (by omega) _
  have hPB : P < B := by
    simp only [P, B, pow_succ']; exact Nat.mul_lt_mul_of_pos_right hpq (pow_pos (by omega) _)
  obtain ⟨c, hc⟩ := exists_L_lt h B
  refine ⟨c + 1, fun n ↦ ?_⟩
  rcases n with _ | n
  · exact (L_zero.2 (by simp)).mono (Nat.zero_le _)
  have := L_frac (S := S) hB (by simpa [B] using hm.2) hc (n + 1) (P ^ (n + 1))
    (Nat.pow_lt_pow_left hPB n.succ_ne_zero)
  convert this using 1
  rw [ex]; simp only [P, B]; push_cast
  rw [← div_pow]; congr 1
  rw [pow_succ']; field_simp

theorem L_of_abs_lt_one (h : ∀ x, ∃ k, S.L k x) (hb : ∀ b : ℕ, 2 ≤ b → ¬ S.PB b) {x : ℚ}
    (hx : |x| < 1) : S.L 1 x := by
  have := (pb_of_lt_one h hb (abs_nonneg x) hx).one 1
  rw [pow_one] at this
  rcases abs_choice x with e | e <;> rw [e] at this
  · exact this
  · simpa using this.neg

/-- If some natural number is unbounded, `A` is bounded in absolute value. -/
theorem exists_abs_le (h : ∀ x, ∃ k, S.L k x) {a : ℕ} (ha : ¬ S.PB a) :
    ∃ C : ℚ, ∀ y ∈ S.A, |y| ≤ C := by
  have hb : ∀ b : ℕ, 2 ≤ b → ¬ S.PB b := fun b hb hpb ↦ ha (pb_of_pb h hb hpb)
  have he0 := S.he0
  refine ⟨|(S.e ^ 2)⁻¹|, fun y hy ↦ ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hpos : 0 < |S.e ^ 2| := abs_pos.2 (pow_ne_zero _ he0)
  have h1 : 1 < |S.e ^ 2 * y| := by
    rw [abs_mul]; rw [abs_inv] at hlt
    rwa [inv_lt_iff_one_lt_mul₀' hpos] at hlt
  have h2 := L_of_abs_lt_one h hb (x := (S.e ^ 2 * y)⁻¹) (by
    rw [abs_inv]; exact inv_lt_one_of_one_lt₀ h1)
  have hy0 : y ≠ 0 := by rintro rfl; simp at h1; linarith
  refine S.hinv ?_
  convert mul_mem h2 hy using 1
  field_simp

end Sc

end

end KernelCore.MP
end
