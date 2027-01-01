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

public import FunctionFieldKernel.Clean.Count

/-!
# Auxiliary estimates
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace CleanPairs

open Finset Real Filter
open scoped Finset
set_option linter.style.openClassical false
open scoped Classical

noncomputable section

/-- Polylogarithmic quantities are eventually below `t`. -/
lemma eventually_log_pow_le (K : ℝ) (n : ℕ) :
    ∀ᶠ t : ℕ in atTop, K * log t ^ n ≤ t := by
  have h := (isLittleO_pow_log_id_atTop (n := n)).def (c := 1 / (|K| + 1)) (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with t ht
  simp only [id, Real.norm_eq_abs, Nat.abs_cast] at ht
  have hK : (0 : ℝ) < |K| + 1 := by positivity
  have h1 : (|K| + 1) * |log t ^ n| ≤ t := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hK] at ht; linarith
  have h2 : K * log t ^ n ≤ (|K| + 1) * |log t ^ n| :=
    (le_abs_self _).trans (by rw [abs_mul]; gcongr; linarith)
  linarith

/-- Every large `X` lies between `t^N` and `(t+1)^N`. -/
lemma exists_base {N X t₀ : ℕ} (hN : 0 < N) (hX : t₀ ^ N ≤ X) :
    ∃ t, t₀ ≤ t ∧ t ^ N ≤ X ∧ X < (t + 1) ^ N := by
  refine ⟨Nat.findGreatest (fun t => t ^ N ≤ X) X, Nat.le_findGreatest
    ((Nat.le_self_pow hN.ne' t₀).trans hX) hX, Nat.findGreatest_spec (P := fun t => t ^ N ≤ X)
    (Nat.zero_le X) (by simp [hN.ne']), ?_⟩
  by_contra h
  push Not at h
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _)
    ((Nat.le_self_pow hN.ne' _).trans h) h

lemma succ_pow_le {t N : ℕ} (ht : 2 ^ N ≤ t) : (t + 1) ^ N ≤ t ^ (N + 1) := by
  have h1 : 1 ≤ t := le_trans Nat.one_le_two_pow ht
  calc (t + 1) ^ N ≤ (2 * t) ^ N := Nat.pow_le_pow_left (by omega) _
    _ = t ^ N * 2 ^ N := by rw [mul_pow, mul_comm]
    _ ≤ t ^ N * t := Nat.mul_le_mul_left _ ht
    _ = _ := (pow_succ _ _).symm

lemma one_le_log {t : ℕ} (ht : 5 ≤ t) : 1 ≤ log t := by
  rw [le_log_iff_exp_le (by positivity)]
  have : (5 : ℝ) ≤ t := by exact_mod_cast ht
  linarith [exp_one_lt_d9]

/-! ### Powers with exponent `1/d` -/

/-- The error shape `Y^(1-1/d)`. -/
def bd (d : ℕ) (Y : ℝ) : ℝ := Y ^ (1 - 1 / (d : ℝ))

/-- `y^(-1/d)`. -/
def iroot (d : ℕ) (y : ℝ) : ℝ := y ^ (-(1 / (d : ℝ)))

lemma bd_nonneg (d : ℕ) {Y : ℝ} (hY : 0 ≤ Y) : 0 ≤ bd d Y := rpow_nonneg hY _

lemma iroot_nonneg (d : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ iroot d y := rpow_nonneg hy _

lemma root_pow {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) : (x ^ d) ^ (1 / (d : ℝ)) = x := by
  rw [one_div, pow_rpow_inv_natCast hx (by omega)]

lemma pow_root {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / (d : ℝ))) ^ d = x := by
  rw [one_div, rpow_inv_natCast_pow hx (by omega)]

lemma bd_eq {d : ℕ} {Y : ℝ} (hY : 0 < Y) : bd d Y = Y / Y ^ (1 / (d : ℝ)) := by
  rw [bd, rpow_sub hY, rpow_one]

/-- `Y^(1-1/d) ≤ Y / r` when `r^d ≤ Y`. -/
lemma bd_le_div {d : ℕ} (hd : 1 ≤ d) {Y r : ℝ} (hr : 0 < r) (h : r ^ d ≤ Y) :
    bd d Y ≤ Y / r := by
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) h
  rw [bd_eq hY]
  refine div_le_div_of_nonneg_left hY.le hr ?_
  rw [← root_pow hd hr.le]
  exact rpow_le_rpow (by positivity) h (by positivity)

/-- `Y^(1-1/d) ≤ Z` when `Y^(d-1) ≤ Z^d`. -/
lemma bd_le {d : ℕ} (hd : 1 ≤ d) {Y Z : ℝ} (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (h : Y ^ (d - 1) ≤ Z ^ d) : bd d Y ≤ Z := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have : bd d Y = (Y ^ (d - 1)) ^ (1 / (d : ℝ)) := by
    rw [bd, ← rpow_natCast, ← rpow_mul hY, Nat.cast_sub hd]; congr 1; push_cast; field_simp
  rw [this, ← root_pow hd hZ]
  exact rpow_le_rpow (by positivity) h (by positivity)

lemma iroot_pow {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) : iroot d (x ^ d) = 1 / x := by
  rw [iroot, rpow_neg (by positivity), root_pow hd hx, one_div]

/-- Error on a subcoset of norm `n ≤ r^d X`. -/
lemma bd_sub_le {d : ℕ} (hd : 1 ≤ d) {X n r : ℝ} (hn : 0 < n) (hr : 0 < r)
    (h : n ≤ r ^ d * X) : bd d (X / n) ≤ X * r * (1 / n) := by
  refine (bd_le_div hd (inv_pos.2 hr) ?_).trans (le_of_eq (by rw [div_inv_eq_mul]; ring))
  rw [inv_pow, le_div_iff₀ hn, inv_mul_le_iff₀ (by positivity)]; exact h

/-- Error on a subcoset of norm `q²`. -/
lemma bd_sq_le {d : ℕ} (hd : 1 ≤ d) {X q r : ℝ} (hX : 0 < X) (hq : 1 ≤ q) (hr : 0 < r)
    (h : r ^ d ≤ X) : bd d (X / (q * q)) ≤ X / r * (1 / q) + 1 := by
  have hq0 : 0 < q := by linarith
  have h0 : 0 ≤ X / r * (1 / q) := by positivity
  rcases Nat.lt_or_ge d 2 with h1 | h2
  · obtain rfl : d = 1 := by omega
    have : bd 1 (X / (q * q)) ≤ 1 := bd_le le_rfl (by positivity) zero_le_one (by simp)
    linarith
  · have : bd d (X / (q * q)) ≤ X / r * (1 / q) := by
      refine bd_le hd (by positivity) h0 ?_
      obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
      rw [show k + 2 - 1 = k + 1 by omega, div_pow, div_mul_eq_mul_div, mul_one_div, div_div,
        div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have e1 : X ^ (k + 1) * (q * r) ^ (k + 2) = X ^ (k + 1) * r ^ (k + 2) * q ^ (k + 2) := by
        rw [mul_pow]; ring
      have e2 : X ^ (k + 2) * (q * q) ^ (k + 1) = X ^ (k + 1) * X * (q ^ (k + 2) * q ^ k) := by
        ring
      rw [e1, e2]
      gcongr
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq)
    linarith

/-! ### Inputs of the asymptotic count -/

/-- Constants fixed before the detector is chosen. -/
structure Consts where
  /-- Degree. -/
  d : ℕ
  d_pos : 1 ≤ d
  /-- Exponent of the sifting level in all error terms. -/
  κ : ℕ
  κ_pos : 1 ≤ κ
  /-- Exponent of the logarithm in the Mertens bound and in Lemma 9(a). -/
  e : ℕ
  /-- Constant in the Mertens bound. -/
  c : ℝ
  c_pos : 0 < c
  /-- Constant in Lemma 9. -/
  C : ℝ
  C_pos : 0 < C
  /-- Constant in the error terms. -/
  Ce : ℝ
  Ce_nonneg : 0 ≤ Ce

/-- The error term of the sieve. -/
def Consts.err (K : Consts) (Y : ℝ) (w : ℕ) : ℝ := K.Ce * (bd K.d Y + 1) * (w : ℝ) ^ K.κ

/-- Lemma 9(a),(b). -/
structure Sums (K : Consts) {I : Type} [CommMonoid I] (R : Arith I) : Prop where
  a : ∀ (w Y : ℕ) (F : Finset I), 5 ≤ w → w ≤ Y → (∀ n ∈ F, R.Rough w n ∧ R.N n < Y) →
    R.rsum F ≤ K.C * (log Y / log w) ^ K.e
  b : ∀ (v w y Y : ℕ) (F : Finset I), 5 ≤ v → v ≤ w → w ≤ y → y ≤ Y →
    (∀ n ∈ F, R.Rough w n ∧ y ≤ R.N n ∧ R.N n < Y) →
    R.rsum F ≤ (log ((Y : ℝ) / y) + 1) * (K.C / log v + K.C * (v : ℝ) ^ K.κ * iroot K.d y)

/-- Lemma 9(c) for one detector, with density `θ` and error constant `E`. -/
def ClsSums (K : Consts) {I G : Type} [CommMonoid I] [AddCommGroup G] (R : Arith I)
    (D : Det I G) (θ E : ℝ) : Prop :=
  ∀ (v w Y : ℕ) (x : G) (F : Finset I), 5 ≤ v → v ≤ w → w ≤ Y →
    (∀ n ∈ F, R.Rough w n ∧ D.ok n ∧ n ≠ 1 ∧ D.cls n = x ∧ R.N n < Y) →
    R.rsum F ≤ (log ((Y : ℝ) / w) + 1) * (K.C * θ / log v + E * (v : ℝ) ^ K.κ * iroot K.d w)

/-- Sieve estimates for one family, with density `V w` of survivors. -/
structure Sifted (K : Consts) {I α G : Type} [CommMonoid I] [AddCommGroup G] (R : Arith I)
    (D : Det I G) (Φ : Family I α) (V : ℕ → ℝ) : Prop where
  dens : ∀ w : ℕ, 5 ≤ w → K.c / log w ^ K.e ≤ V w
  ratio : ∀ v w : ℕ, 5 ≤ v → v ≤ w → K.c * (log v / log w) ^ K.e * V v ≤ V w
  lower : ∀ w : ℕ, 5 ≤ w → Φ.X * V w / 2 - K.err Φ.X w ≤ #(Φ.U R w)
  upper : ∀ (v w : ℕ) (a b : I), 5 ≤ v → v ≤ w → R.Rough w a → R.Rough w b → D.ok a → D.ok b →
    (#(Φ.sub R w a b) : ℝ) ≤
      2 * V v * Φ.X * (1 / (R.N (a * b) : ℝ)) + K.err (Φ.X / R.N (a * b)) v
  sq : ∀ (w : ℕ) (q : I), R.Rough w q → D.ok q →
    (#(Φ.sub R w (q * q) 1) : ℝ) + #(Φ.sub R w 1 (q * q)) ≤
      K.Ce * (Φ.X / ((R.N q : ℝ) * R.N q) + bd K.d (Φ.X / ((R.N q : ℝ) * R.N q)) + 1)

end

end CleanPairs
