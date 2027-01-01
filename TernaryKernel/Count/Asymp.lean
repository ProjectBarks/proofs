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

public import TernaryKernel.Count.Bad

/-!
# Proposition 10: bad members are `o(A²)`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace PlaneLib.Conic

open Finset Real Sv Filter
open scoped Classical

lemma exists_root {e A w₀ : ℕ} (he : 0 < e) (hA : w₀ ^ e ≤ A) :
    ∃ w, w₀ ≤ w ∧ w ^ e ≤ A ∧ A < (w + 1) ^ e := by
  refine ⟨Nat.findGreatest (fun t => t ^ e ≤ A) A, Nat.le_findGreatest
    ((Nat.le_self_pow he.ne' w₀).trans hA) hA, Nat.findGreatest_spec (P := fun t => t ^ e ≤ A)
    (Nat.zero_le A) (by simp [he.ne']), ?_⟩
  by_contra h
  push Not at h
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _)
    ((Nat.le_self_pow he.ne' _).trans h) h

lemma log_sq_small (K : ℝ) : ∀ᶠ x : ℝ in atTop, K * (1 + log x) ^ 2 ≤ x := by
  have h := (isLittleO_pow_log_id_atTop (n := 2)).def (c := 1 / (4 * (|K| + 1))) (by positivity)
  filter_upwards [h, eventually_ge_atTop (exp 1)] with x hx hx1
  have hx0 : 0 < x := (exp_pos 1).trans_le hx1
  have hl : 1 ≤ log x := (le_log_iff_exp_le hx0).2 hx1
  simp only [id, Real.norm_eq_abs, abs_of_pos hx0, abs_of_nonneg (sq_nonneg (log x))] at hx
  have hK : (0 : ℝ) < 4 * (|K| + 1) := by positivity
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hK] at hx
  have h1 : (1 + log x) ^ 2 ≤ 4 * log x ^ 2 := by nlinarith
  have h2 : K * (1 + log x) ^ 2 ≤ (|K| + 1) * (4 * log x ^ 2) :=
    (mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h1 (by positivity))
  linarith

lemma log_small {K : ℝ} (hK : 0 ≤ K) : ∀ᶠ x : ℝ in atTop, K * (1 + log x) ≤ x := by
  filter_upwards [log_sq_small K, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hl := log_nonneg hx1
  exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith) hK) hx

/-- Real arithmetic for the small range. -/
lemma small_arith {ε C R A Λ Q E X : ℝ} (hC : 0 < C) (hR0 : 0 ≤ R) (hR : R ≤ A) (hΛ : 0 ≤ Λ)
    (hQ : 0 < Q) (hX : X ≤ C * (R ^ 2 * (Λ / Q) + E)) (h1 : 4 * C * Λ ≤ ε * Q)
    (h2 : 4 * (C * E) ≤ ε * A ^ 2) : X ≤ ε * A ^ 2 / 2 := by
  have h3 : C * (Λ / Q) ≤ ε / 4 := by
    rw [mul_div_assoc', div_le_iff₀ hQ]; linarith
  have h4 : R ^ 2 ≤ A ^ 2 := by gcongr
  have h5 : C * (R ^ 2 * (Λ / Q)) ≤ ε / 4 * A ^ 2 := by
    rw [mul_left_comm, mul_comm (R ^ 2)]
    exact mul_le_mul h3 h4 (sq_nonneg _) ((by positivity : 0 ≤ C * (Λ / Q)).trans h3)
  linarith

/-- Real arithmetic for the large range. -/
lemma large_arith {ε C G R A Q ℓ L E X : ℝ} (hC : 0 < C) (hR0 : 0 ≤ R) (hR : R ≤ A)
    (hQ : 0 < Q) (hℓ : 0 < ℓ) (hL0 : 0 ≤ L) (hL : L ≤ G * ℓ) (hE : 0 ≤ E)
    (hX : X ≤ C * L * (R ^ 2 / Q / ℓ + E)) (h1 : 4 * C * G ≤ ε * Q)
    (h2 : 4 * (C * L * E) ≤ ε * A ^ 2) : X ≤ ε * A ^ 2 / 2 := by
  have hG : 0 ≤ G := by
    by_contra h; push Not at h; nlinarith
  have h3 : C * G / Q ≤ ε / 4 := by rw [div_le_iff₀ hQ]; linarith
  have h4 : R ^ 2 ≤ A ^ 2 := by gcongr
  have h5 : C * L * (R ^ 2 / Q / ℓ) ≤ ε / 4 * A ^ 2 := by
    calc _ ≤ C * (G * ℓ) * (R ^ 2 / Q / ℓ) := by gcongr
      _ = C * G / Q * R ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul h3 h4 (sq_nonneg _) ((by positivity : 0 ≤ C * G / Q).trans h3)
  linarith

/-- An error `K ℓ² t^77` is negligible against `A² ≥ t^80`. -/
lemma err_small {ε K t ℓ A E : ℝ} (ht : 1 ≤ t) (hA : t ^ 40 ≤ A) (hε : 0 < ε)
    (hE : 4 * E ≤ K * ℓ ^ 2 * t ^ 77) (hK : K / ε * ℓ ^ 2 ≤ t) : 4 * E ≤ ε * A ^ 2 := by
  have h1 : K * ℓ ^ 2 ≤ ε * t := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hK; linarith
  have h2 : t * t ^ 77 ≤ t ^ 80 := by
    rw [← pow_succ']; exact pow_le_pow_right₀ ht (by norm_num)
  have h3 : t ^ 80 ≤ A ^ 2 := by
    rw [show t ^ 80 = (t ^ 40) ^ 2 by ring]; gcongr
  calc 4 * E ≤ K * ℓ ^ 2 * t ^ 77 := hE
    _ ≤ ε * t * t ^ 77 := by gcongr
    _ = ε * (t * t ^ 77) := by ring
    _ ≤ _ := by gcongr; exact h2.trans h3

lemma large_err {C G H t ℓ R V n L : ℝ} (hC : 0 < C) (hG : 0 ≤ G) (hH : 1 ≤ H) (ht : 1 ≤ t)
    (hℓ : 0 ≤ ℓ) (hR0 : 0 ≤ R) (hR : R ≤ H * t ^ 40) (hV0 : 0 ≤ V) (hV : V ≤ t)
    (hn0 : 0 ≤ n) (hn : n ≤ H ^ 2 * t ^ 36) (hL0 : 0 ≤ L) (hL : L ≤ G * ℓ) :
    4 * (C * L * (ℓ * (R + V * n) * n * t)) ≤ 4 * C * G * (H + H ^ 2) * H ^ 2 * ℓ ^ 2 * t ^ 77 := by
  have h37 : t ^ 37 ≤ t ^ 40 := pow_le_pow_right₀ ht (by norm_num)
  have h1 : R + V * n ≤ (H + H ^ 2) * t ^ 40 := by
    calc R + V * n ≤ H * t ^ 40 + t * (H ^ 2 * t ^ 36) := by gcongr
      _ = H * t ^ 40 + H ^ 2 * t ^ 37 := by ring
      _ ≤ H * t ^ 40 + H ^ 2 * t ^ 40 := by gcongr
      _ = _ := by ring
  calc _ ≤ 4 * (C * (G * ℓ) * (ℓ * ((H + H ^ 2) * t ^ 40) * (H ^ 2 * t ^ 36) * t)) := by gcongr
    _ = _ := by ring

lemma log_le_of_le_mul {x : ℕ} {H y : ℝ} (hH : 1 ≤ H) (hy : 1 ≤ y)
    (hx : (x : ℝ) ≤ H * y) : log x ≤ log H + log y := by
  have hlH := log_nonneg hH
  have hly := log_nonneg hy
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp only [Nat.cast_zero, log_zero]; positivity
  · exact (log_le_log (by exact_mod_cast hx0) hx).trans
      (le_of_eq (log_mul (by linarith) (by linarith)))

lemma exists_exp {v : ℕ} (hv : 2 ≤ v) {x : ℝ} (hx : 1 ≤ x) :
    ∃ j, 1 ≤ j ∧ x ≤ (v : ℝ) ^ j ∧ (v : ℝ) ^ j ≤ 2 * v * x := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (x := x) (y := (v : ℝ)) hx (by exact_mod_cast hv)
  refine ⟨n + 1, by omega, h2.le, ?_⟩
  rw [pow_succ]
  have : (0 : ℝ) ≤ v := by positivity
  nlinarith

lemma one_le_log_of_five {w : ℕ} (hw : 5 ≤ w) : 1 ≤ log w := by
  rw [le_log_iff_exp_le (by positivity)]
  have : (5 : ℝ) ≤ w := by exact_mod_cast hw
  linarith [exp_one_lt_d9]

lemma rpow_log_small {K η : ℝ} (hK : 0 ≤ K) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, K * (1 + log x) ≤ x ^ η := by
  have h := (isLittleO_log_rpow_atTop hη).def (c := 1 / (2 * (K + 1))) (by positivity)
  filter_upwards [h, tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℝ)]
    with x hx hl hx1
  have hx0 : 0 ≤ x ^ η := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg hx0, abs_of_nonneg (zero_le_one.trans hl)] at hx
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hx
  nlinarith

/-- The numerical conditions on a scale `t` with `u = log t` and lower threshold `q₀`. -/
structure Scale (ε C₁ C₂ G H P t u q₀ : ℝ) : Prop where
  t1 : 1 ≤ t
  u1 : 1 ≤ u
  q1 : 1 ≤ q₀
  s1 : 4 * C₁ * (1 + log (P * (41 * u)) + log (1 + 2 * (44 * u))) ≤ ε * q₀
  s2 : 4 * C₂ * G ≤ ε * q₀
  s3 : 4 * C₁ / ε * u ^ 2 ≤ t
  s4 : 4 * C₂ * G * (H + H ^ 2) * H ^ 2 / ε * u ^ 2 ≤ t
  s5 : P * (41 * u) ≤ t

/-- The conditions hold for all large scales. -/
lemma eventually_scale {ε C₁ C₂ G H P η : ℝ} (hε : 0 < ε) (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂) (hG : 0 ≤ G) (hH : 1 ≤ H) (hP : 1 ≤ P) (hη : 0 < η) :
    ∀ᶠ t : ℝ in atTop, Scale ε C₁ C₂ G H P t (log t) ((40 * log t) ^ η) := by
  set c0 : ℝ := 1 + log P + log 41 + log 89 with hc0
  have a1 : 0 ≤ log P := log_nonneg hP
  have a2 : 0 ≤ log 41 := log_nonneg (by norm_num)
  have a3 : 0 ≤ log 89 := log_nonneg (by norm_num)
  have hc00 : 0 ≤ c0 := by positivity
  have e1 := tendsto_log_atTop.eventually
    (rpow_log_small (K := 4 * C₁ * (c0 + 2) / ε) (by positivity) hη)
  have e2 := ((tendsto_rpow_atTop hη).comp tendsto_log_atTop).eventually_ge_atTop
    (4 * C₂ * G / ε)
  have e3 := log_sq_small (4 * C₁ / ε)
  have e4 := log_sq_small (4 * C₂ * G * (H + H ^ 2) * H ^ 2 / ε)
  have e5 := log_small (K := P * 41) (by positivity)
  filter_upwards [eventually_ge_atTop 1, tendsto_log_atTop.eventually_ge_atTop 1, e1, e2, e3, e4,
    e5] with t ht hu f1 f2 f3 f4 f5
  simp only [Function.comp] at f2
  have hll := log_nonneg hu
  have hq : log t ^ η ≤ (40 * log t) ^ η := rpow_le_rpow (by linarith) (by linarith) hη.le
  have hsq : log t ^ 2 ≤ (1 + log t) ^ 2 := by gcongr; linarith
  refine ⟨ht, hu, one_le_rpow (by linarith) hη.le, ?_, ?_, ?_, ?_, ?_⟩
  · have f1 := f1.trans hq
    rw [div_mul_eq_mul_div, div_le_iff₀ hε] at f1
    have b1 : log (P * (41 * log t)) = log P + log 41 + log (log t) := by
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]; ring
    have b2 : log (1 + 2 * (44 * log t)) ≤ log 89 + log (log t) := by
      rw [← log_mul (by positivity) (by positivity)]
      exact log_le_log (by positivity) (by linarith)
    have b3 : 1 + log (P * (41 * log t)) + log (1 + 2 * (44 * log t)) ≤
        (c0 + 2) * (1 + log (log t)) := by rw [hc0]; nlinarith
    have := mul_le_mul_of_nonneg_left b3 (show 0 ≤ 4 * C₁ by positivity)
    linarith
  · have := (div_le_iff₀ hε).1 (f2.trans hq); linarith
  · exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans f3
  · exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans f4
  · nlinarith

/-- Combining the two ranges on a fixed scale. -/
lemma combine {ε C₁ C₂ G H P t u q₀ A Q R V n L X₁ X₂ : ℝ} (hε : 0 < ε) (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂) (hG : 0 ≤ G) (hH : 1 ≤ H) (S : Scale ε C₁ C₂ G H P t u q₀)
    (hA1 : t ^ 40 ≤ A) (hA2 : A ≤ H * t ^ 40) (hQ1 : q₀ ≤ Q) (hQ2 : Q ≤ P * (41 * u))
    (hR0 : 0 ≤ R) (hR : R ≤ A) (hV0 : 0 ≤ V) (hV : V ≤ t) (hn0 : 0 ≤ n)
    (hn : n ≤ H ^ 2 * t ^ 36) (hL0 : 0 ≤ L) (hL : L ≤ G * u)
    (hX₁ : X₁ ≤ C₁ * (R ^ 2 * ((1 + log Q + log (1 + 2 * (44 * u))) / Q) + t ^ 44 * t ^ 33))
    (hX₂ : X₂ ≤ C₂ * L * (R ^ 2 / Q / u + u * (R + V * n) * n * t)) :
    X₁ + X₂ ≤ ε * A ^ 2 := by
  have ht := S.t1
  have hu := S.u1
  have hQ : 1 ≤ Q := S.q1.trans hQ1
  have hQ0 : 0 < Q := by linarith
  have hεQ : ε * q₀ ≤ ε * Q := mul_le_mul_of_nonneg_left hQ1 hε.le
  have a1 := log_nonneg hQ
  have a2 := log_nonneg (show 1 ≤ 1 + 2 * (44 * u) by linarith)
  have a3 := log_le_log hQ0 hQ2
  have Y₁ := small_arith (ε := ε) hC₁ hR0 hR (by positivity) hQ0 hX₁
    (le_trans (by gcongr) (S.s1.trans hεQ))
    (err_small ht hA1 hε (K := 4 * C₁) (by
        have : (1 : ℝ) ≤ u ^ 2 := one_le_pow₀ hu
        calc 4 * (C₁ * (t ^ 44 * t ^ 33)) = 4 * C₁ * 1 * t ^ 77 := by ring
          _ ≤ _ := by gcongr) S.s3)
  have Y₂ := large_arith (ε := ε) hC₂ hR0 hR hQ0 (by linarith) hL0 hL (by positivity) hX₂
    (S.s2.trans hεQ)
    (err_small ht hA1 hε (large_err hC₂ hG hH ht (by linarith) hR0 (hR.trans hA2) hV0 hV hn0 hn
      hL0 hL) S.s4)
  linarith

lemma rescale {C κ L R Q ℓ V n t X : ℝ} (hC : 0 < C) (hκ : 1 ≤ κ) (hL : 0 ≤ L) (hQ : 0 < Q)
    (hℓ : 0 < ℓ) (hE : 0 ≤ (R + V * n) * n * t)
    (hX : X ≤ C * L * (R ^ 2 / Q / ℓ + ℓ * (R + V * n) * n * t)) :
    X ≤ κ * C * L * (R ^ 2 / Q / (κ * ℓ) + κ * ℓ * (R + V * n) * n * t) := by
  generalize hEd : (R + V * n) * n * t = E at hE
  rw [show ℓ * (R + V * n) * n * t = ℓ * E by rw [← hEd]; ring] at hX
  rw [show κ * ℓ * (R + V * n) * n * t = κ * ℓ * E by rw [← hEd]; ring]
  refine hX.trans ?_
  have h1 : κ * C * L * (R ^ 2 / Q / (κ * ℓ)) = C * L * (R ^ 2 / Q / ℓ) := by field_simp
  have h2 : C * L * (ℓ * E) ≤ κ * C * L * (κ * ℓ * E) := by
    have : C * L * (ℓ * E) ≤ 1 * C * L * (1 * ℓ * E) := by simp
    refine this.trans ?_; gcongr
  linarith

lemma log_bounds {H lA u : ℝ} (hH : 0 ≤ H) (hu : 1 ≤ u) (h : lA ≤ H + 40 * u) :
    lA ≤ (1 + H) * (41 * u) := by nlinarith

/-- **Proposition 10.** For a suitable `j` with `v^j ≍ (log A)^η`, the number of bad members
is at most `ε A²`. -/
theorem bad_small (K : Cfg) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ A : ℕ in atTop, ∃ j : ℕ, 1 ≤ j ∧ (K.v : ℝ) ^ j ≤ C * log A ^ η ∧
      ∀ T : ℤ, K.OkT T → ∀ (N : ℕ) (a : ℤ × ℤ) (R : ℕ) (F : Finset (ℤ × ℤ)) (M : ℤ × ℤ → ℕ),
      R ≤ A → N ≤ A ^ 2 → F ⊆ box a R →
      (∀ z ∈ F, Mem K T N z (M z) ∧ IsBad (K.v ^ j) (M z)) → (F.card : ℝ) ≤ ε * (A : ℝ) ^ 2 := by
  obtain ⟨C₁, hC₁, hsmall⟩ := small_le K
  obtain ⟨κ, C₂, hκ, hC₂, hlarge⟩ := large_le K
  have hκ' : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hv' : (2 : ℝ) ≤ K.v := by exact_mod_cast K.hv.two_le
  have hvc : (1 : ℝ) ≤ (K.v : ℝ) ^ K.c := one_le_pow₀ (by linarith)
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ, H = 2 ^ (κ * 40) := ⟨_, rfl⟩
  have hH : 1 ≤ H := hHdef ▸ one_le_pow₀ (by norm_num)
  have hH2 : 1 ≤ H ^ 2 := one_le_pow₀ hH
  have hlH := log_nonneg hH
  have hlH2 := log_nonneg hH2
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = 37 + log (H ^ 2) := ⟨_, rfl⟩
  have hG : 0 ≤ G := by rw [hGdef]; positivity
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = (K.v : ℝ) ^ K.c * (2 * K.v) * (1 + log H) := ⟨_, rfl⟩
  have hP : 1 ≤ P := hPdef ▸ one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hvc (by linarith)) (by linarith)
  have hC₃ : 0 < κ * C₂ := by positivity
  have htend : Tendsto (fun w : ℕ => (w : ℝ) ^ κ) atTop atTop :=
    (tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop
  obtain ⟨w₀, hw₀⟩ := eventually_atTop.1 ((eventually_ge_atTop 5).and
    (htend.eventually (eventually_scale hε hC₁ hC₃ hG hH hP hη)))
  refine ⟨2 * K.v, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (w₀ ^ (κ * 40))] with A hA
  obtain ⟨w, hww, hwA, hAw⟩ := exists_root (by omega) hA
  obtain ⟨hw, S⟩ := hw₀ w hww
  have hℓ := one_le_log_of_five hw
  rw [log_pow] at S
  obtain ⟨t, htdef⟩ : ∃ t : ℕ, t = w ^ κ := ⟨_, rfl⟩
  have htc : (w : ℝ) ^ κ = t := by rw [htdef]; push_cast; rfl
  rw [htc] at S
  rw [pow_mul, ← htdef] at hwA
  have ht := S.t1
  have hu := S.u1
  have ht0 : 0 < t := by exact_mod_cast ht
  have hlogt : log t = κ * log w := by rw [← htc, log_pow]
  have hA1 : (t : ℝ) ^ 40 ≤ A := by exact_mod_cast hwA
  have hA2 : (A : ℝ) ≤ H * (t : ℝ) ^ 40 := by
    have : A ≤ 2 ^ (κ * 40) * t ^ 40 := by
      rw [htdef, ← pow_mul, ← mul_pow]
      exact hAw.le.trans (Nat.pow_le_pow_left (by omega) _)
    rw [hHdef]; exact_mod_cast this
  have hlA1 : 40 * (κ * log w) ≤ log A := by
    have := log_le_log (by positivity) hA1
    rwa [log_pow, hlogt] at this
  have hlA2 : log A ≤ (1 + log H) * (41 * (κ * log w)) := by
    have := log_le_of_le_mul hH (one_le_pow₀ ht) hA2
    rw [log_pow, hlogt] at this
    exact log_bounds hlH hu this
  have hlA : 1 ≤ log A := by linarith
  obtain ⟨j, hj, hQ1, hQ2'⟩ := exists_exp K.hv.two_le (one_le_rpow hlA hη.le)
  have hQ2 : (K.v : ℝ) ^ j ≤ 2 * K.v * log A := hQ2'.trans (mul_le_mul_of_nonneg_left
    ((rpow_le_rpow_of_exponent_le hlA hη1).trans_eq (rpow_one _)) (by positivity))
  have hQ3 : (40 * (κ * log w)) ^ η ≤ (K.v : ℝ) ^ j :=
    (rpow_le_rpow (by linarith) hlA1 hη.le).trans hQ1
  refine ⟨j, hj, hQ2', fun T hT N a R F M hR hN hF hmem => ?_⟩
  have hQ0 : (0 : ℝ) < (K.v : ℝ) ^ j := by positivity
  have hV : (K.v : ℝ) ^ (K.c + j) ≤ P * (41 * (κ * log w)) := by
    rw [pow_add, hPdef, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hQ2.trans (by gcongr)) (by positivity)
  have hQP : (K.v : ℝ) ^ j ≤ P * (41 * (κ * log w)) :=
    le_trans (by rw [pow_add]; exact le_mul_of_one_le_left hQ0.le hvc) hV
  let sm : ℤ × ℤ → Prop := fun z => ∃ q, q.Prime ∧ q ∣ M z ∧ BadP (K.v ^ j) q ∧ q < t ^ 44
  have X₁ := hsmall T j N (t ^ 44) (t ^ 33) a R (F.filter sm) M
    (le_of_eq (by rw [← pow_mul, ← pow_mul])) ((filter_subset _ _).trans hF)
    fun z hz => ⟨(hmem z (mem_filter.1 hz).1).1, (mem_filter.1 hz).2⟩
  have hwB : w ≤ t ^ 44 := by
    rw [htdef, ← pow_mul]; exact Nat.le_self_pow (by omega) w
  have X₂ := hlarge T hT j N (t ^ 44) w a R (F.filter fun z => ¬ sm z) M hw hwB
    ((filter_subset _ _).trans hF) fun z hz => by
      obtain ⟨hz, hns⟩ := mem_filter.1 hz
      obtain ⟨hm, q, hq, hd, hb⟩ := hmem z hz
      exact ⟨hm, q, hq, hd, hb, not_lt.1 fun h => hns ⟨q, hq, hd, hb, h⟩⟩
  rw [show log ((t ^ 44 : ℕ) : ℝ) = 44 * (κ * log w) by rw [Nat.cast_pow, log_pow, hlogt]; rfl]
    at X₁
  simp only [Nat.cast_pow] at X₁
  generalize hn' : N / t ^ 44 = n at X₂
  simp only [Nat.cast_pow, Nat.cast_mul, htc] at X₂
  have hn : (n : ℝ) ≤ H ^ 2 * (t : ℝ) ^ 36 := by
    have h1 : (n : ℝ) * (t : ℝ) ^ 44 ≤ (A : ℝ) ^ 2 := by
      rw [← hn']; exact_mod_cast (Nat.div_mul_le_self N (t ^ 44)).trans hN
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < (t : ℝ) ^ 44 by positivity)
    calc _ ≤ (A : ℝ) ^ 2 := h1
      _ ≤ (H * (t : ℝ) ^ 40) ^ 2 := by gcongr
      _ = _ := by ring
  have hL : 1 + log n ≤ G * (κ * log w) := by
    have := log_le_of_le_mul hH2 (one_le_pow₀ ht) hn
    rw [log_pow (t : ℝ), hlogt] at this
    push_cast at this
    rw [hGdef]; nlinarith
  have hL0 : 0 ≤ 1 + log n := by have := log_natCast_nonneg n; positivity
  have X₃ := rescale hC₂ hκ' hL0 hQ0 (by linarith) (by positivity) X₂
  have := combine hε hC₁ hC₃ hG hH S hA1 hA2 hQ3 hQP (Nat.cast_nonneg R)
    (by exact_mod_cast hR) (by positivity) (hV.trans S.s5) (Nat.cast_nonneg n) hn hL0 hL X₁
    X₃
  refine le_trans (le_of_eq ?_) this
  exact_mod_cast (card_filter_add_card_filter_not (s := F) sm).symm

end PlaneLib.Conic
