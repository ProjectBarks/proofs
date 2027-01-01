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

public import TernaryKernel.Orbits.Fam

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open TernaryKernel WithZero
open scoped Matrix

namespace OrbitLib

open CoreLib

noncomputable section

/-! # The witness `d` and the coefficient `κ` -/

variable {Z : Setup}

/-- `a / b = d⁻³` at `v`. -/
def ratio (d : Datum Z) (x : Z.K) : Kv d.v := ev1 d (cjQ (kl d.v x)) / ev1 d (kl d.v x) ^ 2

theorem ev1_mul_cj (d : Datum Z) {x : Z.K} (hx : nq x = 1) :
    ev1 d (kl d.v x) * ev1 d (cjQ (kl d.v x)) = 1 := by
  rw [evH_mul_evH, nq_mapQ, hx, map_one]

theorem ratio_eq (d : Datum Z) {x : Z.K} (hx : nq x = 1) :
    ratio d x = ev1 d (cjQ (kl d.v (x ^ 3))) := by
  have h := ev1_mul_cj d hx
  have h0 : ev1 d (kl d.v x) ≠ 0 := left_ne_zero_of_mul_eq_one h
  rw [ratio, map_pow, map_pow, map_pow, div_eq_iff (pow_ne_zero _ h0)]
  linear_combination (-(ev1 d (cjQ (kl d.v x)) * (1 + ev1 d (kl d.v x) *
    ev1 d (cjQ (kl d.v x))))) * h

theorem ratio_pow (d : Datum Z) {x : Z.K} (hx : nq x = 1) (n : ℕ) :
    ratio d (x ^ n) = ratio d x ^ n := by
  rw [ratio_eq d hx, ratio_eq d (by rw [nq_pow, hx, one_pow]), ← pow_mul, mul_comm n, pow_mul,
    map_pow, map_pow, map_pow]

theorem kl_inj (w : Place) {x y : Z.K} (h : kl w x = kl w y) : x = y :=
  QuadraticAlgebra.ext ((algebraMap ℚ (Kv w)).injective (congrArg QuadraticAlgebra.re h))
    ((algebraMap ℚ (Kv w)).injective (congrArg QuadraticAlgebra.im h))

theorem eq_one_of_ev1 (d : Datum Z) {x : Z.K} (hx : nq x = 1) (h : ev1 d (kl d.v x) = 1) :
    x = 1 := by
  have h2 := ev1_mul_cj d hx
  rw [h, one_mul] at h2
  have hr : d.M.r ≠ 0 := r_ne_zero (valued_root (good_facts d.adm.1).2.1 d.M.r_sq)
  rw [evH_apply] at h h2
  simp only [cjQ_re, cjQ_im] at h2
  apply kl_inj d.v
  rw [map_one]
  have him : (kl d.v x).im = 0 := by
    have : 2 * d.M.r * (kl d.v x).im = 0 := by linear_combination h - h2
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero hr)
  apply QuadraticAlgebra.ext
  · rw [QuadraticAlgebra.re_one]; linear_combination h - d.M.r * him
  · rw [QuadraticAlgebra.im_one]; exact him

/-- The fixed power `d₁` of `d₀`. -/
structure Wit (d : Datum Z) where
  x : Z.K
  i0 : ℕ
  norm : nq x = 1
  int : GI Z x
  deep : GD Z (D0 d * d.v.prime) (x ^ 3 - 1)
  i0_pos : 1 ≤ i0
  dep : VDeep d.v i0 (ratio d x - 1)
  ndep : ¬ VDeep d.v (i0 + 1 : ℕ) (ratio d x - 1)

theorem vdeep_ratio (d : Datum Z) {x : Z.K} (hx : nq x = 1) {n : ℤ}
    (h : QDp n (kl d.v (x ^ 3 - 1))) : VDeep d.v n (ratio d x - 1) := by
  rw [map_sub, map_one] at h
  have := vdeep_evH d.M.r_sq (valued_root (good_facts d.adm.1).2.1 d.M.r_sq) h.cj
  rwa [map_sub, map_one, map_sub, map_one, ← ratio_eq d hx] at this

theorem exists_wit (d : Datum Z) : Nonempty (Wit d) := by
  obtain ⟨x, hx, hi, hinf⟩ := exists_d0 Z
  have hL : D0 d * d.v.prime ≠ 0 := mul_ne_zero (D0_ne d) (prime_prime _).ne_zero
  obtain ⟨N, hN, h⟩ := exists_pow_gd hi hx hL
  have hy : nq (x ^ N) = 1 := by rw [nq_pow, hx, one_pow]
  have h3 := GD.pow (hi.pow N) h 3
  have h1 : VDeep d.v (1 : ℕ) (ratio d (x ^ N) - 1) := vdeep_ratio d hy
    (QDp.mono (h3 d.v d.adm.1.1) (Int.ofNat_le.2
      ((prime_prime _).factorization_pos_of_dvd hL (dvd_mul_left _ _))))
  have h0 : ratio d (x ^ N) - 1 ≠ 0 := fun e => by
    rw [sub_eq_zero, ratio_eq d hy] at e
    have hy3 : nq ((x ^ N) ^ 3) = 1 := by rw [nq_pow, hy, one_pow]
    have := ev1_mul_cj d hy3
    rw [e, mul_one] at this
    exact hinf (N * 3) (by omega) (by rw [pow_mul]; exact eq_one_of_ev1 d hy3 this)
  obtain ⟨i, hi1, ha, hb⟩ := exists_depth h0 h1
  exact ⟨⟨x ^ N, i, hy, hi.pow N, h3, hi1, ha, hb⟩⟩

variable {d : Datum Z}

theorem MOk.not_dvd' {M : ℕ} (h : MOk d M) {q : ℕ} (hq : q.Prime) (hd : q ∣ Qm d) : ¬ q ∣ M :=
  fun h' => h.not_dvd hq hd (Int.natCast_dvd_natCast.2 h')

/-- A prime dividing `M` is good. -/
theorem MOk.good {M : ℕ} (h : MOk d M) (hp : ¬ Z.p.prime ∣ M) {w : Place} (hw : w.prime ∣ M) :
    Z.GoodPl w :=
  good_of_not_dvd d (fun e => hp (e ▸ hw)) fun h' => h.not_dvd' (prime_prime w) h' hw

/-- `ν = 1 - N(ζ)`. -/
def nu (d : Datum Z) (J M : ℕ) : ℚ := ((D0 d * M : ℕ) : ℚ) / (Z.A J : ℚ) ^ 2

/-- `κ = (d̄ - d²)/ν`. -/
def kap (d : Datum Z) (J M : ℕ) (x : Z.K) : Z.K := sc (nu d J M)⁻¹ * (cjQ x - x ^ 2)

theorem nu_ne (J : ℕ) {M : ℕ} (hM : M ≠ 0) : nu d J M ≠ 0 := by
  have := mul_ne_zero (D0_ne d) hM; have := A_ne (Z := Z) J
  unfold nu; positivity

theorem kap_mul (J : ℕ) {M : ℕ} (hM : M ≠ 0) (x : Z.K) :
    kap d J M x * sc (nu d J M) = cjQ x - x ^ 2 := by
  rw [kap, mul_comm, ← mul_assoc, sc_mul_sc, mul_inv_cancel₀ (nu_ne J hM), sc_one, one_mul]

theorem cj_sub_sq {R : Type} [CommRing R] {δ : ℕ} {x : QA R δ} (hx : nq x = 1) :
    cjQ x - x ^ 2 = -(cjQ x * (x ^ 3 - 1)) := by
  have := cj_mul x
  rw [hx, sc_one] at this
  linear_combination x ^ 2 * this

theorem i0_inv_mul {w : Place} {c y : Kv w} {k : ℤ} (hc : Valued.v c = exp (-k))
    (hy : VDeep w k y) : I0 (c⁻¹ * y) := by
  have h0 : c ≠ 0 := by rintro rfl; rw [map_zero] at hc; exact exp_ne_zero hc.symm
  rw [I0, ← vdeep_mul_of_eq hc, add_zero, mul_inv_cancel_left₀ h0]; exact hy

theorem qdp_inv_mul {w : Place} {δ : ℕ} {c : Kv w} {y : QA (Kv w) δ} {k : ℤ}
    (hc : Valued.v c = exp (-k)) (hy : QDp k y) : QDp 0 (sc c⁻¹ * y) := by
  rw [QDp, qa_re_mul, qa_im_mul]
  simp only [sc_re, sc_im, zero_mul, mul_zero, sub_zero, add_zero]
  exact ⟨i0_inv_mul hc hy.1, i0_inv_mul hc hy.2⟩

/-- The properties of the witness for `M`. -/
theorem Wit.spec (W : Wit d) (J : ℕ) {M j : ℕ} (hM : M ≠ 0) (hok : MOk d M)
    (hp : ¬ Z.p.prime ∣ M) (hj : 1 ≤ j) (hbad : ∀ q ∈ M.primeFactors, ¬ BadPrime d.v.prime j q) :
    ∃ x : Z.K, nq x = 1 ∧ GI Z x ∧ GI Z (kap d J M x) ∧
      VDeep d.v 1 (ratio d x - 1) ∧ ¬ VDeep d.v (W.i0 + j : ℕ) (ratio d x - 1) := by
  have hx : nq (W.x ^ expo M) = 1 := by rw [nq_pow, W.norm, one_pow]
  have hi := W.int.pow (expo M)
  have hN := not_dvd_expo (prime_prime _) (good_facts d.adm.1).1 hj
    (hok.not_dvd' (prime_prime _) (v_dvd_Qm d)) hbad
  have hW : I0 (ratio d W.x) := by
    rw [ratio_eq d W.norm]
    exact vdeep_evH d.M.r_sq (valued_root (good_facts d.adm.1).2.1 d.M.r_sq)
      (W.int.pow 3 d.v d.adm.1.1).cj
  obtain ⟨ha, hb⟩ := depth_pow (good_facts d.adm.1).1 W.i0_pos hW W.dep W.ndep hN
  refine ⟨_, hx, hi, fun w hw => ?_, ?_, ?_⟩
  rotate_left
  · rw [ratio_pow d W.norm]; exact VDeep.mono ha (Int.ofNat_le.2 W.i0_pos)
  · rwa [ratio_pow d W.norm]
  have hDM : D0 d * M ≠ 0 := mul_ne_zero (D0_ne d) hM
  have hv : Valued.v (algebraMap ℚ (Kv w) (nu d J M)) =
      exp (-((D0 d * M).factorization w.prime : ℤ)) := by
    rw [nu, map_div₀, map_natCast, map_pow, map_natCast, map_div₀, ((u0_A hw J).pow 2 :),
      div_one, valued_natCast hDM]
  rw [kap, map_mul, mapQ_sc, map_inv₀, cj_sub_sq hx, map_neg, map_mul, mapQ_cjQ]
  refine qdp_inv_mul hv (QDp.neg (QDp.mul0 (hi w hw).cj ?_))
  have h3 : (W.x ^ expo M) ^ 3 = (W.x ^ 3) ^ expo M := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [h3]
  by_cases hd : w.prime ∣ M
  · have hg := hok.good hp hd
    have hD : ¬ w.prime ∣ D0 d := fun h =>
      hok.not_dvd' (prime_prime w) (dvd_Qm_of_D0 d (prime_prime w) h) hd
    rw [Nat.factorization_mul (D0_ne d) hM, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hD, zero_add, map_sub, map_pow, map_one]
    exact qdp_expo hM hd (good_facts hg).1 (good_facts hg).2.1 (W.int.pow 3 w hw)
      (by rw [nq_mapQ, nq_pow, W.norm, one_pow, map_one])
  · rw [Nat.factorization_mul (D0_ne d) hM, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hd, add_zero]
    exact QDp.mono (GD.pow (W.int.pow 3) W.deep (expo M) w hw) (Int.ofNat_le.2
      (fact_le (mul_ne_zero (D0_ne d) (prime_prime _).ne_zero) (dvd_mul_right _ _) _))

end

end OrbitLib
