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

public import TernaryKernel.Orbits.Par

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open TernaryKernel WithZero
open scoped Matrix

namespace OrbitLib

open CoreLib

noncomputable section

/-! # The family of values of `ζ` -/

variable {Z : Setup} (d : Datum Z)

/-- The modulus prime to `p`. -/
def LL (d : Datum Z) : ℕ := D0 d * Qm d

theorem LL_ne : LL d ≠ 0 := mul_ne_zero (D0_ne d) (Qm_ne d)

theorem dvd_Qm_of_LL {q : ℕ} (hq : q.Prime) (h : q ∣ LL d) : q ∣ Qm d :=
  (hq.dvd_mul.1 h).elim (dvd_Qm_of_D0 d hq) id

theorem not_dvd_LL : ¬ Z.p.prime ∣ LL d := fun h => not_dvd_Qm d (dvd_Qm_of_LL d (prime_prime _) h)

theorem ne_p_of_Qm {w : Place} (h : w.prime ∣ Qm d) : w ≠ Z.p := fun e => not_dvd_Qm d (e ▸ h)

theorem v_dvd_Qm : d.v.prime ∣ Qm d := dvd_mul_left _ _

theorem v_dvd_D0 : d.v.prime ∣ D0 d :=
  dvd_mul_of_dvd_left (dvd_pow (dvd_mul_of_dvd_left
    (dvd_pow_self _ (by have := d.k0_pos; omega)) _) two_ne_zero) _

theorem dvd_D0_of_Qm {q : ℕ} (hq : q.Prime) (h : q ∣ Qm d) : q ∣ D0 d := by
  rcases hq.dvd_mul.1 h with h | h
  · exact dvd_mul_of_dvd_left (dvd_pow (dvd_mul_of_dvd_right h _) two_ne_zero) _
  · exact h.trans (v_dvd_D0 d)

/-- The family. -/
def fam : Fam where
  δ := Z.δ
  p := Z.p.prime
  v := d.v.prime
  mod := LL d * Z.p.prime
  D₀ := D0 d
  E := 2 * Z.δ * Z.p.prime * d.v.prime * (LL d * Z.p.prime) * D0 d
  δ_pos := Z.pos.1
  p_prime := prime_prime _
  v_prime := prime_prime _
  v_ne := ⟨(good_facts d.adm.1).1, prime_ne_of_ne d.adm.1.1, (good_facts d.adm.1).2.1⟩
  pos := by
    have := LL_ne d; have := D0_ne d; have := Z.pos.1
    have := (prime_prime Z.p).ne_zero; have := (prime_prime d.v).ne_zero
    refine ⟨?_, ?_, ?_⟩ <;> positivity
  v_dvd := v_dvd_D0 d
  E_dvd _ _ h := h

theorem dvd_E {q : ℕ} (hq : q.Prime) (h : q ∣ (fam d).E) : q = Z.p.prime ∨ q ∣ Qm d := by
  change q ∣ 2 * Z.δ * Z.p.prime * d.v.prime * (LL d * Z.p.prime) * D0 d at h
  have hp : q ∣ Z.p.prime → q = Z.p.prime ∨ q ∣ Qm d := fun h =>
    Or.inl ((Nat.prime_dvd_prime_iff_eq hq (prime_prime _)).1 h)
  have hb : q ∣ Z.bad → q = Z.p.prime ∨ q ∣ Qm d := fun h => by
    by_cases e : q = Z.p.prime
    · exact Or.inl e
    have hw : placeOf q hq ≠ Z.p := fun e' => e (by rw [← e', prime_placeOf])
    have h3 : (placeOf q hq).prime ∣ F0 d := by
      rw [prime_placeOf]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
    have := dvd_F1_of_F0 d hw h3
    rw [prime_placeOf] at this
    exact Or.inr (dvd_mul_of_dvd_left this _)
  simp only [hq.dvd_mul] at h
  rcases h with ((((h | h) | h) | h) | h | h) | h
  · exact hb (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _)
  · exact hb (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  · exact hp h
  · exact Or.inr (dvd_mul_of_dvd_right h _)
  · exact Or.inr (dvd_Qm_of_LL d hq h)
  · exact hp h
  · exact Or.inr (dvd_Qm_of_D0 d hq h)

/-- `D₀` is divisible by `8` at `2` when `p ≠ 2`. -/
theorem eight_dvd_D0 (h2 : Z.p.prime ≠ 2) : 2 ^ 3 ∣ D0 d := by
  have h8 : 2 ^ 3 ∣ F0 d := ⟨Z.δ * Z.b₁ * Z.b₂ * d.mfix, by unfold F0 Setup.bad; ring⟩
  have hc : Nat.Coprime (2 ^ 3) (Z.p.prime ^ (F0 d).factorization Z.p.prime) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes Nat.prime_two (prime_prime _)).2 (Ne.symm h2))
  rw [← Nat.ordProj_mul_ordCompl_eq_self (F0 d) Z.p.prime] at h8
  have h1 : 2 ^ 3 ∣ F1 d := hc.dvd_of_dvd_mul_left h8
  exact dvd_mul_of_dvd_left (dvd_pow (dvd_mul_of_dvd_right h1 _) two_ne_zero) _

/-- A local square root of `A² - D₀ m₀`. -/
theorem exists_root (m₀ : ℤ) (J : ℕ) {w : Place} (hw : w.prime ∣ D0 d) :
    ∃ x : Kv w, I0 x ∧ x ^ 2 = (Z.A J : Kv w) ^ 2 - D0 d * m₀ := by
  have hp := ne_p_of_Qm d (dvd_Qm_of_D0 d (prime_prime w) hw)
  have hA := u0_A hp J
  have hA0 := hA.ne
  set c : Kv w := 1 - (D0 d : Kv w) * (m₀ : Kv w) / (Z.A J : Kv w) ^ 2 with hc
  have hdeep : ∀ n : ℕ, w.prime ^ n ∣ D0 d → VDeep w n (c - 1) := fun n hn => by
    rw [hc, sub_sub_cancel_left, div_eq_mul_inv]
    exact VDeep.neg (VDeep.mul0' (VDeep.mul0' ((vdeep_natCast_iff _ n).2 hn) (i0_int _))
      ((hA.pow 2).inv.i0))
  obtain ⟨s, hs⟩ := exists_sqrt_near' (c := c)
    (VDeep.mono (hdeep 1 (by rwa [pow_one])) le_rfl) fun h2 => by
      have := eight_dvd_D0 d fun e => hp (prime_injective (h2.trans e.symm))
      exact VDeep.mono (hdeep 3 (by rwa [h2])) le_rfl
  have hx : ((Z.A J : Kv w) * s) ^ 2 = (Z.A J : Kv w) ^ 2 - D0 d * m₀ := by
    rw [mul_pow, sq s, hs, hc]; field_simp
  refine ⟨_, ?_, hx⟩
  have hu : U0 (((Z.A J : Kv w) * s) * ((Z.A J : Kv w) * s)) := by
    rw [← sq, hx]
    refine u0_of_near (hA.pow 2) ?_
    rw [sub_sub_cancel_left]
    have h1 : VDeep w 1 (D0 d : Kv w) := by
      simpa using (vdeep_natCast_iff (v := w) (D0 d) 1).2 (by rwa [pow_one])
    exact VDeep.neg (VDeep.mul0' h1 (i0_int _))
  exact (u0_of_sq hu).i0

theorem dvd_of_vdeep {n : ℕ} (hn : n ≠ 0) {z : ℤ}
    (h : ∀ w : Place, w.prime ∣ n → VDeep w (n.factorization w.prime) (z : Kv w)) :
    (n : ℤ) ∣ z :=
  natCast_dvd_of_prime_pow hn fun q hq => by
    have hq' := Nat.prime_of_mem_primeFactors hq
    have := (vdeep_intCast_iff z _).1 (h (placeOf q hq') (by
      rw [prime_placeOf]; exact Nat.dvd_of_mem_primeFactors hq))
    rwa [prime_placeOf] at this

/-- An integer `x ≡ 1 mod p` with `A² - x² ≡ D₀ m₀ mod L`. -/
theorem exists_base (m₀ : ℤ) (J : ℕ) :
    ∃ x : ℤ, (Z.p.prime : ℤ) ∣ x - 1 ∧
      (LL d : ℤ) ∣ (Z.A J : ℤ) ^ 2 - x ^ 2 - D0 d * m₀ := by
  classical
  have hloc : ∀ w : Place, ∃ y : Kv w, I0 y ∧ (w = Z.p → y = 1) ∧
      (w.prime ∣ D0 d → y ^ 2 = (Z.A J : Kv w) ^ 2 - D0 d * m₀) := fun w => by
    by_cases hw : w.prime ∣ D0 d
    · obtain ⟨y, hy, hy'⟩ := exists_root d m₀ J hw
      exact ⟨y, hy, fun e => absurd (dvd_mul_of_dvd_left (e ▸ hw) _) (not_dvd_LL d), fun _ => hy'⟩
    · exact ⟨1, i0_one, fun _ => rfl, fun h => absurd h hw⟩
  choose y hy hy1 hy2 using hloc
  obtain ⟨x, hx⟩ := exists_int_approx (insert Z.p (finite_dvd (LL_ne d)).toFinset) y
    (fun w _ => hy w) fun w => (LL d).factorization w.prime + 1
  refine ⟨x, ?_, dvd_of_vdeep (LL_ne d) ?_⟩
  · have := hx Z.p (Finset.mem_insert_self _ _)
    rw [hy1 _ rfl, vdeep_swap] at this
    have := (vdeep_intCast_iff (v := Z.p) (x - 1) 1).1 (by
      push_cast; exact VDeep.mono this (by simp))
    simpa using this
  · intro w hw'
    have hw := dvd_D0_of_Qm d (prime_prime w) (dvd_Qm_of_LL d (prime_prime w) hw')
    have h1 := VDeep.mono (hx w (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).2 hw')))
      (Int.ofNat_le.2 (Nat.le_succ _))
    have h2 := vdeep_pow_sub (hy w) (i0_int x) h1 2
    rw [hy2 w hw] at h2
    convert h2 using 1; push_cast; ring

/-- The class of `x`. -/
theorem exists_ok {J : ℕ} (hJ : 1 ≤ J) :
    ∃ r : ℤ × ℤ, (fam d).Ok J r ∧ ∀ z, (fam d).Cong r z →
      ∃ m : ℤ, (Z.A J : ℤ) ^ 2 - nm Z.δ z = D0 d * m ∧ MOk d m ∧ ¬ (Z.p.prime : ℤ) ∣ m := by
  obtain ⟨m₀, hm₀⟩ := exists_m0 d
  obtain ⟨x, hx1, k, hk⟩ := exists_base d m₀ J
  have key : ∀ z, (fam d).Cong (x, 0) z →
      ∃ m : ℤ, (Z.A J : ℤ) ^ 2 - nm Z.δ z = D0 d * m ∧ MOk d m ∧ ¬ (Z.p.prime : ℤ) ∣ m := by
    rintro ⟨a, b⟩ ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    change a - x = ((LL d * Z.p.prime : ℕ) : ℤ) * s at hs
    change b - 0 = ((LL d * Z.p.prime : ℕ) : ℤ) * t at ht
    simp only [LL] at hs ht hk
    push_cast at hs ht hk
    have ha : a = x + D0 d * Qm d * Z.p.prime * s := by linear_combination hs
    have hb : b = D0 d * Qm d * Z.p.prime * t := by linear_combination ht
    subst ha hb
    set e : ℤ := k - Z.p.prime * s * (2 * x + D0 d * Qm d * Z.p.prime * s) -
      Z.δ * D0 d * Qm d * Z.p.prime ^ 2 * t ^ 2 with he
    have hm : (Z.A J : ℤ) ^ 2 - nm Z.δ (x + D0 d * Qm d * Z.p.prime * s,
        D0 d * Qm d * Z.p.prime * t) = D0 d * (m₀ + Qm d * e) := by
      simp only [nm, he]; linear_combination hk
    refine ⟨_, hm, hm₀.congr ⟨e, by ring⟩, fun hd => ?_⟩
    have hA : (Z.p.prime : ℤ) ∣ (Z.A J : ℤ) ^ 2 := dvd_pow (Int.natCast_dvd_natCast.2
      (dvd_pow_self _ (by omega))) two_ne_zero
    have h1 : (Z.p.prime : ℤ) ∣ x - 1 + D0 d * Qm d * Z.p.prime * s :=
      dvd_add hx1 ⟨D0 d * Qm d * s, by ring⟩
    have h2 : (Z.p.prime : ℤ) ∣ (Z.A J : ℤ) ^ 2 - nm Z.δ (x + D0 d * Qm d * Z.p.prime * s,
        D0 d * Qm d * Z.p.prime * t) := hm ▸ dvd_mul_of_dvd_right hd _
    have h3 : (Z.p.prime : ℤ) ∣ 1 := by
      have := dvd_sub (dvd_sub (dvd_sub hA h2) (dvd_mul_of_dvd_left h1
        (x + D0 d * Qm d * Z.p.prime * s + 1))) (show (Z.p.prime : ℤ) ∣
          Z.δ * (D0 d * Qm d * Z.p.prime * t) ^ 2 from
          ⟨Z.δ * (D0 d * Qm d * t) ^ 2 * Z.p.prime, by ring⟩)
      convert this using 1; simp only [nm]; ring
    exact (Nat.prime_iff_prime_int.1 (prime_prime Z.p)).not_dvd_one h3
  refine ⟨(x, 0), ⟨hx1, dvd_zero _, dvd_mul_left _ _, fun z hz => ?_⟩, key⟩
  obtain ⟨m, hm, hok, hp⟩ := key z hz
  refine ⟨m, hm, Int.isCoprime_iff_gcd_eq_one.2 (Nat.coprime_of_dvd fun q hq h1 h2 => ?_)⟩
  have h1 : (q : ℤ) ∣ m := Int.ofNat_dvd_left.2 h1
  rcases dvd_E d hq (Int.ofNat_dvd.1 (Int.ofNat_dvd_left.2 h2)) with rfl | h
  · exact hp h1
  · exact hok.not_dvd hq h h1

end

end OrbitLib
