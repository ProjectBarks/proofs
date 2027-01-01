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

public import TernaryKernel.Orbits.Frm
public import TernaryKernel.Orbits.Wit

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open TernaryKernel WithZero
open scoped Matrix

namespace OrbitLib

open CoreLib

noncomputable section

/-! # The fixed parameters and the family -/

variable {Z : Setup}

/-- `4 · bad · mfix`. -/
def F0 (d : Datum Z) : ℕ := 4 * Z.bad * d.mfix

/-- Its part prime to `p`. -/
def F1 (d : Datum Z) : ℕ := F0 d / Z.p.prime ^ (F0 d).factorization Z.p.prime

/-- The scale. -/
def Lam (d : Datum Z) : ℕ := d.v.prime ^ d.k0 * F1 d

/-- The `p`-part of `b₁`. -/
def bp (Z : Setup) : ℕ := Z.p.prime ^ Z.b₁.factorization Z.p.prime

/-- The part of `b₁` prime to `p`. -/
def bq (Z : Setup) : ℕ := Z.b₁ / bp Z

theorem bq_mul_bp (Z : Setup) : bq Z * bp Z = Z.b₁ := Nat.div_mul_cancel (Nat.ordProj_dvd _ _)

theorem bp_ne (Z : Setup) : bp Z ≠ 0 := pow_ne_zero _ (prime_prime _).ne_zero
theorem bq_ne (Z : Setup) : bq Z ≠ 0 := (Nat.ordCompl_pos _ Z.pos.2.1.ne').ne'

/-- `D₀`. -/
def D0 (d : Datum Z) : ℕ := Lam d ^ 2 * bq Z

/-- `nrd z`. -/
def NN (Z : Setup) (M : ℕ) : ℕ := bp Z * M

/-- The modulus for `M`. -/
def Qm (d : Datum Z) : ℕ := F1 d * d.v.prime

/-- `σ = Λ / (A · bp)`. -/
def sig (d : Datum Z) (J : ℕ) : ℚ := (Lam d : ℚ) / ((Z.A J : ℚ) * bp Z)

variable (d : Datum Z)

theorem F0_ne : F0 d ≠ 0 := by
  have := bad_pos Z; have := d.mfix_pos; unfold F0; positivity

theorem F1_ne : F1 d ≠ 0 := (Nat.ordCompl_pos _ (F0_ne d)).ne'

theorem Lam_ne : Lam d ≠ 0 := mul_ne_zero (pow_ne_zero _ (prime_prime _).ne_zero) (F1_ne d)
theorem D0_ne : D0 d ≠ 0 := mul_ne_zero (pow_ne_zero _ (Lam_ne d)) (bq_ne Z)
theorem Qm_ne : Qm d ≠ 0 := mul_ne_zero (F1_ne d) (prime_prime _).ne_zero

theorem not_dvd_F1 : ¬ Z.p.prime ∣ F1 d := Nat.not_dvd_ordCompl (prime_prime _) (F0_ne d)

theorem v_not_dvd_F1 : ¬ d.v.prime ∣ F1 d := fun h => by
  have h := h.trans (Nat.ordCompl_dvd (F0 d) Z.p.prime)
  rcases (prime_prime d.v).dvd_mul.1 h with h | h
  · rcases (prime_prime d.v).dvd_mul.1 h with h | h
    · exact (good_facts d.adm.1).1 ((Nat.prime_dvd_prime_iff_eq (prime_prime _) Nat.prime_two).1
        ((prime_prime d.v).dvd_of_dvd_pow (show d.v.prime ∣ 2 ^ 2 from h)))
    · exact d.adm.1.2 h
  · exact d.coprime h

theorem not_dvd_Qm : ¬ Z.p.prime ∣ Qm d := fun h =>
  ((prime_prime _).dvd_mul.1 h).elim (not_dvd_F1 d) (not_dvd_prime d.adm.1.1.symm)

theorem dvd_Qm_of_Lam {q : ℕ} (hq : q.Prime) (h : q ∣ Lam d) : q ∣ Qm d := by
  rcases hq.dvd_mul.1 h with h | h
  · exact dvd_mul_of_dvd_right (hq.dvd_of_dvd_pow h) _
  · exact dvd_mul_of_dvd_left h _

theorem fact_F1 {w : Place} (hw : w ≠ Z.p) :
    (F1 d).factorization w.prime = (F0 d).factorization w.prime := by
  rw [F1, Nat.factorization_ordCompl, Finsupp.erase_ne (prime_ne_of_ne hw)]

theorem fact_le {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) (q : ℕ) :
    a.factorization q ≤ b.factorization q :=
  (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hb h) hb).2 h q

theorem dvd_F1_of_F0 {w : Place} (hw : w ≠ Z.p) (h : w.prime ∣ F0 d) : w.prime ∣ F1 d := by
  apply Nat.dvd_of_factorization_pos
  rw [fact_F1 d hw]
  exact ((prime_prime w).factorization_pos_of_dvd (F0_ne d) h).ne'

theorem good_of_not_dvd {w : Place} (hw : w ≠ Z.p) (h : ¬ w.prime ∣ Qm d) : Z.GoodPl w :=
  ⟨hw, fun hb => h (dvd_mul_of_dvd_left (dvd_F1_of_F0 d hw
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _)) _)⟩

theorem A_ne (J : ℕ) : Z.A J ≠ 0 := pow_ne_zero _ (prime_prime _).ne_zero

theorem u0_A {w : Place} (hw : w ≠ Z.p) (J : ℕ) : U0 (Z.A J : Kv w) := by
  rw [Setup.A, Nat.cast_pow]; exact U0.pow (valued_other hw) J

theorem u0_bp {w : Place} (hw : w ≠ Z.p) : U0 (bp Z : Kv w) := by
  rw [bp, Nat.cast_pow]; exact U0.pow (valued_other hw) _

theorem sig_cast (J : ℕ) (w : Place) :
    algebraMap ℚ (Kv w) (sig d J) = (Lam d : Kv w) / ((Z.A J : Kv w) * bp Z) := by
  simp [sig]

theorem valued_sig' {w : Place} (hw : w ≠ Z.p) (J : ℕ) :
    Valued.v (algebraMap ℚ (Kv w) (sig d J)) = exp (-((Lam d).factorization w.prime : ℤ)) := by
  rw [sig_cast, map_div₀, ((u0_A hw J).mul (u0_bp hw) :), div_one, valued_natCast (Lam_ne d)]

theorem i0_sig {w : Place} (hw : w ≠ Z.p) (J : ℕ) : I0 (algebraMap ℚ (Kv w) (sig d J)) :=
  VDeep.mono (vdeep_of_valued (valued_sig' d hw J)) (Int.natCast_nonneg _)

theorem vdeep_sig_mfix {w : Place} (hw : w ≠ Z.p) (J : ℕ) :
    VDeep w (d.mfix.factorization w.prime) (algebraMap ℚ (Kv w) (sig d J)) := by
  refine VDeep.mono (vdeep_of_valued (valued_sig' d hw J)) (Int.ofNat_le.2 ?_)
  refine (fact_le (F0_ne d) (dvd_mul_left _ _) _).trans ?_
  rw [← fact_F1 d hw]
  exact fact_le (Lam_ne d) (dvd_mul_left _ _) _

theorem valued_sig (J : ℕ) : Valued.v (algebraMap ℚ (Kv d.v) (sig d J)) = exp (-(d.k0 : ℤ)) := by
  rw [sig_cast, map_div₀, ((u0_A d.adm.1.1 J).mul (u0_bp d.adm.1.1) :), Lam, Nat.cast_mul,
    Nat.cast_pow, map_mul, valued_natCast_of_not_dvd (v_not_dvd_F1 d), ← zpow_natCast,
    valued_pow_prime]
  simp

theorem u0_sig {w : Place} (hw : w ≠ Z.p) (h : ¬ w.prime ∣ Qm d) (J : ℕ) :
    U0 (algebraMap ℚ (Kv w) (sig d J)) := by
  rw [sig_cast]
  exact (u0_nat fun h' => h (dvd_Qm_of_Lam d (prime_prime w) h')).div ((u0_A hw J).mul (u0_bp hw))

theorem sig_ne (J : ℕ) : sig d J ≠ 0 := by
  have := Lam_ne d; have := A_ne (Z := Z) J; have := bp_ne Z
  unfold sig; positivity

theorem sig_sq (J M : ℕ) :
    sig d J ^ 2 * Z.b₁ * (NN Z M : ℚ) = (D0 d * M : ℕ) / (Z.A J : ℚ) ^ 2 := by
  have : (Z.A J : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (A_ne J)
  have : (bp Z : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (bp_ne Z)
  have e : (Z.b₁ : ℚ) = bq Z * bp Z := by exact_mod_cast (bq_mul_bp Z).symm
  unfold sig D0 NN; push_cast; rw [e]; field_simp

theorem dvd_Qm_of_D0 {q : ℕ} (hq : q.Prime) (h : q ∣ D0 d) : q ∣ Qm d := by
  rcases hq.dvd_mul.1 h with h | h
  · exact dvd_Qm_of_Lam d hq (hq.dvd_of_dvd_pow h)
  · by_cases hp : q = Z.p.prime
    · subst hp; exact absurd h (Nat.not_dvd_ordCompl hq Z.pos.2.1.ne')
    · have hw : placeOf q hq ≠ Z.p := fun e => hp (by rw [← e, prime_placeOf])
      have hb : q ∣ Z.bad := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (h.trans (Dvd.intro _ (bq_mul_bp Z))) _) _
      have h3 : (placeOf q hq).prime ∣ F0 d := by
        rw [prime_placeOf]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _
      have := dvd_F1_of_F0 d hw h3
      rw [prime_placeOf] at this
      exact dvd_mul_of_dvd_left this _

/-! ## The class of `M` -/

/-- Square roots of elements close to `1`. -/
theorem exists_sqrt_near' {w : Place} {c : Kv w} (h : VDeep w 1 (c - 1))
    (h3 : w.prime = 2 → VDeep w 3 (c - 1)) : ∃ s : Kv w, s * s = c := by
  by_cases h2 : w.prime = 2
  · exact exists_sqrt8 (h3 h2)
  · obtain ⟨s, hs, -⟩ := exists_sqrt1 (valued_two h2) h; exact ⟨s, hs⟩

/-- The conditions on `M`. -/
structure MOk (M : ℤ) : Prop where
  fix : (F1 d : ℤ) ∣ bp Z * M - 1
  atv : (d.v.prime : ℤ) ∣ Z.b₁ * (bp Z * M) + 1

theorem exists_m0 : ∃ m₀ : ℤ, MOk d m₀ := by
  have c1 : IsCoprime (bp Z : ℤ) (F1 d) := Nat.isCoprime_iff_coprime.2
    (Nat.Coprime.pow_left _ ((prime_prime _).coprime_iff_not_dvd.2 (not_dvd_F1 d)))
  have c2 : IsCoprime ((Z.b₁ * bp Z : ℕ) : ℤ) d.v.prime := Nat.isCoprime_iff_coprime.2
    (Nat.Coprime.mul_left ((prime_prime _).coprime_iff_not_dvd.2 (good_facts d.adm.1).2.2.1).symm
      (Nat.Coprime.pow_left _ ((prime_prime _).coprime_iff_not_dvd.2
        (not_dvd_prime d.adm.1.1.symm))))
  have c3 : IsCoprime (F1 d : ℤ) d.v.prime := Nat.isCoprime_iff_coprime.2
    ((prime_prime _).coprime_iff_not_dvd.2 (v_not_dvd_F1 d)).symm
  obtain ⟨x, y, hxy⟩ := c1
  obtain ⟨x', y', hxy'⟩ := c2
  obtain ⟨s, t, hst⟩ := c3
  push_cast at hxy'
  refine ⟨x * (t * d.v.prime) - x' * (s * F1 d), ⟨-y + (s * (-x' * bp Z - x * bp Z)), ?_⟩,
    ⟨y' + t * (Z.b₁ * bp Z * (x + x')), ?_⟩⟩
  · linear_combination hxy + (x * bp Z) * hst
  · linear_combination (-1 : ℤ) * hxy' - (x' * (Z.b₁ * bp Z)) * hst

variable {d}

theorem MOk.congr {m m' : ℤ} (h : MOk d m) (hc : (Qm d : ℤ) ∣ m' - m) : MOk d m' := by
  rw [Qm, Nat.cast_mul] at hc
  constructor
  · have := dvd_add (dvd_mul_of_dvd_right (dvd_of_mul_right_dvd hc) (bp Z : ℤ)) h.fix
    convert this using 1; ring
  · have := dvd_add (dvd_mul_of_dvd_right (dvd_of_mul_left_dvd hc) ((Z.b₁ : ℤ) * bp Z)) h.atv
    convert this using 1; ring

theorem MOk.not_dvd {m : ℤ} (h : MOk d m) {q : ℕ} (hq : q.Prime) (hd : q ∣ Qm d) :
    ¬ (q : ℤ) ∣ m := fun hm => by
  have one : ∀ a : ℤ, (q : ℤ) ∣ a * m - 1 → False := fun a ha => by
    have := (dvd_sub_right (dvd_mul_of_dvd_right hm a)).1 ha
    exact hq.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  rcases hq.dvd_mul.1 hd with hd | hd
  · exact one _ ((Int.natCast_dvd_natCast.2 hd).trans h.fix)
  · refine one (-(Z.b₁ * bp Z)) ?_
    have := (dvd_neg).2 ((Int.natCast_dvd_natCast.2 hd).trans h.atv)
    convert this using 1; ring

theorem vdeep_of_dvd {w : Place} {n : ℕ} (hn : n ≠ 0) {z : ℤ} (h : (n : ℤ) ∣ z) :
    VDeep w (n.factorization w.prime) (z : Kv w) :=
  have h' : ((w.prime ^ n.factorization w.prime : ℕ) : ℤ) ∣ n :=
    Int.natCast_dvd_natCast.2 (Nat.ordProj_dvd n w.prime)
  (vdeep_intCast_iff _ _).2 ((by rwa [Nat.cast_pow] at h' : (w.prime : ℤ) ^ _ ∣ n).trans h)

theorem vdeep1_of_dvd {w : Place} {z : ℤ} (h : (w.prime : ℤ) ∣ z) : VDeep w 1 (z : Kv w) := by
  simpa using (vdeep_intCast_iff (v := w) z 1).2 (by simpa using h)

/-- At a prime dividing `F1`, `nrd z` is a unit square. -/
theorem MOk.sqrt_fix {M : ℕ} (h : MOk d M) {w : Place} (hw : w ≠ Z.p) (hd : w.prime ∣ F1 d) :
    U0 (NN Z M : Kv w) ∧ ∃ s : Kv w, s * s = NN Z M := by
  have h1 := vdeep_of_dvd (w := w) (F1_ne d) h.fix
  push_cast at h1
  rw [fact_F1 d hw] at h1
  have hpos : (1 : ℤ) ≤ (F0 d).factorization w.prime := by
    exact_mod_cast (prime_prime w).factorization_pos_of_dvd (F0_ne d)
      (hd.trans (Nat.ordCompl_dvd _ _))
  rw [NN, Nat.cast_mul]
  refine ⟨u0_of_near u0_one (VDeep.mono h1 hpos), exists_sqrt_near' (VDeep.mono h1 hpos)
    fun h2 => VDeep.mono h1 ?_⟩
  have : 3 ≤ (F0 d).factorization w.prime := by
    rw [← (prime_prime w).pow_dvd_iff_le_factorization (F0_ne d), h2]
    exact ⟨Z.δ * Z.b₁ * Z.b₂ * d.mfix, by unfold F0 Setup.bad; ring⟩
  exact_mod_cast this

/-- At `v`, `-b₁ nrd z` is a square. -/
theorem MOk.sqrt_v {M : ℕ} (h : MOk d M) :
    ∃ r₀ : Kv d.v, r₀ * r₀ = -((Z.b₁ : Kv d.v) * NN Z M) := by
  have h1 := VDeep.neg (vdeep1_of_dvd h.atv)
  obtain ⟨s, hs, -⟩ := exists_sqrt1 (valued_two (good_facts d.adm.1).1)
    (c := -((Z.b₁ : Kv d.v) * NN Z M)) (by convert h1 using 1; simp [NN]; ring)
  exact ⟨s, hs⟩

end

end OrbitLib
