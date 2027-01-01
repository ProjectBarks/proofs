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

public import TernaryKernel.Count.Dens
public import TernaryKernel.Count.Prog

/-!
# The sieve for large bad primes (second half of Proposition 10)
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace PlaneLib.Conic

open Finset Real Sv

/-! ### Weights -/

lemma wt_nonneg (L : ℕ) : 0 ≤ wt L := prod_nonneg fun _ _ => by positivity

lemma one_le_wt (L : ℕ) : 1 ≤ wt L :=
  one_le_prod₀ fun l _ => le_add_of_nonneg_right (by positivity)

/-- `wt m ≤ ∑_{d ∣ m} 1/d`. -/
lemma wt_le_divisors {m : ℕ} (hm : 0 < m) : wt m ≤ rsum m.divisors := by
  have hpr : ∀ S ∈ m.primeFactors.powerset, ∀ l ∈ S, l.Prime := fun S hS l hl =>
    Nat.prime_of_mem_primeFactors (mem_powerset.1 hS hl)
  have e : wt m = ∑ S ∈ m.primeFactors.powerset, 1 / ((∏ l ∈ S, l : ℕ) : ℝ) := by
    rw [wt, prod_one_add]
    refine sum_congr rfl fun S _ => ?_
    push_cast; rw [prod_div_distrib, prod_const_one]
  rw [e, ← sum_image (f := fun d : ℕ => 1 / (d : ℝ)) (g := fun S => ∏ l ∈ S, l)]
  · refine rsum_mono fun d hd => ?_
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hd
    exact Nat.mem_divisors.2 ⟨(prod_dvd_prod_of_subset _ _ _ (mem_powerset.1 hS)).trans
      (Nat.prod_primeFactors_dvd m), hm.ne'⟩
  · intro S hS S' hS' h
    have := congrArg Nat.primeFactors h
    simpa only [Nat.primeFactors_prod (hpr S hS), Nat.primeFactors_prod (hpr S' hS')] using this

lemma rsum_multiples_le {d N : ℕ} (hd : 0 < d) :
    rsum ((Icc 1 N).filter (d ∣ ·)) ≤ 1 / d * rsum (Icc 1 N) := by
  have e : (Icc 1 N).filter (d ∣ ·) = (Icc 1 (N / d)).image (d * ·) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, k, rfl⟩
      exact ⟨k, ⟨Nat.pos_of_mul_pos_left h1, (Nat.le_div_iff_mul_le hd).2 (by rwa [mul_comm])⟩,
        rfl⟩
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hd h1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).1 h2⟩,
        dvd_mul_right _ _⟩
  rw [e, rsum, sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hd h]
  calc _ = 1 / (d : ℝ) * rsum (Icc 1 (N / d)) := by
        rw [rsum, mul_sum]; exact sum_congr rfl fun k _ => by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rsum_mono (Icc_subset_Icc_right (Nat.div_le_self _ _)))
        (by positivity)

lemma sum_inv_sq_Icc_le (N : ℕ) : ∑ d ∈ Icc 1 N, 1 / (d : ℝ) ^ 2 ≤ 2 := by
  have h := sum_inv_sq_le (Icc 2 N) fun n hn => (mem_Icc.1 hn).1
  have hsub : Icc 1 N ⊆ insert 1 (Icc 2 N) := fun n hn => by
    simp only [mem_Icc, mem_insert] at *; omega
  have := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => 1 / (d : ℝ) ^ 2) hsub
    fun _ _ _ => by positivity
  rw [sum_insert (by simp)] at this
  simp only [Nat.cast_one, one_pow, div_one] at this
  linarith

/-- `∑_{m ≤ N} wt m / m ≪ log N`. -/
lemma sum_wt_div_le (N : ℕ) : ∑ m ∈ Icc 1 N, wt m / m ≤ 2 * (1 + log N) := by
  have hH := rsum_nonneg (Icc 1 N)
  calc ∑ m ∈ Icc 1 N, wt m / m
      ≤ ∑ m ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ m then 1 / (d : ℝ) * (1 / m) else 0 := by
        refine sum_le_sum fun m hm => ?_
        obtain ⟨h1, h2⟩ := mem_Icc.1 hm
        have e : (Icc 1 N).filter (· ∣ m) = m.divisors := by
          ext d; simp only [mem_filter, mem_Icc, Nat.mem_divisors]
          exact ⟨fun h => ⟨h.2, by omega⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 h1,
            (Nat.le_of_dvd h1 h.1).trans h2⟩, h.1⟩⟩
        rw [← sum_filter, e, ← sum_mul, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_right (wt_le_divisors h1) (by positivity)
    _ = ∑ d ∈ Icc 1 N, 1 / (d : ℝ) * rsum ((Icc 1 N).filter (d ∣ ·)) := by
        rw [sum_comm]
        exact sum_congr rfl fun d _ => by rw [rsum, mul_sum, sum_filter]
    _ ≤ ∑ d ∈ Icc 1 N, 1 / (d : ℝ) ^ 2 * rsum (Icc 1 N) := by
        refine sum_le_sum fun d hd => ?_
        rw [show 1 / (d : ℝ) ^ 2 * rsum (Icc 1 N) = 1 / d * (1 / d * rsum (Icc 1 N)) by ring]
        exact mul_le_mul_of_nonneg_left (rsum_multiples_le (mem_Icc.1 hd).1) (by positivity)
    _ ≤ 2 * (1 + log N) := by
        rw [← sum_mul]
        exact mul_le_mul (sum_inv_sq_Icc_le N) (rsum_Icc_le N) hH (by norm_num)

/-! ### Densities -/

/-- The density `θ(L) = ρ(L)/L²`. -/
noncomputable def th (D : ℤ) (L : ℕ) (b : ℤ) : ℝ := rho D L b / (L : ℝ) ^ 2

lemma th_nonneg (D : ℤ) (L : ℕ) (b : ℤ) : 0 ≤ th D L b := by unfold th; positivity

lemma th_mul (D b : ℤ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n) :
    th D (m * n) b = th D m b * th D n b := by
  unfold th; rw [rho_mul D b hm hn h]; push_cast; ring

lemma th_congr {D b b' : ℤ} {L : ℕ} (h : (L : ℤ) ∣ b - b') : th D L b = th D L b' := by
  unfold th; rw [rho_congr h]

lemma th_le {D b : ℤ} {L : ℕ} (h : Adm D b L) : th D L b ≤ wt L / L := by
  have : (0 : ℝ) < L := by exact_mod_cast h.1
  unfold th
  rw [div_le_div_iff₀ (by positivity) this]
  nlinarith [rho_le L h]

lemma th_prime_bounds {D b : ℤ} {l : ℕ} (h : Good D b l) :
    1 / (l : ℝ) - 2 / (l : ℝ) ^ 2 ≤ th D l b ∧ th D l b ≤ (1 + 1 / l) / l := by
  obtain ⟨h1, h2⟩ := rho_prime_bounds h
  have hl : (0 : ℝ) < l := by exact_mod_cast h.1.pos
  have h1' : (l : ℝ) ≤ rho D l b + 2 := by exact_mod_cast h1
  have h2' : (rho D l b : ℝ) ≤ l + 1 := by exact_mod_cast h2
  unfold th
  constructor
  · rw [show 1 / (l : ℝ) - 2 / (l : ℝ) ^ 2 = (l - 2) / (l : ℝ) ^ 2 by field_simp]
    gcongr; linarith
  · rw [show (1 + 1 / (l : ℝ)) / l = (l + 1) / (l : ℝ) ^ 2 by field_simp]
    gcongr

/-- Local density of the condition `m l ∣ T - f` given `m ∣ T - f`. -/
noncomputable def gl (D T : ℤ) (m l : ℕ) : ℝ := if l ∣ m then 1 / (l : ℝ) else th D l T

lemma gl_bounds {D T : ℤ} (m : ℕ) {l : ℕ} (h : Good D T l) (h5 : 5 ≤ l) :
    1 / (l : ℝ) - 2 / (l : ℝ) ^ 2 ≤ gl D T m l ∧ 0 ≤ gl D T m l ∧
      gl D T m l ≤ (1 + 1 / l) / l := by
  have hl : (0 : ℝ) < l := by exact_mod_cast h.1.pos
  have : (0 : ℝ) ≤ 1 / l := by positivity
  unfold gl
  split_ifs
  · have : (0 : ℝ) ≤ 2 / (l : ℝ) ^ 2 := by positivity
    exact ⟨by linarith, by positivity, by gcongr; linarith⟩
  · exact ⟨(th_prime_bounds h).1, th_nonneg _ _ _, (th_prime_bounds h).2⟩

lemma th_mul_prime {D T : ℤ} {m l : ℕ} (hm : Adm D T m) (hl : Good D T l) :
    th D (m * l) T = th D m T * gl D T m l := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl.1.pos
  unfold gl
  split_ifs with hd
  · unfold th; rw [rho_mul_of_dvd hm hl.1 hd]; push_cast; field_simp
  · exact th_mul D T hm.1 hl.1.pos (hl.1.coprime_iff_not_dvd.2 hd).symm

lemma Adm.mul {D b : ℤ} {m n : ℕ} (hm : Adm D b m) (hn : Adm D b n) : Adm D b (m * n) :=
  ⟨Nat.mul_pos hm.1 hn.1, fun l hl hd => (hl.dvd_mul.1 hd).elim (hm.2 l hl) (hn.2 l hl)⟩

lemma adm_prod {D b : ℤ} {J : Finset ℕ} (hJ : ∀ l ∈ J, Good D b l) : Adm D b (∏ l ∈ J, l) := by
  refine ⟨prod_pos fun l hl => (hJ l hl).1.pos, fun l hl hd => ?_⟩
  obtain ⟨p, hp, hlp⟩ := (Prime.dvd_finsetProd_iff hl.prime _).1 hd
  rw [(Nat.prime_dvd_prime_iff_eq hl (hJ p hp).1).1 hlp]; exact hJ p hp

lemma th_mul_prod {D T : ℤ} {m : ℕ} (hm : Adm D T m) (J : Finset ℕ)
    (hJ : ∀ l ∈ J, Good D T l) :
    th D (m * ∏ l ∈ J, l) T = th D m T * ∏ l ∈ J, gl D T m l := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert l J hlJ ih =>
    have hJ' : ∀ p ∈ J, Good D T p := fun p hp => hJ p (mem_insert_of_mem hp)
    have hl := hJ l (mem_insert_self _ _)
    have hnd : ¬ l ∣ ∏ p ∈ J, p := fun hd => by
      obtain ⟨p, hp, hlp⟩ := (Prime.dvd_finsetProd_iff hl.1.prime _).1 hd
      exact hlJ ((Nat.prime_dvd_prime_iff_eq hl.1 (hJ' p hp).1).1 hlp ▸ hp)
    have e : gl D T (m * ∏ p ∈ J, p) l = gl D T m l := by simp [gl, hl.1.dvd_mul, hnd]
    rw [prod_insert hlJ, prod_insert hlJ, mul_comm l, ← mul_assoc,
      th_mul_prime (hm.mul (adm_prod hJ')) hl, ih hJ', e]
    ring

/-! ### Fixed data -/

/-- Fixed data for the count: the form `x² + D y²`, the prime `v`, the fixed divisor
`D0 = v ^ c * D1` of `T - (x² + D y²)`, and a modulus `E` divisible by `v`, by the primes
dividing `D`, `D1` and by the primes dividing `T`. -/
structure Cfg where
  D : ℤ
  v : ℕ
  c : ℕ
  D1 : ℕ
  E : ℕ
  hv : v.Prime
  hv2 : v ≠ 2
  hvD : ¬ (v : ℤ) ∣ D
  hc : 1 ≤ c
  hD1 : 0 < D1
  hE : 0 < E
  hvE : v ∣ E
  hDE : ∀ l : ℕ, l.Prime → (l : ℤ) ∣ D → l ∣ E
  hD1E : ∀ l : ℕ, l.Prime → l ∣ D1 → l ∣ E

namespace Cfg
variable (K : Cfg)

def D0 : ℕ := K.v ^ K.c * K.D1

/-- Admissible values of `T`. -/
def OkT (T : ℤ) : Prop := ¬ (K.v : ℤ) ∣ T ∧ ∀ l : ℕ, l.Prime → (l : ℤ) ∣ T → l ∣ K.E

variable {K}

lemma good_of_not_dvd {T : ℤ} (hT : K.OkT T) {l : ℕ} (hl : l.Prime) (h2 : l ≠ 2)
    (hE : ¬ l ∣ K.E) : Good K.D T l :=
  ⟨hl, h2, fun h => hE (K.hDE l hl h), fun h => hE (hT.2 l hl h)⟩

lemma good_spr {T : ℤ} (hT : K.OkT T) {w l : ℕ} (hl : l ∈ spr K.E w) : Good K.D T l := by
  obtain ⟨a, -, b, d⟩ := mem_spr.1 hl
  exact good_of_not_dvd hT a (by omega) d

lemma adm_vpow {T : ℤ} (hT : K.OkT T) (k : ℕ) : Adm K.D T (K.v ^ k) :=
  ⟨pow_pos K.hv.pos _, fun l hl hd => by
    rw [(Nat.prime_dvd_prime_iff_eq hl K.hv).1 (hl.dvd_of_dvd_pow hd)]
    exact ⟨K.hv, K.hv2, K.hvD, hT.1⟩⟩

lemma coprime_vpow {m : ℕ} (hm : ¬ K.v ∣ m) (k : ℕ) : (K.v ^ k).Coprime m :=
  (K.hv.coprime_iff_not_dvd.2 hm).pow_left _

end Cfg

/-! ### One pair `(m, ε)` -/

/-- The condition `T - f ≡ r (mod V)` and `L ∣ T - f`. -/
def Cond (D T : ℤ) (V : ℕ) (r : ℤ) (L : ℕ) (z : ℤ × ℤ) : Prop :=
  (V : ℤ) ∣ T - val D z - r ∧ (L : ℤ) ∣ T - val D z

instance (D T : ℤ) (V : ℕ) (r : ℤ) (L : ℕ) (z : ℤ × ℤ) : Decidable (Cond D T V r L z) := by
  unfold Cond; infer_instance

lemma exists_cond (D T : ℤ) {V L : ℕ} (h : V.Coprime L) (r : ℤ) :
    ∃ b : ℤ, (V : ℤ) ∣ b - (T - r) ∧ (L : ℤ) ∣ b - T ∧
      ∀ z, Cond D T V r L z ↔ ((V * L : ℕ) : ℤ) ∣ val D z - b := by
  obtain ⟨b, h1, h2⟩ := exists_crt h (T - r) T
  refine ⟨b, h1, h2, fun z => ?_⟩
  rw [dvd_mul_cop h, Cond]
  constructor
  · rintro ⟨a, c⟩
    exact ⟨by convert dvd_neg.2 (dvd_add a h1) using 1; ring,
      by convert dvd_neg.2 (dvd_add c h2) using 1; ring⟩
  · rintro ⟨a, c⟩
    exact ⟨by convert dvd_neg.2 (dvd_add a h1) using 1; ring,
      by convert dvd_neg.2 (dvd_add c h2) using 1; ring⟩

/-- The count for `Cond`. -/
lemma card_cond_approx (D T : ℤ) {V L : ℕ} (hV : 0 < V) (hL : 0 < L) (h : V.Coprime L) (r : ℤ)
    (a : ℤ × ℤ) (R : ℕ) :
    |(((box a R).filter (Cond D T V r L)).card : ℝ) - th D V (T - r) * th D L T * (R : ℝ) ^ 2| ≤
      th D V (T - r) * th D L T * ((V * L : ℕ) * (2 * R + (V * L : ℕ))) := by
  obtain ⟨b, h1, h2, h3⟩ := exists_cond D T h r
  have hVL := Nat.mul_pos hV hL
  have hVL' : (0 : ℝ) < (V * L : ℕ) := by exact_mod_cast hVL
  have := card_box_approx D b a R hVL
  simp only [← h3] at this
  rw [← th_congr h1, ← th_congr h2, ← th_mul D b hV hL h]
  unfold th
  generalize ((V * L : ℕ) : ℝ) = X at *
  rw [show (rho D (V * L) b : ℝ) / X ^ 2 * R ^ 2 = rho D (V * L) b * (R / X) ^ 2 by ring,
    show (rho D (V * L) b : ℝ) / X ^ 2 * (X * (2 * R + X)) =
      rho D (V * L) b * (2 * (R / X) + 1) by field_simp]
  exact this

lemma prod_wt_le (E : ℕ) {w : ℕ} (hw : 5 ≤ w) :
    ∏ l ∈ spr E w, (1 + 1 / (l : ℝ)) ≤ exp 100 * (log w / log 5) := by
  have hw' : (5 : ℝ) ≤ w := by exact_mod_cast hw
  have := prod_inv_one_sub_le (r := 1) le_rfl hw' (by norm_num) (spr E w) (fun l => 1 / l)
    (fun l hl => ⟨(mem_spr.1 hl).1, by exact_mod_cast (mem_spr.1 hl).2.2.1,
      by exact_mod_cast (mem_spr.1 hl).2.1.le⟩)
    (fun l _ => ⟨by positivity, by simp⟩)
  rw [pow_one] at this
  refine le_trans (prod_le_prod₀ (fun _ _ => by positivity) fun l hl => ?_) this
  have h5 : (5 : ℝ) ≤ l := by exact_mod_cast (mem_spr.1 hl).2.2.1
  have h1 : 1 / (l : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  rw [← one_div, le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg (1 / (l : ℝ))]

lemma err_arith {t0 t1 W G R L d : ℝ} (hW : t0 * L ≤ W) (ht0 : 0 ≤ t0) (ht1 : 0 ≤ t1)
    (hG : t1 * d ≤ G) (hR : 0 ≤ R) (hL : 0 ≤ L) (hd : 1 ≤ d) :
    t0 * t1 * (L * d * (2 * R + L * d)) ≤ 2 * W * G * (R + L) * d := by
  have hW0 : 0 ≤ W := (mul_nonneg ht0 hL).trans hW
  have hG0 : 0 ≤ G := (mul_nonneg ht1 (by linarith)).trans hG
  calc t0 * t1 * (L * d * (2 * R + L * d)) = t0 * L * (t1 * d) * (2 * R + L * d) := by ring
    _ ≤ W * G * (2 * (R + L) * d) := by gcongr; nlinarith
    _ = _ := by ring

lemma th_vpow_le {K : Cfg} {T r : ℤ} (hT : K.OkT T) (hr : (K.v : ℤ) ∣ r) (k : ℕ) :
    th K.D (K.v ^ k) (T - r) ≤ 2 / (K.v ^ k : ℕ) := by
  have hadm : Adm K.D (T - r) (K.v ^ k) := ⟨pow_pos K.hv.pos _, fun l hl hd => by
    rw [(Nat.prime_dvd_prime_iff_eq hl K.hv).1 (hl.dvd_of_dvd_pow hd)]
    exact ⟨K.hv, K.hv2, K.hvD, fun h => hT.1 (by simpa using dvd_add h hr)⟩⟩
  refine (th_le hadm).trans ?_
  gcongr
  have hsub : (K.v ^ k).primeFactors ⊆ {K.v} := fun l hl => by
    obtain ⟨hp, hd, -⟩ := Nat.mem_primeFactors.1 hl
    exact mem_singleton.2 ((Nat.prime_dvd_prime_iff_eq hp K.hv).1 (hp.dvd_of_dvd_pow hd))
  have hv1 : (1 : ℝ) ≤ K.v := by exact_mod_cast K.hv.one_lt.le
  calc wt (K.v ^ k) ≤ ∏ l ∈ ({K.v} : Finset ℕ), (1 + 1 / (l : ℝ)) :=
        prod_le_prod_of_subset_of_one_le₀ hsub (fun _ _ => by positivity)
          fun _ _ _ => le_add_of_nonneg_right (by positivity)
    _ ≤ 2 := by
        rw [prod_singleton]
        have : 1 / (K.v : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hv1
        linarith

/-- The sieve for one pair `(m, ε)`. -/
lemma pair_le (K : Cfg) : ∃ (κ : ℕ) (C : ℝ), 1 ≤ κ ∧ 0 < C ∧
    ∀ T : ℤ, K.OkT T → ∀ (k m w : ℕ) (r : ℤ) (a : ℤ × ℤ) (R : ℕ), 5 ≤ w → (K.v : ℤ) ∣ r →
    Adm K.D T m → ¬ K.v ∣ m → ∀ F ⊆ box a R,
    (∀ z ∈ F, Cond K.D T (K.v ^ k) r m z ∧ ∀ l ∈ spr K.E w, ¬ ((m * l : ℕ) : ℤ) ∣ T - val K.D z) →
    (F.card : ℝ) ≤ C * ((R : ℝ) ^ 2 / (K.v ^ k : ℕ) / log w) * (wt m / m) +
      C * log w * (R + (K.v ^ k * m : ℕ)) * wt m * (w : ℝ) ^ κ := by
  obtain ⟨κ, C, hκ, hC, hs⟩ := sift_le K.E K.hE
  have hl5 : 0 < log 5 := log_pos (by norm_num)
  set C' : ℝ := 2 * C + 4 * exp 100 / log 5 with hC'
  refine ⟨κ, C', hκ, by positivity, fun T hT k m w r a R hw hr hm hvm F hF hcond => ?_⟩
  set V := K.v ^ k with hVdef
  have hV : 0 < V := pow_pos K.hv.pos _
  have hV' : (0 : ℝ) < V := by exact_mod_cast hV
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm.1
  have hlw : 0 < log w := log_pos (by exact_mod_cast (by omega : 1 < w))
  set t0 := th K.D V (T - r) * th K.D m T with ht0
  have ht00 : 0 ≤ t0 := mul_nonneg (th_nonneg _ _ _) (th_nonneg _ _ _)
  have hwt := wt_nonneg m
  have ht0le : t0 ≤ 2 / V * (wt m / m) :=
    mul_le_mul (th_vpow_le hT hr k) (th_le hm) (th_nonneg _ _ _) (by positivity)
  set G := ∏ l ∈ spr K.E w, (1 + 1 / (l : ℝ)) with hG
  have hG0 : 0 ≤ G := prod_nonneg fun _ _ => by positivity
  set Er : ℝ := 2 * (2 * wt m) * G * (R + (V * m : ℕ)) with hEr
  have hgood : ∀ J ⊆ spr K.E w, ∀ l ∈ J, Good K.D T l := fun J hJ l hl => Cfg.good_spr hT (hJ hl)
  have hcop : ∀ J ⊆ spr K.E w, V.Coprime (m * ∏ l ∈ J, l) := fun J hJ =>
    (Cfg.coprime_vpow hvm k).mul_right
      ((coprime_of_spr (fun l hl hd => hd.trans K.hvE) hJ).symm.pow_left k)
  have key := hs w ((box a R).filter (Cond K.D T V r m)) (t0 * (R : ℝ) ^ 2) Er
    (fun l z => ((m * l : ℕ) : ℤ) ∣ T - val K.D z) (gl K.D T m) hw (by positivity)
    (by positivity) ?_ ?_ F (fun z hz => mem_filter.2 ⟨hF hz, (hcond z hz).1⟩)
    (fun z hz => (hcond z hz).2)
  · refine key.trans (add_le_add ?_ ?_)
    · have hC2 : 2 * C ≤ C' := le_add_of_nonneg_right (by positivity)
      calc C * (t0 * (R : ℝ) ^ 2) / log w ≤ C * (2 / V * (wt m / m) * (R : ℝ) ^ 2) / log w := by
            gcongr
        _ = 2 * C * ((R : ℝ) ^ 2 / V / log w) * (wt m / m) := by ring
        _ ≤ _ := by gcongr
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hGle := prod_wt_le K.E hw
      have hC4 : 4 * exp 100 / log 5 ≤ C' := le_add_of_nonneg_left (by positivity)
      calc Er ≤ 2 * (2 * wt m) * (exp 100 * (log w / log 5)) * (R + (V * m : ℕ)) := by
            rw [hEr]; gcongr
        _ = 4 * exp 100 / log 5 * (log w * (R + (V * m : ℕ)) * wt m) := by ring
        _ ≤ C' * (log w * (R + (V * m : ℕ)) * wt m) := by gcongr
        _ = _ := by ring
  · intro l hl
    have h5 := (mem_spr.1 hl).2.2.1
    have h5' : (5 : ℝ) ≤ l := by exact_mod_cast h5
    obtain ⟨g1, g2, g3⟩ := gl_bounds m (Cfg.good_spr hT hl) h5
    refine ⟨g1, g2, g3.trans ?_⟩
    have : 1 / (l : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    gcongr; linarith
  · intro J hJ
    have hd0 := prod_spr_pos hJ
    have e : (((box a R).filter (Cond K.D T V r m)).filter fun x =>
        ∀ p ∈ J, ((m * p : ℕ) : ℤ) ∣ T - val K.D x) =
        (box a R).filter (Cond K.D T V r (m * ∏ l ∈ J, l)) := by
      rw [filter_filter]
      refine filter_congr fun z _ => ?_
      have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.1.ne'
      unfold Cond
      simp only [Nat.cast_mul]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, ?_⟩
        obtain ⟨x, hx⟩ := h2
        rw [hx] at h3 ⊢
        simp only [mul_dvd_mul_iff_left hm0] at h3 ⊢
        exact (prod_dvd_iff fun l hl => (hgood J hJ l hl).1).2 h3
      · rintro ⟨h1, h3⟩
        refine ⟨⟨h1, (dvd_mul_right _ _).trans h3⟩, fun p hp => ?_⟩
        exact (mul_dvd_mul_left _ (Int.natCast_dvd_natCast.2 (dvd_prod_of_mem _ hp))).trans h3
    rw [e]
    have := card_cond_approx K.D T hV (Nat.mul_pos hm.1 hd0) (hcop J hJ) r a R
    rw [th_mul_prod hm J (hgood J hJ)] at this
    rw [show t0 * (R : ℝ) ^ 2 * ∏ p ∈ J, gl K.D T m p =
      th K.D V (T - r) * (th K.D m T * ∏ l ∈ J, gl K.D T m l) * (R : ℝ) ^ 2 by rw [ht0]; ring]
    refine this.trans ?_
    set t1 := ∏ l ∈ J, gl K.D T m l
    have hgb : ∀ l ∈ J, _ := fun l hl => gl_bounds m (hgood J hJ l hl) (mem_spr.1 (hJ hl)).2.2.1
    have ht1 : 0 ≤ t1 := prod_nonneg fun l hl => (hgb l hl).2.1
    have hGd : t1 * ∏ p ∈ J, (p : ℝ) ≤ G := by
      rw [← prod_mul_distrib]
      refine (prod_le_prod₀ (fun l hl => mul_nonneg (hgb l hl).2.1 (by positivity))
        fun l hl => ?_).trans (prod_le_prod_of_subset_of_one_le₀ hJ (fun _ _ => by positivity)
          fun _ _ _ => le_add_of_nonneg_right (by positivity))
      have : (0 : ℝ) < l := by exact_mod_cast (hgood J hJ l hl).1.pos
      exact (le_div_iff₀ this).1 (hgb l hl).2.2
    have hW : t0 * (V * m : ℕ) ≤ 2 * wt m := by
      calc _ ≤ 2 / V * (wt m / m) * (V * m : ℕ) := by gcongr
        _ = _ := by push_cast; field_simp
    have := err_arith hW ht00 ht1 hGd (Nat.cast_nonneg R) (Nat.cast_nonneg _)
      (one_le_prod_spr hJ)
    refine le_trans (le_of_eq ?_) this
    rw [ht0]; push_cast; ring

end PlaneLib.Conic
