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

public import TernaryKernel.Orbits.Appr
public import TernaryKernel.Witness.Expo
public import TernaryKernel.Witness.SUnit

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open TernaryKernel WithZero
open scoped Matrix

namespace OrbitLib

open CoreLib

noncomputable section

/-! # The `S`-unit `d₀` and its powers -/

section Loc

variable {v : Place} {δ : ℕ}

/-- `ℤ[√-δ]` inside `K_v`. -/
abbrev zi (v : Place) (δ : ℕ) : QA ℤ δ →+* QA (Kv v) δ := mapQ (Int.castRingHom (Kv v))

theorem qdp_zi (x : QA ℤ δ) : QDp 0 (zi v δ x) := ⟨i0_int _, i0_int _⟩

theorem qdp_zi_of_dvd {x : QA ℤ δ} {n : ℕ} (h : (v.prime : QA ℤ δ) ^ n ∣ x) :
    QDp n (zi v δ x) := by
  obtain ⟨y, rfl⟩ := h
  have hp : VDeep v n ((v.prime : Kv v) ^ n) := by simpa using (vdeep_natCast_iff _ n).2 dvd_rfl
  rw [map_mul, map_pow, map_natCast, ← sc_natCast, ← sc_pow]
  exact (by simpa using QDp.mul (x := sc ((v.prime : Kv v) ^ n)) ⟨hp, vdeep_zero _⟩ (qdp_zi y))

theorem qdp_pow_sub {n : ℤ} {x y : QA (Kv v) δ} (hx : QDp 0 x) (hy : QDp 0 y)
    (h : QDp n (x - y)) (e : ℕ) : QDp n (x ^ e - y ^ e) := by
  induction e with
  | zero => simpa using qdp_zero n
  | succ e ih =>
    rw [show x ^ (e + 1) - y ^ (e + 1) = (x ^ e - y ^ e) * x + y ^ e * (x - y) by ring]
    exact QDp.add (by simpa using ih.mul hx) (by simpa using (hy.pow e).mul h)

theorem vdeep_pow_sub {n : ℤ} {x y : Kv v} (hx : I0 x) (hy : I0 y)
    (h : VDeep v n (x - y)) (e : ℕ) : VDeep v n (x ^ e - y ^ e) := by
  induction e with
  | zero => simpa using vdeep_zero n
  | succ e ih =>
    rw [show x ^ (e + 1) - y ^ (e + 1) = (x ^ e - y ^ e) * x + y ^ e * (x - y) by ring]
    exact VDeep.add (VDeep.mul0' ih hx) (VDeep.mul0 (hy.pow e) h)

theorem qdp_pow_sub_one {n : ℤ} {x : QA (Kv v) δ} (hx : QDp 0 x) (h : QDp n (x - 1)) (e : ℕ) :
    QDp n (x ^ e - 1) := by simpa using qdp_pow_sub hx qdp_one h e

theorem vdeep_pow_sub_one {n : ℤ} {x : Kv v} (hx : I0 x) (h : VDeep v n (x - 1)) (e : ℕ) :
    VDeep v n (x ^ e - 1) := by simpa using vdeep_pow_sub hx i0_one h e

/-- `x ^ expo M ≡ 1` modulo the `q`-part of `M`. -/
theorem qdp_expo {M : ℕ} (hM : M ≠ 0) (hq : v.prime ∣ M) (h2 : v.prime ≠ 2)
    (hδ : ¬ v.prime ∣ δ) {x : QA (Kv v) δ} (hx : QDp 0 x) (hn : nq x = 1) :
    QDp (M.factorization v.prime) (x ^ expo M - 1) := by
  set e := M.factorization v.prime with he
  have hmem : v.prime ∈ M.primeFactors := Nat.mem_primeFactors.2 ⟨prime_prime v, hq, hM⟩
  have he1 : 1 ≤ e := (prime_prime v).factorization_pos_of_dvd hM hq
  obtain ⟨X, hX⟩ := exists_int_near hx.1 e
  obtain ⟨Y, hY⟩ := exists_int_near hx.2 e
  let u : QA ℤ δ := ⟨X, Y⟩
  have hu : QDp e (x - zi v δ u) := ⟨hX, hY⟩
  have hnu : (v.prime : ℤ) ∣ nq u - 1 := by
    have h1 : VDeep v e (nq x - nq (zi v δ u)) := by
      have hX' : VDeep v e (x.re - X) := hX
      have hY' : VDeep v e (x.im - Y) := hY
      change VDeep v e (x.re ^ 2 + δ * x.im ^ 2 - ((X : Kv v) ^ 2 + δ * (Y : Kv v) ^ 2))
      convert VDeep.add (vdeep_pow_sub hx.1 (i0_int X) hX' 2)
        (VDeep.mul0 (i0_nat δ) (vdeep_pow_sub hx.2 (i0_int Y) hY' 2)) using 1
      ring
    rw [hn] at h1
    have h3 : VDeep v (1 : ℕ) ((nq u - 1 : ℤ) : Kv v) := by
      have := VDeep.mono (VDeep.neg h1) (Int.ofNat_le.2 he1)
      convert this using 1
      simp [nq]
    simpa using (vdeep_intCast_iff _ 1).1 h3
  have hdvd : ∀ z : ℤ, (v.prime : ℤ) ∣ z → (v.prime : QA ℤ δ) ∣ (z : QA ℤ δ) := fun z h => by
    simpa using map_dvd (Int.castRingHom (QA ℤ δ)) h
  let ω : QA ℤ δ := ⟨0, 1⟩
  have ic : ∀ z : ℤ, (z : QA ℤ δ) = sc z := fun z => by ext <;> simp
  have two : (2 : QA ℤ δ) = sc 2 := rfl
  have hω : ω ^ 2 = ((-(δ : ℤ) : ℤ) : QA ℤ δ) := by rw [ic]; ext <;> simp [ω, sq]
  have hux : 2 * u = ((2 * X : ℤ) : QA ℤ δ) + ((2 * Y : ℤ) : QA ℤ δ) * ω := by
    rw [ic, ic, two]; ext <;> simp [u, ω]
  have hut : u * (((2 * X : ℤ) : QA ℤ δ) - u) = ((nq u : ℤ) : QA ℤ δ) := by
    rw [ic, ic]; ext <;> simp [u, nq] <;> ring
  have h1 := dvd_pow_sq_sub_one (prime_prime v) h2 (x := u) (ω := ω) (t := 2 * X) (b := 2 * Y)
    (D := -(δ : ℤ)) (by rwa [dvd_neg, Int.natCast_dvd_natCast]) (by rw [hω, sub_self]; exact dvd_zero _)
    (by rw [hux, sub_self]; exact dvd_zero _)
    (by rw [hut]; simpa using hdvd _ hnu)
  have h3 := dvd_sub_pow_of_dvd_sub h1 (e - 1)
  rw [Nat.sub_add_cancel he1, one_pow, ← pow_mul] at h3
  have h4 := qdp_zi_of_dvd (dvd_pow_sub_one_of_dvd h3 (localExpo_dvd_expo hmem))
  rw [map_sub, map_pow, map_one] at h4
  simpa using (qdp_pow_sub hx (qdp_zi u) hu (expo M)).add h4

/-- Lifting the exponent at `v`. -/
theorem depth_pow (h2 : v.prime ≠ 2) {i j N : ℕ} (hi : 1 ≤ i) {a : Kv v} (ha0 : I0 a)
    (ha : VDeep v i (a - 1)) (ha' : ¬ VDeep v (i + 1 : ℕ) (a - 1)) (hN : ¬ v.prime ^ j ∣ N) :
    VDeep v i (a ^ N - 1) ∧ ¬ VDeep v (i + j : ℕ) (a ^ N - 1) := by
  refine ⟨vdeep_pow_sub_one ha0 ha N, fun h => ?_⟩
  obtain ⟨A, hA⟩ := exists_int_near ha0 (i + j + 1)
  have key : ∀ (n : ℕ) (x y : Kv v), n ≤ i + j + 1 → VDeep v (i + j + 1 : ℕ) (x - y) →
      (VDeep v n x ↔ VDeep v n y) := fun n x y hn hxy => by
    have := VDeep.mono hxy (Int.ofNat_le.2 hn)
    exact ⟨fun h => by simpa using VDeep.sub h this, fun h => by simpa using VDeep.add this h⟩
  have hA' : VDeep v (i + j + 1 : ℕ) (a - 1 - ((A - 1 : ℤ) : Kv v)) := by
    convert hA using 1; push_cast; ring
  have hj : j ≠ 0 := by rintro rfl; exact hN (by simp)
  have := depth_pow_sub_one (R := ℤ) (prime_prime v) h2
    (Nat.prime_iff_prime_int.1 (prime_prime v)) hi
    ((vdeep_intCast_iff _ _).1 ((key i _ _ (by omega) hA').1 ha))
    (fun h => ha' ((key (i + 1) _ _ (by omega) hA').2 ((vdeep_intCast_iff _ _).2 h))) hN
  apply this.2
  rw [← vdeep_intCast_iff (v := v)]
  refine (key (i + j) _ _ (by omega) ?_).1 h
  convert vdeep_pow_sub ha0 (i0_int A) hA N using 1; push_cast; ring

theorem exists_depth {x : Kv v} (hx : x ≠ 0) (h : VDeep v (1 : ℕ) x) :
    ∃ i : ℕ, 1 ≤ i ∧ VDeep v i x ∧ ¬ VDeep v (i + 1 : ℕ) x := by
  classical
  have hex : ∃ n : ℕ, ¬ VDeep v n x := by
    by_contra! h'; exact hx (eq_zero_of_forall_vdeep h')
  have hs := Nat.find_spec hex
  have hle : 1 < Nat.find hex := by
    by_contra! hc; exact hs (VDeep.mono h (Int.ofNat_le.2 hc))
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hi] at hs hle
  exact ⟨i, by omega, not_not.1 (Nat.find_min hex (by omega)), hs⟩

/-- Some power of a unit is `≡ 1` mod `q^n`. -/
theorem exists_pow_near {x : QA (Kv v) δ} (hx : QDp 0 x) (hn : nq x = 1) (n : ℕ) :
    ∃ N, 0 < N ∧ QDp n (x ^ N - 1) := by
  have : NeZero (v.prime ^ n) := ⟨pow_ne_zero _ (prime_prime v).ne_zero⟩
  obtain ⟨f, hf⟩ := exists_label (v := v) n
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite
    fun k : ℕ => (f (x ^ k).re, f (x ^ k).im)
  have key : ∀ a b : ℕ, a < b → (f (x ^ b).re, f (x ^ b).im) = (f (x ^ a).re, f (x ^ a).im) →
      ∃ N, 0 < N ∧ QDp n (x ^ N - 1) := fun a b hlt he => by
    simp only [Prod.mk.injEq] at he
    have hd : QDp n (x ^ b - x ^ a) :=
      ⟨hf _ _ (hx.pow b).1 (hx.pow a).1 he.1, hf _ _ (hx.pow b).2 (hx.pow a).2 he.2⟩
    refine ⟨b - a, by omega, ?_⟩
    have hinv : cjQ x ^ a * x ^ a = 1 := by rw [← mul_pow, mul_comm, mul_cj, hn, sc_one, one_pow]
    have : x ^ (b - a) - 1 = cjQ x ^ a * (x ^ b - x ^ a) := by
      rw [mul_sub, hinv, show x ^ b = x ^ a * x ^ (b - a) by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le], ← mul_assoc, hinv, one_mul]
    rw [this]; simpa using (hx.cj.pow a).mul hd
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b h he.symm
  · exact key b a h he

/-- `ℤ_v` as a `PRing`. -/
def pring (v : Place) : PRing (Kv v) v.prime where
  O := (v.adicCompletionIntegers ℚ).toSubring
  prime := prime_prime v
  dvd n z := by
    rintro ⟨t, ht, e⟩
    rw [← vdeep_intCast_iff (v := v), e]
    simpa using (vdeep_pow_mul (m := n) (n := 0)).2 (mem_Zv.1 ht)
  approx n t ht := by
    obtain ⟨r, hr⟩ := exists_int_near (mem_Zv.1 ht) n
    have hp : (v.prime : Kv v) ^ n ≠ 0 := pow_ne_zero _ prime_ne_zero'
    refine ⟨r, (t - r) / (v.prime : Kv v) ^ n, mem_Zv.2 ?_, ?_⟩
    · have := (vdeep_pow_mul (v := v) (m := n) (n := 0) (x := (t - r) / (v.prime : Kv v) ^ n)).1
      rw [mul_div_cancel₀ _ hp] at this
      exact this (by simpa using hr)
    · rw [mul_div_cancel₀ _ hp]; ring

end Loc

variable {Z : Setup}

/-- Integral outside `p`. -/
def GI (Z : Setup) (x : Z.K) : Prop := ∀ w : Place, w ≠ Z.p → QDp 0 (kl w x)

/-- Divisible by `L` outside `p`. -/
def GD (Z : Setup) (L : ℕ) (x : Z.K) : Prop :=
  ∀ w : Place, w ≠ Z.p → QDp (L.factorization w.prime) (kl w x)

theorem GI.pow {x : Z.K} (h : GI Z x) (n : ℕ) : GI Z (x ^ n) := fun w hw => by
  rw [map_pow]; exact (h w hw).pow n

theorem GD.pow {L : ℕ} {x : Z.K} (hx : GI Z x) (h : GD Z L (x - 1)) (n : ℕ) :
    GD Z L (x ^ n - 1) := fun w hw => by
  have := h w hw
  rw [map_sub, map_one] at this
  rw [map_sub, map_pow, map_one]; exact qdp_pow_sub_one (hx w hw) this n

@[simp] theorem nq_pow {R : Type} [CommRing R] {δ : ℕ} (x : QA R δ) (n : ℕ) :
    nq (x ^ n) = nq x ^ n := by
  induction n with
  | zero => simp [nq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  | succ n ih => rw [pow_succ, nq_mul, ih, pow_succ]

theorem exists_pow_gd {x : Z.K} (hx : GI Z x) (hn : nq x = 1) {L : ℕ} (hL : L ≠ 0) :
    ∃ N, 0 < N ∧ GD Z L (x ^ N - 1) := by
  classical
  let T := (finite_dvd hL).toFinset.erase Z.p
  have hT : ∀ w ∈ T, w ≠ Z.p := fun w hw => (Finset.mem_erase.1 hw).1
  have : ∀ w : Place, ∃ N, 0 < N ∧ (w ≠ Z.p → QDp (L.factorization w.prime) (kl w x ^ N - 1)) :=
    fun w => by
      by_cases hw : w = Z.p
      · exact ⟨1, one_pos, fun h => absurd hw h⟩
      · obtain ⟨N, hN, h⟩ := exists_pow_near (hx w hw) (by rw [nq_mapQ, hn, map_one])
          (L.factorization w.prime)
        exact ⟨N, hN, fun _ => h⟩
  choose N hN h using this
  refine ⟨∏ w ∈ T, N w, Finset.prod_pos fun w _ => hN w, fun w hw => ?_⟩
  rw [map_sub, map_pow, map_one]
  by_cases hd : w.prime ∣ L
  · obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem N
      (show w ∈ T from Finset.mem_erase.2 ⟨hw, (Set.Finite.mem_toFinset _).2 hd⟩)
    rw [he, pow_mul]
    exact qdp_pow_sub_one ((hx w hw).pow _) (h w hw) e
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact ((hx w hw).pow _).sub qdp_one

/-- A norm-one `S`-unit of infinite order. -/
theorem exists_d0 (Z : Setup) :
    ∃ d : Z.K, nq d = 1 ∧ GI Z d ∧ ∀ e : ℕ, 0 < e → d ^ e ≠ 1 := by
  obtain ⟨r, hr⟩ := Z.splits
  have hr2 : r ^ 2 = -(Z.δ : Kv Z.p) := by rw [sq, hr]
  have hri : I0 r := by
    by_contra hc
    have h1 : 1 < Valued.v r := not_le.1 (mt vdeep_zero_iff.2 hc)
    have h2 : I0 (r * r) := hr ▸ (i0_nat _).neg
    rw [I0, vdeep_zero_iff, map_mul] at h2
    exact absurd h2 (not_le.2 (one_lt_mul_of_lt_of_le h1 h1.le))
  obtain ⟨x, y, n, hN, hinf⟩ := (pring Z.p).exists_sUnit Z.pos.1 (mem_Zv.2 hri) hr2
  have hp : (Z.p.prime : ℚ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (prime_prime _).ne_zero)
  let a : Z.K := ⟨x, y⟩
  have ha : nq a = (Z.p.prime : ℚ) ^ n := by
    have := congrArg (Int.cast : ℤ → ℚ) hN
    push_cast at this; exact this
  refine ⟨sc ((Z.p.prime : ℚ) ^ n)⁻¹ * a ^ 2, ?_, fun w hw => ?_, fun e he h => hinf (2 * e)
    (by omega) ?_⟩
  · rw [nq_mul, nq_sc, nq_pow, ha]; field_simp
  · rw [map_mul, map_pow, mapQ_sc, map_inv₀, map_pow, map_natCast]
    exact (qdp_sc (U0.inv (U0.pow (valued_other hw) n)).i0).mul'
      (QDp.pow (x := kl w a) ⟨by simp [a]; exact i0_int x, by simp [a]; exact i0_int y⟩ 2)
  · generalize (Z.p.prime : ℚ) ^ n = P at h hp ha
    have h1 : a ^ (2 * e) = sc (P ^ e) := by
      have := congrArg (sc (P ^ e) * ·) h
      simp only [mul_one] at this
      rw [← this, mul_pow, ← pow_mul, ← mul_assoc, ← sc_pow, sc_mul_sc, ← mul_pow,
        mul_inv_cancel₀ hp, one_pow, sc_one, one_mul]
    have h2 := congrArg ((evH r hr).comp (kl Z.p)) h1
    have h3 := congrArg ((evH r hr).comp (kl Z.p)) (mul_cj a)
    have e1 : (evH r hr).comp (kl Z.p) a = PRing.ev r x y := by
      simp [a, evH_apply, PRing.ev, mul_comm]
    have e3 : (evH r hr).comp (kl Z.p) (cjQ a) = PRing.ev r x (-y) := by
      simp [a, evH_apply, PRing.ev, mul_comm]
    have e2 : (evH r hr).comp (kl Z.p) (sc (P ^ e)) =
        (PRing.ev r x y * PRing.ev r x (-y)) ^ e := by
      rw [← e1, ← e3, ← map_mul, h3, ha, ← map_pow, sc_pow]
    rw [map_pow, e1, e2, mul_pow, two_mul, pow_add] at h2
    have h0 : PRing.ev r x y ^ e ≠ 0 := pow_ne_zero _ fun h0 => by
      have := PRing.ev_mul_conj hr2 x y
      rw [h0, zero_mul, hN] at this
      push_cast at this
      exact pow_ne_zero n prime_ne_zero' this.symm
    rw [two_mul, pow_add, pow_add, mul_left_cancel₀ h0 h2]

end

end OrbitLib
