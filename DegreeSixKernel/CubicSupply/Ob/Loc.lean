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
public import DegreeSixKernel.CubicSupply.Ob.Pair
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Exact depths and local roots at auxiliary primes -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Ob

open NumberField Module Finset Polynomial DegreeSixKernel KernelCore CubicSupply.Ar
open CubicSupply.Sup KernelCore.Ord KernelCore.Ap KernelCore.Ob

noncomputable section
open CubicSupply.Dg WithZero

variable {v : Place}

/-! ## Exact depths -/

/-- `x` has depth exactly `n`. -/
def Ex (v : Place) (n : ℕ) (x : Kv v) : Prop := Valued.v x = exp (-(n : ℤ))

theorem ex_one : Ex v 0 1 := by simp [Ex]
theorem ex_of {x : Kv v} (h0 : VDeep v 0 x) (h1 : ¬ VDeep v 1 x) : Ex v 0 x := by
  simpa [Ex] using valued_eq_one h0 h1
theorem Ex.vd {n : ℕ} {x : Kv v} (h : Ex v n x) : VDeep v n x := vdeep_of_valued h
theorem Ex.vd0 {n : ℕ} {x : Kv v} (h : Ex v n x) : VDeep v 0 x := vd_mono h.vd (by omega)
theorem Ex.ne {n : ℕ} {x : Kv v} (h : Ex v n x) : x ≠ 0 := ne_zero_of_valued h
theorem Ex.not {n : ℕ} {x : Kv v} (h : Ex v n x) : ¬ VDeep v (n + 1) x := by
  rw [VDeep, h, exp_le_exp]; omega
theorem Ex.mul {m n : ℕ} {x y : Kv v} (hx : Ex v m x) (hy : Ex v n y) : Ex v (m + n) (x * y) := by
  rw [Ex, map_mul, hx, hy, ← exp_add]; congr 1; push_cast; ring
theorem Ex.pow {n : ℕ} {x : Kv v} (hx : Ex v n x) (k : ℕ) : Ex v (n * k) (x ^ k) := by
  rw [Ex, map_pow, hx, ← exp_nsmul]; congr 1; simp [mul_comm]
theorem Ex.neg {n : ℕ} {x : Kv v} (hx : Ex v n x) : Ex v n (-x) := by
  rw [Ex, Valuation.map_neg]; exact hx
theorem Ex.inv {x : Kv v} (hx : Ex v 0 x) : VDeep v 0 x⁻¹ :=
  vdeep_inv (by simpa [Ex] using hx)
theorem Ex.inv' {x : Kv v} (hx : Ex v 0 x) : Ex v 0 x⁻¹ := by
  simp only [Ex] at *; rw [map_inv₀, hx]; simp
theorem Ex.div {n : ℕ} {x y : Kv v} (hx : Ex v n x) (hy : VDeep v n y) : VDeep v 0 (x⁻¹ * y) :=
  (vdeep_of_eq hx).1 hy
theorem Ex.of_mul {n m : ℕ} {x y : Kv v} (hx : Ex v n x) (h : VDeep v (n + m : ℕ) (x * y)) :
    VDeep v m y := (vdeep_mul_of_eq hx).1 (by exact_mod_cast h)
theorem Ex.of_mul0 {x y : Kv v} {n : ℤ} (hx : Ex v 0 x) (h : VDeep v n (x * y)) : VDeep v n y :=
  (vdeep_mul_of_eq hx).1 (by simpa using h)
theorem Ex.congr {m n : ℕ} {x : Kv v} (hx : Ex v m x) (h : m = n) : Ex v n x := h ▸ hx

theorem ex_of' {n : ℕ} {x : Kv v} (h0 : VDeep v n x) (h1 : ¬ VDeep v (n + 1) x) : Ex v n x :=
  le_antisymm h0 (not_not.1 (mt vdeep_succ_of_not_le h1))

/-- Perturbing by something deeper keeps the depth. -/
theorem Ex.near {n : ℕ} {x y : Kv v} (hx : Ex v n x) (h : VDeep v (n + 1) (y - x)) : Ex v n y := by
  refine ex_of' ?_ fun hy => hx.not (by simpa using vd_sub hy h)
  simpa using vd_add hx.vd (vd_mono h (by omega))

theorem Ex.near0 {x y : Kv v} (hx : Ex v 0 x) (h : VDeep v 1 (y - x)) : Ex v 0 y :=
  hx.near (by simpa using h)

theorem ex_int {z : ℤ} (h : ¬ (v.prime : ℤ) ∣ z) : Ex v 0 (z : Kv v) :=
  ex_of (vdeep_intCast z) (mt (deep_int z).1 h)

theorem ex_nat {z : ℕ} (h : ¬ v.prime ∣ z) : Ex v 0 (z : Kv v) := by
  simpa [Ex] using valued_natCast_of_not_dvd h

theorem vd_swap {n : ℤ} {x y : Kv v} (h : VDeep v n (x - y)) : VDeep v n (y - x) := by
  simpa using vd_neg h

theorem vd_trans {n : ℤ} {x y z : Kv v} (h : VDeep v n (x - y)) (h' : VDeep v n (y - z)) :
    VDeep v n (x - z) := by simpa using vd_add h h'

theorem vd_int_iff (z : ℤ) (n : ℕ) : VDeep v n (z : Kv v) ↔ (v.prime : ℤ) ^ n ∣ z :=
  vdeep_intCast_iff z n

theorem vd_cv {n : ℕ} {f g : Cub} (h : f.Cong (v.prime ^ n) g) {x : Kv v} (hx : VDeep v 0 x) :
    VDeep v n (cv f x - cv g x) := by
  have k : ∀ a b : ℤ, ((v.prime ^ n : ℕ) : ℤ) ∣ a - b → VDeep v n ((a : Kv v) - b) :=
    fun a b hab => by rw [← Int.cast_sub, vd_int_iff]; exact_mod_cast hab
  rw [show cv f x - cv g x = ((g.a : Kv v) - f.a) * x ^ 2 + ((f.b : Kv v) - g.b) * x +
    ((g.c : Kv v) - f.c) by simp only [cv, cub]; push_cast; ring]
  exact vd_add (vd_add (vd_mul0' (k _ _ (dvd_sub_comm.1 h.1)) (vd_pow hx 2))
    (vd_mul0' (k _ _ h.2.1) hx)) (k _ _ (dvd_sub_comm.1 h.2.2))

/-! ## Roots at an auxiliary prime -/

/-- The three roots of the reference cubic. -/
def ar (e : ℕ) (p : ℕ) : Fin 3 → ℤ := ![((p ^ e : ℕ) : ℤ) - 1, ((p ^ e : ℕ) : ℤ), 1]

theorem cv_auxC {R : Type} [CommRing R] (e p : ℕ) (x : R) :
    cv (auxC (p ^ e)) x = (x - ar e p 0) * (x - ar e p 1) * (x - ar e p 2) := cv_ofR _ _ _ _

theorem ar_near {e : ℕ} (he : 0 < e) (i : Fin 3) :
    (v.prime : ℤ) ∣ ar e v.prime i - (![-1, 0, 1] : Fin 3 → ℤ) i := by
  have hq : (v.prime : ℤ) ∣ ((v.prime ^ e : ℕ) : ℤ) := by
    push_cast; exact dvd_pow_self _ he.ne'
  fin_cases i
  · simpa [ar] using hq
  · simpa [ar] using hq
  · simp [ar]

theorem small_ne (h7 : 7 < v.prime) {z : ℤ} (h0 : z ≠ 0) (h : |z| < 8) :
    (z : ZMod v.prime) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ndvd_small h0 (by omega)

/-- The roots of `f` in `ℚ_v` near those of the reference cubic. -/
structure AR (v : Place) (e : ℕ) (f : Cub) : Prop where
  h7 : 7 < v.prime
  he : 0 < e
  cong : f.Cong (v.prime ^ (e + 1)) (auxC (v.prime ^ e))

variable {e : ℕ} {f : Cub}

theorem AR.exists_roots (H : AR v e f) : ∃ ρ : Fin 3 → Kv v,
    (∀ i, VDeep v 0 (ρ i) ∧ cv f (ρ i) = 0 ∧ VDeep v e (ρ i - ar e v.prime i)) ∧
    ∀ i j, i ≠ j → Ex v 0 (ρ i - ρ j) := by
  have := Fact.mk (prime_prime v)
  let m : Fin 3 → ℤ := ![-1, 0, 1]
  let r : Fin 3 → ZMod v.prime := fun i => m i
  have hc1 : f.Cong v.prime (auxC (v.prime ^ e)) := cong_mono (dvd_pow_self _ (by omega)) H.cong
  have har : ∀ i, ((ar e v.prime i : ℤ) : ZMod v.prime) = r i := fun i =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (dvd_sub_comm.1 (ar_near H.he i))
  have hcv : ∀ x : ZMod v.prime, cv f x = (x - r 0) * (x - r 1) * (x - r 2) := fun x => by
    rw [cong_zmod hc1, cv_auxC, har, har, har]
  have hroot : ∀ i, cv f (r i) = 0 := fun i => by rw [hcv]; fin_cases i <;> simp
  have hne : ∀ i j, i ≠ j → r i ≠ r j := fun i j hij h => by
    have hb : ∀ i, -1 ≤ m i ∧ m i ≤ 1 := by decide
    have hi : ∀ i j, m i = m j → i = j := by decide
    refine small_ne H.h7 (z := m i - m j) (sub_ne_zero.2 (mt (hi i j) hij)) ?_ ?_
    · have := hb i; have := hb j; rw [abs_lt]; omega
    · push_cast; exact sub_eq_zero.2 h
  have hinj : Function.Injective r := fun i j h => Classical.byContradiction fun hij => hne i j hij h
  have hd := (three_roots hinj hroot).2
  have : ∀ i, ∃ x : Zv v, cv f x = 0 ∧ red v x = r i := fun i => by
    obtain ⟨x, h1, h2⟩ := hensel (f := cp f) (cubicP_monic _ _ _)
      (by rw [cp_map, cp_eval]; exact hroot i)
      (by rw [← derivative_map, cp_map, cp_der]; exact hd i)
    exact ⟨x, by rwa [cp_eval] at h1, h2⟩
  choose x hx hx' using this
  have hdist : ∀ i j, i ≠ j → Ex v 0 ((x i : Kv v) - ar e v.prime j) := fun i j hij =>
    ex_of (vd_sub (vdeep_coe _) (vdeep_intCast _)) fun h => hne i j hij (by
      rw [← hx', ← har, ← map_intCast (red v), red_eq]; simpa using h)
  have key : ∀ i j k : Fin 3, i ≠ j → i ≠ k →
      (∀ y : Kv v, cv (auxC (v.prime ^ e)) y =
        (y - ar e v.prime j) * (y - ar e v.prime k) * (y - ar e v.prime i)) →
      VDeep v e ((x i : Kv v) - ar e v.prime i) := fun i j k hj hk he => by
    have h := vd_swap (vd_cv (cong_mono (pow_dvd_pow _ (Nat.le_succ e)) H.cong) (vdeep_coe (x i)))
    rw [show cv f (x i : Kv v) = 0 from cv_map0 (Ov v).subtype (hx i), sub_zero, he] at h
    exact ((hdist i j hj).mul (hdist i k hk)).of_mul0 h
  have hnear : ∀ i, VDeep v e ((x i : Kv v) - ar e v.prime i) := fun i => by
    fin_cases i
    · exact key 0 1 2 (by decide) (by decide) fun y => by rw [cv_auxC]; ring
    · exact key 1 0 2 (by decide) (by decide) fun y => by rw [cv_auxC]; ring
    · exact key 2 0 1 (by decide) (by decide) fun y => by rw [cv_auxC]
  refine ⟨fun i => x i, fun i => ⟨vdeep_coe _, cv_map0 (Ov v).subtype (hx i), hnear i⟩,
    fun i j hij => ex_of (vd_sub (vdeep_coe _) (vdeep_coe _)) fun h => hne i j hij ?_⟩
  rw [← hx', ← hx']; exact red_eq.2 h

theorem vd_pow_prime (e : ℕ) : VDeep v e (((v.prime ^ e : ℕ) : ℤ) : Kv v) :=
  (vd_int_iff _ e).2 (by simp)

theorem vd_h0 {x : Kv v} (h : VDeep v e (x - ar e v.prime 0)) : VDeep v e (1 + x) := by
  have := vd_add h (vd_pow_prime (v := v) e)
  rwa [show x - ar e v.prime 0 + (((v.prime ^ e : ℕ) : ℤ) : Kv v) = 1 + x by simp [ar]; ring]
    at this

theorem vd_w1 {x : Kv v} (h : VDeep v e (x - ar e v.prime 1)) : VDeep v e x := by
  have := vd_add h (vd_pow_prime (v := v) e)
  rwa [show x - ar e v.prime 1 + (((v.prime ^ e : ℕ) : ℤ) : Kv v) = x by simp [ar]] at this

/-! ## A square root of `r` -/

/-- `X² - r`. -/
def sqp {R : Type} [CommRing R] (r : ℤ) : R[X] := X ^ 2 - C (r : R)

theorem sqp_monic {R : Type} [CommRing R] (r : ℤ) : (sqp (R := R) r).Monic := by
  unfold sqp; monicity!

theorem sqp_eval {R : Type} [CommRing R] (r : ℤ) (x : R) : (sqp r).eval x = x ^ 2 - r := by
  simp [sqp]

theorem sqp_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (r : ℤ) :
    (sqp (R := R) r).map φ = sqp r := by simp [sqp]

theorem ex_two (h : ¬ v.prime ∣ 2) : Ex v 0 (2 : Kv v) := by simpa using ex_nat h

theorem exists_sqrt (h7 : 7 < v.prime) {r t : ℤ} (hr : ¬ (v.prime : ℤ) ∣ r)
    (ht : (v.prime : ℤ) ∣ t ^ 2 - r) : ∃ σ : Kv v, σ ^ 2 = r ∧ Ex v 0 σ := by
  have := Fact.mk (prime_prime v)
  have h0 : (t : ZMod v.prime) ^ 2 - r = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ht
  have hr' : (r : ZMod v.prime) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hr
  have h2 : (2 : ZMod v.prime) ≠ 0 := by simpa using small_ne h7 (z := 2) (by norm_num) (by norm_num)
  have ht' : (t : ZMod v.prime) ≠ 0 := fun h => hr' (by rw [h] at h0; linear_combination -h0)
  obtain ⟨x, hx, -⟩ := hensel (v := v) (sqp_monic r) (a₀ := (t : ZMod v.prime))
    (by rw [sqp_map, sqp_eval, h0])
    (by
      rw [← derivative_map, sqp_map]
      simpa [sqp, one_add_one_eq_two] using mul_ne_zero h2 ht')
  rw [sqp_eval, sub_eq_zero] at hx
  have hx' : (x : Kv v) ^ 2 = r := by exact_mod_cast congrArg Subtype.val hx
  refine ⟨x, hx', ex_of (vdeep_coe x) fun h => (ex_int hr).not ?_⟩
  rw [← hx', sq]
  simpa using vd_mul0 (vdeep_coe x) h

end

end CubicSupply.Ob
end
