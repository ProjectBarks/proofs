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
public import DegreeSixKernel.CubicSupply.Zeta.Minor
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Nodes for the determinant and the mass of split primes -/

set_option linter.all false

namespace CubicSupply.Zeta

open NumberField Module Finset Ideal Real

noncomputable section
/-- The least `T` with `R ≤ T ^ n`. -/
theorem exists_side {n R : ℕ} (hn : 0 < n) (hR : 1 ≤ R) :
    ∃ T : ℕ, 1 ≤ T ∧ R ≤ T ^ n ∧ T ^ n ≤ 2 ^ n * R := by
  have hex : ∃ T : ℕ, R ≤ T ^ n := ⟨R, Nat.le_self_pow hn.ne' R⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · by_contra h
    have := Nat.find_spec hex
    rw [show Nat.find hex = 0 by omega, zero_pow hn.ne'] at this; omega
  · rcases Nat.lt_or_ge (Nat.find hex) 2 with h | h
    · exact (Nat.pow_le_pow_left (by omega) n).trans (Nat.le_mul_of_pos_right _ hR)
    · have h1 := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      calc _ ≤ (2 * (Nat.find hex - 1)) ^ n := Nat.pow_le_pow_left (by omega) n
        _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (not_le.1 h1).le

/-- The factor in the size of the nodes. -/
def nodeV (H : ℝ) : ℝ := 3 * H ^ 2

theorem one_le_nodeV {H : ℝ} (hH : 1 ≤ H) : 1 ≤ nodeV H := by
  unfold nodeV; nlinarith

/-- The additive term in the inert mass bound. -/
def inertC (H : ℝ) : ℝ := 3 * log (2 * nodeV H) + detC

theorem ab_nd_le {K : Type} [Field K] [NumberField K] {x : 𝓞 K} {H : ℝ} (hH : 1 ≤ H)
    (w : InfinitePlace K) (hx : ab w x ≤ H) {T : ℕ} (a : Nd T) :
    ab w (nd x a) ≤ T * nodeV H := by
  have hc : ∀ i : Fin T, ab w ((i : ℕ) : 𝓞 K) ≤ T := fun i => by
    rw [ab_natCast]; exact_mod_cast i.isLt.le
  have h0 := ab_nonneg w x
  have h1 : ab w x ≤ H ^ 2 := by nlinarith
  have h2 : ab w x ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ h0 hx 2
  have h3 : (1 : ℝ) ≤ H ^ 2 := one_le_pow₀ hH
  unfold nd el nodeV
  refine (ab_add_le w _ _).trans ?_
  rw [ab_mul]
  have e1 := ab_add_le w ((a.1 : ℕ) : 𝓞 K) (((a.2.1 : ℕ) : 𝓞 K) * x)
  rw [ab_mul] at e1
  rw [ab_pow]
  have f1 : ab w ((a.1 : ℕ) : 𝓞 K) ≤ T * H ^ 2 :=
    (hc _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h3)
  have f2 := mul_le_mul (hc a.2.1) h1 h0 (Nat.cast_nonneg _)
  have f3 := mul_le_mul (hc a.2.2) h2 (by positivity) (Nat.cast_nonneg _)
  linarith

variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K]

namespace Clo

variable (g : Clo L K)

/-- **Inert mass bound for a cubic field.** -/
theorem inert_le {R : ℕ} (hi : g.Inert R) (hR : 3200 * 4 ≤ R) (P : Finset ℕ)
    (hPR : P ⊆ Nat.primesLE R) (hP : ∀ p ∈ P, g.Inert p) :
    rmass P ≤ 17 / 20 * log R + inertC g.H := by
  have hV := one_le_nodeV g.one_le_H
  obtain ⟨T, hT1, hT2, hT3⟩ := exists_side (n := 3) (by norm_num) hi.1.pos
  have hTR : T ≤ R := by
    by_contra h
    have a1 : R ^ 3 ≤ T ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have a2 : 9 * R ≤ R ^ 3 := by
      rw [pow_succ]; exact Nat.mul_le_mul_right _ (by nlinarith)
    omega
  have hT1' : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hU1 : (1 : ℝ) ≤ T * nodeV g.H := one_le_mul_of_one_le_of_one_le hT1' hV
  have hx := fun (a : Nd T) v => ab_nd_le g.one_le_H v (g.bound_t v) a
  have hw := fun (a : Nd T) v => ab_nd_le g.one_le_H v (g.bound_s v) a
  have hcard : R ≤ Fintype.card (Nd T) := by simpa [pow_succ, mul_assoc] using hT2
  obtain ⟨Q₀, hQ₀, hm₀, hf₀⟩ := g.exists_frob hi
  obtain ⟨f, hf⟩ := exists_minor_ne_zero (x := nd (T := T) g.t) (w := nd g.s) hi.1
    (Nat.div_le_self _ _) hcard hQ₀ hm₀ (g.frob_nd hi.1 hQ₀ hm₀ hf₀)
    fun i j h => g.nd_inj hi hTR hQ₀ hm₀ h
  choose! Q hQ using fun p (hp : p ∈ P) => g.exists_frob (hP p hp)
  have hmain := inert_mass_le g.degK hU1 hx hw hR hf P hPR Q fun p hp =>
    ⟨(hQ p hp).1, g.le_absNorm (hP p hp) (hQ p hp).1 (hQ p hp).2.1, (hQ p hp).2.1,
      g.frob_nd (hP p hp).1 (hQ p hp).1 (hQ p hp).2.1 (hQ p hp).2.2⟩
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hi.1.pos
  have hUn : ((T : ℝ) * nodeV g.H) ^ 3 ≤ (2 * nodeV g.H) ^ 3 * R := by
    have : (T : ℝ) ^ 3 ≤ 2 ^ 3 * R := by exact_mod_cast hT3
    rw [mul_pow, mul_pow, mul_right_comm]
    gcongr
  have hlog : 3 * log (T * nodeV g.H) ≤ 3 * log (2 * nodeV g.H) + log R := by
    have := log_le_log (by positivity) hUn
    rwa [log_mul (by positivity) hR0.ne', log_pow, log_pow] at this
  have := log_nonneg (show 1 ≤ 2 * nodeV g.H by linarith)
  have := log_natCast_nonneg R
  unfold inertC
  linarith

/-- The square root of the discriminant. -/
def δ : 𝓞 K := (g.t - g.s) * (2 * g.t + g.s) * (g.t + 2 * g.s)

theorem δ_sq : g.δ ^ 2 = ((dsc3 g.b g.c : ℤ) : 𝓞 K) := by
  rw [← eq_intCast (Int.castRingHom (𝓞 K)), map_dsc3]; exact (dsc3_split g.root_t g.cof).symm

theorem δ_ne : g.δ ≠ 0 := fun h => g.dsc_ne (by
  have := g.δ_sq; rw [h] at this; simpa using this.symm)

theorem ab_δ_le (w : InfinitePlace K) : ab w g.δ ≤ 18 * g.H ^ 3 := by
  have h1 := g.bound_t w
  have h2 := g.bound_s w
  have h0 := g.one_le_H
  have two : ab w (2 : 𝓞 K) = 2 := by
    rw [show (2 : 𝓞 K) = ((2 : ℕ) : 𝓞 K) by simp, ab_natCast]; simp
  have a1 : ab w (g.t - g.s) ≤ 2 * g.H := (ab_sub_le w _ _).trans (by linarith)
  have a2 : ab w (2 * g.t + g.s) ≤ 3 * g.H := (ab_add_le w _ _).trans (by
    rw [ab_mul, two]; linarith)
  have a3 : ab w (g.t + 2 * g.s) ≤ 3 * g.H := (ab_add_le w _ _).trans (by
    rw [ab_mul, two]; linarith)
  rw [δ, ab_mul, ab_mul]
  calc _ ≤ 2 * g.H * (3 * g.H) * (3 * g.H) :=
        mul_le_mul (mul_le_mul a1 a2 (ab_nonneg _ _) (by positivity)) a3 (ab_nonneg _ _)
          (by positivity)
    _ = _ := by ring

/-- Primes dividing the discriminant carry little mass. -/
theorem bad_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ (p : ℤ) ∣ dsc3 g.b g.c) :
    rmass P ≤ 6 * log (18 * g.H ^ 3) := by
  have h0 := g.one_le_H
  choose! Q hQ using fun p (hp : p ∈ P) => exists_prime_above (L := K) (hP p hp).1
  have hI : span {g.δ} ≠ ⊥ := by simpa using g.δ_ne
  have hdiv := sum_log_le_of_pow_dvd P Q (fun _ => 1) hI (fun a ha b hb hab => by
      have := rp_eq (hQ a ha).1 (hP a ha).1 (hQ a ha).2
      rw [hab, rp_eq (hQ b hb).1 (hP b hb).1 (hQ b hb).2] at this
      exact this.symm) fun p hp => ⟨(hQ p hp).1, by
    rw [pow_one, dvd_span_singleton]
    obtain ⟨m, hm⟩ := (hP p hp).2
    refine (isPrime_of_prime (hQ p hp).1).mem_of_pow_mem 2 ?_
    rw [g.δ_sq, hm]; push_cast
    exact mul_mem_right _ _ (hQ p hp).2⟩
  have hnm := nm_le_pow g.ab_δ_le
  rw [g.degK] at hnm
  have hl := log_le_log (one_pos.trans_le (one_le_nm g.δ_ne)) hnm
  rw [log_pow] at hl
  refine le_trans (sum_le_sum fun p hp => ?_) (hdiv.trans hl)
  have hr := rp_le (hQ p hp).1
  rw [rp_eq (hQ p hp).1 (hP p hp).1 (hQ p hp).2] at hr
  rw [Nat.cast_one, one_mul]
  exact (div_le_self (log_natCast_nonneg p) (by exact_mod_cast (hP p hp).1.one_lt.le)).trans
    (log_le_log (Nat.cast_pos.2 (hP p hp).1.pos) hr)

open Classical in
/-- Every rational prime is bad, inert, or lies below a prime of `L` of degree one. -/
theorem exists_mass_split (n : ℕ) :
    ∃ Sp : Finset (Ideal (𝓞 L)), (∀ q ∈ Sp, Prime q ∧ absNorm q ≤ n) ∧
      rmass (Nat.primesLE n) ≤ mass L Sp + rmass ((Nat.primesLE n).filter g.Inert) +
        6 * log (18 * g.H ^ 3) := by
  let B := (Nat.primesLE n).filter fun p : ℕ => (p : ℤ) ∣ dsc3 g.b g.c
  let G := (Nat.primesLE n).filter fun p : ℕ => ¬ (p : ℤ) ∣ dsc3 g.b g.c ∧ ¬ g.Inert p
  have hG : ∀ p ∈ G, p ∈ Nat.primesLE n ∧ ¬ (p : ℤ) ∣ dsc3 g.b g.c ∧ ¬ g.Inert p :=
    fun p hp => mem_filter.1 hp
  choose! Q hQ using fun p (hp : p ∈ G) =>
    g.exists_split (Nat.prime_of_mem_primesLE (hG p hp).1) (hG p hp).2.1 (hG p hp).2.2
  have hinj : Set.InjOn Q G := fun a ha b hb e => by rw [← (hQ a ha).2, e, (hQ b hb).2]
  refine ⟨G.image Q, fun q hq => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    exact ⟨(hQ p hp).1, by rw [(hQ p hp).2]; exact (Nat.mem_primesLE.1 (hG p hp).1).1⟩
  have e1 : mass L (G.image Q) = rmass G := by
    rw [mass, sum_image hinj]
    exact sum_congr rfl fun p hp => by rw [N, (hQ p hp).2]
  have e2 := g.bad_le B fun p hp =>
    ⟨Nat.prime_of_mem_primesLE (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩
  have e3 : rmass (Nat.primesLE n) ≤ rmass G + rmass ((Nat.primesLE n).filter g.Inert) +
      rmass B := by
    simp only [rmass, G, B, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    have : 0 ≤ log p / p := div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p)
    split_ifs <;> simp_all
  linarith

end Clo

end

end CubicSupply.Zeta
end
