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
public import DegreeSixKernel.CubicSupply.Zeta.Growth
public import DegreeSixKernel.CubicSupply.Zeta.Det.Mertens
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
-- Uses the bounds for rational primes in the determinant modules of this folder (after
-- github.com/DrMurphyIsIn/boundaries-of-class, commit d7d82c36, Apache-2.0).

/-!
# Mertens' first theorem for the prime ideals of a fixed number field
-/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Zeta

open NumberField Module Finset Ideal Real Filter Topology

variable {L : Type*} [Field L] [NumberField L]

/-! ### Reduction to rational primes -/

/-- The rational prime below a prime ideal. -/
noncomputable def rp (q : Ideal (𝓞 L)) : ℕ := (absNorm q).minFac

theorem rp_spec {q : Ideal (𝓞 L)} (hq : Prime q) :
    ∃ f, 0 < f ∧ f ≤ finrank ℚ L ∧ (rp q : 𝓞 L) ∈ q ∧ (rp q).Prime ∧ absNorm q = rp q ^ f := by
  have := isPrime_of_prime hq
  have := IsPrime.isMaximal this hq.ne_zero
  obtain ⟨p, f, hf, hp, hpr, he⟩ := exists_prime_and_absNorm_eq_pow q
  have : rp q = p := by
    unfold rp; rw [he, Nat.pow_minFac hf.ne', hpr.minFac_eq]
  rw [this]
  refine ⟨f, hf, ?_, hp, hpr, he⟩
  have hd := map_dvd absNorm (dvd_span_singleton.2 hp)
  rw [absNorm_span_natCast, RingOfIntegers.rank, he] at hd
  exact (Nat.pow_le_pow_iff_right hpr.one_lt).1 (Nat.le_of_dvd (pow_pos hpr.pos _) hd)

theorem rp_prime {q : Ideal (𝓞 L)} (hq : Prime q) : (rp q).Prime :=
  (rp_spec hq).choose_spec.2.2.2.1

theorem rp_le {q : Ideal (𝓞 L)} (hq : Prime q) : (rp q : ℝ) ≤ N q := by
  obtain ⟨f, hf, -, -, -, he⟩ := rp_spec hq
  rw [N]; exact_mod_cast he ▸ Nat.le_self_pow hf.ne' _

theorem rp_sq_le {q : Ideal (𝓞 L)} (hq : Prime q) (h : ¬ (absNorm q).Prime) :
    (rp q : ℝ) ^ 2 ≤ N q := by
  obtain ⟨f, hf, -, -, hpr, he⟩ := rp_spec hq
  have : 2 ≤ f := by
    by_contra h2
    obtain rfl : f = 1 := by omega
    exact h (by rw [he, pow_one]; exact hpr)
  rw [N, he]; exact_mod_cast Nat.pow_le_pow_right hpr.pos this

/-- Weighted sums of `log N q` over prime ideals reduce to rational primes. -/
theorem sum_le_rat (P : Finset (Ideal (𝓞 L))) (hP : ∀ q ∈ P, Prime q) (w : ℕ → ℝ)
    (hw : ∀ p, 0 ≤ w p) :
    ∑ q ∈ P, log (N q) * w (rp q) ≤ finrank ℚ L * ∑ p ∈ P.image rp, log p * w p := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := rp) (t := P.image rp) fun q hq => mem_image_of_mem _ hq,
    mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨q₀, hq₀, rfl⟩ := mem_image.1 hp
  have hpr := rp_prime (hP q₀ hq₀)
  have hI : span {((rp q₀ : ℕ) : 𝓞 L)} ≠ ⊥ := by simpa using hpr.ne_zero
  have h := sum_log_dvd_le (P.filter fun q => rp q = rp q₀)
    (fun q hq => hP q (mem_filter.1 hq).1) hI
  rw [sum_congr rfl (g := fun q => log (N q)) fun q hq => if_pos ?_] at h
  · have e : log (N (span {((rp q₀ : ℕ) : 𝓞 L)})) = finrank ℚ L * log (rp q₀) := by
      rw [N, absNorm_span_natCast, RingOfIntegers.rank, Nat.cast_pow, log_pow]
    rw [e] at h
    rw [← mul_assoc]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (hw _))
    rw [sum_mul]
    exact sum_congr rfl fun q hq => by rw [(mem_filter.1 hq).2]
  · obtain ⟨hq, e⟩ := mem_filter.1 hq
    obtain ⟨_, _, _, h, _⟩ := rp_spec (hP q hq)
    exact dvd_span_singleton.2 (e ▸ h)

theorem image_rp_subset {P : Finset (Ideal (𝓞 L))} {x : ℝ} (hP : ∀ q ∈ P, Prime q ∧ N q ≤ x) :
    P.image rp ⊆ Nat.primesLE ⌊x⌋₊ := fun p hp => by
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
  exact Nat.mem_primesLE.2 ⟨Nat.le_floor ((rp_le (hP q hq).1).trans (hP q hq).2),
    rp_prime (hP q hq).1⟩

/-- Chebyshev's upper bound for prime ideals. -/
theorem theta_le {P : Finset (Ideal (𝓞 L))} {x : ℝ} (hx : 0 ≤ x)
    (hP : ∀ q ∈ P, Prime q ∧ N q ≤ x) : ∑ q ∈ P, log (N q) ≤ finrank ℚ L * (3 / 2 * x) := by
  have h := sum_le_rat P (fun q hq => (hP q hq).1) (fun _ => 1) fun _ => zero_le_one
  simp only [mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rcases Nat.eq_zero_or_pos ⌊x⌋₊ with h0 | h0
  · have : P.image rp = ∅ := eq_empty_of_forall_notMem fun p hp => by
      have := Nat.mem_primesLE.1 (image_rp_subset hP hp)
      have := this.2.two_le; omega
    rw [this, sum_empty]; positivity
  · exact (CubicSupply.Zeta.Det.Primes.sum_log_lt_three_halves_mul (image_rp_subset hP) h0).le.trans
      (by gcongr; exact Nat.floor_le hx)

/-- Crude upper bound for the Mertens mass of prime ideals. -/
theorem mass_le {P : Finset (Ideal (𝓞 L))} {x : ℝ} (hx : 1 ≤ x)
    (hP : ∀ q ∈ P, Prime q ∧ N q ≤ x) : mass L P ≤ finrank ℚ L * (log x + 3 / 2) := by
  have h := sum_le_rat P (fun q hq => (hP q hq).1) (fun p => 1 / p) fun _ => by positivity
  simp only [mul_one_div] at h
  refine (sum_le_sum fun q hq => div_le_div_of_nonneg_left (log_N_nonneg q)
    (Nat.cast_pos.2 (rp_prime (hP q hq).1).pos) (rp_le (hP q hq).1)).trans (h.trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  refine (CubicSupply.Zeta.Det.Primes.sum_log_div_lt_log_add_of_subset (image_rp_subset hP) h1).le.trans ?_
  gcongr
  exact Nat.floor_le (by linarith)

/-- Sums of `log N q / p²` over prime ideals are bounded. -/
theorem sum_sq_le {P : Finset (Ideal (𝓞 L))} (hP : ∀ q ∈ P, Prime q) :
    ∑ q ∈ P, log (N q) / (rp q : ℝ) ^ 2 ≤ finrank ℚ L := by
  have h := sum_le_rat P hP (fun p => 1 / (p : ℝ) ^ 2) fun _ => by positivity
  simp only [mul_one_div] at h
  refine h.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ?_)
  refine (CubicSupply.Zeta.Det.Primes.sum_log_div_sq_lt_two_thirds fun p hp => ?_).le.trans
    (by norm_num)
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
  exact rp_prime (hP q hq)

theorem mass_nonprime_le {P : Finset (Ideal (𝓞 L))}
    (hP : ∀ q ∈ P, Prime q ∧ ¬ (absNorm q).Prime) : mass L P ≤ finrank ℚ L :=
  (sum_le_sum fun q hq => div_le_div_of_nonneg_left (log_N_nonneg q)
    (pow_pos (Nat.cast_pos.2 (rp_prime (hP q hq).1).pos) 2)
    (rp_sq_le (hP q hq).1 (hP q hq).2)).trans (sum_sq_le fun q hq => (hP q hq).1)

/-! ### Chebyshev's identity -/

variable (L) in
/-- The number of nonzero ideals of norm at most `x`. -/
noncomputable def cnt (x : ℝ) : ℝ := (ideals L x).card

theorem cnt_nonneg (x : ℝ) : 0 ≤ cnt L x := Nat.cast_nonneg _

theorem cnt_mono {x y : ℝ} (h : x ≤ y) : cnt L x ≤ cnt L y :=
  Nat.cast_le.2 (card_le_card (ideals_mono h))

theorem ideals_eq_empty {x : ℝ} (h : x < 1) : ideals L x = ∅ :=
  eq_empty_of_forall_notMem fun _ hI =>
    ((one_le_N (mem_ideals.1 hI).1).trans (mem_ideals.1 hI).2).not_gt h

open Classical in
/-- The multiplicity of `q` in `I`. -/
noncomputable def val (q I : Ideal (𝓞 L)) : ℕ := (fac I).count q

theorem val_mul {q I : Ideal (𝓞 L)} (hq : Prime q) (hI : I ≠ ⊥) : val q (q * I) = val q I + 1 := by
  classical
  rw [val, val, fac, fac, UniqueFactorizationMonoid.normalizedFactors_mul hq.ne_zero hI,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hq.irreducible, normalize_eq]
  simp

theorem val_eq_zero {q I : Ideal (𝓞 L)} (h : ¬ q ∣ I) : val q I = 0 := by
  classical
  exact Multiset.count_eq_zero_of_notMem fun hm => h (mem_fac.1 hm).2.1

/-- `∑_{N I ≤ x} v_q(I)`. -/
noncomputable def vsum (q : Ideal (𝓞 L)) (x : ℝ) : ℝ := ∑ I ∈ ideals L x, (val q I : ℝ)

theorem vsum_rec {q : Ideal (𝓞 L)} (hq : Prime q) (x : ℝ) :
    vsum q x = cnt L (x / N q) + vsum q (x / N q) := by
  classical
  have : vsum q x = ∑ I ∈ (ideals L x).filter (fun I => q ∣ I), (val q I : ℝ) :=
    (sum_filter_of_ne fun I _ h => by_contra fun hn => h (by simp [val_eq_zero hn])).symm
  rw [this, sum_multiples hq.ne_zero, cnt, vsum, card_eq_sum_ones, Nat.cast_sum,
    ← sum_add_distrib]
  exact sum_congr rfl fun I hI => by rw [val_mul hq (mem_ideals.1 hI).1]; push_cast; ring

theorem vsum_le {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t, 0 ≤ t → cnt L t ≤ C * t) {q : Ideal (𝓞 L)}
    (hq : Prime q) (m : ℕ) : ∀ x : ℝ, 0 ≤ x → x < 2 ^ m → vsum q x ≤ 2 * C * (x / N q) := by
  have h2 := two_le_N hq
  have h0 : 0 < N q := by linarith
  induction m with
  | zero =>
    intro x hx hm
    rw [vsum, ideals_eq_empty (by simpa using hm), sum_empty]; positivity
  | succ m ih =>
    intro x hx hm
    have hx' : 0 ≤ x / N q := by positivity
    have hle : x / N q ≤ x / 2 := div_le_div_of_nonneg_left hx two_pos h2
    have h1 := ih (x / N q) hx' (by rw [pow_succ] at hm; linarith)
    have h3 : x / N q / N q ≤ x / N q / 2 := div_le_div_of_nonneg_left hx' two_pos h2
    rw [vsum_rec hq]
    nlinarith [hC _ hx', mul_le_mul_of_nonneg_left h3 hC0]

variable (L) in
/-- `∑_{N I ≤ x} log N I`. -/
noncomputable def Tsum (x : ℝ) : ℝ := ∑ I ∈ ideals L x, log (N I)

theorem Tsum_eq (x : ℝ) : Tsum L x = ∑ q ∈ primes L x, log (N q) * vsum q x := by
  classical
  simp only [vsum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun I hI => ?_
  obtain ⟨h0, hx⟩ := mem_ideals.1 hI
  rw [log_N_eq_sum h0, sum_multiset_map_count]
  have hsub : (fac I).toFinset ⊆ primes L x := fun q hq => by
    obtain ⟨h1, h2, -⟩ := mem_fac.1 (Multiset.mem_toFinset.1 hq)
    exact mem_primes.2 ⟨h1, (N_le_of_dvd h0 h2).trans hx⟩
  rw [← sum_subset hsub fun q _ hq => by
    rw [val, Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.2 hq)]; simp]
  exact sum_congr rfl fun q _ => by rw [nsmul_eq_mul, mul_comm]; rfl

open Classical in
theorem Tsum_ge {x y : ℝ} (hy : 0 < y) (h : y ≤ x) : (cnt L x - cnt L y) * log y ≤ Tsum L x := by
  unfold Tsum cnt
  rw [← sum_sdiff (ideals_mono (L := L) h), ← Nat.cast_sub (card_le_card (ideals_mono h)),
    ← card_sdiff_of_subset (ideals_mono h), ← nsmul_eq_mul, ← sum_const]
  refine le_add_of_le_of_nonneg (sum_le_sum fun I hI => ?_) (sum_nonneg fun I _ => log_N_nonneg I)
  have hI' := Finset.mem_sdiff.1 hI
  exact log_le_log hy (not_le.1 fun h => hI'.2 (mem_ideals.2 ⟨(mem_ideals.1 hI'.1).1, h⟩)).le

/-- Linear bounds for the number of ideals. -/
theorem cnt_bounds : ∃ C E : ℝ, 0 ≤ C ∧ 0 ≤ E ∧ (∀ t, 0 ≤ t → cnt L t ≤ C * t) ∧
    (∀ t, 0 ≤ t → cnt L t ≤ 51 / 50 * dedekindZeta_residue L * t + E) ∧
    ∀ᶠ t in atTop, 49 / 50 * dedekindZeta_residue L * t ≤ cnt L t := by
  set κ := dedekindZeta_residue L
  have hκ : 0 < κ := dedekindZeta_residue_pos L
  have hev : ∀ᶠ t in atTop, 0 < t ∧ 49 / 50 * κ * t ≤ cnt L t ∧ cnt L t ≤ 51 / 50 * κ * t := by
    filter_upwards [eventually_gt_atTop 0, (tendsto_card_ideals (L := L)).eventually
      (Ioo_mem_nhds (show 49 / 50 * κ < κ by linarith) (show κ < 51 / 50 * κ by linarith))]
      with t ht h
    exact ⟨ht, ((lt_div_iff₀ ht).1 h.1).le, ((div_lt_iff₀ ht).1 h.2).le⟩
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 hev
  have hE := cnt_nonneg (L := L) t₀
  have hup : ∀ t, 0 ≤ t → cnt L t ≤ 51 / 50 * κ * t + cnt L t₀ := fun t ht => by
    rcases le_total t t₀ with h | h
    · have : 0 ≤ 51 / 50 * κ * t := by positivity
      linarith [cnt_mono (L := L) h]
    · linarith [(ht₀ t h).2.2]
  refine ⟨51 / 50 * κ + cnt L t₀, cnt L t₀, by positivity, hE, fun t ht => ?_, hup,
    hev.mono fun t h => h.2.1⟩
  rcases lt_or_ge t 1 with h | h
  · rw [cnt, ideals_eq_empty h]; simp; positivity
  · nlinarith [hup t ht]

theorem Tsum_le {a C E : ℝ} (hC0 : 0 ≤ C) (hE : 0 ≤ E) (hC : ∀ t, 0 ≤ t → cnt L t ≤ C * t)
    (ha : ∀ t, 0 ≤ t → cnt L t ≤ a * t + E) {x : ℝ} (hx : 0 ≤ x) :
    Tsum L x ≤ a * x * mass L (primes L x) + E * (finrank ℚ L * (3 / 2 * x)) +
      2 * C * x * finrank ℚ L := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt x (one_lt_two (α := ℝ))
  have hP : ∀ q ∈ primes L x, Prime q ∧ N q ≤ x := fun q hq => mem_primes.1 hq
  have key : ∀ q ∈ primes L x, log (N q) * vsum q x ≤
      a * x * (log (N q) / N q) + E * log (N q) + 2 * C * x * (log (N q) / (rp q : ℝ) ^ 2) := by
    intro q hq
    have hq' := (hP q hq).1
    have h2 := two_le_N hq'
    have h0 : 0 < N q := by linarith
    have hr : (0 : ℝ) < rp q := Nat.cast_pos.2 (rp_prime hq').pos
    have hx' : 0 ≤ x / N q := by positivity
    have h1 := vsum_le hC0 hC hq' m _ hx' ((div_le_self hx (by linarith)).trans_lt hm)
    have h3 : x / N q / N q ≤ x / (rp q : ℝ) ^ 2 := by
      rw [div_div, ← sq]
      exact div_le_div_of_nonneg_left hx (by positivity) (pow_le_pow_left₀ hr.le (rp_le hq') 2)
    have h4 : vsum q x ≤ a * (x / N q) + E + 2 * C * (x / (rp q : ℝ) ^ 2) := by
      rw [vsum_rec hq']
      nlinarith [ha _ hx', mul_le_mul_of_nonneg_left h3 hC0]
    exact (mul_le_mul_of_nonneg_left h4 (log_N_nonneg q)).trans_eq (by ring)
  rw [Tsum_eq]
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (theta_le hx hP) hE))
    (mul_le_mul_of_nonneg_left (sum_sq_le fun q hq => (hP q hq).1) (by positivity))

theorem mertens_arith {κ x lK g l M c₁ c₂ T : ℝ} (hκ : 0 < κ) (hx : 0 < x) (hlK : 0 ≤ lK)
    (hg : 0 ≤ g) (hl : 100 * (lK + g + 1) ≤ l) (h₁ : 49 / 50 * κ * x ≤ c₁)
    (h₂ : c₂ ≤ κ / 50 * x) (h₃ : (c₁ - c₂) * (l - lK) ≤ T)
    (h₄ : T ≤ 51 / 50 * κ * x * M + κ * x * g) : 9 / 10 * l ≤ M := by
  have h5 : 24 / 25 * κ * x * (l - lK) ≤ (c₁ - c₂) * (l - lK) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h6 : κ * x * (24 / 25 * (l - lK) - g) ≤ κ * x * (51 / 50 * M) := by linarith
  have h7 := le_of_mul_le_mul_left h6 (by positivity)
  linarith

/-- **Mertens' first theorem, lower bound.** -/
theorem mass_ge : ∀ᶠ x in atTop, 9 / 10 * log x ≤ mass L (primes L x) := by
  obtain ⟨C, E, hC0, hE, hC, ha, hlo⟩ := cnt_bounds (L := L)
  have hκ : 0 < dedekindZeta_residue L := dedekindZeta_residue_pos L
  generalize dedekindZeta_residue L = κ at *
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 50 * C / κ + 1 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 50 * C / κ := by positivity
    linarith
  have hK0 : 0 < K := by linarith
  have hCK : C / K ≤ κ / 50 := by
    rw [div_le_iff₀ hK0, hKdef]
    have : κ / 50 * (50 * C / κ + 1) = C + κ / 50 := by field_simp
    linarith
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (E * (finrank ℚ L * (3 / 2)) + 2 * C * finrank ℚ L) / κ :=
    ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  filter_upwards [hlo, eventually_ge_atTop K,
    tendsto_log_atTop.eventually_ge_atTop (100 * (log K + G + 1))] with x hx hxK hlog
  have hx0 : 0 < x := by linarith
  have h1 := Tsum_ge (L := L) (div_pos hx0 hK0) (div_le_self hx0.le hK1)
  have h2 := Tsum_le hC0 hE hC ha hx0.le
  rw [log_div hx0.ne' hK0.ne'] at h1
  have h3 : cnt L (x / K) ≤ κ / 50 * x := by
    refine (hC _ (by positivity)).trans ?_
    rw [← mul_div_assoc, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hCK hx0.le
  refine mertens_arith hκ hx0 (log_nonneg hK1) hG0 hlog hx h3 h1 (h2.trans_eq ?_)
  rw [hG]; field_simp; ring

end CubicSupply.Zeta
end
