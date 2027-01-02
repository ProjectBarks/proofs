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

public import Mathlib

@[expose] public section

set_option linter.all false

/-!
# A uniform upper bound for the class number

For every `ε > 0` there is `C` such that every number field `K` of degree `n` satisfies
`h_K ≤ C ^ n * |d_K| ^ (1/2 + ε)`. This is the second claim of Lemma 4.2 of the written proof.
The argument is elementary: every ideal class contains an ideal of norm at most `2 ^ n √|d_K|`,
and partial sums of the Dedekind zeta function at `s > 1` are at most `C_s ^ n`.

`sum_wt_le_prod` and `rp_spec` are adapted from an earlier Lean development on quaternion groups from the same proof search.
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open NumberField Module Finset Ideal Real
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- The weight `N(I) ^ (-s)`. -/
noncomputable def wt (s : ℝ) (I : Ideal (𝓞 K)) : ℝ := ((absNorm I : ℝ) ^ s)⁻¹

theorem wt_nonneg (s : ℝ) (I : Ideal (𝓞 K)) : 0 ≤ wt s I :=
  inv_nonneg.2 (rpow_nonneg (Nat.cast_nonneg _) _)

theorem wt_mul (s : ℝ) (I J : Ideal (𝓞 K)) : wt s (I * J) = wt s I * wt s J := by
  rw [wt, wt, wt, map_mul, Nat.cast_mul, mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    mul_inv]

theorem two_le_absNorm {q : Ideal (𝓞 K)} (hq : Prime q) : 2 ≤ absNorm q := by
  have h0 : absNorm q ≠ 0 := mt absNorm_eq_zero_iff.mp hq.ne_zero
  have h1 : absNorm q ≠ 1 := mt absNorm_eq_one_iff.mp (isPrime_of_prime hq).ne_top
  omega

theorem inv_rpow_le_half {s x : ℝ} (hs : 1 ≤ s) (hx : 2 ≤ x) : (x ^ s)⁻¹ ≤ 1 / 2 := by
  have : x ≤ x ^ s := by
    simpa using rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) hs
  rw [one_div]; exact inv_anti₀ two_pos (hx.trans this)

theorem wt_le_half {s : ℝ} (hs : 1 ≤ s) {q : Ideal (𝓞 K)} (hq : Prime q) : wt s q ≤ 1 / 2 :=
  inv_rpow_le_half hs (by exact_mod_cast two_le_absNorm hq)

/-- `I` is nonzero and every prime divisor of `I` lies in `P`. -/
def Smooth (P : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : Prop :=
  I ≠ ⊥ ∧ ∀ q, Prime q → q ∣ I → q ∈ P

omit [NumberField K] in
theorem Smooth.of_dvd {P : Finset (Ideal (𝓞 K))} {I J : Ideal (𝓞 K)} (h : Smooth P I)
    (hd : J ∣ I) : Smooth P J :=
  ⟨fun h0 => h.1 (by rw [h0] at hd; exact zero_dvd_iff.1 hd), fun q hq hqJ => h.2 q hq (hqJ.trans hd)⟩

theorem Smooth.eq_top {I : Ideal (𝓞 K)} (h : Smooth ∅ I) : I = ⊤ := by
  by_contra h1
  obtain ⟨q, hq, hd⟩ := WfDvdMonoid.exists_irreducible_factor
    (mt isUnit_iff.1 h1) h.1
  exact notMem_empty q (h.2 q hq.prime hd)

open Classical in
theorem sum_wt_insert {s : ℝ} (hs : 1 ≤ s) {P : Finset (Ideal (𝓞 K))} {q : Ideal (𝓞 K)}
    (hq : Prime q) {A : ℝ}
    (ih : ∀ F : Finset (Ideal (𝓞 K)), (∀ I ∈ F, Smooth P I) → ∑ I ∈ F, wt s I ≤ A) (M : ℕ) :
    ∀ F : Finset (Ideal (𝓞 K)), (∀ I ∈ F, absNorm I ≤ M ∧ Smooth (insert q P) I) →
      (1 - wt s q) * ∑ I ∈ F, wt s I ≤ A := by
  have hpos : 0 < 1 - wt s q := by linarith [wt_le_half hs hq]
  have hq2 := two_le_absNorm hq
  induction M with
  | zero =>
    intro F hF
    have : F = ∅ := eq_empty_of_forall_notMem fun I hI => by
      have := hF I hI
      have : absNorm I ≠ 0 := mt absNorm_eq_zero_iff.mp this.2.1
      omega
    simpa [this] using ih ∅ (by simp)
  | succ M ihM =>
    intro F hF
    set F₀ := F.filter fun I => ¬ q ∣ I
    set F₁ := F.filter fun I => q ∣ I
    have h₀ : ∑ I ∈ F₀, wt s I ≤ A := ih F₀ fun I hI => by
      obtain ⟨hI, hIq⟩ := mem_filter.mp hI
      refine ⟨(hF I hI).2.1, fun r hr hrI => ?_⟩
      rcases mem_insert.mp ((hF I hI).2.2 r hr hrI) with rfl | h
      · exact absurd hrI hIq
      · exact h
    have hdiv : ∀ I ∈ F₁, ∃ m, I = q * m := fun I hI => (mem_filter.mp hI).2
    choose! m hm using hdiv
    have hmem : ∀ I ∈ F₁, I ∈ F := fun I hI => (mem_filter.mp hI).1
    have hinj : Set.InjOn m F₁ := fun a ha b hb h => by rw [hm a ha, hm b hb, h]
    have h₁ := ihM (F₁.image m) fun k hk => by
      obtain ⟨I, hI, rfl⟩ := mem_image.mp hk
      have hc := (hF I (hmem I hI)).2.of_dvd (Dvd.intro_left _ (hm I hI).symm)
      refine ⟨?_, hc⟩
      have hle := (hF I (hmem I hI)).1
      rw [hm I hI, map_mul] at hle
      have : absNorm (m I) ≠ 0 := mt absNorm_eq_zero_iff.mp hc.1
      have := Nat.mul_le_mul_right (absNorm (m I)) hq2
      omega
    rw [sum_image hinj] at h₁
    have hsum : ∑ I ∈ F₁, wt s I = wt s q * ∑ I ∈ F₁, wt s (m I) := by
      rw [mul_sum]
      refine sum_congr rfl fun I hI => ?_
      conv_lhs => rw [hm I hI]
      rw [wt_mul]
    have hsplit : ∑ I ∈ F, wt s I = ∑ I ∈ F₁, wt s I + ∑ I ∈ F₀, wt s I :=
      (sum_filter_add_sum_filter_not F _ _).symm
    rw [hsplit, hsum]
    have a1 := mul_le_mul_of_nonneg_left h₀ hpos.le
    have a2 := mul_le_mul_of_nonneg_left h₁ (wt_nonneg s q)
    linarith

/-- A finite Euler product bound. -/
theorem sum_wt_le_prod {s : ℝ} (hs : 1 ≤ s) (P : Finset (Ideal (𝓞 K)))
    (hP : ∀ q ∈ P, Prime q) (F : Finset (Ideal (𝓞 K))) (hF : ∀ I ∈ F, Smooth P I) :
    ∑ I ∈ F, wt s I ≤ ∏ q ∈ P, (1 - wt s q)⁻¹ := by
  classical
  induction P using Finset.induction_on generalizing F with
  | empty =>
    rw [prod_empty]
    refine (sum_le_sum_of_subset_of_nonneg (t := {⊤}) (fun I hI => ?_)
      fun _ _ _ => wt_nonneg s _).trans (by simp [wt])
    rw [mem_singleton]; exact (hF I hI).eq_top
  | insert q P hq ih =>
    have hq' := hP q (mem_insert_self _ _)
    rw [prod_insert hq, ← div_eq_inv_mul, le_div_iff₀' (by linarith [wt_le_half hs hq'])]
    exact sum_wt_insert hs hq' (ih fun r hr => hP r (mem_insert_of_mem hr)) (F.sup absNorm) F
      fun I hI => ⟨le_sup hI, hF I hI⟩

/-- The rational prime below a prime ideal. -/
noncomputable def rp (q : Ideal (𝓞 K)) : ℕ := (absNorm q).minFac

theorem rp_spec {q : Ideal (𝓞 K)} (hq : Prime q) :
    (rp q).Prime ∧ (rp q : 𝓞 K) ∈ q ∧ rp q ≤ absNorm q := by
  have := isPrime_of_prime hq
  have := IsPrime.isMaximal this hq.ne_zero
  obtain ⟨p, f, hf, hp, hpr, he⟩ := exists_prime_and_absNorm_eq_pow q
  have : rp q = p := by
    unfold rp; rw [he, Nat.pow_minFac hf.ne', hpr.minFac_eq]
  rw [this, he]
  exact ⟨hpr, hp, Nat.le_self_pow hf.ne' _⟩

/-- At most `[K:ℚ]` prime ideals lie above a rational prime. -/
theorem card_rp_le (P : Finset (Ideal (𝓞 K))) (hP : ∀ q ∈ P, Prime q) {p : ℕ} (hp : p.Prime) :
    (P.filter fun q => rp q = p).card ≤ finrank ℚ K := by
  classical
  set Q := P.filter fun q => rp q = p
  have hQ : ∀ q ∈ Q, Prime q ∧ rp q = p := fun q hq =>
    ⟨hP q (mem_filter.1 hq).1, (mem_filter.1 hq).2⟩
  have hd : ∏ q ∈ Q, q ∣ span {(p : 𝓞 K)} :=
    prod_primes_dvd _ (fun q hq => hQ q hq |>.1) fun q hq => by
      rw [dvd_span_singleton, ← (hQ q hq).2]; exact (rp_spec (hQ q hq).1).2.1
  have h1 := map_dvd absNorm hd
  rw [absNorm_span_natCast, RingOfIntegers.rank, map_prod] at h1
  refine (Nat.pow_le_pow_iff_right hp.one_lt).1 (le_trans ?_ (Nat.le_of_dvd (pow_pos hp.pos _) h1))
  rw [← prod_const]
  refine prod_le_prod fun q hq => ?_
  rw [← (hQ q hq).2]; exact (rp_spec (hQ q hq).1).2.2

/-- The value `ζ(s)` of the Riemann zeta function for real `s`. -/
noncomputable def rzeta (s : ℝ) : ℝ := ∑' m : ℕ, ((m : ℝ) ^ s)⁻¹

theorem rzeta_nonneg (s : ℝ) : 0 ≤ rzeta s :=
  tsum_nonneg fun _ => inv_nonneg.2 (rpow_nonneg (Nat.cast_nonneg _) _)

theorem sum_wt_primes_le {s : ℝ} (hs : 1 < s) (P : Finset (Ideal (𝓞 K)))
    (hP : ∀ q ∈ P, Prime q) : ∑ q ∈ P, wt s q ≤ finrank ℚ K * rzeta s := by
  classical
  have hsum : Summable fun m : ℕ => ((m : ℝ) ^ s)⁻¹ := summable_nat_rpow_inv.2 hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hsum.sum_le_tsum (P.image rp) fun _ _ => inv_nonneg.2 (rpow_nonneg (Nat.cast_nonneg _) _))
    (Nat.cast_nonneg _))
  rw [← sum_fiberwise_of_maps_to (g := rp) (t := P.image rp) fun q hq => mem_image_of_mem _ hq,
    mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨q₀, hq₀, rfl⟩ := mem_image.1 hp
  have hpr := (rp_spec (hP q₀ hq₀)).1
  calc ∑ q ∈ P.filter (fun q => rp q = rp q₀), wt s q
      ≤ ∑ _q ∈ P.filter (fun q => rp q = rp q₀), ((rp q₀ : ℝ) ^ s)⁻¹ := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨hq, e⟩ := mem_filter.1 hq
        rw [← e]
        exact inv_anti₀ (rpow_pos_of_pos (Nat.cast_pos.2 (rp_spec (hP q hq)).1.pos) _)
          (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 (rp_spec (hP q hq)).2.2) (by linarith))
    _ = (P.filter (fun q => rp q = rp q₀)).card * ((rp q₀ : ℝ) ^ s)⁻¹ := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_rp_le P hP hpr))
        (inv_nonneg.2 (rpow_nonneg (Nat.cast_nonneg _) _))

theorem inv_one_sub_le_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : (1 - x)⁻¹ ≤ exp (2 * x) := by
  refine le_trans ?_ (add_one_le_exp _)
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

/-- Partial sums of the Dedekind zeta function are at most exponential in the degree. -/
theorem sum_wt_le {s : ℝ} (hs : 1 < s) (F : Finset (Ideal (𝓞 K))) (hF : ∀ I ∈ F, I ≠ ⊥) :
    ∑ I ∈ F, wt s I ≤ exp (2 * rzeta s) ^ finrank ℚ K := by
  classical
  set P := F.biUnion fun I => (UniqueFactorizationMonoid.normalizedFactors I).toFinset
  have hP : ∀ q ∈ P, Prime q := fun q hq => by
    obtain ⟨I, -, hI⟩ := mem_biUnion.1 hq
    exact UniqueFactorizationMonoid.prime_of_normalized_factor q (Multiset.mem_toFinset.1 hI)
  have h := sum_wt_le_prod hs.le P hP F fun I hI => ⟨hF I hI, fun q hq hd =>
    mem_biUnion.2 ⟨I, hI, Multiset.mem_toFinset.2
      ((UniqueFactorizationMonoid.mem_normalizedFactors_iff (hF I hI)).2 ⟨hq, hd⟩)⟩⟩
  refine h.trans ?_
  calc ∏ q ∈ P, (1 - wt s q)⁻¹ ≤ ∏ q ∈ P, exp (2 * wt s q) :=
        prod_le_prod₀ (fun q hq => inv_nonneg.2 (by linarith [wt_le_half hs.le (hP q hq)]))
          fun q hq => inv_one_sub_le_exp (wt_nonneg s q) (wt_le_half hs.le (hP q hq))
    _ = exp (2 * ∑ q ∈ P, wt s q) := by rw [← exp_sum, mul_sum]
    _ ≤ exp (2 * (finrank ℚ K * rzeta s)) := by
        gcongr; exact sum_wt_primes_le hs P hP
    _ = _ := by rw [← exp_nat_mul]; ring_nf

/-- The number of nonzero ideals of norm at most `X` is at most `C_s ^ n X ^ s`. -/
theorem card_ideals_le {s X : ℝ} (hs : 1 < s) (hX : 0 ≤ X) (F : Finset (Ideal (𝓞 K)))
    (hF : ∀ I ∈ F, I ≠ ⊥ ∧ (absNorm I : ℝ) ≤ X) :
    (F.card : ℝ) ≤ exp (2 * rzeta s) ^ finrank ℚ K * X ^ s := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_wt_le hs F fun I hI => (hF I hI).1)
    (rpow_nonneg hX _))
  rw [sum_mul, card_eq_sum_ones, Nat.cast_sum]
  refine sum_le_sum fun I hI => ?_
  have h0 : (0 : ℝ) < absNorm I :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt absNorm_eq_zero_iff.mp (hF I hI).1))
  rw [Nat.cast_one, wt, ← div_eq_inv_mul, one_le_div (rpow_pos_of_pos h0 _)]
  exact rpow_le_rpow h0.le (hF I hI).2 (by linarith)

theorem one_le_abs_discr : (1 : ℝ) ≤ |(discr K : ℝ)| := by
  rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero K)

/-- Minkowski's bound in the form `N(I) ≤ 2 ^ n √|d_K|`. -/
theorem exists_small_ideal (C : ClassGroup (𝓞 K)) :
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧
      (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ 2 ^ finrank ℚ K * √|(discr K : ℝ)| := by
  obtain ⟨I, hI, h⟩ := exists_ideal_in_class_of_norm_le C
  refine ⟨I, hI, h.trans ?_⟩
  have hn : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have h1 : (4 / π) ^ InfinitePlace.nrComplexPlaces K ≤ 2 ^ finrank ℚ K := by
    have hpi : 4 / π ≤ 2 := by rw [div_le_iff₀ pi_pos]; linarith [pi_gt_three]
    refine (pow_le_pow_left₀ (by positivity) hpi _).trans (pow_le_pow_right₀ one_le_two ?_)
    have := InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  have h2 : ((finrank ℚ K).factorial : ℝ) / (finrank ℚ K : ℝ) ^ finrank ℚ K ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.factorial_le_pow _
  refine mul_le_mul h1 ?_ (by positivity) (by positivity)
  exact mul_le_of_le_one_left (sqrt_nonneg _) h2

/-- **Upper bound for the class number, uniform in the degree.** -/
theorem classNumber_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type*) [Field K] [NumberField K],
      (classNumber K : ℝ) ≤ C ^ finrank ℚ K * |(discr K : ℝ)| ^ (1 / 2 + ε) := by
  set s : ℝ := 1 + 2 * ε
  have hs : 1 < s := by simp only [s]; linarith
  refine ⟨exp (2 * rzeta s) * 2 ^ s, by positivity, fun K _ _ => ?_⟩
  classical
  choose I hI hle using exists_small_ideal (K := K)
  have hinj : Function.Injective fun C => (I C : Ideal (𝓞 K)) := fun C D h => by
    rw [← hI C, ← hI D, Subtype.ext h]
  have hD := one_le_abs_discr (K := K)
  have h := card_ideals_le (X := 2 ^ finrank ℚ K * √|(discr K : ℝ)|) hs (by positivity) (univ.image fun C => (I C : Ideal (𝓞 K)))
    fun J hJ => by
      obtain ⟨C, -, rfl⟩ := mem_image.1 hJ
      exact ⟨nonZeroDivisors.coe_ne_zero _, hle C⟩
  rw [card_image_of_injective _ hinj, card_univ] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_rpow (by positivity) (sqrt_nonneg _), ← rpow_natCast_mul (by norm_num),
    sqrt_eq_rpow, ← rpow_mul (by linarith), mul_pow, ← rpow_mul_natCast (by norm_num),
    mul_assoc]
  rw [mul_comm s]; congr 3
  show 1 / 2 * (1 + 2 * ε) = _; ring

end LieArith
