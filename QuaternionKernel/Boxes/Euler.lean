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

public import QuaternionKernel.Boxes.IdealCount

/-!
# Prime ideals and a finite Euler product
-/

@[expose] public section

namespace QuaternionKernel.Boxes

open NumberField Ideal Finset Real IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

theorem two_le_absNorm_prime (q : HeightOneSpectrum (𝓞 K)) : 2 ≤ absNorm q.asIdeal := by
  have h0 : absNorm q.asIdeal ≠ 0 := mt absNorm_eq_zero_iff.mp q.ne_bot
  have h1 : absNorm q.asIdeal ≠ 1 := mt absNorm_eq_one_iff.mp q.isPrime.ne_top
  omega

theorem two_le_absNorm_prime' (q : HeightOneSpectrum (𝓞 K)) : (2 : ℝ) ≤ absNorm q.asIdeal := by
  exact_mod_cast two_le_absNorm_prime q

theorem one_sub_inv_pos (q : HeightOneSpectrum (𝓞 K)) :
    0 < 1 - 1 / (absNorm q.asIdeal : ℝ) := by
  have := two_le_absNorm_prime' q
  rw [sub_pos, div_lt_one (by linarith)]; linarith

variable (K)

open scoped Classical in
/-- The prime ideals of absolute norm less than `y`. -/
noncomputable def primesBelow (y : ℝ) : Finset (HeightOneSpectrum (𝓞 K)) :=
  ((Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) ⌊y⌋₊).toFinset).filter
    fun q => (absNorm q.asIdeal : ℝ) < y

variable {K}

@[simp] theorem mem_primesBelow {y : ℝ} {q : HeightOneSpectrum (𝓞 K)} :
    q ∈ primesBelow K y ↔ (absNorm q.asIdeal : ℝ) < y := by
  classical
  unfold primesBelow
  rw [mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨Nat.le_floor h.le, h⟩⟩

/-- The prime ideals whose absolute norm lies in `[y, y']`. -/
noncomputable def primesIcc (K : Type*) [Field K] [NumberField K] (y y' : ℝ) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  ((Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) ⌊y'⌋₊).toFinset).filter
    fun q => y ≤ (absNorm q.asIdeal : ℝ) ∧ (absNorm q.asIdeal : ℝ) ≤ y'

@[simp] theorem mem_primesIcc {y y' : ℝ} {q : HeightOneSpectrum (𝓞 K)} :
    q ∈ primesIcc K y y' ↔ y ≤ (absNorm q.asIdeal : ℝ) ∧ (absNorm q.asIdeal : ℝ) ≤ y' := by
  unfold primesIcc
  rw [mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨Nat.le_floor h.2, h⟩⟩

/-- Every prime divisor of the nonzero ideal `n` lies in `P`. -/
def ComposedOf (P : Finset (HeightOneSpectrum (𝓞 K))) (n : Ideal (𝓞 K)) : Prop :=
  n ≠ ⊥ ∧ ∀ q : HeightOneSpectrum (𝓞 K), n ≤ q.asIdeal → q ∈ P

omit [NumberField K] in
theorem ComposedOf.of_dvd {P : Finset (HeightOneSpectrum (𝓞 K))} {n m : Ideal (𝓞 K)}
    (h : ComposedOf P n) (hm : m ∣ n) : ComposedOf P m := by
  refine ⟨fun h0 => h.1 ?_, fun q hq => h.2 q ((le_of_dvd hm).trans hq)⟩
  obtain ⟨k, rfl⟩ := hm
  simp [h0]

theorem ComposedOf.eq_top {n : Ideal (𝓞 K)} (h : ComposedOf ∅ n) : n = ⊤ := by
  by_contra hn
  obtain ⟨q, hq⟩ := (HeightOneSpectrum.ideal_ne_top_iff_exists
    (RingOfIntegers.not_isField K) n).mp hn
  simpa using h.2 q hq

open scoped Classical in
/-- Removing one prime from an Euler product. -/
theorem sum_inv_mul_le_of_insert {P : Finset (HeightOneSpectrum (𝓞 K))}
    {q : HeightOneSpectrum (𝓞 K)} {A : ℝ}
    (ih : ∀ F : Finset (Ideal (𝓞 K)), (∀ n ∈ F, ComposedOf P n) →
      ∑ n ∈ F, 1 / (absNorm n : ℝ) ≤ A) (M : ℕ) :
    ∀ F : Finset (Ideal (𝓞 K)), (∀ n ∈ F, absNorm n ≤ M ∧ ComposedOf (insert q P) n) →
      (1 - 1 / (absNorm q.asIdeal : ℝ)) * ∑ n ∈ F, 1 / (absNorm n : ℝ) ≤ A := by
  have hpos := one_sub_inv_pos q
  have hq2 := two_le_absNorm_prime q
  have hq0 : (0 : ℝ) < absNorm q.asIdeal := by linarith [two_le_absNorm_prime' q]
  induction M with
  | zero =>
    intro F hF
    have : F = ∅ := eq_empty_of_forall_notMem fun n hn => by
      have := hF n hn
      have : absNorm n ≠ 0 := mt absNorm_eq_zero_iff.mp this.2.1
      omega
    simpa [this] using ih ∅ (by simp)
  | succ M ihM =>
    intro F hF
    set F₀ := F.filter fun n => ¬ n ≤ q.asIdeal
    set F₁ := F.filter fun n => n ≤ q.asIdeal
    have h₀ : ∑ n ∈ F₀, 1 / (absNorm n : ℝ) ≤ A := ih F₀ fun n hn => by
      obtain ⟨hn, hnq⟩ := mem_filter.mp hn
      refine ⟨(hF n hn).2.1, fun r hr => ?_⟩
      rcases mem_insert.mp ((hF n hn).2.2 r hr) with rfl | h
      · exact absurd hr hnq
      · exact h
    have hdiv : ∀ n ∈ F₁, ∃ m, n = q.asIdeal * m := fun n hn =>
      dvd_iff_le.mpr (mem_filter.mp hn).2
    choose! m hm using hdiv
    have hmem : ∀ n ∈ F₁, n ∈ F := fun n hn => (mem_filter.mp hn).1
    have hinj : Set.InjOn m F₁ := fun a ha b hb h => by rw [hm a ha, hm b hb, h]
    have h₁ := ihM (F₁.image m) fun k hk => by
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
      have hc := (hF n (hmem n hn)).2.of_dvd (Dvd.intro_left _ (hm n hn).symm)
      refine ⟨?_, hc⟩
      have hle := (hF n (hmem n hn)).1
      rw [hm n hn, map_mul] at hle
      have : absNorm (m n) ≠ 0 := mt absNorm_eq_zero_iff.mp hc.1
      have := Nat.mul_le_mul_right (absNorm (m n)) hq2
      omega
    rw [sum_image hinj] at h₁
    have hsum : ∑ n ∈ F₁, 1 / (absNorm n : ℝ) =
        1 / (absNorm q.asIdeal : ℝ) * ∑ n ∈ F₁, 1 / (absNorm (m n) : ℝ) := by
      rw [mul_sum]
      refine sum_congr rfl fun n hn => ?_
      conv_lhs => rw [hm n hn]
      rw [map_mul, Nat.cast_mul]; ring
    have hsplit : ∑ n ∈ F, 1 / (absNorm n : ℝ) =
        ∑ n ∈ F₁, 1 / (absNorm n : ℝ) + ∑ n ∈ F₀, 1 / (absNorm n : ℝ) :=
      (sum_filter_add_sum_filter_not F _ _).symm
    rw [hsplit, hsum]
    have hi : (0 : ℝ) ≤ 1 / (absNorm q.asIdeal : ℝ) := by positivity
    have a1 := mul_le_mul_of_nonneg_left h₀ hpos.le
    have a2 := mul_le_mul_of_nonneg_left h₁ hi
    linarith

/-- A finite sum of `1 / N(n)` over ideals composed of the primes in `P` is at most the
corresponding Euler product. -/
theorem sum_inv_le_prod (P : Finset (HeightOneSpectrum (𝓞 K))) (F : Finset (Ideal (𝓞 K)))
    (hF : ∀ n ∈ F, ComposedOf P n) :
    ∑ n ∈ F, 1 / (absNorm n : ℝ) ≤ ∏ q ∈ P, (1 - 1 / (absNorm q.asIdeal : ℝ))⁻¹ := by
  classical
  induction P using Finset.induction_on generalizing F with
  | empty =>
    rw [prod_empty]
    refine (sum_le_sum_of_subset_of_nonneg (t := {⊤}) (fun n hn => ?_)
      fun _ _ _ => by positivity).trans (by simp)
    rw [mem_singleton]; exact (hF n hn).eq_top
  | insert q P hq ih =>
    rw [prod_insert hq, ← div_eq_inv_mul, le_div_iff₀' (one_sub_inv_pos q)]
    exact sum_inv_mul_le_of_insert ih (F.sup absNorm) F fun n hn => ⟨le_sup hn, hF n hn⟩

variable (K)

/-- Upper bound for `∏_{N(q) < y} (1 - 1 / N(q))`. -/
theorem exists_prod_primesBelow_le :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
      ∏ q ∈ primesBelow K y, (1 - 1 / (absNorm q.asIdeal : ℝ)) ≤ C / log y := by
  obtain ⟨c, hc, h⟩ := exists_le_idealInvSum K
  refine ⟨2 / c, by positivity, fun y hy => ?_⟩
  have hl : 0 < log y := log_pos (by linarith)
  have hpos : 0 < ∏ q ∈ primesBelow K y, (1 - 1 / (absNorm q.asIdeal : ℝ)) :=
    prod_pos fun q _ => one_sub_inv_pos q
  set t := √y
  have ht1 : 1 ≤ t := one_le_sqrt.mpr (by linarith)
  have hty : t < y := (sqrt_lt' (by linarith)).mpr (by nlinarith)
  have hlt : log t = log y / 2 := log_sqrt (by linarith)
  have hsum := sum_inv_le_prod (primesBelow K y) (idealsLE K t) fun n hn => by
    obtain ⟨h0, h1⟩ := mem_idealsLE.mp hn
    refine ⟨h0, fun q hq => mem_primesBelow.mpr ?_⟩
    have : absNorm q.asIdeal ≤ absNorm n :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (mt absNorm_eq_zero_iff.mp h0))
        (absNorm_dvd_absNorm_of_le hq)
    exact lt_of_le_of_lt ((Nat.cast_le.mpr this).trans h1) hty
  rw [prod_inv_distrib] at hsum
  have key : c * log y / 2 ≤ (∏ q ∈ primesBelow K y, (1 - 1 / (absNorm q.asIdeal : ℝ)))⁻¹ := by
    have := (h t ht1).trans hsum
    rw [hlt] at this
    linarith
  rw [le_inv_comm₀ (by positivity) hpos] at key
  refine key.trans_eq ?_
  field_simp

end QuaternionKernel.Boxes
