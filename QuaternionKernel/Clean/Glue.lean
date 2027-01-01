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

public import QuaternionKernel.Clean.Assemble

/-!
# Boxes and the hypotheses on the modulus
-/

@[expose] public section

namespace QuaternionKernel.Clean

open Finset Real Filter
open scoped Finset
set_option linter.style.openClassical false
open scoped Classical

noncomputable section

open NumberField Ideal IsDedekindDomain
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K]

variable (K) in
/-- The boxes of `K` with Lemma 7. -/
def boxRegions : Regions K (Boxes.Box K) where
  pts := Boxes.Box.pts
  size := Boxes.Box.size
  mem B I c z _ := by simp
  size_nonneg B I _ := B.size_nonneg I
  size_mul B J I _ _ := B.size_mul J I
  C := (Boxes.statements K).count.choose
  C_nonneg := (Boxes.statements K).count.choose_spec.1
  count := (Boxes.statements K).count.choose_spec.2

/-- If `(x) = r n` with `r` supported on the primes of `M` and `n` prime to `M`, then `n` is
the part of `(x)` prime to `M`. -/
lemma isPart_of {M r n : Ideal (𝓞 K)} {x : 𝓞 K} (hx : x ≠ 0) (he : span {x} = r * n)
    (hr : ∀ q, Prime q → q ∣ r → q ∣ M) (hn : Disj n M) : Inst.IsPart M n x := by
  have h0 : r * n ≠ 0 := he ▸ fun h => hx (span_singleton_eq_bot.1 h)
  have hn0 := right_ne_zero_of_mul h0
  refine ⟨hn0, hn, fun a ha haM => ⟨fun h => dvd_span.1 (he ▸ dvd_mul_of_dvd_right h r),
    fun h => ?_⟩⟩
  rw [← dvd_span, he] at h
  exact dvd_of_dvd_mul_of_disj ha (fun q hq h1 h2 => haM q hq h1 (hr q hq h2)) h

lemma isPart_self {M : Ideal (𝓞 K)} {x : 𝓞 K} (hx : x ≠ 0) (hn : Disj (span {x}) M) :
    Inst.IsPart M (span {x}) x :=
  isPart_of hx (one_mul _).symm (fun _ hq h => absurd h hq.not_dvd_one) hn

/-- A prime ideal of norm below 5 divides 6. -/
lemma six_mem {q : Ideal (𝓞 K)} (hq : Prime q) (h5 : absNorm q < 5) : (6 : 𝓞 K) ∈ q := by
  have := (isPrime_of_prime hq).isMaximal hq.ne_zero
  obtain ⟨p, n, hn, hpq, hp, he⟩ := exists_prime_and_absNorm_eq_pow q
  have hp5 : p < 5 := (Nat.le_self_pow hn.ne' p).trans_lt (he ▸ h5)
  have : p ∣ 6 := by
    interval_cases p
    all_goals first | decide | exact absurd hp (by decide)
  obtain ⟨k, hk⟩ := this
  have : (6 : 𝓞 K) = p * k := by exact_mod_cast congrArg (Nat.cast : ℕ → 𝓞 K) hk
  rw [this]; exact mul_mem_right _ _ hpq

lemma disj_iff {n M : Ideal (𝓞 K)} {T : HeightOneSpectrum (𝓞 K) → Prop}
    (hT : ∀ v, v.asIdeal ∣ M ↔ T v) : Disj n M ↔ ∀ v, T v → ¬ v.asIdeal ∣ n :=
  ⟨fun h v hv hd => h _ v.prime hd ((hT v).2 hv), fun h _ hq hd hqM =>
    h (HeightOneSpectrum.ofPrime hq) ((hT (HeightOneSpectrum.ofPrime hq)).1 hqM) hd⟩

lemma disj_iff_not_le {n M : Ideal (𝓞 K)} {T : HeightOneSpectrum (𝓞 K) → Prop}
    (hT : ∀ v, v.asIdeal ∣ M ↔ T v) : Disj n M ↔ ∀ v, T v → ¬ n ≤ v.asIdeal := by
  simp only [disj_iff hT, dvd_iff_le]

lemma forall_prime {p : Ideal (𝓞 K) → Prop} (h : ∀ v : HeightOneSpectrum (𝓞 K), p v.asIdeal) :
    ∀ q, Prime q → p q := fun _ hq => h (HeightOneSpectrum.ofPrime hq)

lemma suppM_of {M : Ideal (𝓞 K)} {A : 𝓞 K}
    (h : ∀ v : HeightOneSpectrum (𝓞 K), A ∈ v.asIdeal → v.asIdeal ∣ M) : SuppM M A :=
  forall_prime h

/-- Choose `m` so that `b / 2^m ≤ θ`. -/
lemma exists_m (b : ℝ) (m₀ : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ m, m₀ < m ∧ ∀ g : ℝ, 0 < g → (2 : ℝ) ^ m ≤ b * g → 1 / g ≤ θ := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (b / θ) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨max m m₀ + 1, by omega, fun g hg h => ?_⟩
  have h1 : (2 : ℝ) ^ m ≤ 2 ^ (max m m₀ + 1) := pow_le_pow_right₀ one_le_two (by omega)
  rw [div_lt_iff₀ hθ] at hm
  rw [div_le_iff₀ hg]
  by_contra hc
  have h2 : θ * g < 1 := not_le.1 hc
  have h3 : (2 : ℝ) ^ m * θ ≤ b * (θ * g) := by nlinarith
  rcases le_or_gt b 0 with hb | hb
  · nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) m]
  · nlinarith

lemma outIdl_mul (T : Finset (Place K)) {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) :
    outIdl T (x * y) = outIdl T x * outIdl T y := by
  have h : ∀ {x : 𝓞 K}, x ≠ 0 → (span {x} : Ideal (𝓞 K)) ≠ 0 := fun h e =>
    h (span_singleton_eq_bot.1 e)
  rw [outIdl, outIdl, outIdl, ← span_singleton_mul_span_singleton,
    UniqueFactorizationMonoid.normalizedFactors_mul (h hx) (h hy), Multiset.filter_add,
    Multiset.prod_add]

lemma outIdl_eq {T : Finset (Place K)} {x : 𝓞 K} (h : PrimeTo T (span {x})) :
    outIdl T x = span {x} := by
  rw [outIdl, Multiset.filter_eq_self.2, prod_normalizedFactors_eq_self h.1]
  intro p hp hT
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hT
  exact h.2 v hv (dvd_iff_le.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp))

lemma dvd_prodV {T : Finset (Place K)} {v : Place K} (h : v.asIdeal ∣ prodV T) : v ∈ T := by
  obtain ⟨w, hw, hd⟩ := v.prime.exists_mem_finset_dvd h
  rwa [HeightOneSpectrum.ext (associated_iff_eq.1 (v.prime.associated_of_dvd w.prime hd))]

lemma notMem_of_unitSq {v : Place K} {x : 𝓞 K} (h : UnitSq v x) : x ∉ v.asIdeal := fun hx => by
  obtain ⟨a, d, ha, -, e, -⟩ := h
  have : x * d = a := RingOfIntegers.coe_injective (by simpa using e)
  exact ha (this ▸ mul_mem_right d _ hx)

lemma expo_mul (v : Place K) {T : Finset (Place K)} (hv : v ∉ T) {I : Ideal (𝓞 K)}
    (hI : I ≠ 0) : expo v (prodV T * I) = expo v I := by
  have hT : prodV T ≠ 0 := prod_ne_zero_iff.2 fun v _ => v.ne_bot
  rw [expo, expo, UniqueFactorizationMonoid.normalizedFactors_mul hT hI, Multiset.count_add,
    Multiset.count_eq_zero.2 fun hm =>
      hv (dvd_prodV (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hm)), zero_add]

lemma ordv_eq_expo (v : Place K) {x : 𝓞 K} (hx : x ≠ 0) : ordv v x = expo v (span {x}) := by
  change -WithZero.log (v.valuation K (algebraMap (𝓞 K) K x)) = _
  rw [v.valuation_of_algebraMap, v.intValuation_if_neg hx, WithZero.log_exp, neg_neg,
    expo, count_associates_factors_eq (fun h => hx (span_singleton_eq_bot.1 h)) v.isPrime
      v.ne_bot]

end

end QuaternionKernel.Clean
