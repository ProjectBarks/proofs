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

/-!
# Ideals of bounded norm and reciprocal sums
-/

@[expose] public section

namespace QuaternionKernel.Ideals

open Finset Real NumberField Ideal
set_option linter.style.openClassical false
open scoped Finset Classical nonZeroDivisors

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-- The absolute norm of an ideal, as a real number. -/
def nm (n : Ideal (𝓞 K)) : ℝ := (absNorm n : ℝ)

lemma nm_nonneg (n : Ideal (𝓞 K)) : 0 ≤ nm n := Nat.cast_nonneg _

lemma nm_mul (a b : Ideal (𝓞 K)) : nm (a * b) = nm a * nm b := by simp [nm]

lemma nm_pow (a : Ideal (𝓞 K)) (k : ℕ) : nm (a ^ k) = nm a ^ k := by simp [nm]

lemma nm_one : nm (1 : Ideal (𝓞 K)) = 1 := by simp [nm]

lemma nm_prod {ι : Type*} (s : Finset ι) (f : ι → Ideal (𝓞 K)) :
    nm (∏ i ∈ s, f i) = ∏ i ∈ s, nm (f i) := by simp [nm]

lemma one_le_nm {n : Ideal (𝓞 K)} (hn : n ≠ 0) : 1 ≤ nm n := by
  have : absNorm n ≠ 0 := fun h => hn (absNorm_eq_zero_iff.1 h)
  unfold nm; exact_mod_cast Nat.one_le_iff_ne_zero.2 this

lemma nm_pos {n : Ideal (𝓞 K)} (hn : n ≠ 0) : 0 < nm n := lt_of_lt_of_le one_pos (one_le_nm hn)

lemma two_le_nm {q : Ideal (𝓞 K)} (hq : Prime q) : 2 ≤ nm q := by
  have h0 : absNorm q ≠ 0 := fun h => hq.ne_zero (absNorm_eq_zero_iff.1 h)
  have h1 : absNorm q ≠ 1 := fun h => hq.not_isUnit (isUnit_iff.2 (absNorm_eq_one_iff.1 h))
  unfold nm; exact_mod_cast (by omega : 2 ≤ absNorm q)

lemma nm_le_of_dvd {a b : Ideal (𝓞 K)} (hb : b ≠ 0) (h : a ∣ b) : nm a ≤ nm b := by
  have : absNorm b ≠ 0 := fun h => hb (absNorm_eq_zero_iff.1 h)
  unfold nm; exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero this) (map_dvd absNorm h)

variable (K) in
/-- Nonzero ideals of norm at most `y`. -/
def idealsLE (y : ℕ) : Finset (Ideal (𝓞 K)) :=
  {n ∈ (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) y).toFinset | n ≠ 0}

lemma mem_idealsLE {y : ℕ} {n : Ideal (𝓞 K)} : n ∈ idealsLE K y ↔ n ≠ 0 ∧ absNorm n ≤ y := by
  simp [idealsLE, and_comm]

/-- `∑_{n ∈ F} 1 / N n`. -/
def rsum (F : Finset (Ideal (𝓞 K))) : ℝ := ∑ n ∈ F, 1 / nm n

lemma rsum_nonneg (F : Finset (Ideal (𝓞 K))) : 0 ≤ rsum F :=
  sum_nonneg fun n _ => div_nonneg zero_le_one (nm_nonneg n)

lemma rsum_mono {F G : Finset (Ideal (𝓞 K))} (h : F ⊆ G) : rsum F ≤ rsum G :=
  sum_le_sum_of_subset_of_nonneg h fun n _ _ => div_nonneg zero_le_one (nm_nonneg n)

/-! ### Prime factors -/

/-- The set of prime factors of an ideal. -/
def pf (n : Ideal (𝓞 K)) : Finset (Ideal (𝓞 K)) :=
  (UniqueFactorizationMonoid.normalizedFactors n).toFinset

lemma mem_pf {q n : Ideal (𝓞 K)} : q ∈ pf n ↔ Prime q ∧ q ∣ n ∧ n ≠ 0 := by
  rw [pf, Multiset.mem_toFinset]
  by_cases hn : n = 0
  · subst hn; simp [show UniqueFactorizationMonoid.normalizedFactors (⊥ : Ideal (𝓞 K)) = 0 from UniqueFactorizationMonoid.normalizedFactors_zero]
  · rw [UniqueFactorizationMonoid.mem_normalizedFactors_iff hn]
    exact ⟨fun h => ⟨h.1, h.2, hn⟩, fun h => ⟨h.1, h.2.1⟩⟩

lemma exists_prime_dvd {n : Ideal (𝓞 K)} (h0 : n ≠ 0) (h1 : n ≠ 1) : ∃ q, Prime q ∧ q ∣ n :=
  WfDvdMonoid.exists_irreducible_factor (mt isUnit_iff_eq_one.1 h1) h0 |>.imp fun _ h =>
    ⟨h.1.prime, h.2⟩

/-- `n` is nonzero and all its prime factors have norm at least `w`. -/
def Rough (w : ℝ) (n : Ideal (𝓞 K)) : Prop := n ≠ 0 ∧ ∀ q, Prime q → q ∣ n → w ≤ nm q

lemma Rough.of_dvd {w : ℝ} {m n : Ideal (𝓞 K)} (h : Rough w n) (hm : m ∣ n) : Rough w m :=
  ⟨ne_zero_of_dvd_ne_zero h.1 hm, fun q hq hqm => h.2 q hq (hqm.trans hm)⟩

lemma Rough.le {w : ℝ} {n : Ideal (𝓞 K)} (h : Rough w n) (hn : n ≠ 1) : w ≤ nm n := by
  obtain ⟨q, hq, hd⟩ := exists_prime_dvd h.1 hn
  exact (h.2 q hq hd).trans (nm_le_of_dvd h.1 hd)

lemma Rough.mul {w : ℝ} {m n : Ideal (𝓞 K)} (hm : Rough w m) (hn : Rough w n) :
    Rough w (m * n) :=
  ⟨mul_ne_zero hm.1 hn.1, fun q hq hd => (hq.dvd_or_dvd hd).elim (hm.2 q hq) (hn.2 q hq)⟩

lemma rough_one (w : ℝ) : Rough w (1 : Ideal (𝓞 K)) :=
  ⟨one_ne_zero, fun _ hq hd => absurd hd hq.not_dvd_one⟩

/-- Split `n` into the part supported on primes satisfying `p` and the rest. -/
lemma exists_split (p : Ideal (𝓞 K) → Prop) {n : Ideal (𝓞 K)} (hn : n ≠ 0) :
    ∃ a b, n = a * b ∧ (∀ q, Prime q → q ∣ a → p q) ∧ ∀ q, Prime q → q ∣ b → ¬ p q := by
  set s := UniqueFactorizationMonoid.normalizedFactors n
  have hs : s.prod = n := Ideal.prod_normalizedFactors_eq_self hn
  have key : ∀ (t : Ideal (𝓞 K) → Prop) [DecidablePred t] q, Prime q →
      q ∣ (s.filter t).prod → t q := by
    intro t _ q hq hd
    obtain ⟨r, hr, hqr⟩ := hq.exists_mem_multiset_dvd hd
    rw [Multiset.mem_filter] at hr
    have hr' := UniqueFactorizationMonoid.prime_of_normalized_factor r hr.1
    rw [associated_iff_eq.1 (hq.associated_of_dvd hr' hqr)]; exact hr.2
  refine ⟨(s.filter p).prod, (s.filter fun q => ¬ p q).prod, ?_, key p, key _⟩
  rw [← Multiset.prod_add, Multiset.filter_add_not, hs]

/-- If `a` and `b` share no prime factor, then `a ∣ b * c` gives `a ∣ c`. -/
lemma dvd_of_dvd_mul_of_disj {a b c : Ideal (𝓞 K)} (ha : a ≠ 0)
    (h : ∀ q, Prime q → q ∣ a → ¬ q ∣ b) (hd : a ∣ b * c) : a ∣ c :=
  UniqueFactorizationMonoid.dvd_of_dvd_mul_right_of_no_prime_factors ha
    (fun h1 h2 hq => h _ hq h1 h2) hd

/-- Products of ideals with disjoint sets of allowed prime factors determine the factors. -/
lemma eq_of_mul_eq_mul {a b c d : Ideal (𝓞 K)} (ha : a ≠ 0) (hc : c ≠ 0)
    (h1 : ∀ q, Prime q → q ∣ a → ¬ q ∣ d) (h2 : ∀ q, Prime q → q ∣ c → ¬ q ∣ b)
    (h : a * b = c * d) : a = c ∧ b = d := by
  have hac : a = c := dvd_antisymm
    (dvd_of_dvd_mul_of_disj ha h1 ⟨b, by rw [mul_comm d, ← h]⟩)
    (dvd_of_dvd_mul_of_disj hc h2 ⟨d, by rw [mul_comm b, h]⟩)
  subst hac
  exact ⟨rfl, mul_left_cancel₀ ha h⟩

/-! ### Counting ideals -/

lemma card_idealsLE (y : ℕ) : (#(idealsLE K y) : ℝ) =
    Nat.card (Subtype fun I : (Ideal (𝓞 K))⁰ => (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (y : ℝ)) := by
  have : Nat.card (Subtype fun I : (Ideal (𝓞 K))⁰ => (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (y : ℝ)) =
      #(idealsLE K y) := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr ⟨fun I => ⟨I.1.1, mem_idealsLE.2
      ⟨nonZeroDivisors.coe_ne_zero _, by exact_mod_cast I.2⟩⟩, fun I =>
      ⟨⟨I.1, mem_nonZeroDivisors_of_ne_zero (mem_idealsLE.1 I.2).1⟩,
        by exact_mod_cast (mem_idealsLE.1 I.2).2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [this]

variable (K) in
/-- The number of ideals of norm at most `y` is comparable to `y`. -/
lemma card_idealsLE_bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y : ℕ, 1 ≤ y →
    c * y ≤ #(idealsLE K y) ∧ (#(idealsLE K y) : ℝ) ≤ C * y := by
  have ht := (NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop
  have hκ := dedekindZeta_residue_pos K
  rw [dedekindZeta_residue_def] at hκ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (ht.eventually (Ioo_mem_nhds (half_lt_self hκ) (lt_two_mul_self hκ)))
  set κ := dedekindZeta_residue K with hκdef
  rw [dedekindZeta_residue_def] at hκdef
  set M := max N 1 with hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast le_max_right N 1
  have hbig : ∀ y : ℕ, M ≤ y → κ / 2 * y ≤ #(idealsLE K y) ∧ (#(idealsLE K y) : ℝ) ≤ 2 * κ * y := by
    intro y hy
    have hy0 : (0 : ℝ) < y := by exact_mod_cast (lt_of_lt_of_le one_pos ((le_max_right N 1).trans hy))
    obtain ⟨h1, h2⟩ := hN y ((le_max_left N 1).trans hy)
    simp only [Function.comp_apply] at h1 h2
    rw [← card_idealsLE, ← hκdef] at h1 h2
    exact ⟨((lt_div_iff₀ hy0).1 h1).le, ((div_lt_iff₀ hy0).1 h2).le⟩
  rw [← hκdef] at hκ
  refine ⟨min (κ / 2) (1 / M), 2 * κ * M, by positivity, by positivity, fun y hy => ?_⟩
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  rcases le_total M y with h | h
  · obtain ⟨h1, h2⟩ := hbig y h
    refine ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)) h1,
      h2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hM1) (by linarith)
  · have hsub : idealsLE K y ⊆ idealsLE K M := fun n hn => by
      rw [mem_idealsLE] at hn ⊢; exact ⟨hn.1, hn.2.trans h⟩
    have hyM : (y : ℝ) ≤ M := by exact_mod_cast h
    have hone : (1 : ℝ) ≤ #(idealsLE K y) := by
      exact_mod_cast card_pos.2 ⟨1, mem_idealsLE.2 ⟨one_ne_zero, by simpa using hy⟩⟩
    constructor
    · calc min (κ / 2) (1 / M) * y ≤ 1 / M * y := by gcongr; exact min_le_right _ _
        _ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one (by linarith)]; linarith
        _ ≤ _ := hone
    · calc (#(idealsLE K y) : ℝ) ≤ #(idealsLE K M) := by exact_mod_cast card_le_card hsub
        _ ≤ 2 * κ * M := (hbig M le_rfl).2
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hy1

/-! ### Harmonic sums -/

lemma rsum_idealsLE_succ (y : ℕ) : rsum (idealsLE K (y + 1)) =
    rsum (idealsLE K y) + ((#(idealsLE K (y + 1)) : ℝ) - #(idealsLE K y)) / (y + 1) := by
  have hsub : idealsLE K y ⊆ idealsLE K (y + 1) := fun n hn => by
    rw [mem_idealsLE] at hn ⊢; exact ⟨hn.1, hn.2.trans y.le_succ⟩
  have h : rsum (idealsLE K (y + 1) \ idealsLE K y) =
      #(idealsLE K (y + 1) \ idealsLE K y) * (1 / ((y : ℝ) + 1)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun n hn => ?_
    rw [mem_sdiff, mem_idealsLE, mem_idealsLE] at hn
    have h3 := hn.2
    rw [not_and_or, not_le] at h3
    have : absNorm n = y + 1 := by have := hn.1.2; have := h3.resolve_left (not_not.2 hn.1.1); omega
    simp [nm, this]
  rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), mul_one_div] at h
  rw [← h, rsum, rsum, rsum, add_comm (∑ n ∈ idealsLE K y, _), sum_sdiff hsub]

/-- Partial summation, in the form of two-sided bounds. -/
lemma rsum_idealsLE_aux {c C : ℝ} (h : ∀ y : ℕ, 1 ≤ y →
    c * y ≤ #(idealsLE K y) ∧ (#(idealsLE K y) : ℝ) ≤ C * y) (y : ℕ) (hy : 1 ≤ y) :
    c * (harmonic y - 1) ≤ rsum (idealsLE K y) - #(idealsLE K y) / y ∧
      rsum (idealsLE K y) - #(idealsLE K y) / y ≤ C * (harmonic y - 1) := by
  induction y, hy using Nat.le_induction with
  | base =>
    have := rsum_idealsLE_succ (K := K) 0
    have h0 : idealsLE K 0 = ∅ := eq_empty_of_forall_notMem fun n hn => by
      obtain ⟨h1, h2⟩ := mem_idealsLE.1 hn
      exact h1 (absNorm_eq_zero_iff.1 (by omega))
    simp only [h0, zero_add, Nat.cast_zero] at this
    rw [this]; simp [rsum]
  | succ y hy ih =>
    rw [rsum_idealsLE_succ, harmonic_succ]
    obtain ⟨h1, h2⟩ := h y hy
    have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
    have e : ∀ a b s : ℝ, s + (b - a) / (y + 1) - b / (y + 1) =
        s - a / y + a / y * (1 / (y + 1)) := fun a b s => by field_simp; ring
    push_cast
    rw [e, ← one_div]
    have k1 : c ≤ #(idealsLE K y) / y := (le_div_iff₀ hy0).2 h1
    have k2 : #(idealsLE K y) / (y : ℝ) ≤ C := (div_le_iff₀ hy0).2 h2
    have hp : (0 : ℝ) ≤ 1 / (y + 1) := by positivity
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right k1 hp]
    · nlinarith [mul_le_mul_of_nonneg_right k2 hp]

variable (K) in
/-- `∑_{N n ≤ y} 1 / N n` is comparable to `log y`. -/
lemma rsum_idealsLE_bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y : ℕ, 1 ≤ y →
    c * log y ≤ rsum (idealsLE K y) ∧ rsum (idealsLE K y) ≤ C * (1 + log y) := by
  obtain ⟨c, C, hc, hC, h⟩ := card_idealsLE_bounds K
  refine ⟨c, C, hc, hC, fun y hy => ?_⟩
  obtain ⟨a1, a2⟩ := rsum_idealsLE_aux h y hy
  obtain ⟨h1, h2⟩ := h y hy
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have k1 : c ≤ #(idealsLE K y) / y := (le_div_iff₀ hy0).2 h1
  have k2 : #(idealsLE K y) / (y : ℝ) ≤ C := (div_le_iff₀ hy0).2 h2
  have l1 : log y ≤ harmonic y :=
    (log_le_log hy0 (by push_cast; linarith)).trans (log_add_one_le_harmonic y)
  have l2 := harmonic_le_one_add_log y
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left l1 hc.le]
  · nlinarith [mul_le_mul_of_nonneg_left l2 hC.le]

end

end QuaternionKernel.Ideals
