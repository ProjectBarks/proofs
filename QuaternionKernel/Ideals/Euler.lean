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

public import QuaternionKernel.Ideals.Basic

/-!
# Finite Euler products and Lemma 9(a)
-/

@[expose] public section

namespace QuaternionKernel.Ideals

open Finset Real NumberField Ideal
set_option linter.style.openClassical false
open scoped Finset Classical

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-- If every element of `F` is a product of an element of `A` and one of `B`, then
`rsum F ≤ rsum A * rsum B`. -/
lemma rsum_le_mul {F A B : Finset (Ideal (𝓞 K))}
    (h : ∀ n ∈ F, ∃ a ∈ A, ∃ b ∈ B, n = a * b) : rsum F ≤ rsum A * rsum B := by
  have hsub : F ⊆ (A ×ˢ B).image fun x => x.1 * x.2 := fun n hn => by
    obtain ⟨a, ha, b, hb, rfl⟩ := h n hn
    exact mem_image.2 ⟨(a, b), mem_product.2 ⟨ha, hb⟩, rfl⟩
  refine (rsum_mono hsub).trans ?_
  rw [rsum, rsum, rsum, sum_mul_sum, ← sum_product']
  refine (sum_image_le_of_nonneg fun n _ => div_nonneg zero_le_one (nm_nonneg n)).trans
    (le_of_eq (sum_congr rfl fun x _ => ?_))
  rw [nm_mul, one_div_mul_one_div]

/-- Partial geometric sums. -/
lemma sum_geom_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (e : ℕ) (S : Finset ℕ)
    (hS : ∀ k ∈ S, e ≤ k) : ∑ k ∈ S, x ^ k ≤ x ^ e / (1 - x) := by
  have hsub : S ⊆ (range (S.sup id + 1)).image (e + ·) := fun k hk => by
    have := hS k hk
    have : k ≤ S.sup id := le_sup (f := id) hk
    exact mem_image.2 ⟨k - e, mem_range.2 (by omega), by omega⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hx0 _).trans ?_
  rw [sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]
  simp only [pow_add, ← mul_sum, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hx0 _)
  rw [← one_div, le_div_iff₀ (by linarith), geom_sum_mul_neg]
  linarith [pow_nonneg hx0 (S.sup id + 1)]

/-- One step of an Euler product: peel off the powers of `q`. -/
lemma rsum_peel {q : Ideal (𝓞 K)} (hq : Prime q) (e : ℕ) (F : Finset (Ideal (𝓞 K)))
    (hF : ∀ n ∈ F, n ≠ 0 ∧ q ^ e ∣ n) :
    ∃ B : Finset (Ideal (𝓞 K)), (∀ b ∈ B, ∃ n ∈ F, (∃ k, n = q ^ k * b) ∧ ¬ q ∣ b) ∧
      rsum F ≤ (nm q)⁻¹ ^ e / (1 - (nm q)⁻¹) * rsum B := by
  have : q.IsMaximal := (isPrime_of_prime hq).isMaximal hq.ne_zero
  have hdec : ∀ n ∈ F, ∃ kb : ℕ × Ideal (𝓞 K), e ≤ kb.1 ∧ ¬ q ∣ kb.2 ∧ n = q ^ kb.1 * kb.2 := by
    intro n hn
    obtain ⟨b, hb, hnb⟩ := eq_prime_pow_mul_coprime (hF n hn).1 q
    generalize (UniqueFactorizationMonoid.normalizedFactors n).count q = k at hnb
    have hqb : ¬ q ∣ b := fun hd => hq.not_isUnit (isUnit_iff.2 (by
      rw [← hb, sup_eq_left.2 (le_of_dvd hd)]))
    refine ⟨(k, b), ?_, hqb, hnb⟩
    by_contra hlt
    have h1 := (hF n hn).2
    rw [hnb] at h1
    have h2 : q ^ (k + 1) ∣ q ^ k * b := (pow_dvd_pow q (not_le.1 hlt)).trans h1
    rw [pow_succ] at h2
    exact hqb ((mul_dvd_mul_iff_left (pow_ne_zero _ hq.ne_zero)).1 h2)
  choose! f hf using hdec
  refine ⟨F.image fun n => (f n).2, fun b hb => ?_, ?_⟩
  · obtain ⟨n, hn, rfl⟩ := mem_image.1 hb
    exact ⟨n, hn, ⟨_, (hf n hn).2.2⟩, (hf n hn).2.1⟩
  have h2 := two_le_nm hq
  have hx0 : 0 ≤ (nm q)⁻¹ := inv_nonneg.2 (nm_nonneg q)
  have hx1 : (nm q)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  set S := F.image fun n => (f n).1
  have hS := sum_geom_le hx0 hx1 e S fun k hk => by
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hk; exact (hf n hn).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hS (rsum_nonneg _))
  have hinj : Set.InjOn f F := fun a ha b hb h => by
    rw [(hf a ha).2.2, (hf b hb).2.2, h]
  have : rsum F = ∑ kb ∈ F.image f, (nm q)⁻¹ ^ kb.1 * (1 / nm kb.2) := by
    rw [sum_image hinj]
    refine sum_congr rfl fun n hn => ?_
    conv_lhs => rw [(hf n hn).2.2]
    rw [nm_mul, nm_pow, inv_pow]; ring
  rw [this, rsum, sum_mul_sum, ← sum_product']
  refine sum_le_sum_of_subset_of_nonneg (fun kb hkb => ?_) fun kb _ _ =>
    mul_nonneg (pow_nonneg hx0 _) (div_nonneg zero_le_one (nm_nonneg _))
  obtain ⟨n, hn, rfl⟩ := mem_image.1 hkb
  exact mem_product.2 ⟨mem_image_of_mem _ hn, mem_image_of_mem (f := fun n => (f n).2) hn⟩

lemma pf_of_dvd {b n : Ideal (𝓞 K)} (hn : n ≠ 0) (h : b ∣ n) : pf b ⊆ pf n := fun q hq => by
  rw [mem_pf] at hq ⊢; exact ⟨hq.1, hq.2.1.trans h, hn⟩

lemma rsum_le_one {F : Finset (Ideal (𝓞 K))} (h : ∀ n ∈ F, n ≠ 0 ∧ pf n ⊆ ∅) : rsum F ≤ 1 := by
  have : F ⊆ {1} := fun n hn => by
    rw [mem_singleton]
    by_contra h1
    obtain ⟨q, hq, hd⟩ := exists_prime_dvd (h n hn).1 h1
    exact notMem_empty q ((h n hn).2 (mem_pf.2 ⟨hq, hd, (h n hn).1⟩))
  exact (rsum_mono this).trans (by rw [rsum, sum_singleton, nm_one, div_one])

/-- Finite Euler product bound. With `e = 0` the factor is `(1 - 1/N q)⁻¹`; with `e = 1`,
when every `q ∈ P` divides every `n ∈ F`, it is `1 / (N q - 1)`. -/
lemma rsum_le_euler (e : ℕ) (P : Finset (Ideal (𝓞 K))) (hP : ∀ q ∈ P, Prime q)
    (F : Finset (Ideal (𝓞 K))) (hF : ∀ n ∈ F, n ≠ 0 ∧ pf n ⊆ P ∧ ∀ q ∈ P, q ^ e ∣ n) :
    rsum F ≤ ∏ q ∈ P, (nm q)⁻¹ ^ e / (1 - (nm q)⁻¹) := by
  induction P using Finset.induction_on generalizing F with
  | empty => rw [prod_empty]; exact rsum_le_one fun n hn => ⟨(hF n hn).1, (hF n hn).2.1⟩
  | insert q P hqP ih =>
    have hq := hP q (mem_insert_self _ _)
    obtain ⟨B, hB, hle⟩ := rsum_peel hq e F fun n hn =>
      ⟨(hF n hn).1, (hF n hn).2.2 q (mem_insert_self _ _)⟩
    rw [prod_insert hqP]
    refine hle.trans (mul_le_mul_of_nonneg_left (ih (fun r hr => hP r (mem_insert_of_mem hr)) B
      fun b hb => ?_) ?_)
    · obtain ⟨n, hn, ⟨k, rfl⟩, hqb⟩ := hB b hb
      obtain ⟨hn0, hsub, hdiv⟩ := hF _ hn
      refine ⟨right_ne_zero_of_mul hn0, fun r hr => ?_, fun r hr => ?_⟩
      · rcases mem_insert.1 (hsub (pf_of_dvd hn0 (dvd_mul_left _ _) hr)) with rfl | h
        · exact absurd (mem_pf.1 hr).2.1 hqb
        · exact h
      · have hr' := hP r (mem_insert_of_mem hr)
        refine dvd_of_dvd_mul_of_disj (pow_ne_zero _ hr'.ne_zero) (fun t ht htr htq => hqP ?_)
          (hdiv r (mem_insert_of_mem hr))
        have h1 := associated_iff_eq.1 (ht.associated_of_dvd hr' (ht.dvd_of_dvd_pow htr))
        have h2 := associated_iff_eq.1 (ht.associated_of_dvd hq (ht.dvd_of_dvd_pow htq))
        rwa [← h2, h1]
    · have h2 := two_le_nm hq
      have : (nm q)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      exact div_nonneg (pow_nonneg (inv_nonneg.2 (nm_nonneg q)) _) (by linarith)

lemma euler0 (q : Ideal (𝓞 K)) :
    (nm q)⁻¹ ^ 0 / (1 - (nm q)⁻¹) = (1 - 1 / nm q)⁻¹ := by simp

lemma euler1 {q : Ideal (𝓞 K)} (hq : Prime q) :
    (nm q)⁻¹ ^ 1 / (1 - (nm q)⁻¹) = 1 / (nm q - 1) := by
  have := two_le_nm hq
  have : nm q ≠ 0 := by linarith
  field_simp

/-- Ideals supported on `P`. -/
lemma rsum_supp_le (P : Finset (Ideal (𝓞 K))) (hP : ∀ q ∈ P, Prime q)
    (F : Finset (Ideal (𝓞 K))) (hF : ∀ n ∈ F, n ≠ 0 ∧ pf n ⊆ P) :
    rsum F ≤ ∏ q ∈ P, (1 - 1 / nm q)⁻¹ :=
  (rsum_le_euler 0 P hP F fun n hn => ⟨(hF n hn).1, (hF n hn).2, fun _ _ => by simp⟩).trans_eq
    (prod_congr rfl fun q hq => euler0 q)

/-- Ideals whose set of prime factors is exactly `P`. -/
lemma rsum_exact_le (P : Finset (Ideal (𝓞 K))) (hP : ∀ q ∈ P, Prime q)
    (F : Finset (Ideal (𝓞 K))) (hF : ∀ n ∈ F, n ≠ 0 ∧ pf n = P) :
    rsum F ≤ ∏ q ∈ P, 1 / (nm q - 1) :=
  (rsum_le_euler 1 P hP F fun n hn => ⟨(hF n hn).1, (hF n hn).2.le, fun q hq => by
    rw [pow_one]; exact (mem_pf.1 ((hF n hn).2 ▸ hq)).2.1⟩).trans_eq
    (prod_congr rfl fun q hq => euler1 (hP q hq))

/-! ### Lemma 9(a) -/

lemma rsum_mul_le {F : Finset (Ideal (𝓞 K))} {w Y : ℕ}
    (hF : ∀ n ∈ F, Rough w n ∧ absNorm n ≤ Y) :
    rsum F * rsum {m ∈ idealsLE K w | absNorm m < w} ≤ rsum (idealsLE K (w * Y)) := by
  set M := {m ∈ idealsLE K w | absNorm m < w}
  have hM : ∀ m ∈ M, m ≠ 0 ∧ absNorm m < w := fun m hm => by
    rw [mem_filter, mem_idealsLE] at hm; exact ⟨hm.1.1, hm.2⟩
  have hdis : ∀ n ∈ F, ∀ m ∈ M, ∀ q, Prime q → q ∣ n → ¬ q ∣ m := fun n hn m hm q hq hqn hqm =>
    absurd ((hF n hn).1.2 q hq hqn |>.trans (nm_le_of_dvd (hM m hm).1 hqm))
      (not_le.2 (by unfold nm; exact_mod_cast (hM m hm).2))
  have hinj : Set.InjOn (fun x : Ideal (𝓞 K) × Ideal (𝓞 K) => x.1 * x.2) ↑(F ×ˢ M) := by
    rintro ⟨a, b⟩ ha ⟨c, d⟩ hc h
    rw [mem_coe, mem_product] at ha hc
    obtain ⟨rfl, rfl⟩ := eq_of_mul_eq_mul (hF a ha.1).1.1 (hF c hc.1).1.1
      (hdis a ha.1 d hc.2) (hdis c hc.1 b ha.2) h
    rfl
  have : rsum F * rsum M = rsum ((F ×ˢ M).image fun x => x.1 * x.2) := by
    rw [rsum, rsum, rsum, sum_image hinj, sum_mul_sum, ← sum_product']
    exact sum_congr rfl fun x _ => by rw [nm_mul, one_div_mul_one_div]
  rw [this]
  refine rsum_mono fun n hn => ?_
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 hn
  rw [mem_product] at hab
  refine mem_idealsLE.2 ⟨mul_ne_zero (hF a hab.1).1.1 (hM b hab.2).1, ?_⟩
  rw [map_mul, mul_comm]
  exact Nat.mul_le_mul (hM b hab.2).2.le (hF a hab.1).2

variable (K) in
/-- **Lemma 9(a)**, explicit form. -/
theorem rsum_rough_le : ∃ C : ℝ, 0 < C ∧ ∀ w Y : ℕ, 5 ≤ w → w ≤ Y →
    ∀ F : Finset (Ideal (𝓞 K)), (∀ n ∈ F, Rough w n ∧ absNorm n ≤ Y) →
      rsum F ≤ C * log Y / log w := by
  obtain ⟨c, C, hc, hC, h⟩ := rsum_idealsLE_bounds K
  refine ⟨6 * C / c, by positivity, fun w Y hw hwY F hF => ?_⟩
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  have hM : {m ∈ idealsLE K (w' + 1) | absNorm m < w' + 1} = idealsLE K w' := by
    ext m; simp only [mem_filter, mem_idealsLE]; constructor
    · exact fun h => ⟨h.1.1, by omega⟩
    · exact fun h => ⟨⟨h.1, by omega⟩, by omega⟩
  have key := rsum_mul_le hF
  rw [hM] at key
  have h1 := (h w' (by omega)).1
  have h2 := (h ((w' + 1) * Y) (Nat.mul_pos (by omega) (by omega))).2
  have hw5 : (5 : ℝ) ≤ (w' + 1 : ℕ) := by exact_mod_cast hw
  have hwY' : ((w' + 1 : ℕ) : ℝ) ≤ Y := by exact_mod_cast hwY
  have hw' : (4 : ℝ) ≤ w' := by exact_mod_cast (by omega : 4 ≤ w')
  have hlw : 1 ≤ log (w' + 1 : ℕ) := by
    rw [le_log_iff_exp_le (by linarith)]; linarith [exp_one_lt_d9]
  have hlY : log (w' + 1 : ℕ) ≤ log Y := log_le_log (by linarith) hwY'
  have hl2 : log (w' + 1 : ℕ) ≤ 2 * log w' := by
    have : log (w' + 1 : ℕ) ≤ log ((w' : ℝ) ^ 2) :=
      log_le_log (by linarith) (by push_cast; nlinarith)
    rwa [log_pow, Nat.cast_ofNat] at this
  rw [Nat.cast_mul, log_mul (by linarith) (by linarith)] at h2
  rw [le_div_iff₀ (by linarith), div_mul_eq_mul_div, le_div_iff₀ hc]
  have hr := rsum_nonneg F
  have h3 : rsum F * (c * (log (w' + 1 : ℕ) / 2)) ≤ C * (3 * log Y) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hr) (key.trans (h2.trans ?_))
    · exact (mul_le_mul_of_nonneg_left (by linarith) hc.le).trans h1
    · exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  linarith

end

end QuaternionKernel.Ideals
