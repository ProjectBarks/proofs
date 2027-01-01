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

public import FunctionFieldKernel.Poly.Base
public import FunctionFieldKernel.Sieve.Brun

/-!
# Counting polynomials in residue classes, and the sieve
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

namespace Polys

open Finset Real Polynomial CleanPairs Mon
open scoped Finset Classical

noncomputable section

variable {F : Type} [Field F] [Finite F]

/-- The residue class of `r` modulo `B` among polynomials of degree less than `n`. -/
def cls (n : ℕ) (B : Mon F) (r : F[X]) : Finset F[X] := {u ∈ low n | (B : F[X]) ∣ u - r}

lemma mem_cls {n : ℕ} {B : Mon F} {r u : F[X]} :
    u ∈ cls n B r ↔ u.degree < n ∧ (B : F[X]) ∣ u - r := by
  rw [cls, mem_filter, mem_low]

lemma res_lt (B : Mon F) (r : F[X]) : (r %ₘ (B : F[X])).degree < B.deg := by
  have := degree_modByMonic_lt r B.monic
  rwa [degree_eq_natDegree B.ne] at this

lemma res_dvd (B : Mon F) (r : F[X]) : (B : F[X]) ∣ r %ₘ (B : F[X]) - r := dvd_modByMonic_sub _ _

lemma res_eq {B : Mon F} {u s : F[X]} (hs : s.degree < B.deg) :
    u %ₘ (B : F[X]) = s ↔ (B : F[X]) ∣ u - s := by
  constructor
  · rintro rfl
    rw [← neg_sub]; exact (dvd_neg).2 (res_dvd B u)
  · intro h
    rw [modByMonic_eq_of_dvd_sub B.monic h, modByMonic_eq_self_iff B.monic,
      degree_eq_natDegree B.ne]
    exact hs

lemma cls_congr {n : ℕ} {B : Mon F} {r s : F[X]} (h : (B : F[X]) ∣ r - s) :
    cls n B r = cls n B s := by
  ext u
  simp only [mem_cls]
  refine and_congr_right fun _ => ⟨fun h' => ?_, fun h' => ?_⟩
  · convert dvd_add h' h using 1; ring
  · convert dvd_sub h' h using 1; ring

lemma card_cls {n : ℕ} {B : Mon F} (hB : B.deg ≤ n) (r : F[X]) :
    #(cls n B r) = qq F ^ (n - B.deg) := by
  rw [← cls_congr (res_dvd B r), ← card_low (F := F)]
  set s := r %ₘ (B : F[X])
  have hs : s.degree < n := (res_lt B r).trans_le (by exact_mod_cast hB)
  have key : ∀ t : F[X], ((B : F[X]) * t).degree < n ↔ t.degree < (n - B.deg : ℕ) := fun t => by
    by_cases ht : t = 0
    · simp [ht]
    rw [← natDegree_lt_iff_degree_lt ht, ← natDegree_lt_iff_degree_lt (mul_ne_zero B.ne ht),
      natDegree_mul B.ne ht]
    change B.deg + _ < _ ↔ _
    omega
  symm
  refine card_nbij (fun t => (B : F[X]) * t + s) (fun t ht => ?_) (fun t _ t' _ h => ?_)
    (fun u hu => ?_)
  · refine mem_cls.2 ⟨low_add ((key t).2 (mem_low.1 ht)) hs, ?_⟩
    simp
  · exact mul_left_cancel₀ B.ne (add_right_cancel h)
  · obtain ⟨hu, t, ht⟩ := mem_cls.1 hu
    have e : (B : F[X]) * t + s = u := by rw [← ht]; ring
    refine ⟨t, mem_low.2 ((key t).1 ?_), e⟩
    rw [← ht]; exact low_sub hu hs

lemma card_cls_le_one {n : ℕ} {B : Mon F} (hB : n ≤ B.deg) (r : F[X]) : #(cls n B r) ≤ 1 := by
  refine card_le_one.2 fun u hu v hv => ?_
  rw [mem_cls] at hu hv
  have h : (B : F[X]) ∣ u - v := by convert dvd_sub hu.2 hv.2 using 1; ring
  have hlt : (u - v).degree < B.deg := (low_sub hu.1 hv.1).trans_le (by exact_mod_cast hB)
  have := (modByMonic_eq_zero_iff_dvd B.monic).2 h
  rw [(res_eq hlt).2 (by simp : (B : F[X]) ∣ u - v - (u - v))] at this
  exact sub_eq_zero.1 this

/-- Size of a class. -/
def sz (n : ℕ) (B : Mon F) : ℝ := (qq F : ℝ) ^ n / (qq F : ℝ) ^ B.deg

lemma sz_nonneg (n : ℕ) (B : Mon F) : 0 ≤ sz n B := by unfold sz; positivity

lemma sz_mul (n : ℕ) (B C : Mon F) : sz n (B * C) = sz n B * (1 / (qq F : ℝ) ^ C.deg) := by
  rw [sz, sz, deg_mul, pow_add]; ring

lemma sz_eq {n : ℕ} {B : Mon F} (hB : B.deg ≤ n) : sz n B = (qq F : ℝ) ^ (n - B.deg) := by
  have := qq_pos (F := F)
  rw [sz, div_eq_iff (by positivity), ← pow_add, Nat.sub_add_cancel hB]

lemma sz_le_one {n : ℕ} {B : Mon F} (hB : n ≤ B.deg) : sz n B ≤ 1 := by
  have := qq_pos (F := F)
  rw [sz, div_le_one (by positivity)]
  exact pow_le_pow_right₀ (by exact_mod_cast (by have := two_le_qq (F := F); omega : 1 ≤ qq F)) hB

lemma card_cls_approx (n : ℕ) (B : Mon F) (r : F[X]) : |(#(cls n B r) : ℝ) - sz n B| ≤ 1 := by
  rcases le_total B.deg n with h | h
  · rw [card_cls h, sz_eq h]; simp
  · have h1 : (#(cls n B r) : ℝ) ≤ 1 := by exact_mod_cast card_cls_le_one h r
    have h2 := sz_le_one h
    have h3 := sz_nonneg n B
    have h4 : (0 : ℝ) ≤ #(cls n B r) := by positivity
    rw [abs_le]; constructor <;> linarith

lemma card_cls_le (n : ℕ) (B : Mon F) (r : F[X]) : (#(cls n B r) : ℝ) ≤ sz n B + 1 := by
  linarith [(abs_le.1 (card_cls_approx n B r)).2]

lemma exists_crt {B C : Mon F} (h : IsCoprime (B : F[X]) C) (r s : F[X]) :
    ∃ x : F[X], (B : F[X]) ∣ x - r ∧ (C : F[X]) ∣ x - s := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨r + a * B * (s - r), ⟨a * (s - r), by ring⟩, ⟨-b * (s - r), ?_⟩⟩
  linear_combination (s - r) * hab

lemma cls_mul {n : ℕ} {B C : Mon F} (h : IsCoprime (B : F[X]) C) {r s x : F[X]}
    (hr : (B : F[X]) ∣ x - r) (hs : (C : F[X]) ∣ x - s) :
    cls n (B * C) x = {u ∈ cls n B r | (C : F[X]) ∣ u - s} := by
  rw [← cls_congr hr]
  ext u
  simp only [mem_filter, mem_cls, Submonoid.coe_mul]
  have : (C : F[X]) ∣ u - s ↔ (C : F[X]) ∣ u - x :=
    ⟨fun h' => by convert dvd_sub h' hs using 1; ring, fun h' => by convert dvd_add h' hs using 1; ring⟩
  rw [this]
  exact ⟨fun h' => ⟨⟨h'.1, (dvd_mul_right _ _).trans h'.2⟩, (dvd_mul_left _ _).trans h'.2⟩,
    fun h' => ⟨h'.1.1, h.mul_dvd h'.1.2 h'.2⟩⟩

/-- Admissible systems of conditions. -/
structure Sys (B : Mon F) (J : Finset (Mon F)) (R : Mon F → Finset F[X]) : Prop where
  cop : ∀ p ∈ J, IsCoprime (B : F[X]) p
  pair : ∀ p ∈ J, ∀ q ∈ J, p ≠ q → IsCoprime (p : F[X]) q
  res : ∀ p ∈ J, ∀ s ∈ R p, s.degree < p.deg

/-- Elements of a class satisfying all conditions. -/
def hit (n : ℕ) (B : Mon F) (r : F[X]) (J : Finset (Mon F)) (R : Mon F → Finset F[X]) :
    Finset F[X] := {u ∈ cls n B r | ∀ p ∈ J, u %ₘ (p : F[X]) ∈ R p}

/-- Density of one condition. -/
def gd (R : Mon F → Finset F[X]) (p : Mon F) : ℝ := #(R p) / (qq F : ℝ) ^ p.deg

/-- The general counting lemma, with an error `e` per class. -/
lemma count_gen (n : ℕ) (e : ℝ) (R : Mon F → Finset F[X]) (J : Finset (Mon F)) :
    ∀ (B : Mon F) (r : F[X]), Sys B J R →
      (∀ x, |(#(cls n (B * ∏ p ∈ J, p) x) : ℝ) - sz n (B * ∏ p ∈ J, p)| ≤ e) →
      |(#(hit n B r J R) : ℝ) - sz n B * ∏ p ∈ J, gd R p| ≤ e * ∏ p ∈ J, (#(R p) : ℝ) := by
  induction J using Finset.induction_on with
  | empty => intro B r _ h; simpa [hit] using h r
  | insert p J hp ih =>
    intro B r S h
    have hc := S.cop p (mem_insert_self _ _)
    have hres := S.res p (mem_insert_self _ _)
    have S' : Sys (B * p) J R :=
      ⟨fun q hq => (S.cop q (mem_insert_of_mem hq)).mul_left
        (S.pair p (mem_insert_self _ _) q (mem_insert_of_mem hq) fun e => hp (e ▸ hq)),
       fun q hq q' hq' => S.pair q (mem_insert_of_mem hq) q' (mem_insert_of_mem hq'),
       fun q hq => S.res q (mem_insert_of_mem hq)⟩
    rw [prod_insert hp, ← mul_assoc] at h
    choose! x hx using fun s => exists_crt hc r s
    have hsplit : #(hit n B r (insert p J) R) = ∑ s ∈ R p, #(hit n (B * p) (x s) J R) := by
      rw [card_eq_sum_card_fiberwise (f := fun u => u %ₘ (p : F[X])) (t := R p)
        fun u hu => (mem_filter.1 (show u ∈ hit n B r (insert p J) R from hu)).2 p (mem_insert_self _ _)]
      refine sum_congr rfl fun s hs => congrArg card ?_
      ext u
      simp only [hit, mem_filter, cls_mul hc (hx s).1 (hx s).2, forall_mem_insert p J,
        res_eq (hres s hs)]
      constructor
      · rintro ⟨⟨h1, -, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, (res_eq (hres s hs)).2 h3 ▸ hs, h2⟩, h3⟩
    rw [hsplit, Nat.cast_sum, prod_insert hp, prod_insert hp]
    have e1 : sz n B * (gd R p * ∏ p ∈ J, gd R p) =
        ∑ s ∈ R p, sz n (B * p) * ∏ p ∈ J, gd R p := by
      rw [sum_const, nsmul_eq_mul, sz_mul, gd]; ring
    have e2 : e * ((#(R p) : ℝ) * ∏ p ∈ J, (#(R p) : ℝ)) =
        ∑ s ∈ R p, e * ∏ p ∈ J, (#(R p) : ℝ) := by
      rw [sum_const, nsmul_eq_mul]; ring
    rw [e1, e2, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ih _ _ S' h)

lemma count_approx (n : ℕ) {B : Mon F} (r : F[X]) {J : Finset (Mon F)}
    {R : Mon F → Finset F[X]} (S : Sys B J R) :
    |(#(hit n B r J R) : ℝ) - sz n B * ∏ p ∈ J, gd R p| ≤ ∏ p ∈ J, (#(R p) : ℝ) := by
  simpa using count_gen n 1 R J B r S fun x => card_cls_approx _ _ _

lemma count_exact {n : ℕ} {B : Mon F} (r : F[X]) {J : Finset (Mon F)}
    {R : Mon F → Finset F[X]} (S : Sys B J R) (h : B.deg + ∑ p ∈ J, p.deg ≤ n) :
    (#(hit n B r J R) : ℝ) = sz n B * ∏ p ∈ J, gd R p := by
  have := count_gen n 0 R J B r S fun x => by
    have h' : (B * ∏ p ∈ J, p).deg ≤ n := by rwa [deg_mul, deg_prod]
    rw [card_cls h', sz_eq h']; simp
  rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at this
  exact this

/-- Exact inclusion and exclusion. -/
lemma exact_ie {ι α : Type*} [DecidableEq ι] (bad : ι → α → Prop) (g : ι → ℝ) (Q : Finset ι) :
    ∀ (S : Finset α) (Y : ℝ),
      (∀ J ⊆ Q, (#(S.filter fun x => ∀ i ∈ J, bad i x) : ℝ) = Y * ∏ i ∈ J, g i) →
      (#(S.filter fun x => ∀ i ∈ Q, ¬ bad i x) : ℝ) = Y * ∏ i ∈ Q, (1 - g i) := by
  induction Q using Finset.induction_on with
  | empty => intro S Y h; simpa using h ∅ (empty_subset _)
  | insert q Q hq ih =>
    intro S Y h
    have := ih (S.filter fun x => ¬ bad q x) (Y * (1 - g q)) fun J hJ => by
      have h1 := h J (hJ.trans (subset_insert _ _))
      have h2 := h (insert q J) (insert_subset_insert _ hJ)
      rw [prod_insert fun h => hq (hJ h)] at h2
      have h3 := congrArg (Nat.cast (R := ℝ))
        (card_filter_add_card_filter_not (s := S.filter fun x => ∀ i ∈ J, bad i x) (bad q))
      have h4 : (S.filter fun x => ∀ i ∈ J, bad i x).filter (bad q) =
          S.filter fun x => ∀ i ∈ insert q J, bad i x := by
        ext x; simp only [mem_filter, forall_mem_insert q J]; tauto
      have h5 : (S.filter fun x => ¬ bad q x).filter (fun x => ∀ i ∈ J, bad i x) =
          (S.filter fun x => ∀ i ∈ J, bad i x).filter fun x => ¬ bad q x := by
        ext x; simp only [mem_filter]; tauto
      rw [Nat.cast_add, h1, h4, h2] at h3
      rw [h5]; linarith
    rw [prod_insert hq, ← mul_assoc, ← this, filter_filter]
    simp only [forall_mem_insert q Q]

lemma cls_one (n : ℕ) : cls n (1 : Mon F) 0 = low n := by
  ext u; simp [mem_cls, mem_low]

lemma sz_one (n : ℕ) : sz n (1 : Mon F) = (qq F : ℝ) ^ n := by simp [sz, deg_one]

lemma sys_primes {B : Mon F} {J : Finset (Mon F)} {R : Mon F → Finset F[X]}
    (hJ : ∀ p ∈ J, p.IsP) (hB : ∀ p ∈ J, ¬ p ∣ B) (hR : ∀ p ∈ J, ∀ s ∈ R p, s.degree < p.deg) :
    Sys B J R :=
  ⟨fun p hp => ((hJ p hp).cop (hB p hp)).symm,
   fun p hp q hq hne => (hJ p hp).cop fun hd => hne ((hJ p hp).eq (hJ q hq) hd), hR⟩

lemma zero_lt_deg {p : Mon F} : (0 : F[X]).degree < p.deg := by simp

/-- The number of polynomials of degree less than `n` divisible by no element of `Q`. -/
lemma card_avoid {n : ℕ} {Q : Finset (Mon F)} (hQ : ∀ p ∈ Q, p.IsP)
    (h : ∑ p ∈ Q, p.deg ≤ n) :
    (#({u ∈ low n | ∀ p ∈ Q, ¬ (p : F[X]) ∣ u}) : ℝ) =
      (qq F : ℝ) ^ n * ∏ p ∈ Q, (1 - 1 / (qq F : ℝ) ^ p.deg) := by
  refine exact_ie (fun (p : Mon F) (u : F[X]) => (p : F[X]) ∣ u) _ Q _ _ fun J hJ => ?_
  have S : Sys 1 J fun _ => {0} := sys_primes (fun p hp => hQ p (hJ hp))
    (fun p hp hd => Prime.not_dvd_one (hQ p (hJ hp)) (dvd_iff.1 hd)) (by simp)
  have := count_exact (n := n) 0 S (by
    rw [deg_one, zero_add]; exact (sum_le_sum_of_subset hJ).trans h)
  rw [sz_one] at this
  simp only [gd, card_singleton, Nat.cast_one] at this
  rw [← this, hit, cls_one]
  congr 2
  refine filter_congr fun u _ => forall₂_congr fun p _ => ?_
  rw [mem_singleton, modByMonic_eq_zero_iff_dvd p.monic]

end

end Polys
