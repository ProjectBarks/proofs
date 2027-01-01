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

public import TernaryKernel.Sieve.Brun
public import TernaryKernel.Sieve.Count

/-!
# Reciprocal sums of primes in a progression

A weak form of the Brun–Titchmarsh inequality, deduced from Brun's sieve.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace PlaneLib.Sv

open Finset Real

/-- The statement of `brun_sieve` for a fixed exponent. -/
def SieveK (κ : ℕ) : Prop :=
  ∀ {α : Type} (w : ℝ) (S : Finset α) (Y E : ℝ) (P : Finset ℕ) (bad : ℕ → α → Prop)
      [∀ p x, Decidable (bad p x)] (g : ℕ → ℝ),
      5 ≤ w → 0 ≤ Y → 0 ≤ E → (∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ (p : ℝ) < w) →
      (∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 2 / p) →
      (∀ J ⊆ P, |((S.filter fun x => ∀ p ∈ J, bad p x).card : ℝ) - Y * ∏ p ∈ J, g p| ≤
        E * ∏ p ∈ J, (p : ℝ)) →
      |((S.filter fun x => ∀ p ∈ P, ¬ bad p x).card : ℝ) - Y * ∏ p ∈ P, (1 - g p)| ≤
        Y * (∏ p ∈ P, (1 - g p)) / 2 + E * w ^ κ

lemma exists_sieveK : ∃ κ, 1 ≤ κ ∧ SieveK κ := brun_sieve

/-- Sifting primes in `[5, w)` not dividing `E`. -/
def spr (E w : ℕ) : Finset ℕ := (w.primesBelow).filter fun l => 5 ≤ l ∧ ¬ l ∣ E

lemma mem_spr {E w l : ℕ} : l ∈ spr E w ↔ l.Prime ∧ l < w ∧ 5 ≤ l ∧ ¬ l ∣ E := by
  simp [spr, Nat.mem_primesBelow, and_comm, and_left_comm, and_assoc]

lemma prod_spr_pos {E w : ℕ} {J : Finset ℕ} (hJ : J ⊆ spr E w) : 0 < ∏ l ∈ J, l :=
  prod_pos fun l hl => (mem_spr.1 (hJ hl)).1.pos

lemma coprime_prod_spr {E w : ℕ} {J : Finset ℕ} (hJ : J ⊆ spr E w) : (∏ l ∈ J, l).Coprime E :=
  Nat.Coprime.prod_left fun l hl =>
    (mem_spr.1 (hJ hl)).1.coprime_iff_not_dvd.2 (mem_spr.1 (hJ hl)).2.2.2

lemma prod_dvd_iff {J : Finset ℕ} (hJ : ∀ l ∈ J, l.Prime) {x : ℤ} :
    ((∏ l ∈ J, l : ℕ) : ℤ) ∣ x ↔ ∀ l ∈ J, (l : ℤ) ∣ x := by
  refine ⟨fun h l hl => (Int.natCast_dvd_natCast.2 (dvd_prod_of_mem _ hl)).trans h, fun h => ?_⟩
  rw [Int.natCast_dvd]
  exact prod_primes_dvd _ (fun l hl => (hJ l hl).prime) fun l hl => Int.natCast_dvd.1 (h l hl)

/-- Upper bound for `∏ (1 - g l)` over the sifting primes when `g l ≥ 1/l - 2/l²`. -/
lemma surv_spr_le (E : ℕ) (hE : 0 < E) : ∃ C : ℝ, 0 < C ∧ ∀ w : ℕ, 5 ≤ w → ∀ g : ℕ → ℝ,
    (∀ l ∈ spr E w, 1 / (l : ℝ) - 2 / (l : ℝ) ^ 2 ≤ g l ∧ g l ≤ 1) →
    ∏ l ∈ spr E w, (1 - g l) ≤ C / log w := by
  obtain ⟨C, hC, hup⟩ := exists_prod_primesBelow_le
  set K : ℝ := ∏ l ∈ (E * 6).primeFactors, (1 - 1 / (l : ℝ))⁻¹
  have hinv : ∀ l : ℕ, l.Prime → 1 ≤ (1 - 1 / (l : ℝ))⁻¹ := fun l hl => by
    have : (2 : ℝ) ≤ l := by exact_mod_cast hl.two_le
    have h1 : 1 / (l : ℝ) ≤ 1 / 2 := by gcongr
    have h0 : 0 ≤ 1 / (l : ℝ) := by positivity
    exact (one_le_inv₀ (by linarith)).2 (by linarith)
  have hK : 1 ≤ K := one_le_prod₀ fun l hl => hinv l (Nat.prime_of_mem_primeFactors hl)
  refine ⟨K * C * exp 4, by positivity, fun w hw g hg => ?_⟩
  have hw2 : (2 : ℝ) ≤ w := by exact_mod_cast (by omega : 2 ≤ w)
  have hlw := log_pos_of_two_le hw2
  have h1 := hup w hw2
  rw [Nat.ceil_natCast] at h1
  have hnn : ∀ l ∈ w.primesBelow, 0 ≤ 1 - 1 / (l : ℝ) := fun l hl => by
    have : (1 : ℝ) ≤ l := by exact_mod_cast (Nat.prime_of_mem_primesBelow hl).one_lt.le
    rw [sub_nonneg, div_le_one (by linarith)]; exact this
  -- compare with the full product
  have hsplit := prod_filter_mul_prod_filter_not w.primesBelow (fun l => 5 ≤ l ∧ ¬ l ∣ E)
    fun l : ℕ => 1 - 1 / (l : ℝ)
  set R := w.primesBelow.filter fun l => ¬ (5 ≤ l ∧ ¬ l ∣ E)
  have hR : R ⊆ (E * 6).primeFactors := fun l hl => by
    obtain ⟨hl1, hl2⟩ := mem_filter.1 hl
    have hp := Nat.prime_of_mem_primesBelow hl1
    refine Nat.mem_primeFactors.2 ⟨hp, ?_, by omega⟩
    by_cases h5 : 5 ≤ l
    · exact (not_not.1 fun h => hl2 ⟨h5, h⟩).mul_right _
    · have := hp.two_le
      refine Dvd.dvd.mul_left ?_ _
      interval_cases l <;> first | decide | exact absurd hp (by decide)
  have hRK : ∏ l ∈ R, (1 - 1 / (l : ℝ))⁻¹ ≤ K := by
    rw [show K = (∏ l ∈ (E * 6).primeFactors \ R, (1 - 1 / (l : ℝ))⁻¹) *
      ∏ l ∈ R, (1 - 1 / (l : ℝ))⁻¹ from (prod_sdiff hR).symm]
    refine le_mul_of_one_le_left (prod_nonneg fun l hl => ?_) (one_le_prod₀ fun l hl =>
      hinv l (Nat.prime_of_mem_primeFactors (mem_sdiff.1 hl).1))
    exact zero_le_one.trans (hinv l (Nat.prime_of_mem_primeFactors (hR hl)))
  have hRpos : 0 < ∏ l ∈ R, (1 - 1 / (l : ℝ)) := prod_pos fun l hl => by
    have : (1 : ℝ) < l := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (hR hl)).one_lt
    rw [sub_pos, div_lt_one (by linarith)]; exact this
  have h2 : ∏ l ∈ spr E w, (1 - 1 / (l : ℝ)) ≤ K * C / log w := by
    have : ∏ l ∈ spr E w, (1 - 1 / (l : ℝ)) =
        (∏ l ∈ R, (1 - 1 / (l : ℝ))⁻¹) * ∏ l ∈ w.primesBelow, (1 - 1 / (l : ℝ)) := by
      rw [← hsplit, prod_inv_distrib, mul_comm, mul_assoc, mul_inv_cancel₀ hRpos.ne', mul_one]
      rfl
    rw [this, mul_div_assoc]
    exact mul_le_mul hRK h1 (prod_nonneg hnn) (by linarith)
  have hg0 : ∀ l ∈ spr E w, 0 ≤ 1 - g l := fun l hl => sub_nonneg.2 (hg l hl).2
  have h3 : ∏ l ∈ spr E w, (1 - g l) ≤
      (∏ l ∈ spr E w, (1 - 1 / (l : ℝ))) * exp (∑ l ∈ spr E w, 4 / (l : ℝ) ^ 2) := by
    rw [exp_sum, ← prod_mul_distrib]
    refine prod_le_prod₀ hg0 fun l hl => ?_
    obtain ⟨a, b⟩ := hg l hl
    have h5 : (5 : ℝ) ≤ l := by exact_mod_cast (mem_spr.1 hl).2.2.1
    have hl0 : (0 : ℝ) < l := by linarith
    set u : ℝ := 1 / l with hu
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 / 5 := by rw [hu]; gcongr
    have e1 : 2 / (l : ℝ) ^ 2 = 2 * u ^ 2 := by rw [hu]; ring
    rw [e1] at a
    rw [show 4 / (l : ℝ) ^ 2 = 4 * u ^ 2 by rw [hu]; ring]
    have := mul_le_mul_of_nonneg_left (add_one_le_exp (4 * u ^ 2)) (show 0 ≤ 1 - u by linarith)
    have := mul_nonneg (sq_nonneg u) (show 0 ≤ 2 - 4 * u by linarith)
    nlinarith
  have h4 : exp (∑ l ∈ spr E w, 4 / (l : ℝ) ^ 2) ≤ exp 4 := by
    rw [exp_le_exp]
    have := sum_inv_sq_le (spr E w) fun l hl => (mem_spr.1 hl).1.two_le
    have e : ∑ l ∈ spr E w, 4 / (l : ℝ) ^ 2 = 4 * ∑ l ∈ spr E w, 1 / (l : ℝ) ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    linarith
  have h5 : 0 ≤ ∏ l ∈ spr E w, (1 - 1 / (l : ℝ)) :=
    prod_nonneg fun l hl => hnn l (mem_filter.1 hl).1
  calc _ ≤ _ := h3
    _ ≤ K * C / log w * exp 4 := mul_le_mul h2 h4 (exp_pos _).le (by positivity)
    _ = _ := by ring

/-- Upper bound form of the sieve over `spr E w`. -/
lemma sift_le (E : ℕ) (hE : 0 < E) : ∃ (κ : ℕ) (C : ℝ), 1 ≤ κ ∧ 0 < C ∧
    ∀ {α : Type} (w : ℕ) (S : Finset α) (Y Er : ℝ) (bad : ℕ → α → Prop)
      [∀ p x, Decidable (bad p x)] (g : ℕ → ℝ),
      5 ≤ w → 0 ≤ Y → 0 ≤ Er →
      (∀ l ∈ spr E w, 1 / (l : ℝ) - 2 / (l : ℝ) ^ 2 ≤ g l ∧ 0 ≤ g l ∧ g l ≤ 2 / l) →
      (∀ J ⊆ spr E w, |((S.filter fun x => ∀ p ∈ J, bad p x).card : ℝ) -
        Y * ∏ p ∈ J, g p| ≤ Er * ∏ p ∈ J, (p : ℝ)) →
      ∀ F ⊆ S, (∀ x ∈ F, ∀ l ∈ spr E w, ¬ bad l x) →
      (F.card : ℝ) ≤ C * Y / log w + Er * (w : ℝ) ^ κ := by
  obtain ⟨κ, hκ, hs⟩ := exists_sieveK
  obtain ⟨C, hC, hsurv⟩ := surv_spr_le E hE
  refine ⟨κ, 2 * C, hκ, by positivity, ?_⟩
  intro α w S Y Er bad _ g hw hY hEr hg happ F hF hsurvF
  have hw' : (5 : ℝ) ≤ w := by exact_mod_cast hw
  have h := hs w S Y Er (spr E w) bad g hw' hY hEr (fun l hl => by
    obtain ⟨a, b, c, -⟩ := mem_spr.1 hl; exact ⟨a, c, by exact_mod_cast b⟩)
    (fun l hl => (hg l hl).2) happ
  have hg1 : ∀ l ∈ spr E w, g l ≤ 1 := fun l hl => by
    have h5 : (5 : ℝ) ≤ l := by exact_mod_cast (mem_spr.1 hl).2.2.1
    exact (hg l hl).2.2.trans (by rw [div_le_one (by linarith)]; linarith)
  have hV := hsurv w hw g fun l hl => ⟨(hg l hl).1, hg1 l hl⟩
  have hV0 : 0 ≤ ∏ l ∈ spr E w, (1 - g l) := prod_nonneg fun l hl => sub_nonneg.2 (hg1 l hl)
  have hc : (F.card : ℝ) ≤ (S.filter fun x => ∀ p ∈ spr E w, ¬ bad p x).card := by
    exact_mod_cast card_le_card fun x hx => mem_filter.2 ⟨hF hx, hsurvF x hx⟩
  have h2 := (abs_le.1 h).2
  have h3 := mul_le_mul_of_nonneg_left hV hY
  have h4 := mul_nonneg hY hV0
  have : 2 * C * Y / log w = 2 * (Y * (C / log w)) := by ring
  linarith

/-- Sum of reciprocals. -/
noncomputable def rsum (F : Finset ℕ) : ℝ := ∑ n ∈ F, 1 / (n : ℝ)

lemma rsum_nonneg (F : Finset ℕ) : 0 ≤ rsum F := sum_nonneg fun _ _ => by positivity

lemma rsum_mono {F G : Finset ℕ} (h : F ⊆ G) : rsum F ≤ rsum G :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

lemma rsum_Icc_le (N : ℕ) : rsum (Icc 1 N) ≤ 1 + log N := by
  have := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at this
  push_cast at this
  simpa [rsum] using this

lemma rsum_le_harm {N : ℕ} {F : Finset ℕ} (hF : ∀ n ∈ F, 1 ≤ n ∧ n ≤ N) :
    rsum F ≤ 1 + log N :=
  (rsum_mono fun n hn => mem_Icc.2 (hF n hn)).trans (rsum_Icc_le N)

lemma rsum_block_le {F : Finset ℕ} {y : ℕ} (hy : 0 < y) (hF : ∀ n ∈ F, y ≤ n) :
    rsum F ≤ F.card / y := by
  have : (F.card : ℝ) / y = ∑ _n ∈ F, 1 / (y : ℝ) := by simp [div_eq_mul_inv]
  rw [this]
  exact sum_le_sum fun n hn => by gcongr; exact hF n hn

/-- `n ≡ r (mod Q)`. -/
def InCls (Q : ℕ) (r : ℤ) (n : ℕ) : Prop := (Q : ℤ) ∣ (n : ℤ) - r

instance (Q : ℕ) (r : ℤ) (n : ℕ) : Decidable (InCls Q r n) := by unfold InCls; infer_instance

lemma inCls_iff {Q : ℕ} {r : ℤ} {n : ℕ} : InCls Q r n ↔ r ≡ (n : ℤ) [ZMOD Q] :=
  Int.modEq_iff_dvd.symm

lemma card_cls_le {a b Q : ℕ} (hab : a ≤ b) (hQ : 0 < Q) (r : ℤ) :
    |(((Ico a b).filter (InCls Q r)).card : ℝ) - ((b : ℝ) - a) / Q| ≤ 1 := by
  have := abs_card_Ico_modEq_sub_le (a := a) (b := b) (M := Q) (by exact_mod_cast hab)
    (by exact_mod_cast hQ) r
  have e : ((Ico a b).filter (InCls Q r)).card =
      ((Ico (a : ℤ) b).filter fun x => x ≡ r [ZMOD Q]).card := by
    refine card_nbij (fun n : ℕ => (n : ℤ)) ?_ (fun _ _ _ _ h => by simpa using h) ?_
    · intro n hn
      obtain ⟨h1, h2⟩ := mem_filter.1 hn
      rw [mem_Ico] at h1
      exact mem_filter.2 ⟨mem_Ico.2 (by push_cast; exact_mod_cast h1), (inCls_iff.1 h2).symm⟩
    · intro x hx
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      rw [mem_Ico] at h1
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (by positivity) h1.1)
      exact ⟨n, mem_filter.2 ⟨mem_Ico.2 (by exact_mod_cast h1), inCls_iff.2 h2.symm⟩, rfl⟩
  rw [e]; simpa using this

/-- Trivial bound for the reciprocal sum in a residue class. -/
lemma rsum_cls_triv {Q N : ℕ} (hQ : 0 < Q) (r : ℤ) (F : Finset ℕ)
    (hF : ∀ n ∈ F, InCls Q r n ∧ Q ≤ 2 * n ∧ n ≤ N) :
    rsum F ≤ 2 / Q * (1 + log (2 * N : ℕ)) := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hinj : Set.InjOn (fun n => 2 * n / Q) F := by
    intro m hm n hn e
    simp only at e
    have hd : (Q : ℤ) ∣ (m : ℤ) - n := by
      have := dvd_sub (hF m hm).1 (hF n hn).1
      simpa using this
    have h1 := Nat.div_add_mod (2 * m) Q
    have h2 := Nat.div_add_mod (2 * n) Q
    have h3 := Nat.mod_lt (2 * m) hQ
    have h4 := Nat.mod_lt (2 * n) hQ
    rw [e] at h1
    have : |(m : ℤ) - n| < Q := abs_lt.2 ⟨by omega, by omega⟩
    have := Int.eq_zero_of_abs_lt_dvd hd this
    omega
  calc rsum F ≤ ∑ n ∈ F, 2 / Q * (1 / ((2 * n / Q : ℕ) : ℝ)) := by
        refine sum_le_sum fun n hn => ?_
        have hk : 1 ≤ 2 * n / Q := Nat.div_pos (hF n hn).2.1 hQ
        have hle : ((2 * n / Q : ℕ) : ℝ) * Q ≤ 2 * n := by exact_mod_cast Nat.div_mul_le_self _ _
        have hk' : (0 : ℝ) < (2 * n / Q : ℕ) := by exact_mod_cast hk
        have hn' : (0 : ℝ) < n := by nlinarith
        rw [div_mul_div_comm, mul_one, div_le_div_iff₀ hn' (by positivity)]
        linarith
    _ = 2 / Q * rsum (F.image fun n => 2 * n / Q) := by
        rw [rsum, sum_image hinj, mul_sum]
    _ ≤ _ := by
        gcongr
        refine rsum_le_harm fun k hk => ?_
        obtain ⟨n, hn, rfl⟩ := mem_image.1 hk
        exact ⟨Nat.div_pos (hF n hn).2.1 hQ, (Nat.div_le_self _ _).trans (by
          have := (hF n hn).2.2; omega)⟩

lemma coprime_of_spr {E w Q : ℕ} (hQE : ∀ l, l.Prime → l ∣ Q → l ∣ E) {J : Finset ℕ}
    (hJ : J ⊆ spr E w) : (∏ l ∈ J, l).Coprime Q :=
  Nat.Coprime.prod_left fun l hl => (mem_spr.1 (hJ hl)).1.coprime_iff_not_dvd.2
    fun h => (mem_spr.1 (hJ hl)).2.2.2 (hQE l (mem_spr.1 (hJ hl)).1 h)

lemma prod_nat_dvd_iff {J : Finset ℕ} (hJ : ∀ l ∈ J, l.Prime) {x : ℕ} :
    (∏ l ∈ J, l) ∣ x ↔ ∀ l ∈ J, l ∣ x :=
  ⟨fun h l hl => (dvd_prod_of_mem _ hl).trans h,
    fun h => prod_primes_dvd _ (fun l hl => (hJ l hl).prime) h⟩

lemma one_le_prod_spr {E w : ℕ} {J : Finset ℕ} (hJ : J ⊆ spr E w) :
    (1 : ℝ) ≤ ∏ p ∈ J, (p : ℝ) := by
  rw [← Nat.cast_prod]; exact_mod_cast prod_spr_pos hJ

/-- Number of primes in `[y, 2y)` in a residue class modulo `Q`. -/
lemma cls_block_le (E : ℕ) (hE : 0 < E) : ∃ (κ : ℕ) (C : ℝ), 1 ≤ κ ∧ 0 < C ∧
    ∀ Q : ℕ, 0 < Q → (∀ l, l.Prime → l ∣ Q → l ∣ E) → ∀ (r : ℤ) (w y : ℕ), 5 ≤ w → w ≤ y →
    ∀ F : Finset ℕ, (∀ n ∈ F, n.Prime ∧ InCls Q r n ∧ y ≤ n ∧ n < 2 * y) →
    (F.card : ℝ) ≤ C * (y / Q) / log w + (w : ℝ) ^ κ := by
  obtain ⟨κ, C, hκ, hC, hs⟩ := sift_le E hE
  refine ⟨κ, C, hκ, hC, fun Q hQ hQE r w y hw hwy F hF => ?_⟩
  have key := hs w ((Ico y (2 * y)).filter (InCls Q r)) (y / Q) 1 (fun l n => l ∣ n)
    (fun l => 1 / (l : ℝ)) hw (by positivity) zero_le_one ?_ ?_ F ?_ ?_
  · rwa [one_mul] at key
  · intro l hl
    have h5 : (5 : ℝ) ≤ l := by exact_mod_cast (mem_spr.1 hl).2.2.1
    have : (0 : ℝ) ≤ 2 / (l : ℝ) ^ 2 := by positivity
    refine ⟨by linarith, by positivity, ?_⟩
    gcongr; norm_num
  · intro J hJ
    have hd0 : 0 < ∏ l ∈ J, l := prod_spr_pos hJ
    have hcop := (Nat.isCoprime_iff_coprime.2 (coprime_of_spr hQE hJ)).symm
    obtain ⟨u, v, huv⟩ := hcop
    set d := ∏ l ∈ J, l
    set r' : ℤ := r * (v * d)
    have e : (((Ico y (2 * y)).filter (InCls Q r)).filter fun x => ∀ p ∈ J, p ∣ x) =
        (Ico y (2 * y)).filter (InCls (Q * d) r') := by
      rw [filter_filter]
      refine filter_congr fun x _ => ?_
      rw [← prod_nat_dvd_iff fun l hl => (mem_spr.1 (hJ hl)).1, ← Int.natCast_dvd_natCast]
      change _ ∣ _ ∧ (d : ℤ) ∣ _ ↔ _
      unfold InCls
      push_cast
      have h1 : (Q : ℤ) ∣ r' - r := ⟨-(u * r), by simp only [r']; linear_combination r * huv⟩
      have h2 : (d : ℤ) ∣ r' := ⟨r * v, by simp only [r']; ring⟩
      constructor
      · rintro ⟨a, b⟩
        exact IsCoprime.mul_dvd ⟨u, v, huv⟩ (by convert dvd_sub a h1 using 1; ring)
          (dvd_sub b h2)
      · intro h
        refine ⟨?_, ?_⟩
        · convert dvd_add ((dvd_mul_right _ _).trans h) h1 using 1; ring
        · simpa using dvd_add ((dvd_mul_left _ _).trans h) h2
    rw [e]
    have := card_cls_le (a := y) (b := 2 * y) (by omega) (Nat.mul_pos hQ hd0) r'
    have e2 : (y : ℝ) / Q * ∏ p ∈ J, 1 / (p : ℝ) = (((2 * y : ℕ) : ℝ) - y) / (Q * d : ℕ) := by
      simp only [d]; push_cast; rw [prod_div_distrib, prod_const_one]; ring
    rw [e2, one_mul]
    exact this.trans (one_le_prod_spr hJ)
  · intro n hn
    exact mem_filter.2 ⟨mem_Ico.2 (hF n hn).2.2, (hF n hn).2.1⟩
  · intro n hn l hl hdl
    obtain ⟨hp, -, hy, -⟩ := hF n hn
    obtain ⟨hlp, hlw, -⟩ := mem_spr.1 hl
    have := (Nat.prime_dvd_prime_iff_eq hlp hp).1 hdl
    omega

lemma natLog_le (n : ℕ) : (Nat.log 2 n : ℝ) * log 2 ≤ log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hn.ne')

lemma half_le_log_two : (1 / 2 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]

/-- Arithmetic for one dyadic block. -/
lemma block_arith {κ s i Q : ℕ} {C X : ℝ} (hC : 0 < C) (hs : 1 ≤ s) (hi : (κ + 2) * s ≤ i)
    (hQ : 0 < Q) (hQs : Q ≤ 2 ^ s)
    (hX : X ≤ C * (((2 ^ i : ℕ) : ℝ) / Q) / log ((2 ^ s : ℕ) : ℝ) + ((2 ^ s : ℕ) : ℝ) ^ κ) :
    X / ((2 ^ i : ℕ) : ℝ) ≤ (2 * C + 1) / Q / s := by
  push_cast at hX ⊢
  rw [log_pow] at hX
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hl : (s : ℝ) / 2 ≤ s * log 2 := by nlinarith [half_le_log_two]
  have hl0 : (0 : ℝ) < s * log 2 := by linarith
  have hy : (0 : ℝ) < 2 ^ i := by positivity
  have h1 : ((2 : ℝ) ^ s) ^ κ * (Q * s) ≤ 2 ^ i := by
    have a : Q * s ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul hQs Nat.lt_two_pow_self.le
    have b : (2 ^ s) ^ κ * (Q * s) ≤ 2 ^ i := by
      calc _ ≤ (2 ^ s) ^ κ * (2 ^ s * 2 ^ s) := Nat.mul_le_mul_left _ a
        _ = 2 ^ ((κ + 2) * s) := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hi
    exact_mod_cast b
  have h2 : C * (2 ^ i / Q) / (s * log 2) ≤ 2 * C / Q / s * 2 ^ i := by
    calc _ ≤ C * (2 ^ i / Q) / (s / 2) := by gcongr
      _ = _ := by field_simp
  have h3 : ((2 : ℝ) ^ s) ^ κ ≤ 1 / Q / s * 2 ^ i := by
    rw [show (1 : ℝ) / Q / s * 2 ^ i = 2 ^ i / (Q * s) by ring, le_div_iff₀ (by positivity)]
    exact h1
  rw [div_le_iff₀ hy]
  have : (2 * C + 1) / Q / s * 2 ^ i = 2 * C / Q / s * 2 ^ i + 1 / Q / s * 2 ^ i := by ring
  linarith

/-- **Brun–Titchmarsh for reciprocal sums.** The reciprocal sum of primes `n ≤ N` in one
residue class modulo `Q` is `O((log Q + log log N) / Q)`. -/
theorem rsum_cls_le (E : ℕ) (hE : 0 < E) : ∃ C : ℝ, 0 < C ∧
    ∀ Q : ℕ, 0 < Q → (∀ l, l.Prime → l ∣ Q → l ∣ E) → ∀ (r : ℤ) (N : ℕ) (F : Finset ℕ),
    (∀ n ∈ F, n.Prime ∧ InCls Q r n ∧ Q ≤ 2 * n ∧ n ≤ N) →
    rsum F ≤ C * (1 + log Q + log (1 + 2 * log N)) / Q := by
  obtain ⟨κ, C, hκ, hC, hb⟩ := cls_block_le E hE
  set c := κ + 2 with hc
  have hc0 : 0 < c := by omega
  have hcr : (1 : ℝ) ≤ c := by exact_mod_cast hc0
  set K : ℝ := 2 * c * (2 * C + 1) + 10 * c + 10 with hK
  refine ⟨K, by positivity, fun Q hQ hQE r N F hF => ?_⟩
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hlQ : 0 ≤ log Q := log_natCast_nonneg Q
  have hlN : 0 ≤ log N := log_natCast_nonneg N
  have hllN : 0 ≤ log (1 + 2 * log N) := log_nonneg (by linarith)
  set L := Nat.log 2 Q + 3 with hL
  have hQL : Q ≤ 2 ^ L := (Nat.lt_pow_succ_log_self (by norm_num) Q).le.trans
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hsplit : rsum F = rsum (F.filter fun n => Nat.log 2 n < c * L) +
      rsum (F.filter fun n => ¬ Nat.log 2 n < c * L) :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hsmall : rsum (F.filter fun n => Nat.log 2 n < c * L) ≤
      2 / Q * (1 + (1 + c * (log Q + 3))) := by
    refine (rsum_cls_triv (N := 2 ^ (c * L)) hQ r _ fun n hn => ?_).trans ?_
    · obtain ⟨hn, hlt⟩ := mem_filter.1 hn
      obtain ⟨-, h1, h2, -⟩ := hF n hn
      exact ⟨h1, h2, (Nat.lt_pow_of_log_lt (by norm_num) hlt).le⟩
    · gcongr
      push_cast
      rw [log_mul (by norm_num) (by positivity), log_pow]
      have h2 := log_two_lt_d9
      have h3 := natLog_le Q
      have : (L : ℝ) * log 2 ≤ log Q + 3 := by rw [hL]; push_cast; linarith
      push_cast
      nlinarith
  set I := Nat.log 2 N
  have hbig : rsum (F.filter fun n => ¬ Nat.log 2 n < c * L) ≤
      2 * c * (2 * C + 1) / Q * (1 + log (1 + 2 * log N)) := by
    set G := F.filter fun n => ¬ Nat.log 2 n < c * L
    have hG : ∀ n ∈ G, Nat.log 2 n ∈ Icc 1 I := fun n hn => by
      obtain ⟨hn, hlt⟩ := mem_filter.1 hn
      have : 0 < c * L := Nat.mul_pos hc0 (by omega)
      exact mem_Icc.2 ⟨by omega, Nat.log_mono_right (hF n hn).2.2.2⟩
    rw [rsum, ← sum_fiberwise_of_maps_to hG]
    calc _ ≤ ∑ i ∈ Icc 1 I, 2 * c * (2 * C + 1) / Q * (1 / (i : ℝ)) := by
          refine sum_le_sum fun i hi => ?_
          change rsum _ ≤ _
          set B := (F.filter fun n => ¬ Nat.log 2 n < c * L).filter fun n => Nat.log 2 n = i
          rcases B.eq_empty_or_nonempty with hB | ⟨n0, hn0⟩
          · rw [hB]; simp only [rsum, sum_empty]; positivity
          have hci : c * L ≤ i := by
            obtain ⟨h, rfl⟩ := mem_filter.1 hn0
            exact not_lt.1 (mem_filter.1 h).2
          set s := i / c with hsdef
          have hsL : L ≤ s := (Nat.le_div_iff_mul_le hc0).2 (by rwa [mul_comm])
          have hsi : c * s ≤ i := Nat.mul_div_le i c
          have his : i ≤ 2 * c * s := by
            have := Nat.lt_mul_div_succ i hc0
            rw [← hsdef] at this
            have : c * (s + 1) ≤ c * (2 * s) := Nat.mul_le_mul_left _ (by omega)
            nlinarith
          have hB : ∀ n ∈ B, n.Prime ∧ InCls Q r n ∧ 2 ^ i ≤ n ∧ n < 2 * 2 ^ i := fun n hn => by
            obtain ⟨hn1, rfl⟩ := mem_filter.1 hn
            obtain ⟨hp, h1, -⟩ := hF n (mem_filter.1 hn1).1
            refine ⟨hp, h1, Nat.pow_log_le_self 2 hp.ne_zero, ?_⟩
            rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by norm_num) n
          have hw5 : 5 ≤ 2 ^ s := le_trans (by norm_num : 5 ≤ 2 ^ 3)
            (Nat.pow_le_pow_right (by norm_num) (by omega))
          have hwy : 2 ^ s ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num)
            ((Nat.le_mul_of_pos_left s hc0).trans hsi)
          have h1 := rsum_block_le (by positivity) fun n hn => (hB n hn).2.2.1
          have h2 := block_arith hC (by omega) hsi hQ
            (hQL.trans (Nat.pow_le_pow_right (by norm_num) hsL))
            (hb Q hQ hQE r _ _ hw5 hwy B hB)
          refine h1.trans (h2.trans ?_)
          have hs' : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
          have hi' : (0 : ℝ) < i := by exact_mod_cast (mem_Icc.1 hi).1
          have his' : (i : ℝ) ≤ 2 * c * s := by exact_mod_cast his
          rw [show 2 * (c : ℝ) * (2 * C + 1) / Q * (1 / i) = (2 * C + 1) / Q * (2 * c / i) by ring,
            div_eq_mul_one_div ((2 * C + 1) / Q)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ hs' hi']; linarith
      _ = 2 * c * (2 * C + 1) / Q * rsum (Icc 1 I) := by rw [rsum, mul_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ((rsum_Icc_le I).trans ?_) (by positivity)
          refine add_le_add_right ?_ _
          rcases Nat.eq_zero_or_pos I with h | h
          · rw [h, Nat.cast_zero, log_zero]; exact hllN
          · refine log_le_log (Nat.cast_pos.2 h) ?_
            have := natLog_le N
            have : (0 : ℝ) ≤ I := by positivity
            nlinarith [half_le_log_two]
  rw [hsplit]
  refine (add_le_add hsmall hbig).trans ?_
  rw [show 2 / (Q : ℝ) * (1 + (1 + c * (log Q + 3))) +
      2 * c * (2 * C + 1) / Q * (1 + log (1 + 2 * log N)) =
      (2 * (1 + (1 + c * (log Q + 3))) + 2 * c * (2 * C + 1) * (1 + log (1 + 2 * log N))) / Q by
    ring]
  gcongr
  rw [hK]
  have : 0 ≤ (c : ℝ) * C := by positivity
  nlinarith [mul_nonneg this hlQ, mul_nonneg this hllN, mul_nonneg (Nat.cast_nonneg c : (0:ℝ) ≤ c) hllN,
    mul_nonneg (Nat.cast_nonneg c : (0:ℝ) ≤ c) hlQ]

end PlaneLib.Sv
