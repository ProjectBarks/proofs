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

public import TernaryKernel.Count.Switch

/-!
# Counting bad members: the explicit bound behind Proposition 10
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace PlaneLib.Conic

open Finset Real Sv
open scoped Classical

/-- `q ≡ ±1 (mod Q)`. -/
def BadP (Q q : ℕ) : Prop := InCls Q 1 q ∨ InCls Q (-1) q

instance (Q q : ℕ) : Decidable (BadP Q q) := by unfold BadP; infer_instance

/-- Some bad prime divides `M`. -/
def IsBad (Q M : ℕ) : Prop := ∃ q, q.Prime ∧ q ∣ M ∧ BadP Q q

lemma BadP.le {Q q : ℕ} (h : BadP Q q) (hq : 2 ≤ q) : Q ≤ 2 * q := by
  rcases h with h | h
  · have := Int.le_of_dvd (by omega) h
    omega
  · have := Int.le_of_dvd (by omega) h
    omega

/-- Hypotheses on one member `z` with value `M`. -/
structure Mem (K : Cfg) (T : ℤ) (N : ℕ) (z : ℤ × ℤ) (M : ℕ) : Prop where
  eq : T - val K.D z = (K.D0 : ℤ) * M
  pos : 0 < M
  le : M ≤ N
  adm : Adm K.D T M
  cop : ¬ K.v ∣ M

lemma Mem.dvd {K : Cfg} {T : ℤ} {N M L : ℕ} {z : ℤ × ℤ} (h : Mem K T N z M) (hL : L ∣ M) :
    (L : ℤ) ∣ T - val K.D z := by
  rw [h.eq]; exact (Int.natCast_dvd_natCast.2 hL).mul_left _

/-- Union bound. -/
lemma card_cover_le {α β : Type} (F : Finset α) (I : Finset β) (P : β → α → Prop)
    [∀ i x, Decidable (P i x)] (h : ∀ x ∈ F, ∃ i ∈ I, P i x) :
    (F.card : ℝ) ≤ ∑ i ∈ I, ((F.filter (P i)).card : ℝ) := by
  classical
  have : F ⊆ I.biUnion fun i => F.filter (P i) := fun x hx => by
    obtain ⟨i, hi, hp⟩ := h x hx
    exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨hx, hp⟩⟩
  exact_mod_cast (card_le_card this).trans card_biUnion_le

lemma rpow_le_of_pow {q B U : ℕ} (hq : q ≤ B) (hU : B ^ 3 ≤ U ^ 4) :
    (q : ℝ) ^ (3 / 4 : ℝ) ≤ U := by
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num
  exact_mod_cast (Nat.pow_le_pow_left hq 3).trans hU

lemma Cfg.primes_vpow (K : Cfg) (j : ℕ) : ∀ l, l.Prime → l ∣ K.v ^ j → l ∣ K.E :=
  fun _ hl hd => (hl.dvd_of_dvd_pow hd).trans K.hvE

/-- Small bad primes. -/
lemma small_le (K : Cfg) : ∃ C : ℝ, 0 < C ∧
    ∀ (T : ℤ) (j N B U : ℕ) (a : ℤ × ℤ) (R : ℕ) (F : Finset (ℤ × ℤ)) (M : ℤ × ℤ → ℕ),
    B ^ 3 ≤ U ^ 4 → F ⊆ box a R →
    (∀ z ∈ F, Mem K T N z (M z) ∧ ∃ q, q.Prime ∧ q ∣ M z ∧ BadP (K.v ^ j) q ∧ q < B) →
    (F.card : ℝ) ≤ C * ((R : ℝ) ^ 2 * ((1 + log (K.v ^ j : ℕ) + log (1 + 2 * log B)) /
      (K.v ^ j : ℕ)) + B * U) := by
  obtain ⟨C, hC, hrs⟩ := rsum_cls_le K.E K.hE
  refine ⟨400 * (C + 1), by positivity, fun T j N B U a R F M hU hF hmem => ?_⟩
  set Q := K.v ^ j with hQ
  have hQ0 : 0 < Q := pow_pos K.hv.pos _
  set I := (range B).filter fun q => Good K.D T q ∧ BadP Q q with hI
  have hcov := card_cover_le F I (fun q z => (q : ℤ) ∣ val K.D z - T) fun z hz => by
    obtain ⟨hm, q, hq, hd, hb, hlt⟩ := hmem z hz
    exact ⟨q, mem_filter.2 ⟨mem_range.2 hlt, hm.adm.2 q hq hd, hb⟩, dvd_sub_comm.1 (hm.dvd hd)⟩
  have hI' : ∀ q ∈ I, q.Prime ∧ BadP Q q ∧ Q ≤ 2 * q ∧ q ≤ B := fun q hq => by
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hq
    exact ⟨h2.1, h3, h3.le h2.1.two_le, (mem_range.1 h1).le⟩
  set Λ := (1 + log Q + log (1 + 2 * log B))
  have hΛ : 0 ≤ Λ := by
    have := log_natCast_nonneg Q
    have := log_natCast_nonneg B
    have := log_nonneg (show (1 : ℝ) ≤ 1 + 2 * log B by linarith)
    positivity
  have hsum : rsum I ≤ 2 * (C * Λ / Q) := by
    have h1 := hrs Q hQ0 (K.primes_vpow j) 1 B (I.filter (InCls Q 1)) fun q hq => by
      obtain ⟨hq, hc⟩ := mem_filter.1 hq
      exact ⟨(hI' q hq).1, hc, (hI' q hq).2.2⟩
    have h2 := hrs Q hQ0 (K.primes_vpow j) (-1) B (I.filter (InCls Q (-1))) fun q hq => by
      obtain ⟨hq, hc⟩ := mem_filter.1 hq
      exact ⟨(hI' q hq).1, hc, (hI' q hq).2.2⟩
    have hsub : I ⊆ I.filter (InCls Q 1) ∪ I.filter (InCls Q (-1)) := fun q hq => by
      rcases (hI' q hq).2.1 with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨hq, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hq, h⟩)
    have h3 := rsum_mono hsub
    have h4 := sum_union_inter (s₁ := I.filter (InCls Q 1)) (s₂ := I.filter (InCls Q (-1)))
      (f := fun n : ℕ => 1 / (n : ℝ))
    have h5 := rsum_nonneg (I.filter (InCls Q 1) ∩ I.filter (InCls Q (-1)))
    unfold rsum at *
    linarith
  have hone : ∀ q ∈ I, ((F.filter fun z => (q : ℤ) ∣ val K.D z - T).card : ℝ) ≤
      200 * (R : ℝ) ^ 2 * (1 / q) + 200 * U := fun q hq => by
    obtain ⟨hp, h2, hD, hT⟩ := (mem_filter.1 hq).2.1
    have := Fact.mk hp
    have h1 := card_box_le' hD h2 hT a R
    have h2 := rpow_le_of_pow (hI' q hq).2.2.2 hU
    have h3 : ((F.filter fun z => (q : ℤ) ∣ val K.D z - T).card : ℝ) ≤
        ((box a R).filter fun z => (q : ℤ) ∣ val K.D z - T).card := by
      exact_mod_cast card_le_card (filter_subset_filter _ hF)
    rw [mul_one_div, mul_div_assoc]
    linarith
  have hcard : (I.card : ℝ) ≤ B := by
    exact_mod_cast (card_filter_le _ _).trans (card_range B).le
  refine hcov.trans ((sum_le_sum hone).trans ?_)
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  change 200 * (R : ℝ) ^ 2 * rsum I + _ ≤ _
  have hA : (0 : ℝ) ≤ (R : ℝ) ^ 2 * (Λ / Q) := by positivity
  have hB : (0 : ℝ) ≤ B * U := by positivity
  calc _ ≤ 200 * (R : ℝ) ^ 2 * (2 * (C * Λ / Q)) + B * (200 * U) := by gcongr
    _ ≤ _ := by
      rw [show 200 * (R : ℝ) ^ 2 * (2 * (C * Λ / Q)) = 400 * C * ((R : ℝ) ^ 2 * (Λ / Q)) by ring]
      nlinarith [mul_nonneg hC.le hB]

lemma dvd_D0 (K : Cfg) : (K.v : ℤ) ∣ K.D0 :=
  Int.natCast_dvd_natCast.2 ((dvd_pow_self _ (by have := K.hc; omega)).mul_right _)

lemma cond_of_mem {K : Cfg} {T : ℤ} {N M m q j : ℕ} {z : ℤ × ℤ} {ε : ℤ} (h : Mem K T N z M)
    (hM : M = m * q) (hε : InCls (K.v ^ j) ε q) :
    Cond K.D T (K.v ^ (K.c + j)) (ε * K.D0 * m) m z := by
  refine ⟨?_, h.dvd ⟨q, hM⟩⟩
  rw [h.eq, hM]
  obtain ⟨s, hs⟩ := hε
  refine ⟨K.D1 * m * s, ?_⟩
  simp only [Cfg.D0]
  push_cast at hs ⊢
  rw [pow_add]
  linear_combination (K.v : ℤ) ^ K.c * K.D1 * m * hs

/-- Large bad primes. -/
lemma large_le (K : Cfg) : ∃ (κ : ℕ) (C : ℝ), 1 ≤ κ ∧ 0 < C ∧
    ∀ T : ℤ, K.OkT T → ∀ (j N B w : ℕ) (a : ℤ × ℤ) (R : ℕ) (F : Finset (ℤ × ℤ))
    (M : ℤ × ℤ → ℕ), 5 ≤ w → w ≤ B → F ⊆ box a R →
    (∀ z ∈ F, Mem K T N z (M z) ∧ ∃ q, q.Prime ∧ q ∣ M z ∧ BadP (K.v ^ j) q ∧ B ≤ q) →
    (F.card : ℝ) ≤ C * (1 + log (N / B : ℕ)) *
      ((R : ℝ) ^ 2 / (K.v ^ j : ℕ) / log w +
        log w * (R + (K.v ^ (K.c + j) * (N / B) : ℕ)) * (N / B : ℕ) * (w : ℝ) ^ κ) := by
  obtain ⟨κ, C, hκ, hC, hp⟩ := pair_le K
  refine ⟨κ, 4 * C, hκ, by positivity, fun T hT j N B w a R F M hw hwB hF hmem => ?_⟩
  have hB : 0 < B := by omega
  have hlw : 0 < log w := log_pos (by exact_mod_cast (by omega : 1 < w))
  set n := N / B with hn
  set V := K.v ^ (K.c + j) with hV
  set A1 : ℝ := C * ((R : ℝ) ^ 2 / (K.v ^ j : ℕ) / log w) with hA1
  set A2 : ℝ := C * log w * (R + (V * n : ℕ)) * n * (w : ℝ) ^ κ with hA2
  let P : ℤ → ℕ → ℤ × ℤ → Prop := fun ε m z => Cond K.D T V (ε * K.D0 * m) m z ∧
    ∀ l ∈ spr K.E w, ¬ ((m * l : ℕ) : ℤ) ∣ T - val K.D z
  set I := (Icc 1 n).filter fun m => Adm K.D T m ∧ ¬ K.v ∣ m with hI
  have hone : ∀ ε : ℤ, ∀ m ∈ I, ((F.filter (P ε m)).card : ℝ) ≤ (A1 + A2) * (wt m / m) := by
    intro ε m hm
    obtain ⟨hm1, hm2, hm3⟩ := mem_filter.1 hm
    obtain ⟨hm0, hmn⟩ := mem_Icc.1 hm1
    have hr : (K.v : ℤ) ∣ ε * K.D0 * m := ((dvd_D0 K).mul_left _).mul_right _
    refine (hp T hT (K.c + j) m w _ a R hw hr hm2 hm3 _ ((filter_subset _ _).trans hF)
      fun z hz => (mem_filter.1 hz).2).trans ?_
    rw [add_mul]
    refine add_le_add ?_ ?_
    · have hQV : ((K.v ^ j : ℕ) : ℝ) ≤ V := by
        exact_mod_cast Nat.pow_le_pow_right K.hv.pos (Nat.le_add_left _ _)
      have : (0 : ℝ) < (K.v ^ j : ℕ) := by exact_mod_cast pow_pos K.hv.pos _
      have := wt_nonneg m
      rw [hA1]; gcongr
    · have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
      have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
      have := wt_nonneg m
      calc C * log w * (R + (K.v ^ (K.c + j) * m : ℕ)) * wt m * (w : ℝ) ^ κ
          ≤ C * log w * (R + (V * n : ℕ)) * wt m * (w : ℝ) ^ κ := by gcongr
        _ = C * log w * (R + (V * n : ℕ)) * m * (w : ℝ) ^ κ * (wt m / m) := by field_simp
        _ ≤ _ := by rw [hA2]; gcongr
  have hside : ∀ ε : ℤ, ∑ m ∈ I, ((F.filter (P ε m)).card : ℝ) ≤
      (A1 + A2) * (2 * (1 + log n)) := fun ε => by
    refine (sum_le_sum (hone ε)).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (sum_wt_div_le n)) (by positivity)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ =>
      div_nonneg (wt_nonneg m) (by positivity)
  have hcov := card_cover_le F (I ×ˢ ({1, -1} : Finset ℤ)) (fun i => P i.2 i.1) fun z hz => by
    obtain ⟨hm, q, hq, ⟨m, hM⟩, hb, hBq⟩ := hmem z hz
    rw [mul_comm] at hM
    have hmd : m ∣ M z := ⟨q, hM⟩
    have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hmd hm.pos
    have hmI : m ∈ I := by
      refine mem_filter.2 ⟨mem_Icc.2 ⟨hm0, (Nat.le_div_iff_mul_le hB).2 ?_⟩, hm.adm.of_dvd hmd,
        fun h => hm.cop (h.trans hmd)⟩
      exact (Nat.mul_le_mul_left m hBq).trans (hM ▸ hm.le)
    have hsurv : ∀ l ∈ spr K.E w, ¬ ((m * l : ℕ) : ℤ) ∣ T - val K.D z := by
      intro l hl hd
      obtain ⟨hlp, hlw, -, hlE⟩ := mem_spr.1 hl
      rw [hm.eq, hM, ← Nat.cast_mul, Int.natCast_dvd_natCast, show K.D0 * (m * q) = m * (K.D0 * q) by ring,
        Nat.mul_dvd_mul_iff_left hm0] at hd
      rcases hlp.dvd_mul.1 hd with hd | hd
      · rcases hlp.dvd_mul.1 hd with hd | hd
        · exact hlE (K.primes_vpow _ l hlp hd)
        · exact hlE (K.hD1E l hlp hd)
      · have := (Nat.prime_dvd_prime_iff_eq hlp hq).1 hd
        omega
    rcases hb with hb | hb
    · exact ⟨(m, 1), by simpa using hmI, cond_of_mem hm hM hb, hsurv⟩
    · exact ⟨(m, -1), by simpa using hmI, cond_of_mem hm hM hb, hsurv⟩
  rw [sum_product_right, sum_pair (by norm_num)] at hcov
  refine hcov.trans ((add_le_add (hside 1) (hside (-1))).trans (le_of_eq ?_))
  rw [hA1, hA2]; ring

end PlaneLib.Conic
