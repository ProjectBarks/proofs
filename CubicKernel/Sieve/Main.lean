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

public import CubicKernel.Base
public import CubicKernel.Sieve.Mem
public import CubicKernel.Sieve.Box

@[expose] public section

/-! # The sieve lower bound -/

set_option linter.all false

namespace CubicKernel.Arith.Sv

open NumberField Module Finset Filter CubicKernel.Core

noncomputable section

theorem pow_succ_le (n : ℕ) : ∀ k, k ≤ n + 1 → (n + 1) ^ k * (n + 1 - k) ≤ n ^ k * (n + 1)
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := pow_succ_le n k (by omega)
    obtain ⟨r, hr⟩ : ∃ r, n + 1 - k = r + 1 := ⟨n - k, by omega⟩
    rw [hr] at ih
    rw [show n + 1 - (k + 1) = r by omega]
    have hn : n = r + k := by omega
    calc (n + 1) ^ (k + 1) * r = (n + 1) ^ k * ((n + 1) * r) := by ring
      _ ≤ (n + 1) ^ k * ((r + 1) * n) := Nat.mul_le_mul_left _ (by subst hn; nlinarith)
      _ = (n + 1) ^ k * (r + 1) * n := by ring
      _ ≤ n ^ k * (n + 1) * n := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

/-- An integral scale. -/
theorem exists_scale {n₀ : ℕ} {X : ℝ} (hX : ((n₀ + 32 : ℕ) : ℝ) ^ 16 ≤ X) :
    ∃ n : ℕ, n₀ + 32 ≤ n ∧ (n : ℝ) ^ 16 ≤ X ∧ X ≤ 2 * (n : ℝ) ^ 16 := by
  have hX0 : 0 ≤ X := le_trans (by positivity) hX
  set n := Nat.nthRoot 16 ⌊X⌋₊
  have h1 : n ^ 16 ≤ ⌊X⌋₊ := Nat.pow_nthRoot_le (Or.inl (by norm_num))
  have h2 : ⌊X⌋₊ + 1 ≤ (n + 1) ^ 16 := Nat.lt_pow_nthRoot_add_one (by norm_num) _
  have h3 : n₀ + 32 ≤ n := by
    by_contra hlt
    have : (n + 1) ^ 16 ≤ (n₀ + 32) ^ 16 := Nat.pow_le_pow_left (by omega) _
    have : ((n₀ + 32 : ℕ) : ℝ) ^ 16 < ((n + 1 : ℕ) : ℝ) ^ 16 :=
      hX.trans_lt ((Nat.lt_floor_add_one X).trans_le (by exact_mod_cast h2))
    exact absurd this (not_lt.2 (by exact_mod_cast ‹(n + 1) ^ 16 ≤ _›))
  refine ⟨n, h3, le_trans (by exact_mod_cast h1) (Nat.floor_le hX0), ?_⟩
  have h4 : (n + 1) ^ 16 ≤ 2 * n ^ 16 := by
    have := pow_succ_le n 16 (by omega)
    refine Nat.le_of_mul_le_mul_right (c := n + 1 - 16) (this.trans ?_) (by omega)
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  exact (Nat.lt_floor_add_one X).le.trans (by exact_mod_cast h2.trans h4)

theorem scale_B {n : ℕ} {X : ℝ} (hX0 : 0 ≤ X) (hX : X ≤ 2 * (n : ℝ) ^ 16) :
    400 * X ^ 6 ≤ ((n ^ 30 : ℕ) : ℝ) ^ 2 * ((16 * n ^ 9 : ℕ) : ℝ) ^ 4 := by
  calc 400 * X ^ 6 ≤ 400 * (2 * (n : ℝ) ^ 16) ^ 6 := by gcongr
    _ = 25600 * (n : ℝ) ^ 96 := by ring
    _ ≤ 65536 * (n : ℝ) ^ 96 := by gcongr; norm_num
    _ = _ := by push_cast; ring

/-- The numerical comparison. -/
theorem compare {v w n I J s t u : ℝ} (hv : 0 < v) (hw : w = v * n ^ 48) (hn : 1 ≤ n)
    (hbig : 10 ^ 20 ≤ v * n) (hI : I ≤ 2 * n ^ 16) (hI0 : 0 ≤ I)
    (hIJ : w / 16384 ≤ I * J) (hs : I * J ≤ s + t + u)
    (ht : t ≤ 3 * I * J / 16 + 3 * I * n ^ 30) (hu : u ≤ 10 ^ 15 * n ^ 45) :
    w / 65536 ≤ s := by
  have hn0 : 0 < n := by linarith
  have e1 : n ^ 46 * (v * n) ≤ w := by
    rw [hw, show v * n ^ 48 = n ^ 46 * (v * n) * n by ring]
    exact le_mul_of_one_le_right (by positivity) hn
  have e2 : n ^ 46 * 10 ^ 20 ≤ w := (mul_le_mul_of_nonneg_left hbig (by positivity)).trans e1
  have e3 : n ^ 45 ≤ n ^ 46 := pow_le_pow_right₀ hn (by norm_num)
  have e4 : I * n ^ 30 ≤ 2 * n ^ 46 := by
    calc I * n ^ 30 ≤ 2 * n ^ 16 * n ^ 30 := by gcongr
      _ = _ := by ring
  have e5 : (0 : ℝ) ≤ n ^ 46 := by positivity
  have e6 : (0 : ℝ) ≤ n ^ 45 := by positivity
  rw [mul_assoc 3, mul_assoc 3] at ht
  generalize n ^ 46 = a at *
  generalize n ^ 45 = b at *
  generalize I * n ^ 30 = c at *
  generalize I * J = q at *
  linarith

theorem vol_eq {R : Req} (F : Fam R) :
    F.vol = 1 / (((F.N : ℝ) ^ 2 * rad F.N) * ((F.N : ℝ) ^ 3 * rad F.N)) := by
  unfold Fam.vol rad; congr 1; ring

theorem vol_pos {R : Req} (F : Fam R) : 0 < F.vol := by
  have := Nat.pos_of_ne_zero F.fits.1
  have := rad_pos F.N
  rw [vol_eq]; positivity

theorem inj_f {N : ℕ} (hN : N ≠ 0) {P Q P' Q' : ℤ} (h1 : fB N P = fB N P')
    (h2 : fC N P Q = fC N P' Q') : P = P' ∧ Q = Q' :=
  coef_injective (R := ℤ) (by exact_mod_cast hN) h1 h2

/-- The lower bound at one scale. -/
theorem sieve_at {R : Req} (F : Fam R) (hK : ∀ p, p.Prime → p < 17 → p ∣ F.N) {X : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hXn : (n : ℝ) ^ 16 ≤ X) (hXn' : X ≤ 2 * (n : ℝ) ^ 16)
    (hX : 1000 * ((F.N : ℝ) ^ 3 * rad F.N) ≤ X) (hbig : 10 ^ 20 ≤ F.vol * n) :
    ∃ S : Finset (ℤ × ℤ), 1 / 65536 * X ^ 3 * F.vol ≤ S.card ∧
      ∀ pq ∈ S, F.Mem pq.1 pq.2 ∧ Member R F.N X pq.1 pq.2 := by
  classical
  have hN0 := F.fits.1
  have hN := Nat.pos_of_ne_zero hN0
  have hm := rad_pos F.N
  obtain ⟨P₀, Q₀, h0⟩ := exists_crt F
  obtain ⟨k, l, I, J, hI, hJ, hIX, hbox⟩ := exists_box hN hm P₀ Q₀ hX
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ (F.N : ℝ) ^ 3 * rad F.N :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hN)) (by exact_mod_cast hm)
  have hX100 : 100 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  let P : ℕ → ℤ := fun i => P₀ + rad F.N * (k + i)
  let Q : ℕ → ℤ := fun j => Q₀ + rad F.N * (l + j)
  let pq : ℕ × ℕ → ℤ × ℤ := fun ij => (P ij.1, Q ij.2)
  let bc : ℕ × ℕ → ℤ × ℤ := fun ij => (fB F.N (P ij.1), fC F.N (P ij.1) (Q ij.2))
  have hmem : ∀ ij : ℕ × ℕ, F.Mem (P ij.1) (Q ij.2) := fun ij => mem_add h0 _ _
  have hinj : Function.Injective pq := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have hm' : ((rad F.N : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [pq, P, Q, Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff, hm', or_false,
      Nat.cast_inj] at h
    rw [h.1, h.2]
  have hbinj : Function.Injective bc := fun ij ij' h =>
    hinj (Prod.ext (inj_f hN0 (congrArg Prod.fst h) (congrArg Prod.snd h)).1
      (inj_f hN0 (congrArg Prod.fst h) (congrArg Prod.snd h)).2)
  let G := range I ×ˢ range J
  let mid : ℕ × ℕ → Prop := fun ij => ∃ p : ℕ, p.Prime ∧ ¬ p ∣ F.N ∧ p < n ^ 30 ∧
    Def p (fB F.N (P ij.1)) (fC F.N (P ij.1) (Q ij.2)) (-1)
  let good : ℕ × ℕ → Prop := fun ij => Member R F.N X (P ij.1) (Q ij.2)
  let S := G.filter good
  let T := G.filter mid
  let U := G.filter fun ij => Small X (16 * n ^ 9) (bc ij)
  have hcov : G ⊆ S ∪ T ∪ U := fun ij hij => by
    obtain ⟨hi, hj⟩ := mem_product.1 hij
    rcases member_or F hX100 (hmem ij) (hbox _ (mem_range.1 hi) _ (mem_range.1 hj))
      (M := n ^ 30) (Nat.one_le_pow _ _ hn) (scale_B hX0.le hXn') with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hij, h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hij, h⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨hij, h⟩)
  have hcard : I * J ≤ S.card + T.card + U.card := by
    have := (card_le_card hcov).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    simpa [G] using this
  have hT := card_mid_le (K := 17) (M := n ^ 30) (I := I) (J := J) (by norm_num)
    (d := (F.N : ℤ) ^ 3 * rad F.N) (fun i => fB F.N (P i)) (fun i => fC F.N (P i) (Q 0)) T
    (filter_subset _ _) fun ij hij => by
      obtain ⟨p, hp, hpN, hpM, hdef⟩ := (mem_filter.1 hij).2
      refine ⟨p, hp, not_lt.1 fun h => hpN (hK p hp h), hpM, fun hd => hpN ?_, ?_⟩
      · have hd : p ∣ F.N ^ 3 * rad F.N := by exact_mod_cast hd
        rcases hp.dvd_mul.1 hd with h | h
        · exact hp.dvd_of_dvd_pow h
        · exact h.trans (Nat.prod_primeFactors_dvd _)
      · convert hdef using 1; simp only [Q, fC]; push_cast; ring
  have hU := card_small_le hX100 (B := 16 * n ^ 9) (by have := Nat.one_le_pow 9 n hn; omega)
    (U.image bc) fun x hx => by
      obtain ⟨ij, hij, rfl⟩ := mem_image.1 hx; exact (mem_filter.1 hij).2
  rw [card_image_of_injective _ hbinj] at hU
  refine ⟨S.image pq, ?_, fun x hx => ?_⟩
  · rw [card_image_of_injective _ hinj]
    have hv := vol_pos F
    have hIJ : X ^ 3 * F.vol / 16384 ≤ (I : ℝ) * J := by
      calc X ^ 3 * F.vol / 16384 = X / (128 * ((F.N : ℝ) ^ 2 * rad F.N)) *
            (X ^ 2 / (128 * ((F.N : ℝ) ^ 3 * rad F.N))) := by rw [vol_eq]; field_simp; ring
        _ ≤ _ := mul_le_mul hI hJ (by positivity) (Nat.cast_nonneg _)
    have := compare (v := X ^ 3 * F.vol / (n : ℝ) ^ 48) (w := X ^ 3 * F.vol) (n := n)
      (s := S.card) (t := T.card) (u := U.card) (by positivity) (by field_simp) hn1 ?_
      (hIX.trans hXn') (Nat.cast_nonneg _) hIJ (by exact_mod_cast hcard) ?_ ?_
    · linarith
    · refine hbig.trans ?_
      gcongr
      rw [le_div_iff₀ (by positivity), mul_comm]
      gcongr
      calc (n : ℝ) ^ 48 = ((n : ℝ) ^ 16) ^ 3 := by ring
        _ ≤ X ^ 3 := by gcongr
    · push_cast at hT; norm_num at hT; exact hT
    · have : (U.card : ℝ) ≤ 8 ^ 3 * (25 * 49 * 33 * (16 * (n : ℝ) ^ 9) ^ 5) := by
        exact_mod_cast hU
      refine this.trans ?_
      calc _ = (8 ^ 3 * (25 * 49 * 33) * 16 ^ 5 : ℝ) * (n : ℝ) ^ 45 := by ring
        _ ≤ _ := by gcongr; norm_num
  · obtain ⟨ij, hij, rfl⟩ := mem_image.1 hx
    exact ⟨hmem ij, (mem_filter.1 hij).2⟩

theorem sieve_main : Sieve := by
  refine ⟨1 / 65536, by norm_num, fun R => ?_⟩
  obtain ⟨F, hK⟩ := exists_fam R 17 (by norm_num)
  refine ⟨F, ?_⟩
  have hv := vol_pos F
  filter_upwards [eventually_ge_atTop (((⌈10 ^ 20 / F.vol⌉₊ + 32 : ℕ) : ℝ) ^ 16),
    eventually_ge_atTop (1000 * ((F.N : ℝ) ^ 3 * rad F.N))] with X h1 h2
  obtain ⟨n, hn, h3, h4⟩ := exists_scale h1
  refine sieve_at F hK (by omega) h3 h4 h2 ?_
  rw [← div_le_iff₀' hv]
  exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_right _ 32).trans hn)

end

end CubicKernel.Arith.Sv
