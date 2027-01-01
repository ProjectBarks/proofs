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

public import TernaryKernel.Count.Conic

/-!
# Points of a box on a conic modulo `q`

Lemma 8: the number of `(x, y)` in a square of side `R` with
`x² + D y² ≡ b (mod q)` is `O(R² / q + q ^ (3/4))`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace PlaneLib.Conic

open Finset

/-- The square `[a.1, a.1 + R) × [a.2, a.2 + R)`. -/
def box (a : ℤ × ℤ) (R : ℕ) : Finset (ℤ × ℤ) := Ico a.1 (a.1 + R) ×ˢ Ico a.2 (a.2 + R)

lemma mem_box {a z : ℤ × ℤ} {R : ℕ} :
    z ∈ box a R ↔ (a.1 ≤ z.1 ∧ z.1 < a.1 + R) ∧ (a.2 ≤ z.2 ∧ z.2 < a.2 + R) := by
  simp [box]

/-- The form on integer points. -/
def val (D : ℤ) (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + D * z.2 ^ 2

def idx (L : ℕ) : Finset (ℕ × ℕ) := range L ×ˢ range L

def dif (i : ℕ × ℕ) : ℤ := (i.1 : ℤ) - i.2

lemma le_card_dif (R : ℕ) {k : ℤ} (hk : 0 ≤ k) (hk' : k < R) :
    R ≤ ((idx (2 * R)).filter fun i => dif i = k).card := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  refine (card_range R).ge.trans (card_le_card_of_injOn (fun j => (j + k, j)) ?_ ?_)
  · intro j hj
    have hj : j < R := mem_range.1 hj
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 ?_, mem_range.2 ?_⟩, ?_⟩ <;>
      simp only [dif] <;> omega
  · intro i _ j _ h; simpa using h

variable {q : ℕ} [hq : Fact q.Prime]

lemma card_dif_dvd_le (L : ℕ) :
    ((idx L).filter fun i : ℕ × ℕ => ((dif i : ℤ) : ZMod q) = 0).card ≤ L * (L / q + 1) := by
  have := card_le_card_of_injOn (s := (idx L).filter fun i : ℕ × ℕ => ((dif i : ℤ) : ZMod q) = 0)
    (t := range L ×ˢ range (L / q + 1)) (fun i => (i.1, i.2 / q)) ?_ ?_
  · simpa using this
  · intro i hi
    simp only [coe_filter, Set.mem_setOf_eq, idx, mem_product, mem_range] at hi
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨hi.1.1, Nat.lt_succ_of_le (Nat.div_le_div_right hi.1.2.le)⟩
  · intro i hi j hj h
    have hi := (mem_filter.1 hi).2
    have hj := (mem_filter.1 hj).2
    simp only [dif] at hi hj
    simp only [Prod.mk.injEq] at h
    push_cast at hi hj
    rw [h.1] at hi
    have e : (i.2 : ZMod q) = j.2 := by linear_combination hj - hi
    rw [ZMod.natCast_eq_natCast_iff] at e
    refine Prod.ext h.1 ?_
    rw [← Nat.div_add_mod i.2 q, ← Nat.div_add_mod j.2 q, h.2, e]

/-- The transform of the triangular weight. -/
noncomputable def W (L : ℕ) (u : ZMod q) : ℝ := ‖∑ i ∈ range L, ψ (u * (i : ZMod q))‖ ^ 2

lemma W_nonneg (L : ℕ) (u : ZMod q) : 0 ≤ W L u := by unfold W; positivity

lemma W_eq (L : ℕ) (u : ZMod q) : (W L u : ℂ) = ∑ i ∈ idx L, ψ (u * (dif i : ZMod q)) := by
  rw [W, normSq_sum, idx, sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1; simp only [dif]; push_cast; ring

lemma W_zero (L : ℕ) : W L (0 : ZMod q) = (L : ℝ) ^ 2 := by simp [W, ψ_zero]

lemma sum_W_le (L : ℕ) : ∑ u : ZMod q, W L u ≤ q * (L * (((L / q : ℕ) : ℝ) + 1)) := by
  have : ((∑ u : ZMod q, W L u : ℝ) : ℂ) =
      (((q : ℝ) * ((idx L).filter fun i : ℕ × ℕ => ((dif i : ℤ) : ZMod q) = 0).card : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [W_eq]
    rw [sum_comm]
    simp only [sum_ψ]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    push_cast; ring
  rw [Complex.ofReal_injective this]
  have := card_dif_dvd_le (q := q) L
  have : (((idx L).filter fun i : ℕ × ℕ => ((dif i : ℤ) : ZMod q) = 0).card : ℝ) ≤
      L * ((L / q : ℕ) + 1) := by exact_mod_cast this
  gcongr

lemma sum_W_mul_le (L : ℕ) {D : ZMod q} (hD : D ≠ 0) : ∑ u : ZMod q, W L (u * D) = ∑ u : ZMod q, W L u :=
  Fintype.sum_equiv (Equiv.mulRight₀ D hD) _ _ fun _ => rfl

/-- The weighted count. -/
lemma weighted_le {D : ZMod q} (hD : D ≠ 0) (h2 : (2 : ZMod q) ≠ 0) {b : ZMod q} (hb : b ≠ 0)
    (a : ℤ × ℤ) (L : ℕ) {M : ℝ} (hM : 36 * (q : ℝ) ^ 3 ≤ M ^ 4) (hM0 : 0 ≤ M) :
    (q : ℝ) ^ 2 * (((idx L ×ˢ idx L).filter fun p =>
      nrm D ((a.1 + dif p.1 : ℤ), (a.2 + dif p.2 : ℤ)) = b).card : ℝ) ≤
      (L : ℝ) ^ 4 * (2 * q) + (∑ u : ZMod q, W L u) ^ 2 * M := by
  set P := idx L ×ˢ idx L
  let pt : (ℕ × ℕ) × (ℕ × ℕ) → ZMod q × ZMod q :=
    fun p => ((a.1 + dif p.1 : ℤ), (a.2 + dif p.2 : ℤ))
  let F : ZMod q × ZMod q → ℂ := fun w => ∑ p ∈ P, ψ (bil D w (pt p))
  have hF : ∀ w, F w = ψ (bil D w (a.1, a.2)) * ((W L w.1 * W L (w.2 * D) : ℝ) : ℂ) := by
    intro w
    rw [Complex.ofReal_mul, W_eq, W_eq, sum_mul_sum, mul_sum]
    simp only [F, P, sum_product, mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    rw [← ψ_add, ← ψ_add]; congr 1; simp only [bil, pt]; push_cast; ring
  have hFn : ∀ w, ‖F w‖ = W L w.1 * W L (w.2 * D) := by
    intro w
    rw [hF, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (W_nonneg _ _) (W_nonneg _ _))]
    simp [ψ, ZMod.stdAddChar_apply]
  set N := (P.filter fun p => nrm D (pt p) = b).card
  have hid : (((q : ℝ) ^ 2 * N : ℝ) : ℂ) = ∑ w, F w * S D b (-w) := by
    have : ∀ w, F w * S D b (-w) = ∑ p ∈ P, ∑ z ∈ con D b, ψ (bil D w (pt p - z)) := by
      intro w
      simp only [F, S, sum_mul_sum, ← ψ_add]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
      congr 1; simp only [bil, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; ring
    simp only [this]
    rw [sum_comm]
    have h3 : ∀ p ∈ P, ∑ w, ∑ z ∈ con D b, ψ (bil D w (pt p - z)) =
        if nrm D (pt p) = b then (q : ℂ) ^ 2 else 0 := by
      intro p _
      rw [sum_comm]
      simp only [sum_bil hD, sub_eq_zero, sum_ite_eq, mem_con]
    rw [sum_congr rfl h3, ← sum_filter, sum_const, nsmul_eq_mul]
    simp only [N]; push_cast; ring
  have hle : (q : ℝ) ^ 2 * N ≤ ∑ w, W L w.1 * W L (w.2 * D) * ‖S D b (-w)‖ := by
    have := norm_sum_le univ fun w => F w * S D b (-w)
    rw [← hid, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    simpa only [norm_mul, hFn] using this
  refine hle.trans ?_
  have hpt : ∀ w : ZMod q × ZMod q, W L w.1 * W L (w.2 * D) * ‖S D b (-w)‖ ≤
      (if w = 0 then (L : ℝ) ^ 4 * (2 * q) else 0) + W L w.1 * W L (w.2 * D) * M := by
    intro w
    have h0 := mul_nonneg (W_nonneg L w.1) (W_nonneg L (w.2 * D))
    split_ifs with hw
    · subst hw
      have : ‖S D b (-0)‖ ≤ 2 * q := by
        refine (norm_sum_le _ _).trans ?_
        simp only [ψ, ZMod.stdAddChar_apply, Circle.norm_coe, sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_level_le b
      have e : W L (0 : ZMod q × ZMod q).1 * W L ((0 : ZMod q × ZMod q).2 * D) = (L : ℝ) ^ 4 := by
        simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, W_zero]; ring
      have := mul_le_mul_of_nonneg_left this h0
      have := mul_nonneg h0 hM0
      rw [e] at *; linarith
    · rw [zero_add]
      refine mul_le_mul_of_nonneg_left ?_ h0
      exact le_of_pow_le_pow_left₀ (by norm_num) hM0
        ((S_pow_four_le hD h2 hb (neg_ne_zero.2 hw)).trans hM)
  refine (sum_le_sum fun w _ => hpt w).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_ite_eq' , ← sum_mul, Fintype.sum_prod_type]
  simp only [mem_univ, if_true]
  rw [← sum_mul_sum univ univ (W L) (fun u => W L (u * D)), sum_W_mul_le L hD, sq]

/-- **Lemma 8**, with the error `M` where `M ^ 4 ≥ 36 q ^ 3`. -/
theorem card_box_le {D : ℤ} (hD : (D : ZMod q) ≠ 0) (h2 : (2 : ZMod q) ≠ 0) {b : ℤ}
    (hb : (b : ZMod q) ≠ 0) (a : ℤ × ℤ) {R : ℕ} (hR : 0 < R) {M : ℝ}
    (hM : 36 * (q : ℝ) ^ 3 ≤ M ^ 4) (hM0 : 0 ≤ M) :
    (((box a R).filter fun z => (q : ℤ) ∣ val D z - b).card : ℝ) ≤
      32 * (R : ℝ) ^ 2 / q + 4 * (2 * R / q + 1) ^ 2 * M := by
  set B := (box a R).filter fun z => (q : ℤ) ∣ val D z - b
  set P := (idx (2 * R) ×ˢ idx (2 * R)).filter fun p =>
      nrm (D : ZMod q) ((a.1 + dif p.1 : ℤ), (a.2 + dif p.2 : ℤ)) = b
  have hmaj : R ^ 2 * B.card ≤ P.card := by
    rw [card_eq_sum_card_fiberwise (f := fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      ((a.1 + dif p.1, a.2 + dif p.2) : ℤ × ℤ)) (s := P)
      (t := B ∪ P.image fun p => ((a.1 + dif p.1, a.2 + dif p.2) : ℤ × ℤ))
      (fun p hp => mem_union_right _ (mem_image_of_mem _ hp))]
    refine le_trans ?_ (sum_le_sum_of_subset subset_union_left)
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun z hz => ?_
    obtain ⟨hzb, hzd⟩ := mem_filter.1 hz
    rw [mem_box] at hzb
    have h1 := le_card_dif R (k := z.1 - a.1) (by omega) (by omega)
    have h3 := le_card_dif R (k := z.2 - a.2) (by omega) (by omega)
    rw [sq]
    refine (Nat.mul_le_mul h1 h3).trans ?_
    rw [← card_product]
    refine card_le_card fun p hp => ?_
    simp only [mem_product, mem_filter] at hp
    have e1 : a.1 + dif p.1 = z.1 := by omega
    have e2 : a.2 + dif p.2 = z.2 := by omega
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hp.1.1, hp.2.1⟩, ?_⟩, Prod.ext e1 e2⟩
    rw [e1, e2, ← sub_eq_zero]
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hzd
    simpa [val, nrm] using this
  have hw := weighted_le hD h2 hb a (2 * R) hM hM0
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.out.pos
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hW : ∑ u : ZMod q, W (2 * R) u ≤ q * (2 * R * (2 * R / q + 1)) := by
    refine (sum_W_le _).trans ?_
    push_cast
    gcongr
    simpa using Nat.cast_div_le (α := ℝ) (m := 2 * R) (n := q)
  have hW0 : 0 ≤ ∑ u : ZMod q, W (2 * R) u := sum_nonneg fun _ _ => W_nonneg _ _
  have hmaj' : (R : ℝ) ^ 2 * B.card ≤ P.card := by exact_mod_cast hmaj
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < q ^ 2 * R ^ 2 by positivity)
  calc (q : ℝ) ^ 2 * R ^ 2 * B.card ≤ q ^ 2 * P.card := by rw [mul_assoc]; gcongr
    _ ≤ _ := hw
    _ ≤ ((2 * R : ℕ) : ℝ) ^ 4 * (2 * q) + (q * (2 * R * (2 * R / q + 1))) ^ 2 * M := by gcongr
    _ = _ := by push_cast; field_simp; ring

/-- **Lemma 8** in the form `O(R² / q + q ^ (3/4))`. -/
theorem card_box_le' {D : ℤ} (hD : ¬ (q : ℤ) ∣ D) (hq2 : q ≠ 2) {b : ℤ}
    (hb : ¬ (q : ℤ) ∣ b) (a : ℤ × ℤ) (R : ℕ) :
    (((box a R).filter fun z => (q : ℤ) ∣ val D z - b).card : ℝ) ≤
      200 * ((R : ℝ) ^ 2 / q + (q : ℝ) ^ (3 / 4 : ℝ)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.out.pos
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.out.one_lt.le
  set m : ℝ := (q : ℝ) ^ (3 / 4 : ℝ) with hm
  have hm0 : 0 ≤ m := by positivity
  have hm4 : m ^ 4 = (q : ℝ) ^ 3 := by
    rw [hm, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
  have hmq : m ≤ q := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hq0.le ?_
    rw [hm4]; exact pow_le_pow_right₀ hq1 (by norm_num)
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [box]; positivity
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).1 this)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hD hb
  refine (card_box_le hD h2 hb a hR (M := 3 * m) (by rw [mul_pow, hm4]; nlinarith [pow_pos hq0 3])
    (by positivity)).trans ?_
  set t : ℝ := R / q
  have ht : 0 ≤ t := by positivity
  have e1 : 2 * (R : ℝ) / q = 2 * t := by rw [mul_div_assoc]
  have e2 : (R : ℝ) ^ 2 / q = t ^ 2 * q := by simp only [t]; field_simp
  rw [e1, mul_div_assoc, e2]
  have h3 : (2 * t + 1) ^ 2 ≤ 8 * t ^ 2 + 2 := by nlinarith [sq_nonneg (2 * t - 1)]
  have h4 : (2 * t + 1) ^ 2 * m ≤ (8 * t ^ 2 + 2) * m := by gcongr
  have h5 : t ^ 2 * m ≤ t ^ 2 * q := by gcongr
  have h6 : 0 ≤ t ^ 2 * q := by positivity
  nlinarith

end PlaneLib.Conic
