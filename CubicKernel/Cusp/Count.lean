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
public import CubicKernel.Cusp.Coset

@[expose] public section

/-! The cusp count over `ℤ`. -/

set_option linter.all false

namespace CubicKernel.Forms.Cusp

open Finset Matrix

/-- The leading `2 × 2` block. -/
def blk (t : ℤ × ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![t.1, t.2.1; t.2.1, t.2.2]

lemma det_blk (t : ℤ × ℤ × ℤ) : (blk t).det = t.1 * t.2.2 - t.2.1 ^ 2 := by
  simp [blk, det_fin_two]; ring

lemma blk_symm (t : ℤ × ℤ × ℤ) : (blk t).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The entries `(a, b, c)` of `M`. -/
def tri (M : Matrix (Fin 3) (Fin 3) ℤ) : ℤ × ℤ × ℤ := (M 0 0, M 0 1, M 1 1)

/-- The entries `(d, e)` of `M`. -/
def col (M : Matrix (Fin 3) (Fin 3) ℤ) : Fin 2 → ℤ := ![M 0 2, M 1 2]

lemma det_tri {M : Matrix (Fin 3) (Fin 3) ℤ} : (blk (tri M)).det = M 0 0 * M 1 1 - M 0 1 ^ 2 :=
  det_blk _

lemma det_split {M : Matrix (Fin 3) (Fin 3) ℤ} (hs : M.IsSymm) :
    M.det = (blk (tri M)).det * M 2 2 - col M ⬝ᵥ (blk (tri M)).adjugate *ᵥ col M := by
  rw [det_tri, det_fin_three, hs.apply 0 1, hs.apply 0 2, hs.apply 1 2]
  simp [blk, tri, col, adjugate_fin_two, dotProduct, mulVec, Fin.sum_univ_two]; ring

lemma eq_of_split {M M' : Matrix (Fin 3) (Fin 3) ℤ} (hs : M.IsSymm) (hs' : M'.IsSymm)
    (hd : M.det = M'.det) (hG : (blk (tri M)).det ≠ 0) (h1 : tri M = tri M')
    (h2 : col M = col M') : M = M' := by
  have hz : M 2 2 = M' 2 2 := by
    rw [det_split hs, det_split hs', ← h1, ← h2] at hd
    exact mul_left_cancel₀ hG (sub_left_inj.1 hd)
  simp only [tri, Prod.mk.injEq] at h1
  have h02 : M 0 2 = M' 0 2 := congrFun h2 0
  have h12 : M 1 2 = M' 1 2 := congrFun h2 1
  ext i j
  fin_cases i <;> fin_cases j
  · exact h1.1
  · exact h1.2.1
  · exact h02
  · exact (hs.apply 0 1).trans (h1.2.1.trans (hs'.apply 0 1).symm)
  · exact h1.2.2
  · exact h12
  · exact (hs.apply 0 2).trans (h02.trans (hs'.apply 0 2).symm)
  · exact (hs.apply 1 2).trans (h12.trans (hs'.apply 1 2).symm)
  · exact hz

/-- Matrices with a fixed leading block. -/
lemma card_fiber_le (κ : ℤ) (t : ℤ × ℤ × ℤ) (hG : (blk t).det ≠ 0) (b : Fin 2 → ℝ)
    (hb : ∀ i, 0 ≤ b i) (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (hS : ∀ M ∈ S, M.IsSymm ∧ M.det = κ ∧ tri M = t ∧ ∀ i, |(col M i : ℝ)| ≤ b i) :
    (S.card : ℝ) ≤ wt (dd (blk t)) * boxSize (blk t) b := by
  have hinj : (S.image col).card = S.card := card_image_of_injOn fun M hM M' hM' h => by
    obtain ⟨s1, d1, t1, -⟩ := hS M hM
    obtain ⟨s2, d2, t2, -⟩ := hS M' hM'
    exact eq_of_split s1 s2 (d1.trans d2.symm) (t1 ▸ hG) (t1.trans t2.symm) h
  rw [← hinj]
  refine card_quad_le hG (blk_symm t) (-((blk t).det.sign * κ)) b hb _ fun x hx => ?_
  obtain ⟨M, hM, rfl⟩ := mem_image.1 hx
  obtain ⟨s1, d1, rfl, h⟩ := hS M hM
  refine ⟨⟨M 2 2, ?_⟩, h⟩
  have e : (dd (blk (tri M)) : ℤ) = (blk (tri M)).det.sign * (blk (tri M)).det :=
    (Int.sign_mul_self _).symm
  rw [qf, adj, smul_mulVec, dotProduct_smul, smul_eq_mul, e, ← d1, det_split s1]; ring

lemma boxSize_le {t : ℤ × ℤ × ℤ} (hG : (blk t).det ≠ 0) {X τ : ℝ} (hX : 1 ≤ X) (hτ : 1 ≤ τ)
    (h1 : |(t.1 : ℝ)| ≤ X) (h2 : |(t.2.1 : ℝ)| ≤ X) (h3 : |(t.2.2 : ℝ)| ≤ X) :
    boxSize (blk t) ![X, X * τ] ≤ 49 * X ^ 2 * τ := by
  have r0 : (rad (blk t) 0 : ℝ) ≤ 2 * X := by
    simp only [rad, Fin.sum_univ_two, blk]; push_cast; simp; linarith
  have r1 : (rad (blk t) 1 : ℝ) ≤ 2 * X := by
    simp only [rad, Fin.sum_univ_two, blk]; push_cast; simp; linarith
  have n0 := rad_nonneg hG 0
  have n1 := rad_nonneg hG 1
  have hXτ : X ≤ X * τ := le_mul_of_one_le_right (by linarith) hτ
  simp only [boxSize, Fin.prod_univ_two, cons_val_zero, cons_val_one]
  calc _ ≤ (7 * X) * (7 * (X * τ)) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    _ = _ := by ring

lemma sum_signed_le (D : Finset ℤ) (w : ℕ → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∑ d ∈ D, w d.natAbs ≤ 2 * ∑ e ∈ D.image Int.natAbs, w e := by
  rw [← sum_fiberwise_of_maps_to (fun d hd => mem_image_of_mem Int.natAbs hd), mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [sum_congr rfl fun d hd => by rw [(mem_filter.1 hd).2], sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hw e)
  have : (D.filter fun d => d.natAbs = e).card ≤ ({(e : ℤ), -(e : ℤ)} : Finset ℤ).card :=
    card_le_card fun d hd => by
      have := (mem_filter.1 hd).2
      simp only [mem_insert, mem_singleton]; omega
  exact_mod_cast this.trans card_le_two

/-- The determinant of the leading block. -/
def dl (t : ℤ × ℤ × ℤ) : ℤ := (blk t).det

/-- The entry kept fixed when summing over blocks. -/
def key (t : ℤ × ℤ × ℤ) : ℤ := if t.2.2 = 0 then t.1 else t.2.1

/-- Summing the weight over blocks. -/
lemma sum_tri_le {B L M : ℝ} (hB : 1 ≤ B) (hL : 0 ≤ L) (hM : 0 ≤ M) (T : Finset (ℤ × ℤ × ℤ))
    (hT : ∀ t ∈ T, |(key t : ℝ)| ≤ B)
    (hw : ∀ D : Finset ℤ, D ⊆ T.image dl → ∑ d ∈ D, wt d.natAbs ≤ L)
    (hf : ∀ k d, ((T.filter fun t => key t = k ∧ dl t = d).card : ℝ) ≤ M) :
    ∑ t ∈ T, wt (dd (blk t)) ≤ 3 * B * (M * L) := by
  rw [← sum_fiberwise_of_maps_to (fun t ht => mem_image_of_mem key ht)]
  have hcard : ((T.image key).card : ℝ) ≤ 3 * B := by
    refine (card_int_le (b := B) (by linarith) _ fun a ha => ?_).trans (by linarith)
    obtain ⟨t, ht, rfl⟩ := mem_image.1 ha
    exact hT t ht
  refine (sum_le_card_nsmul _ _ (M * L) fun k _ => ?_).trans ?_
  · set U := T.filter fun t => key t = k
    rw [← sum_fiberwise_of_maps_to (fun t ht => mem_image_of_mem dl ht)]
    refine (sum_le_sum (g := fun d => M * wt d.natAbs) fun d _ => ?_).trans ?_
    · rw [sum_congr rfl fun t ht => show wt (dd (blk t)) = wt d.natAbs by
        rw [← (mem_filter.1 ht).2]; rfl, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (hf k d)) (wt_nonneg _)
      rw [filter_filter]
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hw _ (image_subset_image (filter_subset _ _))) hM
  · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- Blocks with fixed key and determinant. -/
lemma card_key_le {M : ℝ} (hM : 2 ≤ M) (T : Finset (ℤ × ℤ × ℤ)) (k d : ℤ)
    (hT : ∀ t ∈ T, t.1 ≠ 0 ∧ 2 * ((t.1 * t.2.2).natAbs.divisors.card : ℝ) ≤ M) :
    ((T.filter fun t => key t = k ∧ dl t = d).card : ℝ) ≤ M + 2 := by
  set U := T.filter fun t => key t = k ∧ dl t = d
  have hU : ∀ t ∈ U, t ∈ T ∧ key t = k ∧ t.1 * t.2.2 - t.2.1 ^ 2 = d := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 ht
    exact ⟨h1, h2, (det_blk t).symm.trans h3⟩
  rw [← card_filter_add_card_filter_not (s := U) fun t => t.2.2 = 0, Nat.cast_add, add_comm]
  gcongr
  · set V := U.filter fun t => ¬ t.2.2 = 0
    have hV : ∀ t ∈ V, t.2.1 = k ∧ t.1 * t.2.2 = d + k ^ 2 ∧ t.1 * t.2.2 ≠ 0 := fun t ht => by
      obtain ⟨ht, hc⟩ := mem_filter.1 ht
      obtain ⟨h1, h2, h3⟩ := hU t ht
      rw [key, ite_eq_right hc] at h2
      subst h2
      exact ⟨rfl, by linear_combination h3, mul_ne_zero (hT t h1).1 hc⟩
    rcases V.eq_empty_or_nonempty with h | ⟨t0, ht0⟩
    · rw [h]; simp; linarith
    obtain ⟨-, e0, n0⟩ := hV t0 ht0
    set n := (d + k ^ 2).natAbs
    have hn : n ≠ 0 := Int.natAbs_ne_zero.2 (e0 ▸ n0)
    have hinj : (V.image Prod.fst).card = V.card := card_image_of_injOn fun t ht t' ht' h => by
      obtain ⟨a1, b1, -⟩ := hV t ht
      obtain ⟨a2, b2, -⟩ := hV t' ht'
      rw [← h] at b2
      exact Prod.ext h (Prod.ext (a1.trans a2.symm)
        (mul_left_cancel₀ (hT t (hU t (mem_filter.1 ht).1).1).1 (b1.trans b2.symm)))
    have := sum_signed_le (V.image Prod.fst) (fun _ => 1) fun _ => zero_le_one
    simp only [sum_const, nsmul_eq_mul, mul_one, hinj] at this
    refine this.trans (le_trans ?_ (e0 ▸ (hT t0 (hU t0 (mem_filter.1 ht0).1).1).2))
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_card fun e he => ?_)) (by norm_num)
    obtain ⟨w, hw, rfl⟩ := mem_image.1 he
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
    exact Nat.mem_divisors.2 ⟨Int.natAbs_dvd_natAbs.2 ⟨t.2.2, (hV t ht).2.1.symm⟩, hn⟩
  · set V := U.filter fun t => t.2.2 = 0
    have hV : ∀ t ∈ V, t.1 = k ∧ t.2.2 = 0 ∧ -t.2.1 ^ 2 = d := fun t ht => by
      obtain ⟨ht, hc⟩ := mem_filter.1 ht
      obtain ⟨-, h2, h3⟩ := hU t ht
      rw [key, ite_eq_left hc] at h2
      exact ⟨h2, hc, by rw [← h3, hc]; ring⟩
    rcases V.eq_empty_or_nonempty with h | ⟨t0, ht0⟩
    · rw [h]; simp
    obtain ⟨a0, c0, e0⟩ := hV t0 ht0
    have : V ⊆ {t0, (k, -t0.2.1, 0)} := fun t ht => by
      obtain ⟨a1, c1, e1⟩ := hV t ht
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (neg_inj.1 (e1.trans e0.symm)) with h | h
      · exact mem_insert.2 (Or.inl (Prod.ext (a1.trans a0.symm) (Prod.ext h (c1.trans c0.symm))))
      · exact mem_insert_of_mem (mem_singleton.2 (Prod.ext a1 (Prod.ext h c1)))
    exact_mod_cast (card_le_card this).trans card_le_two

/-- The hypotheses of the cusp count. -/
structure InCusp (κ : ℤ) (X τ : ℝ) (M : Matrix (Fin 3) (Fin 3) ℤ) : Prop where
  symm : M.IsSymm
  det : M.det = κ
  ne : M 0 0 ≠ 0
  minor : M 0 0 * M 1 1 - M 0 1 ^ 2 ≠ 0
  b00 : |(M 0 0 : ℝ)| * τ ^ 2 ≤ X
  b01 : |(M 0 1 : ℝ)| * τ ≤ X
  b11 : |(M 1 1 : ℝ)| ≤ X
  b02 : |(M 0 2 : ℝ)| ≤ X
  b12 : |(M 1 2 : ℝ)| ≤ X * τ

lemma one_le_abs {a : ℤ} (h : a ≠ 0) : (1 : ℝ) ≤ |(a : ℝ)| := by
  exact_mod_cast Int.one_le_abs h

lemma cast_natAbs (d : ℤ) : (d.natAbs : ℝ) = |(d : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

/-- The number of matrices in the cusp at depth `τ`. -/
theorem card_cusp_le {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (κ : ℤ) (X τ : ℝ), 1 ≤ X → 1 ≤ τ →
    ∀ S : Finset (Matrix (Fin 3) (Fin 3) ℤ), (∀ M ∈ S, InCusp κ X τ M) →
      (S.card : ℝ) ≤ C * X ^ 3 * X ^ η := by
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨C, hC, h⟩ := sum_wt_le hη4
  obtain ⟨C', hC', h'⟩ := card_divisors_le hη4
  set E : ℝ := 2 ^ (η / 4)
  have hE : 0 ≤ E := by positivity
  refine ⟨147 * ((2 * C' * E + 4) * (2 * C * E)), by positivity, fun κ X τ hX hτ S hS => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨M0, hM0⟩
  · simp; positivity
  have hτ2 : τ ^ 2 ≤ X :=
    (le_mul_of_one_le_left (by positivity) (one_le_abs (hS M0 hM0).ne)).trans (hS M0 hM0).b00
  have hτ0 : 0 < τ := by linarith
  have hττ : τ ≤ τ ^ 2 := by nlinarith
  set A := X / τ ^ 2 with hAdef
  set B := X / τ with hBdef
  have hB : 1 ≤ B := (one_le_div hτ0).2 (hττ.trans hτ2)
  have hAB : A ≤ B := div_le_div_of_nonneg_left (by linarith) hτ0 hττ
  have hBX : B ≤ X := div_le_self (by linarith) hτ
  have hT : ∀ t ∈ S.image tri, (blk t).det ≠ 0 ∧ t.1 ≠ 0 ∧ |(t.1 : ℝ)| ≤ A ∧
      |(t.2.1 : ℝ)| ≤ B ∧ |(t.2.2 : ℝ)| ≤ X := by
    intro t ht
    obtain ⟨M, hM, rfl⟩ := mem_image.1 ht
    have c := hS M hM
    exact ⟨det_tri ▸ c.minor, c.ne, (le_div_iff₀ (by positivity)).2 c.b00,
      (le_div_iff₀ hτ0).2 c.b01, c.b11⟩
  have hac : ∀ t ∈ S.image tri, |((t.1 * t.2.2 : ℤ) : ℝ)| ≤ X ^ 2 := fun t ht => by
    obtain ⟨-, -, h1, -, h3⟩ := hT t ht
    rw [Int.cast_mul, abs_mul, sq]
    exact mul_le_mul ((h1.trans hAB).trans hBX) h3 (abs_nonneg _) (by linarith)
  set Y : ℝ := 2 * X ^ 2
  have hY : (1 : ℝ) ≤ Y := by simp only [Y]; nlinarith
  set Z : ℝ := X ^ (η / 2)
  have hZ : 1 ≤ Z := Real.one_le_rpow hX (by positivity)
  have hpow : Y ^ (η / 4) = E * Z := by
    simp only [Y, E, Z]
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast X 2,
      ← Real.rpow_mul (by linarith)]
    congr 2; push_cast; ring
  have hZZ : X ^ η = Z * Z := by
    simp only [Z]; rw [← Real.rpow_add (by linarith)]; congr 1; ring
  set L := 2 * (C * (E * Z)) with hLdef
  have hL : 0 ≤ L := by positivity
  have hw : ∀ D : Finset ℤ, D ⊆ (S.image tri).image dl →
      ∑ d ∈ D, wt d.natAbs ≤ L := fun D hD => by
    rw [hLdef, ← hpow]
    refine (sum_signed_le D wt wt_nonneg).trans (mul_le_mul_of_nonneg_left
      (h _ hY _ fun e he => ?_) (by norm_num))
    obtain ⟨d, hd, rfl⟩ := mem_image.1 he
    obtain ⟨t, ht, rfl⟩ := mem_image.1 (hD hd)
    obtain ⟨h0, -, -, h2, -⟩ := hT t ht
    refine ⟨Int.natAbs_ne_zero.2 h0, ?_⟩
    rw [cast_natAbs, dl, det_blk, Int.cast_sub]
    have p2 : |((t.2.1 ^ 2 : ℤ) : ℝ)| ≤ X ^ 2 := by
      rw [Int.cast_pow, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h2.trans hBX) 2
    exact (abs_sub _ _).trans (by simp only [Y]; linarith [hac t ht])
  set M := 2 * (C' * (E * Z)) + 2
  have hM : 2 ≤ M := by simp only [M]; linarith [show 0 ≤ C' * (E * Z) by positivity]
  have hdiv : ∀ t ∈ S.image tri, t.1 ≠ 0 ∧ 2 * ((t.1 * t.2.2).natAbs.divisors.card : ℝ) ≤ M :=
    fun t ht => by
    refine ⟨(hT t ht).2.1, ?_⟩
    have : ((t.1 * t.2.2).natAbs : ℝ) ^ (η / 4) ≤ E * Z := by
      rw [← hpow, cast_natAbs]
      exact Real.rpow_le_rpow (abs_nonneg _) (by simp only [Y]; nlinarith [hac t ht]) hη4.le
    have := (h' (t.1 * t.2.2).natAbs).trans (mul_le_mul_of_nonneg_left this hC')
    simp only [M]; linarith
  have hsum := sum_tri_le hB hL (by linarith) _ (fun t ht => by
    unfold key; split_ifs
    · exact (hT t ht).2.2.1.trans hAB
    · exact (hT t ht).2.2.2.1) hw fun k d => card_key_le hM _ k d hdiv
  have hmain := card_le_fiber S tri (fun t => wt (dd (blk t)) * (49 * X ^ 2 * τ)) fun t ht => by
    obtain ⟨h0, -, h1, h2, h3⟩ := hT t ht
    refine (card_fiber_le κ t h0 ![X, X * τ] (fun i => by fin_cases i <;> simp <;> positivity) _
      fun N hN => ?_).trans (mul_le_mul_of_nonneg_left
        (boxSize_le h0 hX hτ ((h1.trans hAB).trans hBX) (h2.trans hBX) h3) (wt_nonneg _))
    have c := hS _ (mem_filter.1 hN).1
    obtain ⟨-, rfl⟩ := mem_filter.1 hN
    refine ⟨c.symm, c.det, rfl, fun i => ?_⟩
    fin_cases i
    · exact c.b02
    · exact c.b12
  rw [← sum_mul] at hmain
  have hBτ : B * τ = X := div_mul_cancel₀ _ hτ0.ne'
  have hM4 : M + 2 ≤ (2 * C' * E + 4) * Z := by simp only [M]; nlinarith
  calc (S.card : ℝ) ≤ _ := hmain
    _ ≤ 3 * B * ((M + 2) * L) * (49 * X ^ 2 * τ) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = 147 * ((M + 2) * L) * X ^ 2 * (B * τ) := by ring
    _ ≤ 147 * ((2 * C' * E + 4) * Z * L) * X ^ 2 * (B * τ) := by gcongr
    _ = _ := by rw [hLdef, hZZ, hBτ]; ring

end CubicKernel.Forms.Cusp
