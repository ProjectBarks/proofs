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

public import SparseCorners.Defs

/-!
# Exponential sums

The second derivative test and exponential sums selected by differences of integer parts.
Numbered lemmas refer to `PROOF.md`.
-/

@[expose] public section

section
/-! Exponential characters, distance to the integers, geometric sums and Fejér kernels. -/

namespace SparseCorners.Control

open Finset Real Complex
open scoped ComplexConjugate

noncomputable section

/-- The character `e(x) = exp(2πix)`. -/
def ex (x : ℝ) : ℂ := Complex.exp (((2 * π * x : ℝ) : ℂ) * I)

/-- Distance from `x` to the nearest integer. -/
def dst (x : ℝ) : ℝ := |x - round x|

lemma ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring

@[simp] lemma ex_zero : ex 0 = 1 := by simp [ex]

@[simp] lemma norm_ex (x : ℝ) : ‖ex x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma ex_re (x : ℝ) : (ex x).re = Real.cos (2 * π * x) := Complex.exp_ofReal_mul_I_re _

lemma ex_im (x : ℝ) : (ex x).im = Real.sin (2 * π * x) := Complex.exp_ofReal_mul_I_im _

lemma ex_neg (x : ℝ) : ex (-x) = conj (ex x) := by
  unfold ex; rw [← Complex.exp_conj]; congr 1; simp [map_ofNat]

lemma ex_sub (x y : ℝ) : ex (x - y) = ex x * conj (ex y) := by
  rw [sub_eq_add_neg, ex_add, ex_neg]

lemma ex_int (k : ℤ) : ex k = 1 := by
  unfold ex; rw [← Complex.exp_int_mul_two_pi_mul_I k]; congr 1; push_cast; ring

lemma ex_add_int (x : ℝ) (k : ℤ) : ex (x + k) = ex x := by rw [ex_add, ex_int, mul_one]

lemma ex_nat_mul (n : ℕ) (x : ℝ) : ex (n * x) = ex x ^ n := by
  unfold ex; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring

lemma norm_ex_sub_one_le (x : ℝ) : ‖ex x - 1‖ ≤ 2 * π * |x| := by
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * x)
  rw [mul_comm I, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at this
  exact this

lemma norm_ex_sub_ex_le (x y : ℝ) : ‖ex x - ex y‖ ≤ 2 * π * |x - y| := by
  have : ex x - ex y = ex y * (ex (x - y) - 1) := by
    rw [mul_sub, ← ex_add, mul_one]; ring_nf
  rw [this, norm_mul, norm_ex, one_mul]; exact norm_ex_sub_one_le _

lemma norm_ex_sub_one (x : ℝ) : ‖ex x - 1‖ = 2 * |Real.sin (π * x)| := by
  have := Complex.norm_exp_I_mul_ofReal_sub_one (2 * π * x)
  rw [mul_comm I, show 2 * π * x / 2 = π * x by ring, norm_mul, Real.norm_two,
    Real.norm_eq_abs] at this
  exact this

lemma dst_nonneg (x : ℝ) : 0 ≤ dst x := abs_nonneg _

lemma dst_le (x : ℝ) (k : ℤ) : dst x ≤ |x - k| := round_le x k

lemma dst_le_half (x : ℝ) : dst x ≤ 1 / 2 := abs_sub_round x

lemma dst_le_abs (x : ℝ) : dst x ≤ |x| := by simpa using dst_le x 0

lemma dst_add_int (x : ℝ) (k : ℤ) : dst (x + k) = dst x := by
  simp [dst, round_add_intCast]

lemma dst_neg (x : ℝ) : dst (-x) = dst x := by
  apply le_antisymm
  · have := dst_le (-x) (-round x)
    rw [Int.cast_neg, show -x - -(round x : ℝ) = -(x - round x) by ring, abs_neg] at this
    exact this
  · have := dst_le x (-round (-x))
    rw [Int.cast_neg, show x - -(round (-x) : ℝ) = -(-x - round (-x)) by ring, abs_neg] at this
    exact this

lemma ex_sub_round (x : ℝ) : ex (x - round x) = ex x := by
  rw [sub_eq_add_neg, ← Int.cast_neg, ex_add_int]

lemma four_dst_le (x : ℝ) : 4 * dst x ≤ ‖ex x - 1‖ := by
  rw [← ex_sub_round x, norm_ex_sub_one]
  have h := abs_sub_round x
  have : |π * (x - round x)| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos pi_pos]; nlinarith [pi_pos]
  have h2 := Real.mul_abs_le_abs_sin this
  rw [abs_mul, abs_of_pos pi_pos, ← mul_assoc, div_mul_cancel₀ _ pi_pos.ne'] at h2
  unfold dst; linarith

lemma ex_ne_one {x : ℝ} (h : 0 < dst x) : ex x ≠ 1 := by
  intro e; have := four_dst_le x; rw [e] at this; simp at this; linarith

/-- Geometric sum bound. -/
lemma norm_geom_le (x : ℝ) (L : ℕ) :
    4 * dst x * ‖∑ i ∈ range L, ex (i * x)‖ ≤ 2 := by
  have h1 : (ex x - 1) * ∑ i ∈ range L, ex (i * x) = ex x ^ L - 1 := by
    simp_rw [ex_nat_mul]; rw [mul_comm, geom_sum_mul]
  have h2 : ‖ex x - 1‖ * ‖∑ i ∈ range L, ex (i * x)‖ ≤ 2 := by
    rw [← norm_mul, h1]
    calc ‖ex x ^ L - 1‖ ≤ ‖ex x ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp; norm_num
  exact le_trans (mul_le_mul_of_nonneg_right (four_dst_le x) (norm_nonneg _)) h2

/-- Orthogonality of characters on the grid `t / D`. -/
lemma sum_grid (D : ℕ) (hD : 0 < D) (h : ℤ) (hh : |h| < D) :
    ∑ t ∈ range D, ex (h * (t / D)) = if h = 0 then (D : ℂ) else 0 := by
  split_ifs with h0
  · simp [h0]
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hne : ex (h / D) ≠ 1 := by
    apply ex_ne_one
    rw [lt_iff_le_and_ne]; refine ⟨dst_nonneg _, fun e => h0 ?_⟩
    have e' : (h : ℝ) / D = round ((h : ℝ) / D) := by
      have := e.symm; unfold dst at this; rw [abs_eq_zero] at this; linarith
    rw [div_eq_iff hD'.ne'] at e'
    have e2 : h = round ((h : ℝ) / D) * D := by exact_mod_cast e'
    exact Int.eq_zero_of_abs_lt_dvd ⟨_, by rw [mul_comm]; exact e2⟩ hh
  have : ∑ t ∈ range D, ex (h * (t / D)) = ∑ t ∈ range D, ex (h / D) ^ t := by
    refine sum_congr rfl fun t _ => ?_
    rw [← ex_nat_mul]; congr 1; ring
  rw [this, geom_sum_eq hne, ← ex_nat_mul, mul_div_cancel₀ _ hD'.ne', ex_int]; simp

/-- The normalized Fejér kernel `|E_{i<M} e(i y)|^2`. -/
def fej (M : ℕ) (y : ℝ) : ℝ := ‖∑ i ∈ range M, ex (i * y)‖ ^ 2 / (M : ℝ) ^ 2

lemma fej_nonneg (M : ℕ) (y : ℝ) : 0 ≤ fej M y := by unfold fej; positivity

lemma normSq_sum_ex {ι : Type*} (s : Finset ι) (w f : ι → ℝ) :
    ((‖∑ i ∈ s, (w i : ℂ) * ex (f i)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, ((w i * w j : ℝ) : ℂ) * ex (f i - f j) := by
  rw [ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [ex_sub, map_mul, conj_ofReal]; push_cast; ring

lemma fej_eq (M : ℕ) (y : ℝ) :
    (fej M y : ℂ) = ∑ i ∈ range M, ∑ j ∈ range M, (((M : ℝ) ^ 2)⁻¹ : ℝ) * ex ((i - j : ℝ) * y) := by
  have := normSq_sum_ex (range M) (fun _ => 1) (fun i => i * y)
  simp only [ofReal_one, one_mul, mul_one] at this
  unfold fej; rw [div_eq_inv_mul, ofReal_mul, this, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
  rw [sub_mul]

lemma fej_le_one (M : ℕ) (y : ℝ) : fej M y ≤ 1 := by
  unfold fej
  apply div_le_one_of_le₀ _ (by positivity)
  gcongr
  calc ‖∑ i ∈ range M, ex (i * y)‖ ≤ ∑ i ∈ range M, ‖ex (i * y)‖ := norm_sum_le _ _
    _ = M := by simp

lemma fej_add_int (M : ℕ) (y : ℝ) (k : ℤ) : fej M (y + k) = fej M y := by
  unfold fej
  have : ∀ i : ℕ, ex (i * (y + k)) = ex (i * y) := fun i => by
    rw [mul_add, show (i : ℝ) * k = ((i * k : ℤ) : ℝ) by push_cast; ring, ex_add_int]
  simp_rw [this]

/-- Near the integers the Fejér kernel is at least `1/2`. -/
lemma half_le_fej {M : ℕ} (hM : 0 < M) {y : ℝ} (hy : 32 * M * dst y ≤ 1) : 1 / 2 ≤ fej M y := by
  have e : fej M y = fej M (y - round y) := by
    conv_lhs => rw [show y = y - round y + round y by ring]
    rw [fej_add_int]
  rw [e]; unfold fej
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set z := y - round y
  have hre : 3 / 4 * (M : ℝ) ≤ (∑ i ∈ range M, ex (i * z)).re := by
    rw [Complex.re_sum]
    calc 3 / 4 * (M : ℝ) = ∑ i ∈ range M, (3 / 4 : ℝ) := by simp; ring
      _ ≤ _ := by
        refine sum_le_sum fun i hi => ?_
        have hi' : (i : ℝ) ≤ M := by exact_mod_cast (mem_range.1 hi).le
        have h1 := norm_ex_sub_one_le (i * z)
        have h2 := Complex.abs_re_le_norm (ex (i * z) - 1)
        rw [sub_re, one_re] at h2
        have h3 := neg_abs_le ((ex (i * z)).re - 1)
        rw [abs_mul, Nat.abs_cast] at h1
        have h4 : (i : ℝ) * |z| ≤ 1 / 32 := by
          have : (i : ℝ) * |z| ≤ M * |z| := mul_le_mul_of_nonneg_right hi' (abs_nonneg _)
          have : 32 * M * |z| ≤ 1 := hy
          linarith
        have h5 : 2 * π * (i * |z|) ≤ 8 * (1 / 32) := by
          exact mul_le_mul (by linarith [pi_lt_four]) h4 (by positivity) (by norm_num)
        linarith
  rw [le_div_iff₀ (by positivity)]
  have := hre.trans (Complex.re_le_norm _)
  nlinarith

/-- Away from the integers the Fejér kernel is small. -/
lemma fej_le {M : ℕ} (hM : 0 < M) {y η : ℝ} (hη : 0 < η) (hy : η ≤ dst y) :
    fej M y ≤ 1 / (4 * η ^ 2 * (M : ℝ) ^ 2) := by
  unfold fej
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h := norm_geom_le y M
  set s := ‖∑ i ∈ range M, ex (i * y)‖
  have hs : 0 ≤ s := norm_nonneg _
  have : 2 * η * s ≤ 1 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (2 * η * s) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) this
  nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (M : ℝ))]

end

end SparseCorners.Control
end


section
/-! The second derivative test for exponential sums, in discrete form. -/

namespace SparseCorners.Control

open Finset Real Complex

noncomputable section

/-- `(1/2) cot(π t)`, the imaginary part of `1/(1-e(t))`. -/
def hcot (t : ℝ) : ℝ := Real.cos (π * t) / (2 * Real.sin (π * t))

def kcoef (t : ℝ) : ℂ := ⟨1 / 2, hcot t⟩

lemma sin_pi_ge {ρ t : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ t) (h2 : t ≤ 1 - ρ) :
    2 * ρ ≤ Real.sin (π * t) := by
  have key : ∀ s : ℝ, ρ ≤ s → s ≤ 1 / 2 → 2 * ρ ≤ Real.sin (π * s) := by
    intro s hs hs2
    have := Real.mul_le_sin (x := π * s) (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    rw [← mul_assoc, div_mul_cancel₀ _ pi_pos.ne'] at this; linarith
  rcases le_total t (1 / 2) with h | h
  · exact key t h1 h
  · rw [← Real.sin_pi_sub, show π - π * t = π * (1 - t) by ring]
    exact key _ (by linarith) (by linarith)

lemma kcoef_mul {ρ t : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ t) (h2 : t ≤ 1 - ρ) :
    kcoef t * (1 - ex t) = 1 := by
  have hs : 0 < Real.sin (π * t) := by linarith [sin_pi_ge hρ h1 h2]
  have hc : (ex t).re = 1 - 2 * Real.sin (π * t) ^ 2 := by
    rw [ex_re, mul_assoc, Real.cos_two_mul_eq_one_sub]
  have hi : (ex t).im = 2 * Real.sin (π * t) * Real.cos (π * t) := by
    rw [ex_im, mul_assoc, Real.sin_two_mul]
  have hsc := Real.sin_sq_add_cos_sq (π * t)
  apply Complex.ext
  · rw [mul_re, sub_re, sub_im, hc, hi]; simp only [kcoef, hcot, one_re, one_im]
    field_simp
    nlinarith [mul_pos hs hs]
  · rw [mul_im, sub_re, sub_im, hc, hi]; simp only [kcoef, hcot, one_re, one_im]
    field_simp; ring

lemma hcot_sub {ρ s t : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ s) (hst : s ≤ t) (h2 : t ≤ 1 - ρ) :
    0 ≤ hcot s - hcot t := by
  have hs : 0 < Real.sin (π * s) := by linarith [sin_pi_ge hρ h1 (hst.trans h2)]
  have ht : 0 < Real.sin (π * t) := by linarith [sin_pi_ge hρ (h1.trans hst) h2]
  have hd : 0 ≤ Real.sin (π * t - π * s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  rw [Real.sin_sub] at hd
  unfold hcot
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma norm_kcoef_le {ρ t : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ t) (h2 : t ≤ 1 - ρ) :
    ‖kcoef t‖ ≤ 1 / (4 * ρ) := by
  have h := congrArg norm (kcoef_mul hρ h1 h2)
  rw [norm_mul, norm_one, norm_sub_rev, norm_ex_sub_one] at h
  have hs := sin_pi_ge hρ h1 h2
  rw [abs_of_pos (by linarith)] at h
  rw [le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg (kcoef t)]

lemma abs_hcot_le {ρ t : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ t) (h2 : t ≤ 1 - ρ) :
    |hcot t| ≤ 1 / (4 * ρ) :=
  (Complex.abs_im_le_norm (kcoef t)).trans (norm_kcoef_le hρ h1 h2)

lemma norm_kcoef_sub {ρ s t : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ s) (hst : s ≤ t) (h2 : t ≤ 1 - ρ) :
    ‖kcoef t - kcoef s‖ = hcot s - hcot t := by
  have : kcoef t - kcoef s = ((hcot t - hcot s : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [kcoef]
  rw [this, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_sub_comm,
    abs_of_nonneg (hcot_sub hρ h1 hst h2)]

/-- Clamp to `[ρ, 1-ρ]`. -/
def clp (ρ t : ℝ) : ℝ := max ρ (min t (1 - ρ))

lemma clp_mem {ρ : ℝ} (hρ : ρ ≤ 1 / 2) (t : ℝ) : ρ ≤ clp ρ t ∧ clp ρ t ≤ 1 - ρ :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

lemma clp_mono (ρ : ℝ) {s t : ℝ} (h : s ≤ t) : clp ρ s ≤ clp ρ t :=
  max_le_max le_rfl (min_le_min h le_rfl)

/-- Potential controlling the variation of the clamped coefficient. -/
def pot (ρ d : ℝ) : ℝ := ⌊d⌋ / ρ - hcot (clp ρ (Int.fract d))

lemma pot_step {ρ d d' : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (h : d ≤ d') :
    ‖kcoef (clp ρ (Int.fract d')) - kcoef (clp ρ (Int.fract d))‖ ≤ pot ρ d' - pot ρ d := by
  obtain ⟨a1, a2⟩ := clp_mem hρ2 (Int.fract d)
  obtain ⟨b1, b2⟩ := clp_mem hρ2 (Int.fract d')
  unfold pot
  rcases (Int.floor_le_floor h).eq_or_lt with e | e
  · have hf : Int.fract d ≤ Int.fract d' := by
      rw [← Int.self_sub_floor, ← Int.self_sub_floor, e]; linarith
    rw [norm_kcoef_sub hρ a1 (clp_mono ρ hf) b2, e]; linarith
  · have e' : (⌊d⌋ : ℝ) + 1 ≤ ⌊d'⌋ := by exact_mod_cast e
    have h3 : (⌊d⌋ : ℝ) / ρ + 1 / ρ ≤ ⌊d'⌋ / ρ := by rw [← add_div]; gcongr
    have h4 : (1 : ℝ) / ρ = 4 * (1 / (4 * ρ)) := by field_simp
    have := abs_le.1 (abs_hcot_le hρ a1 a2)
    have := abs_le.1 (abs_hcot_le hρ b1 b2)
    have := norm_kcoef_le hρ a1 a2
    have := norm_kcoef_le hρ b1 b2
    have := norm_sub_le (kcoef (clp ρ (Int.fract d'))) (kcoef (clp ρ (Int.fract d)))
    linarith

lemma pot_total {ρ d d' : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) :
    pot ρ d' - pot ρ d ≤ (d' - d + 2) / ρ := by
  obtain ⟨a1, a2⟩ := clp_mem hρ2 (Int.fract d)
  obtain ⟨b1, b2⟩ := clp_mem hρ2 (Int.fract d')
  have := abs_le.1 (abs_hcot_le hρ a1 a2)
  have := abs_le.1 (abs_hcot_le hρ b1 b2)
  have h3 : ((⌊d'⌋ : ℝ) - ⌊d⌋ + 1 / 2) / ρ ≤ (d' - d + 2) / ρ := by
    gcongr ?_ / ρ; linarith [Int.floor_le d', Int.lt_floor_add_one d]
  have h4 : ((⌊d'⌋ : ℝ) - ⌊d⌋ + 1 / 2) / ρ = ⌊d'⌋ / ρ - ⌊d⌋ / ρ + 2 * (1 / (4 * ρ)) := by
    field_simp; ring
  unfold pot; linarith

/-- Potential counting the indices whose increment is within `ρ` of an integer. -/
def cnt (ρ l d : ℝ) : ℝ := ⌊d + ρ⌋ * (2 * ρ + l) + min (Int.fract (d + ρ)) (2 * ρ + l)

lemma cnt_step {ρ l d d' : ℝ} (hρ : 0 < ρ) (hl : 0 < l) (h : d + l ≤ d') :
    cnt ρ l d ≤ cnt ρ l d' ∧ (Int.fract (d + ρ) < 2 * ρ → cnt ρ l d + l ≤ cnt ρ l d') := by
  unfold cnt
  have h0 := Int.fract_nonneg (d + ρ)
  have h0' := Int.fract_nonneg (d' + ρ)
  have hf : Int.fract (d + ρ) = d + ρ - ⌊d + ρ⌋ := rfl
  have hf' : Int.fract (d' + ρ) = d' + ρ - ⌊d' + ρ⌋ := rfl
  have hm' : 0 ≤ min (Int.fract (d' + ρ)) (2 * ρ + l) := le_min h0' (by linarith)
  have hm := min_le_right (Int.fract (d + ρ)) (2 * ρ + l)
  rcases (Int.floor_le_floor (show d + ρ ≤ d' + ρ by linarith)).eq_or_lt with e | e
  · rw [e] at hf ⊢
    constructor
    · have : min (Int.fract (d + ρ)) (2 * ρ + l) ≤ min (Int.fract (d' + ρ)) (2 * ρ + l) :=
        min_le_min (by linarith) le_rfl
      linarith
    · intro hb
      rw [min_eq_left (by linarith : Int.fract (d + ρ) ≤ 2 * ρ + l)]
      have : Int.fract (d + ρ) + l ≤ min (Int.fract (d' + ρ)) (2 * ρ + l) :=
        le_min (by linarith) (by linarith)
      linarith
  · have e' : (⌊d + ρ⌋ : ℝ) + 1 ≤ ⌊d' + ρ⌋ := by exact_mod_cast e
    have : ((⌊d + ρ⌋ : ℝ) + 1) * (2 * ρ + l) ≤ ⌊d' + ρ⌋ * (2 * ρ + l) := by gcongr
    constructor
    · linarith
    · intro hb
      rw [min_eq_left (by linarith : Int.fract (d + ρ) ≤ 2 * ρ + l)]
      linarith

lemma cnt_total {ρ l d d' : ℝ} (hρ : 0 < ρ) (hl : 0 < l) :
    cnt ρ l d' - cnt ρ l d ≤ (d' - d + 2) * (2 * ρ + l) := by
  unfold cnt
  have hm' := min_le_right (Int.fract (d' + ρ)) (2 * ρ + l)
  have hm : 0 ≤ min (Int.fract (d + ρ)) (2 * ρ + l) := le_min (Int.fract_nonneg _) (by linarith)
  have : ((⌊d' + ρ⌋ : ℝ) - ⌊d + ρ⌋ + 1) * (2 * ρ + l) ≤ (d' - d + 2) * (2 * ρ + l) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [Int.floor_le (d' + ρ), Int.lt_floor_add_one (d + ρ)]
  linarith

/-- Residual of one step. -/
lemma resid_le {ρ d : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) :
    ‖1 - kcoef (clp ρ (Int.fract d)) * (1 - ex d)‖ ≤
      if Int.fract (d + ρ) < 2 * ρ then 2 else 0 := by
  have hex : ex d = ex (Int.fract d) := by
    conv_lhs => rw [← Int.fract_add_floor d]
    rw [ex_add_int]
  have hf0 := Int.fract_nonneg d
  have hf1 := Int.fract_lt_one d
  rw [hex]
  by_cases hg : ρ ≤ Int.fract d ∧ Int.fract d ≤ 1 - ρ
  · have : clp ρ (Int.fract d) = Int.fract d := by
      unfold clp; rw [min_eq_left hg.2, max_eq_right hg.1]
    rw [this, kcoef_mul hρ hg.1 hg.2]; simp; split_ifs <;> norm_num
  · have hb : Int.fract (d + ρ) < 2 * ρ := by
      have hfr : Int.fract (d + ρ) = Int.fract (Int.fract d + ρ) := by
        conv_lhs => rw [← Int.fract_add_floor d, add_right_comm, Int.fract_add_intCast]
      rw [hfr]
      rcases not_and_or.1 hg with h | h
      · rw [not_le] at h
        rw [Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]; linarith
      · rw [not_le] at h
        rw [← Int.fract_sub_intCast _ 1, Int.fract_eq_self.2 ⟨by push_cast; linarith,
          by push_cast; linarith⟩]; push_cast; linarith
    rw [ite_eq_left hb]
    obtain ⟨a1, a2⟩ := clp_mem hρ2 (Int.fract d)
    have e : 1 - kcoef (clp ρ (Int.fract d)) * (1 - ex (Int.fract d)) =
        kcoef (clp ρ (Int.fract d)) * (ex (Int.fract d) - ex (clp ρ (Int.fract d))) := by
      linear_combination -kcoef_mul hρ a1 a2
    have hd : |Int.fract d - clp ρ (Int.fract d)| ≤ ρ := by
      unfold clp
      rw [abs_le]
      rcases not_and_or.1 hg with h | h
      · rw [not_le] at h
        rw [min_eq_left (by linarith), max_eq_left h.le]; constructor <;> linarith
      · rw [not_le] at h
        rw [min_eq_right h.le, max_eq_right (by linarith)]; constructor <;> linarith
    rw [e, norm_mul]
    calc _ ≤ 1 / (4 * ρ) * (2 * π * ρ) := by
          gcongr
          · exact norm_kcoef_le hρ a1 a2
          · exact (norm_ex_sub_ex_le _ _).trans (by gcongr)
      _ = π / 2 := by field_simp; ring
      _ ≤ 2 := by linarith [pi_lt_four]

/-- Second derivative test with a free threshold `ρ`. -/
lemma second_deriv_aux (g : ℕ → ℝ) (L : ℕ) {ρ l U : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2)
    (hl : 0 < l) (hstep : ∀ n < L, l ≤ (g (n + 2) - g (n + 1)) - (g (n + 1) - g n) ∧
      (g (n + 2) - g (n + 1)) - (g (n + 1) - g n) ≤ U) :
    ‖∑ n ∈ range L, ex (g n)‖ ≤ (U * L + 2) * (2 / ρ + 4 * ρ / l + 2) := by
  set d : ℕ → ℝ := fun n => g (n + 1) - g n with hd
  set c : ℕ → ℂ := fun n => kcoef (clp ρ (Int.fract (d n))) with hc
  have hinv : ∀ m ≤ L, ‖∑ n ∈ range m, ex (g n) - c 0 * ex (g 0) + c m * ex (g m)‖ ≤
      pot ρ (d m) - pot ρ (d 0) + 2 / l * (cnt ρ l (d m) - cnt ρ l (d 0)) ∧
      d 0 ≤ d m ∧ d m - d 0 ≤ U * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      obtain ⟨s1, s2⟩ := hstep m (by omega)
      have s1' : d m + l ≤ d (m + 1) := by simp only [hd]; linarith
      have s2' : d (m + 1) - d m ≤ U := s2
      refine ⟨?_, by linarith, by push_cast; linarith⟩
      have hg : ex (g (m + 1)) = ex (g m) * ex (d m) := by rw [← ex_add]; simp [hd]
      have e : ∑ n ∈ range (m + 1), ex (g n) - c 0 * ex (g 0) + c (m + 1) * ex (g (m + 1)) =
          (∑ n ∈ range m, ex (g n) - c 0 * ex (g 0) + c m * ex (g m)) +
          (1 - c m * (1 - ex (d m))) * ex (g m) + (c (m + 1) - c m) * ex (g (m + 1)) := by
        rw [sum_range_succ, hg]; ring
      rw [e]
      refine (norm_add₃_le).trans ?_
      rw [norm_mul, norm_mul, norm_ex, norm_ex, mul_one, mul_one]
      have p := pot_step hρ hρ2 (show d m ≤ d (m + 1) by linarith)
      obtain ⟨q1, q2⟩ := cnt_step hρ hl s1'
      have r := resid_le hρ hρ2 (d := d m)
      have r2 : ‖1 - c m * (1 - ex (d m))‖ ≤ 2 / l * (cnt ρ l (d (m + 1)) - cnt ρ l (d m)) := by
        refine r.trans ?_
        split_ifs with hb
        · rw [div_mul_eq_mul_div, le_div_iff₀ hl]; linarith [q2 hb]
        · exact mul_nonneg (by positivity) (by linarith)
      have p' : ‖c (m + 1) - c m‖ ≤ pot ρ (d (m + 1)) - pot ρ (d m) := p
      linarith
  obtain ⟨i1, i2, i3⟩ := hinv L le_rfl
  have hcn : ∀ n, ‖c n * ex (g n)‖ ≤ 1 / (4 * ρ) := fun n => by
    rw [norm_mul, norm_ex, mul_one]
    exact norm_kcoef_le hρ (clp_mem hρ2 _).1 (clp_mem hρ2 _).2
  have t1 := pot_total (d := d 0) (d' := d L) hρ hρ2
  have t2 := cnt_total (d := d 0) (d' := d L) hρ hl
  have hS : ‖∑ n ∈ range L, ex (g n)‖ ≤
      ‖∑ n ∈ range L, ex (g n) - c 0 * ex (g 0) + c L * ex (g L)‖ + 2 * (1 / (4 * ρ)) := by
    have e : ∑ n ∈ range L, ex (g n) =
        (∑ n ∈ range L, ex (g n) - c 0 * ex (g 0) + c L * ex (g L)) + c 0 * ex (g 0) +
          -(c L * ex (g L)) := by ring
    conv_lhs => rw [e]
    refine norm_add₃_le.trans ?_
    rw [norm_neg]; linarith [hcn 0, hcn L]
  have t3 : (d L - d 0 + 2) / ρ ≤ (U * L + 2) / ρ := by gcongr
  have t4 : 2 / l * (cnt ρ l (d L) - cnt ρ l (d 0)) ≤ (U * L + 2) * (4 * ρ / l + 2) := by
    calc _ ≤ 2 / l * ((U * L + 2) * (2 * ρ + l)) := by
          gcongr; exact t2.trans (by gcongr)
      _ = _ := by field_simp; ring
  have t5 : (U * L + 2) / ρ + 2 * (1 / (4 * ρ)) ≤ (U * L + 2) * (2 / ρ) := by
    have : 0 ≤ U * L := by linarith
    rw [show (U * L + 2) / ρ + 2 * (1 / (4 * ρ)) = (U * L + 2 + 1 / 2) / ρ by field_simp; ring,
      show (U * L + 2) * (2 / ρ) = (U * L + 2) * 2 / ρ by ring]
    gcongr; linarith
  linarith

/-- **Second derivative test.** If the increments of `g` grow by an amount in `[l, U]` at each
step, the exponential sum is at most `20 (U L + 2) (l^(-1/2) + 1)`. -/
lemma second_deriv (g : ℕ → ℝ) (L : ℕ) {l U : ℝ} (hl : 0 < l) (hU : 0 ≤ U)
    (hstep : ∀ n < L, l ≤ (g (n + 2) - g (n + 1)) - (g (n + 1) - g n) ∧
      (g (n + 2) - g (n + 1)) - (g (n + 1) - g n) ≤ U) :
    ‖∑ n ∈ range L, ex (g n)‖ ≤ 20 * (U * L + 2) * (1 / √l + 1) := by
  have hs : 0 < √l := Real.sqrt_pos.2 hl
  have hsq : √l ^ 2 = l := Real.sq_sqrt hl.le
  have hUL : 0 ≤ U * L := by positivity
  by_cases h : √l ≤ 1 / 4
  · refine (second_deriv_aux g L hs (by linarith) hl hstep).trans ?_
    have : 4 * √l / l = 4 * (1 / √l) := by
      rw [div_eq_iff hl.ne']; field_simp; nlinarith
    rw [this, show 2 / √l = 2 * (1 / √l) by ring]
    have : 0 < 1 / √l := by positivity
    nlinarith [mul_nonneg hUL this.le]
  · have h1 : ‖∑ n ∈ range L, ex (g n)‖ ≤ L :=
      (norm_sum_le _ _).trans (by simp)
    have h2 : (L : ℝ) ≤ 16 * (U * L) := by
      rcases Nat.eq_zero_or_pos L with h0 | h0
      · subst h0; simp
      · have := hstep 0 h0
        have hl16 : 1 / 16 ≤ U := by nlinarith
        nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    have : 0 < 1 / √l := by positivity
    nlinarith [mul_nonneg hUL this.le]

end

end SparseCorners.Control
end


section
/-! Approximation of periodic functions by Fejér interpolation on a grid. -/

namespace SparseCorners.Control

open Finset Real Complex

noncomputable section

lemma fej_eq' (M : ℕ) (y : ℝ) :
    (fej M y : ℂ) = ∑ i ∈ range M, ∑ j ∈ range M,
      ((((M : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ex ((((i : ℤ) - j : ℤ) : ℝ) * y) := by
  rw [fej_eq]; push_cast; rfl

lemma abs_diff_lt {M i j : ℕ} (hi : i ∈ range M) (hj : j ∈ range M) : |(i : ℤ) - j| < M := by
  rw [mem_range] at hi hj; rw [abs_lt]; omega

/-- The Fejér kernels centred at the grid points `j/K` form a partition of unity. -/
lemma fej_partition {K : ℕ} (hK : 0 < K) (x : ℝ) :
    ∑ j ∈ range K, fej K (x - j / K) = 1 := by
  have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  apply ofReal_injective
  rw [ofReal_sum]
  simp only [fej_eq']
  rw [sum_comm]
  have : ∀ i ∈ range K, ∑ j ∈ range K, ∑ l ∈ range K, ((((K : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
      ex ((((i : ℤ) - l : ℤ) : ℝ) * (x - j / K)) = 1 / K := by
    intro i hi
    rw [sum_comm, sum_eq_single_of_mem i hi]
    · simp; field_simp
    · intro l hl hli
      have := sum_grid K hK ((l : ℤ) - i) (abs_diff_lt hl hi)
      rw [ite_eq_right (by omega)] at this
      have e : ∀ j : ℕ, ((((K : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ex ((((i : ℤ) - l : ℤ) : ℝ) * (x - j / K)) =
          ((((K : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ex ((((i : ℤ) - l : ℤ) : ℝ) * x) *
            ex ((((l : ℤ) - i : ℤ) : ℝ) * (j / K)) := by
        intro j; rw [mul_assoc, ← ex_add]; congr 2; push_cast; ring
      simp only [e, ← mul_sum, this, mul_zero]
  rw [sum_congr rfl this]; simp; field_simp

/-- Bound for a modulated sum of an interpolated function. -/
lemma interp_sum_le {K : ℕ} (hK : 0 < K) (v : ℕ → ℂ) (hv : ∀ j, ‖v j‖ ≤ 1) (J : Finset ℕ)
    (x : ℕ → ℝ) (θ S : ℝ)
    (hS : ∀ r : ℤ, |r| < K → ‖∑ n ∈ J, ex ((θ + r) * x n)‖ ≤ S) :
    ‖∑ n ∈ J, (∑ j ∈ range K, v j * fej K (x n - j / K)) * ex (θ * x n)‖ ≤ K * S := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set c : ℤ → ℂ := fun r => ∑ j ∈ range K, v j * ex (-(r * (j / K))) with hc
  have hcn : ∀ r, ‖c r‖ ≤ K := fun r => (norm_sum_le _ _).trans <| by
    calc _ ≤ ∑ j ∈ range K, (1 : ℝ) := sum_le_sum fun j _ => by simpa using hv j
      _ = K := by simp
  have e : ∑ n ∈ J, (∑ j ∈ range K, v j * fej K (x n - j / K)) * ex (θ * x n) =
      ∑ i ∈ range K, ∑ l ∈ range K, ((((K : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * c ((i : ℤ) - l) *
        ∑ n ∈ J, ex ((θ + (((i : ℤ) - l : ℤ) : ℝ)) * x n) := by
    have e1 : ∀ n, (∑ j ∈ range K, v j * fej K (x n - j / K)) * ex (θ * x n) =
        ∑ i ∈ range K, ∑ l ∈ range K, ((((K : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * c ((i : ℤ) - l) *
          ex ((θ + (((i : ℤ) - l : ℤ) : ℝ)) * x n) := by
      intro n
      simp only [fej_eq', mul_sum, sum_mul, hc]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
      have : ex ((((i : ℤ) - l : ℤ) : ℝ) * (x n - j / K)) * ex (θ * x n) =
          ex (-((((i : ℤ) - l : ℤ) : ℝ) * (j / K))) *
            ex ((θ + (((i : ℤ) - l : ℤ) : ℝ)) * x n) := by
        rw [← ex_add, ← ex_add]; congr 1; ring
      linear_combination v j * ((((K : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * this
    simp only [e1, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  rw [e]
  calc _ ≤ ∑ i ∈ range K, ∑ l ∈ range K, ((K : ℝ) ^ 2)⁻¹ * K * S := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun i hi =>
          (norm_sum_le _ _).trans (sum_le_sum fun l hl => ?_))
        rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
        gcongr
        · exact hcn _
        · exact hS _ (abs_diff_lt hi hl)
    _ = K * S := by simp; field_simp; simp

/-- Bound for the sum of a Fejér kernel along a sequence. -/
lemma fej_sum_le {M : ℕ} (hM : 0 < M) (J : Finset ℕ) (x : ℕ → ℝ) (β S : ℝ) (hS' : 0 ≤ S)
    (hS : ∀ r : ℤ, |r| < M → r ≠ 0 → ‖∑ n ∈ J, ex (r * x n)‖ ≤ S) :
    ∑ n ∈ J, fej M (x n + β) ≤ J.card / M + S := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have e : ((∑ n ∈ J, fej M (x n + β) : ℝ) : ℂ) = ∑ i ∈ range M, ∑ l ∈ range M,
      ((((M : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ex ((((i : ℤ) - l : ℤ) : ℝ) * β) *
        ∑ n ∈ J, ex ((((i : ℤ) - l : ℤ) : ℝ) * x n) := by
    simp only [ofReal_sum, fej_eq', mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun n _ => ?_
    rw [mul_assoc, ← ex_add]; congr 2; ring
  have h0 : 0 ≤ ∑ n ∈ J, fej M (x n + β) := sum_nonneg fun _ _ => fej_nonneg _ _
  have hS0 : ∀ i ∈ range M, ∀ l ∈ range M,
      ‖((((M : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ex ((((i : ℤ) - l : ℤ) : ℝ) * β) *
        ∑ n ∈ J, ex ((((i : ℤ) - l : ℤ) : ℝ) * x n)‖ ≤
      ((M : ℝ) ^ 2)⁻¹ * ((if i = l then (J.card : ℝ) else 0) + S) := by
    intro i hi l hl
    rw [norm_mul, norm_mul, norm_ex, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
    split_ifs with hil
    · subst hil; simp; linarith
    · rw [zero_add]; exact (hS _ (abs_diff_lt hi hl) (by omega))
  have hmain := (norm_sum_le (range M) _).trans (sum_le_sum fun i hi =>
    (norm_sum_le (range M) _).trans (sum_le_sum (hS0 i hi)))
  rw [← e, norm_real, Real.norm_of_nonneg h0] at hmain
  refine hmain.trans ?_
  have : ∀ i ∈ range M, ∑ l ∈ range M, ((M : ℝ) ^ 2)⁻¹ *
      ((if i = l then (J.card : ℝ) else 0) + S) =
      ((M : ℝ) ^ 2)⁻¹ * (J.card + M * S) := by
    intro i hi
    rw [← mul_sum, sum_add_distrib]; simp [hi]
  rw [sum_congr rfl this]; simp
  apply le_of_eq; field_simp

/-- Signed offset of `x` from the grid point `j/K`. -/
def off (K j : ℕ) (x : ℝ) : ℝ := x - j / K - round (x - j / K)

/-- Pointwise approximation error. `G` majorizes the error near discontinuities. -/
lemma interp_err {K : ℕ} (hK : 0 < K) (φ : ℝ → ℂ) (hφ : ∀ x, ‖φ x‖ ≤ 1)
    (hper : ∀ (x : ℝ) (k : ℤ), φ (x + k) = φ x) {η δ G x : ℝ} {z : ℂ} (hη : 0 < η)
    (hδ : 0 ≤ δ) (hG : 0 ≤ G) (hz : ‖z‖ ≤ 1)
    (hgood : 2 ≤ G ∨ ∀ y : ℝ, |y| ≤ η → ‖z - φ (x - y)‖ ≤ δ) :
    ‖z - ∑ j ∈ range K, φ (j / K) * fej K (x - j / K)‖ ≤ δ + G + 1 / (2 * η ^ 2 * K) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hpart := fej_partition hK x
  have e : z - ∑ j ∈ range K, φ (j / K) * fej K (x - j / K) =
      ∑ j ∈ range K, (z - φ (j / K)) * fej K (x - j / K) := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, ← ofReal_sum, hpart]; simp
  rw [e]
  have hpt : ∀ j ∈ range K, ‖(z - φ (j / K)) * fej K (x - j / K)‖ ≤
      (δ + G) * fej K (x - j / K) + 1 / (2 * η ^ 2 * (K : ℝ) ^ 2) := by
    intro j _
    rw [norm_mul, norm_real, Real.norm_of_nonneg (fej_nonneg _ _)]
    have h2 : ‖z - φ (j / K)‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hφ (j / K)])
    have hf0 := fej_nonneg K (x - j / K)
    have ht : 0 ≤ 1 / (2 * η ^ 2 * (K : ℝ) ^ 2) := by positivity
    rcases hgood with hg | hg
    · nlinarith
    by_cases hy : |off K j x| ≤ η
    · have : φ (x - off K j x) = φ (j / K) := by
        rw [show x - off K j x = j / K + round (x - j / K) by unfold off; ring, hper]
      have := hg _ hy
      rw [‹φ (x - off K j x) = _›] at this
      nlinarith
    · have h3 := fej_le hK hη (y := x - j / K) (not_le.1 hy).le
      have h4 : 1 / (2 * η ^ 2 * (K : ℝ) ^ 2) = 2 * (1 / (4 * η ^ 2 * (K : ℝ) ^ 2)) := by
        field_simp; ring
      rw [h4]; nlinarith
  refine (norm_sum_le _ _).trans ((sum_le_sum hpt).trans (le_of_eq ?_))
  rw [sum_add_distrib, ← mul_sum, hpart]; simp; field_simp

/-- Bound on one piece for an abstract family of amplitudes. -/
lemma piece_bound {ι : Type*} {K M : ℕ} (hK : 0 < K) (hM : 0 < M) (φ : ℝ → ℂ)
    (hφ : ∀ x, ‖φ x‖ ≤ 1) (hper : ∀ (x : ℝ) (k : ℤ), φ (x + k) = φ x)
    (I : Finset ι) (β : ι → ℝ) (J : Finset ℕ) (x : ℕ → ℝ) (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1)
    {η δ θ S : ℝ} (hη : 0 < η) (hηM : 64 * M * η ≤ 1) (hδ : 0 ≤ δ) (hS0 : 0 ≤ S)
    (hgood : ∀ n ∈ J, (∀ i ∈ I, 2 * η < dst (x n + β i)) →
      ∀ y : ℝ, |y| ≤ η → ‖z n - φ (x n - y)‖ ≤ δ)
    (hS1 : ∀ r : ℤ, |r| < K → ‖∑ n ∈ J, ex ((θ + r) * x n)‖ ≤ S)
    (hS2 : ∀ r : ℤ, |r| < M → r ≠ 0 → ‖∑ n ∈ J, ex (r * x n)‖ ≤ S) :
    ‖∑ n ∈ J, z n * ex (θ * x n)‖ ≤
      (δ + 4 * I.card / M + 1 / (2 * η ^ 2 * K)) * J.card + (K + 4 * I.card) * S := by
  set G : ℕ → ℝ := fun n => 4 * ∑ i ∈ I, fej M (x n + β i) with hGdef
  set ψ : ℕ → ℂ := fun n => ∑ j ∈ range K, φ (j / K) * fej K (x n - j / K) with hψ
  have hG0 : ∀ n, 0 ≤ G n := fun n =>
    mul_nonneg (by norm_num) (sum_nonneg fun _ _ => fej_nonneg _ _)
  have herr : ∀ n ∈ J, ‖(z n - ψ n) * ex (θ * x n)‖ ≤ δ + G n + 1 / (2 * η ^ 2 * K) := by
    intro n hn
    rw [norm_mul, norm_ex, mul_one]
    refine interp_err hK φ hφ hper hη hδ (hG0 n) (hz n) ?_
    by_cases hfar : ∀ i ∈ I, 2 * η < dst (x n + β i)
    · exact Or.inr (hgood n hn hfar)
    left
    push Not at hfar
    obtain ⟨i, hi, hd⟩ := hfar
    have h1 : 1 / 2 ≤ fej M (x n + β i) := half_le_fej hM (by
      have : (0 : ℝ) ≤ M := by positivity
      nlinarith)
    have h2 : fej M (x n + β i) ≤ ∑ i ∈ I, fej M (x n + β i) :=
      single_le_sum (f := fun i => fej M (x n + β i)) (fun _ _ => fej_nonneg _ _) hi
    simp only [hGdef]; linarith
  have e : ∑ n ∈ J, z n * ex (θ * x n) =
      ∑ n ∈ J, (z n - ψ n) * ex (θ * x n) + ∑ n ∈ J, ψ n * ex (θ * x n) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun n _ => by ring
  have hGsum : ∑ n ∈ J, G n ≤ 4 * (I.card * (J.card / M + S)) := by
    simp only [hGdef]; rw [← mul_sum, sum_comm]
    gcongr
    calc _ ≤ ∑ i ∈ I, ((J.card : ℝ) / M + S) := sum_le_sum fun i _ => fej_sum_le hM J x _ S hS0 hS2
      _ = _ := by simp; ring
  have hA := (norm_sum_le J _).trans (sum_le_sum herr)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at hA
  have hB := interp_sum_le hK (fun j => φ (j / K)) (fun _ => hφ _) J x θ S hS1
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have : (δ + 4 * I.card / M + 1 / (2 * η ^ 2 * K)) * J.card + (K + 4 * I.card) * S =
      J.card * δ + 4 * (I.card * (J.card / M + S)) + J.card * (1 / (2 * η ^ 2 * K)) + K * S := by
    ring
  rw [this]
  have hB' : ‖∑ n ∈ J, ψ n * ex (θ * x n)‖ ≤ K * S := hB
  linarith

end

end SparseCorners.Control
end


section
/-! Exponential sums selected by differences of integer parts (Lemma 3.1). -/

namespace SparseCorners.Control

open Finset Real Complex

noncomputable section

/-- Differences of integer parts, masked outside `I`. -/
def lagv (I : Finset ℕ) (b : ℕ → ℝ) (x : ℝ) : ℕ → ℤ :=
  fun i => if i ∈ I then ⌊x + b i⌋ - ⌊x⌋ else 0

/-- The periodic amplitude. -/
def amp (I : Finset ℕ) (Ξ : (ℕ → ℤ) → Bool) (θ : ℝ) (b : ℕ → ℝ) (x : ℝ) : ℂ :=
  if Ξ (lagv I b x) then ex (-θ * Int.fract x) else 0

lemma norm_amp_le (I : Finset ℕ) (Ξ : (ℕ → ℤ) → Bool) (θ : ℝ) (b : ℕ → ℝ) (x : ℝ) :
    ‖amp I Ξ θ b x‖ ≤ 1 := by unfold amp; split_ifs <;> simp

lemma amp_per (I : Finset ℕ) (Ξ : (ℕ → ℤ) → Bool) (θ : ℝ) (b : ℕ → ℝ) (x : ℝ) (k : ℤ) :
    amp I Ξ θ b (x + k) = amp I Ξ θ b x := by
  have : lagv I b (x + k) = lagv I b x := by
    funext i; unfold lagv; rw [add_right_comm, Int.floor_add_intCast, Int.floor_add_intCast]
    simp
  simp only [amp, this, Int.fract_add_intCast]

lemma amp_mul (I : Finset ℕ) (Ξ : (ℕ → ℤ) → Bool) (θ : ℝ) (b : ℕ → ℝ) (x : ℝ) :
    amp I Ξ θ b x * ex (θ * x) = if Ξ (lagv I b x) then ex (⌊x⌋ * θ) else 0 := by
  unfold amp; split_ifs
  · rw [← ex_add, ← Int.self_sub_floor]; congr 1; ring
  · simp

lemma floor_stable {z y : ℝ} (h : |y| < dst z) : ⌊z + y⌋ = ⌊z⌋ := by
  unfold dst at h
  rw [abs_sub_round_eq_min, lt_min_iff, ← Int.self_sub_floor] at h
  rw [Int.floor_eq_iff]
  have := abs_lt.1 h.1; have := abs_lt.1 h.2
  constructor <;> linarith

lemma amp_close (I : Finset ℕ) (Ξ : (ℕ → ℤ) → Bool) {θ η x y : ℝ} (hθ : |θ| ≤ 1 / 2)
    {b b0 : ℕ → ℝ} (hb : ∀ i ∈ I, |b i - b0 i| ≤ η) (hy : |y| ≤ η) (h0 : 2 * η < dst x)
    (hI : ∀ i ∈ I, 2 * η < dst (x + b0 i)) :
    ‖amp I Ξ θ b x - amp I Ξ θ b0 (x - y)‖ ≤ 4 * η := by
  have hη : 0 ≤ η := (abs_nonneg _).trans hy
  have hy' : |-y| ≤ η := by rwa [abs_neg]
  have f0 : ⌊x - y⌋ = ⌊x⌋ := by rw [sub_eq_add_neg]; exact floor_stable (by linarith)
  have hl : lagv I b x = lagv I b0 (x - y) := by
    funext i; unfold lagv
    split_ifs with hi
    · have h1 := hI i hi
      have e1 : ⌊x + b i⌋ = ⌊x + b0 i⌋ := by
        rw [show x + b i = x + b0 i + (b i - b0 i) by ring]
        exact floor_stable (by linarith [hb i hi])
      have e2 : ⌊x - y + b0 i⌋ = ⌊x + b0 i⌋ := by
        rw [show x - y + b0 i = x + b0 i + -y by ring]; exact floor_stable (by linarith)
      rw [e1, e2, f0]
    · rfl
  unfold amp; rw [hl]
  split_ifs
  · refine (norm_ex_sub_ex_le _ _).trans ?_
    rw [← Int.self_sub_floor, ← Int.self_sub_floor, f0,
      show -θ * (x - ⌊x⌋) - -θ * (x - y - ⌊x⌋) = -(θ * y) by ring, abs_neg, abs_mul]
    calc 2 * π * (|θ| * |y|) ≤ 8 * (1 / 2 * η) := by gcongr; linarith [pi_lt_four]
      _ = 4 * η := by ring
  · simp; linarith

/-- A convex subset of `range L` is an interval. -/
def Convex' (L : ℕ) (J : Finset ℕ) : Prop :=
  J ⊆ range L ∧ ∀ i ∈ J, ∀ j ∈ J, ∀ k, i ≤ k → k ≤ j → k ∈ J

lemma Convex'.eq_Ico {L : ℕ} {J : Finset ℕ} (h : Convex' L J) :
    ∃ lo len, lo + len ≤ L ∧ J = Ico lo (lo + len) := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 0, by simp⟩
  have h1 := mem_range.1 (h.1 (J.max'_mem hne))
  have h2 := J.min'_le_max' hne
  refine ⟨J.min' hne, J.max' hne + 1 - J.min' hne, by omega, ?_⟩
  ext k; rw [mem_Ico]
  exact ⟨fun hk => ⟨J.min'_le k hk, by have := J.le_max' k hk; omega⟩,
    fun hk => h.2 _ (J.min'_mem hne) _ (J.max'_mem hne) k hk.1 (by omega)⟩

/-- Hypothesis on plain exponential sums over subintervals. -/
def SumBound (L : ℕ) (x : ℕ → ℝ) (K : ℕ) (θ S : ℝ) : Prop :=
  ∀ J, Convex' L J → ∀ r : ℤ, |r| < K →
    ‖∑ n ∈ J, ex ((θ + r) * x n)‖ ≤ S ∧ (r ≠ 0 → ‖∑ n ∈ J, ex (r * x n)‖ ≤ S)

/-- **Lemma 3.1.** -/
lemma selected_sum (q : ℕ) {V ε : ℝ} (hV : 0 ≤ V) (hε : 0 < ε) :
    ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (L : ℕ) (x : ℕ → ℝ) (I : Finset ℕ) (b : ℕ → ℕ → ℝ)
      (Ξ : (ℕ → ℤ) → Bool) (θ S : ℝ), I.card ≤ q → |θ| ≤ 1 / 2 → 0 ≤ S →
      (∀ i ∈ I, ∀ m n, m ≤ n → n < L → b i m ≤ b i n ∧ b i n - b i m ≤ V) →
      SumBound L x K θ S →
      ‖∑ n ∈ range L, if Ξ (lagv I (fun i => b i n) (x n)) then ex (⌊x n⌋ * θ) else 0‖ ≤
        ε * L + C * S := by
  obtain ⟨M, hM⟩ := exists_nat_gt (10 * (q + 1) / ε)
  rw [div_lt_iff₀ hε] at hM
  have hM0 : (0 : ℝ) < M := by
    by_contra h; rw [not_lt] at h; nlinarith [(Nat.cast_nonneg q : (0:ℝ) ≤ q)]
  have hMn : 0 < M := by exact_mod_cast hM0
  set η : ℝ := 1 / (64 * M) with hηdef
  have hη : 0 < η := by positivity
  set K : ℕ := 4 * 64 * 64 * (M * M) * M with hKdef
  have hK : 0 < K := by positivity
  have hMK : M ≤ K := Nat.le_mul_of_pos_left _ (by positivity)
  set P : ℕ := ⌊q * V / η⌋₊ + 1 with hP
  refine ⟨K, P * (K + 4 * (q + 1)), by positivity, ?_⟩
  intro L x I b Ξ θ S hq hθ hS hb hsum
  have hrate : 4 * η + 4 * ((I.card : ℝ) + 1) / M + 1 / (2 * η ^ 2 * K) ≤ ε := by
    have hq' : (I.card : ℝ) ≤ q := by exact_mod_cast hq
    have : 4 * η + 4 * ((I.card : ℝ) + 1) / M + 1 / (2 * η ^ 2 * K) =
        (1 / 16 + 4 * ((I.card : ℝ) + 1) + 1 / 8) / M := by
      rw [hηdef, hKdef]; push_cast; field_simp; ring
    rw [this, div_le_iff₀ hM0]; nlinarith [(Nat.cast_nonneg q : (0:ℝ) ≤ q)]
  -- pieces
  set tot : ℕ → ℝ := fun n => ∑ i ∈ I, (b i n - b i 0) with htot
  set pc : ℕ → ℕ := fun n => ⌊tot n / η⌋₊ with hpc
  have htot0 : ∀ n < L, 0 ≤ tot n := fun n hn =>
    sum_nonneg fun i hi => sub_nonneg.2 (hb i hi 0 n (Nat.zero_le _) hn).1
  have hdiff : ∀ m n, m ≤ n → n < L → tot n - tot m = ∑ i ∈ I, (b i n - b i m) := by
    intro m n _ _; simp only [htot, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  have hmono : ∀ m n, m ≤ n → n < L → pc m ≤ pc n := by
    intro m n hmn hn
    apply Nat.floor_le_floor; gcongr
    have := hdiff m n hmn hn
    have : 0 ≤ tot n - tot m := this ▸ sum_nonneg fun i hi => sub_nonneg.2 (hb i hi m n hmn hn).1
    linarith
  have hmaps : ∀ n ∈ range L, pc n ∈ range P := by
    intro n hn; rw [mem_range] at hn ⊢
    refine Nat.lt_succ_of_le (Nat.floor_le_floor ?_)
    gcongr
    calc tot n ≤ ∑ i ∈ I, V := sum_le_sum fun i hi => (hb i hi 0 n (Nat.zero_le _) hn).2
      _ = I.card * V := by simp
      _ ≤ q * V := by gcongr
  simp only [← amp_mul]
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hpiece : ∀ p ∈ range P, ‖∑ n ∈ range L with pc n = p,
      amp I Ξ θ (fun i => b i n) (x n) * ex (θ * x n)‖ ≤
      ε * ((range L).filter fun n => pc n = p).card + (K + 4 * (q + 1)) * S := by
    intro p _
    set J := (range L).filter fun n => pc n = p with hJ
    have hJL : ∀ n ∈ J, n < L ∧ pc n = p := fun n hn => by simpa [hJ] using hn
    have hconv : Convex' L J := by
      refine ⟨filter_subset _ _, fun i hi j hj k hik hkj => ?_⟩
      obtain ⟨_, rfl⟩ := hJL i hi
      obtain ⟨hjL, hjp⟩ := hJL j hj
      have := hmono i k hik (by omega); have := hmono k j hkj hjL
      simp only [hJ, mem_filter, mem_range]; exact ⟨by omega, by omega⟩
    rcases J.eq_empty_or_nonempty with he | hne
    · rw [he]; simp; positivity
    set n0 := J.min' hne
    obtain ⟨_, hn0⟩ := hJL n0 (J.min'_mem hne)
    have hclose : ∀ n ∈ J, ∀ i ∈ I, |b i n - b i n0| ≤ η := by
      intro n hn i hi
      obtain ⟨hnL, hnp⟩ := hJL n hn
      have hle : n0 ≤ n := J.min'_le n hn
      have d1 := (hb i hi n0 n hle hnL).1
      have d2 : b i n - b i n0 ≤ tot n - tot n0 := by
        rw [hdiff n0 n hle hnL]
        exact single_le_sum (f := fun i => b i n - b i n0)
          (fun j hj => sub_nonneg.2 (hb j hj n0 n hle hnL).1) hi
      have d3 : tot n / η < p + 1 := by rw [← hnp]; exact Nat.lt_floor_add_one _
      have d4 : (p : ℝ) ≤ tot n0 / η := by
        rw [← hn0]; exact Nat.floor_le (div_nonneg (htot0 n0 (by omega)) hη.le)
      rw [div_lt_iff₀ hη] at d3; rw [le_div_iff₀ hη] at d4
      rw [abs_of_nonneg (by linarith)]; linarith
    let b0 : ℕ → ℝ := fun i => b i n0
    have := piece_bound hK hMn (amp I Ξ θ b0) (norm_amp_le _ _ _ _) (amp_per _ _ _ _)
      I.insertNone (fun o => o.elim 0 b0) J x
      (fun n => amp I Ξ θ (fun i => b i n) (x n)) (fun _ => norm_amp_le _ _ _ _ _)
      (θ := θ) hη (by rw [hηdef]; field_simp; rfl) (by positivity : 0 ≤ 4 * η) hS
      (fun n hn hfar y hy => amp_close I Ξ hθ (hclose n hn) hy
        (by simpa using hfar none (by simp))
        (fun i hi => hfar (some i) (by simpa using hi)))
      (fun r hr => (hsum J hconv r hr).1)
      (fun r hr => (hsum J hconv r (hr.trans_le (by exact_mod_cast hMK))).2)
    rw [card_insertNone] at this; push_cast at this
    refine this.trans ?_
    gcongr
  refine (norm_sum_le _ _).trans ((sum_le_sum hpiece).trans (le_of_eq ?_))
  rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise hmaps]
  simp; ring

end

end SparseCorners.Control
end


section
/-! Discrete curvature of `n ↦ n ^ c` and exponential sums along it. -/

namespace SparseCorners.Control

open Finset Real Complex Filter

noncomputable section

/-- Second difference. -/
def curv (a : ℕ → ℝ) (n : ℕ) : ℝ := (a (n + 2) - a (n + 1)) - (a (n + 1) - a n)

/-- The curvature of `a` on `[lo, hi)` lies in `[l, 4 l]`. -/
def CurvOn (a : ℕ → ℝ) (lo hi : ℕ) (l : ℝ) : Prop :=
  ∀ n, lo ≤ n → n < hi → l ≤ curv a n ∧ curv a n ≤ 4 * l

lemma CurvOn.mono {a : ℕ → ℝ} {lo hi lo' hi' : ℕ} {l : ℝ} (h : CurvOn a lo hi l)
    (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : CurvOn a lo' hi' l :=
  fun n hn hn' => h n (h1.trans hn) (hn'.trans_le h2)

lemma mvt1 {f f' : ℝ → ℝ} {x : ℝ} (h : ∀ t, x ≤ t → t ≤ x + 1 → HasDerivAt f (f' t) t) :
    ∃ t, x < t ∧ t < x + 1 ∧ f (x + 1) - f x = f' t := by
  obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope f f' (lt_add_one x)
    (fun t ht => (h t ht.1 ht.2).continuousAt.continuousWithinAt)
    (fun t ht => h t ht.1.le ht.2.le)
  exact ⟨t, ht.1, ht.2, by rw [e]; ring⟩

set_option linter.unusedVariables false in
lemma curv_rpow {c : ℝ} (hc : 1 < c) {n : ℕ} (hn : 1 ≤ n) :
    ∃ t : ℝ, n < t ∧ t < n + 2 ∧ curv (fun n => (n : ℝ) ^ c) n = c * (c - 1) * t ^ (c - 2) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have d : ∀ t p : ℝ, 0 < t → HasDerivAt (fun x : ℝ => x ^ p) (p * t ^ (p - 1)) t :=
    fun t p ht => hasDerivAt_rpow_const (Or.inl ht.ne')
  obtain ⟨s, hs1, hs2, hs⟩ := mvt1 (x := n) (f := fun t => (t + 1) ^ c - t ^ c)
    (f' := fun t => c * ((t + 1) ^ (c - 1) - t ^ (c - 1))) fun t ht _ => by
      have := ((d (t + 1) c (by linarith)).comp_add_const t 1).sub (d t c (by linarith))
      convert this using 1; ring
  obtain ⟨u, hu1, hu2, hu⟩ := mvt1 (x := s) (f := fun t => t ^ (c - 1))
    (f' := fun t => (c - 1) * t ^ (c - 1 - 1)) fun t ht _ => d t _ (by linarith)
  refine ⟨u, by linarith, by linarith, ?_⟩
  rw [hu, show c - 1 - 1 = c - 2 by ring] at hs
  unfold curv; push_cast
  rw [show (n : ℝ) + 1 + 1 = n + 2 by ring] at hs
  linear_combination hs

/-- Lower curvature bound on the block starting at `N`. -/
def lam (c : ℝ) (N : ℕ) : ℝ := c * (c - 1) * (N : ℝ) ^ (c - 2) / 4

lemma lam_pos {c : ℝ} (hc : 1 < c) {N : ℕ} (hN : 1 ≤ N) : 0 < lam c N := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  have : 0 < c - 1 := by linarith
  unfold lam; positivity

lemma curvOn_rpow {c : ℝ} (hc : 1 < c) (hc2 : c < 2) {N : ℕ} (hN : 2 ≤ N) :
    CurvOn (fun n => (n : ℝ) ^ c) N (3 * N) (lam c N) := by
  intro n hn hn2
  obtain ⟨t, ht1, ht2, ht⟩ := curv_rpow hc (by omega : 1 ≤ n)
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℝ) + 2 ≤ 4 * N := by exact_mod_cast (by omega : n + 2 ≤ 4 * N)
  have hcc : 0 < c * (c - 1) := mul_pos (by linarith) (by linarith)
  have up : t ^ (c - 2) ≤ (N : ℝ) ^ (c - 2) :=
    rpow_le_rpow_of_nonpos hN' (by linarith) (by linarith)
  have dn : (4 * (N : ℝ)) ^ (c - 2) ≤ t ^ (c - 2) :=
    rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  rw [mul_rpow (by norm_num) hN'.le] at dn
  have h4 : (1 / 4 : ℝ) ≤ (4 : ℝ) ^ (c - 2) := by
    have := rpow_le_rpow_of_exponent_le (x := 4) (y := -1) (z := c - 2) (by norm_num) (by linarith)
    rwa [rpow_neg_one, ← one_div] at this
  have hp : 0 < (N : ℝ) ^ (c - 2) := by positivity
  have dn' : 1 / 4 * (N : ℝ) ^ (c - 2) ≤ t ^ (c - 2) :=
    (mul_le_mul_of_nonneg_right h4 hp.le).trans dn
  rw [ht]; unfold lam
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left dn' hcc.le]
  · nlinarith [mul_le_mul_of_nonneg_left up hcc.le]

lemma lam_small {c : ℝ} (hc : 1 < c) (hc2 : c < 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, lam c N ≤ ε := by
  have hcc : 0 < c * (c - 1) := mul_pos (by linarith) (by linarith)
  have := ((tendsto_rpow_neg_atTop (y := 2 - c) (by linarith)).comp
    tendsto_natCast_atTop_atTop).const_mul (c * (c - 1) / 4)
  rw [mul_zero] at this
  filter_upwards [this.eventually (ge_mem_nhds hε)] with N hN
  convert hN using 1; simp only [lam, Function.comp, neg_sub]; ring

lemma lam_mul_large {c : ℝ} (hc : 1 < c) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, A ≤ N * lam c N := by
  have hcc : 0 < c * (c - 1) / 4 := by
    have : 0 < c - 1 := by linarith
    positivity
  have := ((tendsto_rpow_atTop (y := c - 1) (by linarith)).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop hcc
  filter_upwards [this.eventually_ge_atTop A, eventually_ge_atTop 1] with N hN h1
  have hN' : (N : ℝ) ≠ 0 := by positivity
  convert hN using 1
  simp only [lam, Function.comp]
  rw [show c - 1 = c - 2 + 1 by ring, rpow_add_one hN']; ring

/-! ### Real lags -/

/-- Growth of the real lag `a (n+o) - a n`. -/
lemma lag_growth {a : ℕ → ℝ} {l : ℝ} (o n m : ℕ)
    (h : CurvOn a n (n + m + o) l) :
    o * l * m ≤ (a (n + m + o) - a (n + m)) - (a (n + o) - a n) ∧
      (a (n + m + o) - a (n + m)) - (a (n + o) - a n) ≤ o * (4 * l) * m := by
  have step : ∀ n, CurvOn a n (n + o) l →
      o * l ≤ (a (n + 1 + o) - a (n + 1)) - (a (n + o) - a n) ∧
      (a (n + 1 + o) - a (n + 1)) - (a (n + o) - a n) ≤ o * (4 * l) := by
    intro n h
    have : ∀ j ≤ o, j * l ≤ (a (n + j + 1) - a (n + j)) - (a (n + 1) - a n) ∧
        (a (n + j + 1) - a (n + j)) - (a (n + 1) - a n) ≤ j * (4 * l) := by
      intro j; induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        obtain ⟨i1, i2⟩ := ih (by omega)
        obtain ⟨c1, c2⟩ := h (n + j) (by omega) (by omega)
        unfold curv at c1 c2
        rw [show n + (j + 1) = n + j + 1 by ring]; push_cast
        constructor <;> linarith
    have := this o le_rfl
    rw [show n + 1 + o = n + o + 1 by ring]
    constructor <;> linarith [this.1, this.2]
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨i1, i2⟩ := ih (h.mono le_rfl (by omega))
    obtain ⟨c1, c2⟩ := step (n + m) (h.mono (by omega) (by omega))
    rw [show n + (m + 1) = n + m + 1 by ring]; push_cast
    constructor <;> linarith

/-! ### Exponential sums -/

/-- The size of exponential sums along `a`. -/
def sbound (l η : ℝ) (K L : ℕ) : ℝ := 20 * (4 * K * l * L + 2) * (1 / √(η * l) + 1)

lemma sbound_nonneg {l η : ℝ} (hl : 0 ≤ l) (K L : ℕ) : 0 ≤ sbound l η K L := by
  unfold sbound; positivity

lemma exp_sum_pos {a : ℕ → ℝ} {l η ξ : ℝ} {K lo L len : ℕ} (hl : 0 < l) (hη : 0 < η)
    (h1 : η ≤ ξ) (h2 : ξ ≤ K) (hlen : len ≤ L) (hc : CurvOn a lo (lo + len) l) :
    ‖∑ n ∈ range len, ex (ξ * a (lo + n))‖ ≤ sbound l η K L := by
  have hξ : 0 < ξ := hη.trans_le h1
  refine (second_deriv (fun n => ξ * a (lo + n)) len (l := η * l) (U := 4 * K * l)
    (by positivity) (by positivity) fun n hn => ?_).trans ?_
  · obtain ⟨c1, c2⟩ := hc (lo + n) (by omega) (by omega)
    unfold curv at c1 c2
    rw [show lo + (n + 2) = lo + n + 2 by ring, show lo + (n + 1) = lo + n + 1 by ring]
    have e : ξ * a (lo + n + 2) - ξ * a (lo + n + 1) - (ξ * a (lo + n + 1) - ξ * a (lo + n)) =
        ξ * ((a (lo + n + 2) - a (lo + n + 1)) - (a (lo + n + 1) - a (lo + n))) := by ring
    rw [e]
    exact ⟨mul_le_mul h1 c1 hl.le hξ.le, by nlinarith⟩
  · unfold sbound; gcongr

lemma exp_sum {a : ℕ → ℝ} {l η ξ : ℝ} {K lo L len : ℕ} (hl : 0 < l) (hη : 0 < η)
    (h1 : η ≤ |ξ|) (h2 : |ξ| ≤ K) (hlen : len ≤ L) (hc : CurvOn a lo (lo + len) l) :
    ‖∑ n ∈ range len, ex (ξ * a (lo + n))‖ ≤ sbound l η K L := by
  rcases le_total 0 ξ with h | h
  · rw [abs_of_nonneg h] at h1 h2; exact exp_sum_pos hl hη h1 h2 hlen hc
  · rw [abs_of_nonpos h] at h1 h2
    have := exp_sum_pos hl hη h1 h2 hlen hc
    simp only [neg_mul, ex_neg, ← map_sum, Complex.norm_conj] at this
    exact this

lemma sumBound_curve {a : ℕ → ℝ} {l η θ : ℝ} {K lo L : ℕ} (hl : 0 < l) (hη : 0 < η)
    (hη1 : η ≤ 1) (h1 : η ≤ |θ|) (h2 : |θ| ≤ 1 / 2) (hc : CurvOn a lo (lo + L) l) :
    SumBound L (fun n => a (lo + n)) K θ (sbound l η K L) := by
  intro J hJ r hr
  obtain ⟨s, len, hs, rfl⟩ := hJ.eq_Ico
  simp only [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← Nat.add_assoc]
  have hc' : CurvOn a (lo + s) (lo + s + len) l := hc.mono (by omega) (by omega)
  have hr' : |(r : ℝ)| + 1 ≤ K := by
    have : |r| + 1 ≤ (K : ℤ) := Int.add_one_le_of_lt hr
    exact_mod_cast this
  have hr1 : r ≠ 0 → 1 ≤ |(r : ℝ)| := fun h => by exact_mod_cast Int.one_le_abs h
  have hlen : len ≤ L := by omega
  have a1 : η ≤ |θ + r| := by
    by_cases h : r = 0
    · simpa [h] using h1
    · have := abs_sub_abs_le_abs_sub (r : ℝ) (-θ)
      rw [abs_neg, sub_neg_eq_add, add_comm] at this
      linarith [hr1 h]
  have a2 : |θ + r| ≤ K := (abs_add_le _ _).trans (by linarith)
  refine ⟨?_, fun h => ?_⟩
  · exact exp_sum (ξ := θ + r) (K := K) hl hη a1 a2 hlen hc'
  · have a3 : |(r : ℝ)| ≤ K := by linarith
    exact exp_sum (ξ := r) (K := K) hl hη (hη1.trans (hr1 h)) a3 hlen hc'

end

end SparseCorners.Control
end

end
