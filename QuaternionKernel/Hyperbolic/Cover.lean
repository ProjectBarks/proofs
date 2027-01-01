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

public import QuaternionKernel.Hyperbolic.Cartan

/-!
# Coverings and packings by balls of fixed radius

Explicit grids in upper half-space coordinates. These give the growth `exp (e r)` of balls,
both for invariant measures and for counts of points.
-/

@[expose] public section

namespace QuaternionKernel.Hyperbolic

open RCLike Real Finset

noncomputable section

variable {𝕜 : Type} [RCLike 𝕜]

/-! ## Elementary comparisons -/

theorem two_cosh_le (x : ℝ) : 2 * cosh x ≤ 2 * exp |x| := by
  rw [← cosh_abs, cosh_eq]
  have : exp (-|x|) ≤ exp |x| := exp_le_exp.2 (by linarith [abs_nonneg x])
  linarith

theorem hdist_le_of_cosh_le {g h : SL2 𝕜} {r : ℝ} (hr : 0 ≤ r)
    (H : 2 * cosh (hdist g h) ≤ exp r) : hdist g h ≤ r := by
  rw [hdist_le_iff_cosh hr, cosh_eq r]; linarith [exp_pos (-r)]

theorem exp_three_gt : (20 : ℝ) < exp 3 := by
  have h := exp_one_gt_d9
  have : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
  rw [this]
  calc (20 : ℝ) < 2.7182818283 ^ 3 := by norm_num
    _ < _ := by gcongr

theorem exp_one_lt_three : exp 1 < 3 := exp_one_lt_d9.trans (by norm_num)

theorem cosh_hdist_eq (g h : SL2 𝕜) :
    2 * cosh (hdist g h) =
      2 * cosh (log (ht g) - log (ht h)) + normSq (hor g - hor h) / (ht g * ht h) := by
  have h1 := ht_pos g
  have h2 := ht_pos h
  rw [cosh_hdist_coords, cosh_eq (log (ht g) - log (ht h)), exp_neg, exp_sub, exp_log h1,
    exp_log h2]
  field_simp
  ring

/-- Points whose log-heights differ by at most `1` and whose horizontal coordinates differ by
at most `2 * ht h`, with `ht h ≤ ht g`, are at distance at most `3`. -/
theorem hdist_le_three {g h : SL2 𝕜} (h1 : ht h ≤ ht g) (h2 : ht g ≤ 3 * ht h)
    (h3 : normSq (hor g - hor h) ≤ 4 * ht h ^ 2) : hdist g h ≤ 3 := by
  have hh := ht_pos h
  have hg := ht_pos g
  apply hdist_le_of_cosh_le (by norm_num)
  refine le_trans ?_ exp_three_gt.le
  rw [cosh_hdist_coords, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul h2 h2 hg.le (by positivity), mul_le_mul_of_nonneg_right h1 hh.le,
    mul_le_mul_of_nonneg_right h1 hg.le]

theorem abs_log_ht_le (g : SL2 𝕜) : |log (ht g)| ≤ disp g := by
  simpa using abs_log_ht_sub_le g 1

theorem exp_neg_disp_le_ht (g : SL2 𝕜) : exp (-disp g) ≤ ht g := by
  rw [← exp_log (ht_pos g)]; exact exp_le_exp.2 (abs_le.1 (abs_log_ht_le g)).1

theorem ht_le_exp_disp (g : SL2 𝕜) : ht g ≤ exp (disp g) := by
  rw [← exp_log (ht_pos g)]; exact exp_le_exp.2 (abs_le.1 (abs_log_ht_le g)).2

theorem normSq_hor_le (g : SL2 𝕜) : normSq (hor g) ≤ 2 * exp (disp g) * ht g := by
  have h := coords_of_hdist_le (g := g) (h := 1) (r := disp g) (by simp)
  simp only [hor_one, ht_one, sub_zero, mul_one, one_pow] at h
  have h2 := two_cosh_le (disp g)
  rw [abs_of_nonneg (disp_nonneg g)] at h2
  nlinarith [ht_pos g]

/-! ## Grids in `𝕜` -/

theorem growth_eq_one_of_I (h : (I : 𝕜) = 0) : growth 𝕜 = 1 := by
  rw [growth, (realLinearIsometryEquiv h).toLinearEquiv.finrank_eq]; simp

theorem growth_eq_two_of_I (h : im (I : 𝕜) = 1) : growth 𝕜 = 2 := by
  rcases growth_cases (𝕜 := 𝕜) with h1 | h1
  · exfalso
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (1 : 𝕜) one_ne_zero).1 h1 I
    rw [← hc, smul_im] at h; simp at h
  · exact h1

/-- The point `δ (i + j I)`. -/
def gpt (δ : ℝ) (p : ℤ × ℤ) : 𝕜 := ((δ * p.1 : ℝ) : 𝕜) + ((δ * p.2 : ℝ) : 𝕜) * I

/-- Indices of the imaginary direction. -/
def jIdx (𝕜 : Type) [RCLike 𝕜] (S : Finset ℤ) : Finset ℤ := if growth 𝕜 = 1 then {0} else S

open Classical in
/-- A grid of mesh `δ` with real indices in `S`. -/
def grid (𝕜 : Type) [RCLike 𝕜] (δ : ℝ) (S : Finset ℤ) : Finset 𝕜 :=
  ((S ×ˢ jIdx 𝕜 S).image (gpt δ))

theorem card_jIdx_pow (S : Finset ℤ) : (S ×ˢ jIdx 𝕜 S).card = S.card ^ growth 𝕜 := by
  rw [card_product, jIdx]
  rcases growth_cases (𝕜 := 𝕜) with h | h <;> simp [h, sq]

theorem card_grid_le (δ : ℝ) (S : Finset ℤ) : (grid 𝕜 δ S).card ≤ S.card ^ growth 𝕜 :=
  card_image_le.trans (card_jIdx_pow S).le

theorem re_gpt (δ : ℝ) (p : ℤ × ℤ) : re (gpt (𝕜 := 𝕜) δ p) = δ * p.1 := by simp [gpt]

theorem im_gpt (δ : ℝ) (p : ℤ × ℤ) : im (gpt (𝕜 := 𝕜) δ p) = δ * p.2 * im (I : 𝕜) := by
  simp [gpt]

theorem floor_close {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ x - δ * ⌊x / δ⌋ ∧ x - δ * ⌊x / δ⌋ ≤ δ := by
  have h1 := Int.floor_le (x / δ)
  have h2 := Int.lt_floor_add_one (x / δ)
  rw [le_div_iff₀ hδ] at h1
  rw [div_lt_iff₀ hδ] at h2
  constructor <;> linarith

theorem floor_mem {δ x : ℝ} {M : ℕ} (hδ : 0 < δ) (hx : |x| ≤ δ * M) :
    ⌊x / δ⌋ ∈ Icc (-(M : ℤ)) M := by
  rw [mem_Icc, abs_le] at *
  constructor
  · rw [Int.le_floor, le_div_iff₀ hδ]; push_cast; linarith
  · rw [Int.floor_le_iff, div_lt_iff₀ hδ]; push_cast; linarith

/-- Every `z` with `‖z‖ ≤ δ M` is within `2δ` of the grid. -/
theorem exists_mem_grid {δ : ℝ} (hδ : 0 < δ) {M : ℕ} {z : 𝕜} (hz : ‖z‖ ≤ δ * M) :
    ∃ w ∈ grid 𝕜 δ (Icc (-(M : ℤ)) M), normSq (z - w) ≤ 2 * δ ^ 2 := by
  obtain ⟨a1, a2⟩ := floor_close hδ (re z)
  have hre : ⌊re z / δ⌋ ∈ Icc (-(M : ℤ)) M := floor_mem hδ ((abs_re_le_norm z).trans hz)
  rcases I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · refine ⟨gpt δ (⌊re z / δ⌋, 0), mem_image_of_mem _ (mem_product.2 ⟨hre, ?_⟩), ?_⟩
    · simp [jIdx, growth_eq_one_of_I hI]
    · rw [normSq_apply, map_sub, map_sub, re_gpt, im_eq_zero hI z, im_eq_zero hI]
      simp only
      nlinarith
  · obtain ⟨b1, b2⟩ := floor_close hδ (im z)
    have him : ⌊im z / δ⌋ ∈ Icc (-(M : ℤ)) M := floor_mem hδ ((abs_im_le_norm z).trans hz)
    refine ⟨gpt δ (⌊re z / δ⌋, ⌊im z / δ⌋), mem_image_of_mem _ (mem_product.2 ⟨hre, ?_⟩), ?_⟩
    · simpa [jIdx, growth_eq_two_of_I hI] using him
    · rw [normSq_apply, map_sub, map_sub, re_gpt, im_gpt, hI]
      simp only [mul_one]
      nlinarith

/-! ## Covering a ball -/

/-- Half-width, in grid units, of layer `j`. -/
def layerW (j : ℕ) : ℕ := ⌈3 * exp (j / 2)⌉₊

open Classical in
/-- Layer `j` of the cover of the ball of radius `N`. -/
def layer (𝕜 : Type) [RCLike 𝕜] (N j : ℕ) : Finset (SL2 𝕜) :=
  (grid 𝕜 (exp (N - j)) (Icc (-(layerW j : ℤ)) (layerW j))).image fun w => aff w (N - j)

theorem card_Icc_symm (M : ℕ) : (Icc (-(M : ℤ)) M).card = 2 * M + 1 := by
  rw [Int.card_Icc]; omega

theorem card_layer_le (N j : ℕ) :
    ((layer 𝕜 N j).card : ℝ) ≤ 81 * exp (growth 𝕜 * (j / 2)) := by
  have h1 : (layer 𝕜 N j).card ≤ (2 * layerW j + 1) ^ growth 𝕜 := by
    refine card_image_le.trans ((card_grid_le _ _).trans ?_)
    rw [card_Icc_symm]
  have he : 1 ≤ exp ((j : ℝ) / 2) := one_le_exp (by positivity)
  have h2 : ((2 * layerW j + 1 : ℕ) : ℝ) ≤ 9 * exp (j / 2) := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 3 * exp (j / 2) by positivity)
    unfold layerW; push_cast; linarith
  have h3 : ((layer 𝕜 N j).card : ℝ) ≤ (9 * exp (j / 2)) ^ growth 𝕜 := by
    refine le_trans (Nat.cast_le.2 h1) ?_
    rw [Nat.cast_pow]; gcongr
  rw [mul_pow, ← exp_nat_mul] at h3
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  rcases growth_cases (𝕜 := 𝕜) with h | h <;> rw [h] <;> norm_num

theorem sum_exp_le {a : ℝ} (ha : 1 / 2 ≤ a) (n : ℕ) :
    ∑ j ∈ range (n + 1), exp (a * j) ≤ 3 * exp (a * n) := by
  have hq : 3 / 2 ≤ exp a := by linarith [add_one_le_exp a]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have : exp (a * ((n + 1 : ℕ) : ℝ)) = exp (a * n) * exp a := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [this]
    nlinarith [exp_pos (a * n)]

theorem one_le_growth : (1 : ℝ) ≤ growth 𝕜 := by
  rcases growth_cases (𝕜 := 𝕜) with h | h <;> rw [h] <;> norm_num

theorem exists_mem_layer {N : ℕ} {g : SL2 𝕜} (hg : disp g ≤ N) :
    ∃ j ≤ 2 * N, ∃ c ∈ layer 𝕜 N j, hdist g c ≤ 3 := by
  have hlog := abs_le.1 ((abs_log_ht_le g).trans hg)
  set t := log (ht g) with ht'
  -- choose `j` with `N - j ≤ t < N - j + 1`
  obtain ⟨j, hj, hj1, hj2⟩ : ∃ j : ℕ, j ≤ 2 * N ∧ (N : ℝ) - j ≤ t ∧ t ≤ N - j + 1 := by
    have h0 : 0 ≤ (N : ℝ) - t := by linarith
    refine ⟨⌈(N : ℝ) - t⌉₊, Nat.ceil_le.2 (by push_cast; linarith), ?_, ?_⟩
    · linarith [Nat.le_ceil ((N : ℝ) - t)]
    · linarith [Nat.ceil_lt_add_one h0]
  refine ⟨j, hj, ?_⟩
  set y := exp ((N : ℝ) - j) with hy
  have hypos : 0 < y := exp_pos _
  have hgt : ht g = exp t := (exp_log (ht_pos g)).symm
  have hlow : y ≤ ht g := by rw [hgt]; exact exp_le_exp.2 hj1
  have hupp : ht g ≤ 3 * y := by
    rw [hgt]
    calc exp t ≤ exp (1 + (N - j)) := exp_le_exp.2 (by linarith)
      _ = exp 1 * y := exp_add _ _
      _ ≤ 3 * y := by gcongr; exact exp_one_lt_three.le
  have hz : ‖hor g‖ ≤ y * layerW j := by
    have hsq : normSq (hor g) ≤ (3 * exp (j / 2) * y) ^ 2 := by
      have e : (3 * exp (j / 2) * y) ^ 2 = 9 * (exp N * y) := by
        have : exp (j / 2) ^ 2 * y = exp N := by
          rw [← exp_nat_mul, hy, ← exp_add]; congr 1; push_cast; ring
        rw [← this]; ring
      rw [e]
      have := normSq_hor_le g
      have hN : exp (disp g) ≤ exp N := exp_le_exp.2 hg
      calc normSq (hor g) ≤ 2 * exp (disp g) * ht g := this
        _ ≤ 2 * exp N * (3 * y) := by gcongr; exact (ht_pos g).le
        _ ≤ 9 * (exp N * y) := by nlinarith [mul_pos (exp_pos (N : ℝ)) hypos]
    have : ‖hor g‖ ≤ 3 * exp (j / 2) * y := by
      rw [normSq_eq_def'] at hsq
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    refine this.trans ?_
    rw [mul_comm y]; gcongr; exact Nat.le_ceil _
  obtain ⟨w, hw, hd⟩ := exists_mem_grid hypos hz
  refine ⟨aff w (N - j), mem_image_of_mem _ hw, hdist_le_three ?_ ?_ ?_⟩
  · rwa [ht_aff]
  · rwa [ht_aff]
  · rw [ht_aff, hor_aff, ← hy]; nlinarith

open Classical in
/-- The ball of radius `r` is covered by `O(exp (e r))` balls of radius `3`. -/
theorem exists_cover_ball (𝕜 : Type) [RCLike 𝕜] :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → ∃ S : Finset (SL2 𝕜),
      (S.card : ℝ) ≤ C * exp (growth 𝕜 * r) ∧ ∀ g : SL2 𝕜, disp g ≤ r → ∃ c ∈ S, hdist g c ≤ 3 := by
  refine ⟨243 * exp (growth 𝕜), by positivity, fun r hr => ?_⟩
  set N := ⌈r⌉₊
  refine ⟨(range (2 * N + 1)).biUnion (layer 𝕜 N), ?_, fun g hg => ?_⟩
  · have hN : (N : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr).le
    have he := one_le_growth (𝕜 := 𝕜)
    calc (((range (2 * N + 1)).biUnion (layer 𝕜 N)).card : ℝ)
        ≤ ∑ j ∈ range (2 * N + 1), ((layer 𝕜 N j).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ j ∈ range (2 * N + 1), 81 * exp (growth 𝕜 / 2 * j) := by
          refine sum_le_sum fun j _ => (card_layer_le N j).trans_eq ?_
          ring_nf
      _ = 81 * ∑ j ∈ range (2 * N + 1), exp (growth 𝕜 / 2 * j) := by rw [mul_sum]
      _ ≤ 81 * (3 * exp (growth 𝕜 / 2 * ((2 * N : ℕ) : ℝ))) := by
          gcongr; exact sum_exp_le (by linarith) _
      _ ≤ 243 * exp (growth 𝕜) * exp (growth 𝕜 * r) := by
          rw [mul_assoc 243, ← exp_add, show (81 : ℝ) * (3 * exp (growth 𝕜 / 2 * ((2 * N : ℕ) : ℝ)))
            = 243 * exp (growth 𝕜 * N) by push_cast; ring_nf]
          gcongr; nlinarith
  · obtain ⟨j, hj, c, hc, hd⟩ := exists_mem_layer (hg.trans (Nat.le_ceil r))
    exact ⟨c, mem_biUnion.2 ⟨j, mem_range.2 (Nat.lt_succ_of_le hj), hc⟩, hd⟩

open Classical in
/-- The same for a ball around any center. -/
theorem exists_cover_ball' (𝕜 : Type) [RCLike 𝕜] :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : SL2 𝕜) (r : ℝ), 0 ≤ r → ∃ S : Finset (SL2 𝕜),
      (S.card : ℝ) ≤ C * exp (growth 𝕜 * r) ∧
        ∀ g : SL2 𝕜, hdist a g ≤ r → ∃ c ∈ S, hdist g c ≤ 3 := by
  obtain ⟨C, hC, H⟩ := exists_cover_ball 𝕜
  refine ⟨C, hC, fun a r hr => ?_⟩
  obtain ⟨S, hS, hcov⟩ := H r hr
  refine ⟨S.image (a * ·), (Nat.cast_le.2 card_image_le).trans hS, fun g hg => ?_⟩
  obtain ⟨c, hc, hd⟩ := hcov _ hg
  refine ⟨a * c, mem_image_of_mem _ hc, ?_⟩
  rwa [← hdist_mul_left a⁻¹, inv_mul_cancel_left]

open Classical in
/-- A shell `{|disp g - r| ≤ W}` is covered by `O(exp (e r))` balls of radius `W + 6`
centered on the sphere of radius `r`. -/
theorem exists_cover_shell (𝕜 : Type) [RCLike 𝕜] (W : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → ∃ S : Finset (SL2 𝕜),
      (S.card : ℝ) ≤ C * exp (growth 𝕜 * r) ∧ (∀ c ∈ S, disp c = r) ∧
        ∀ g : SL2 𝕜, |disp g - r| ≤ W → ∃ c ∈ S, hdist g c ≤ W + 6 := by
  obtain ⟨C, hC, H⟩ := exists_cover_ball 𝕜
  refine ⟨C * exp (growth 𝕜 * max W 0), by positivity, fun r hr => ?_⟩
  obtain ⟨S, hS, hcov⟩ := H (r + max W 0) (by positivity)
  choose f hf1 hf2 using fun c : SL2 𝕜 => exists_on_sphere 1 c hr
  simp only [hdist_one_left] at hf1 hf2
  refine ⟨S.image f, ?_, fun c hc => ?_, fun g hg => ?_⟩
  · refine (Nat.cast_le.2 card_image_le).trans (hS.trans_eq ?_)
    rw [mul_add, exp_add]; ring
  · obtain ⟨c', -, rfl⟩ := mem_image.1 hc; exact hf1 c'
  · have hg' := abs_le.1 hg
    obtain ⟨c, hc, hd⟩ := hcov g (by linarith [le_max_left W 0])
    refine ⟨f c, mem_image_of_mem _ hc, ?_⟩
    have h1 := hdist_triangle g c (f c)
    have h2 := abs_le.1 ((abs_disp_sub_disp_le g c).trans hd)
    rw [hdist_comm c, hf2] at h1
    have : |disp c - r| ≤ W + 3 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith

end

end QuaternionKernel.Hyperbolic
