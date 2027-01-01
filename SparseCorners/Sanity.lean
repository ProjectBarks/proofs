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
# Sanity checks

Checks on the meaning of the definitions in `Challenge.lean`. None of them is selected for
comparison.
-/

@[expose] public section

namespace SparseCorners.Sanity

open MeasureTheory Filter Topology Finset
open scoped ENNReal BigOperators

universe u

noncomputable section

/-! ## The integer part of `n ^ c` -/

/-- `[n^c]` as an integer. -/
def intPart (c : ℝ) (n : ℕ) : ℤ := ⌊(n : ℝ) ^ c⌋

/-- The natural-number floor agrees with the integer floor. -/
lemma natCast_floor (c : ℝ) (n : ℕ) : ((⌊(n : ℝ) ^ c⌋₊ : ℕ) : ℤ) = intPart c n :=
  Int.natCast_floor_eq_floor (Real.rpow_nonneg n.cast_nonneg c)

/-- On the summation range `1 ≤ n ≤ N` the iterate is at least `n`. -/
lemma le_floor {c : ℝ} (hc : 1 < c) {n : ℕ} (hn : 1 ≤ n) : n ≤ ⌊(n : ℝ) ^ c⌋₊ :=
  Nat.le_floor (Real.self_le_rpow_of_one_le (by exact_mod_cast hn) hc.le)

/-- `⌊2 ^ (3/2)⌋ = 2` and `⌊3 ^ (3/2)⌋ = 5`. -/
lemma floor_examples : ⌊((2 : ℕ) : ℝ) ^ (3 / 2 : ℝ)⌋₊ = 2 ∧ ⌊((3 : ℕ) : ℝ) ^ (3 / 2 : ℝ)⌋₊ = 5 := by
  have key : ∀ x : ℝ, 0 ≤ x → (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := fun x hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_natCast x 3]; norm_num
  constructor
  · rw [Nat.floor_eq_iff (by positivity)]
    have h0 : (0 : ℝ) ≤ ((2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have h := key _ (Nat.cast_nonneg 2)
    push_cast at h h0 ⊢
    constructor <;> nlinarith
  · rw [Nat.floor_eq_iff (by positivity)]
    have h0 : (0 : ℝ) ≤ ((3 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have h := key _ (Nat.cast_nonneg 3)
    push_cast at h h0 ⊢
    constructor <;> nlinarith

/-! ## The multiple average -/

section Average

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} {l : ℕ}

/-- For constant functions and `N ≥ 1` the average is their product. -/
lemma multipleAverage_const (T : Fin l → X ≃ᵐ X) (z : Fin l → ℂ) (a : ℕ → ℕ) {N : ℕ} (hN : N ≠ 0) (x : X) :
    multipleAverage T (fun i _ => z i) a N x = ∏ i, z i := by
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  simp only [multipleAverage, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  field_simp

/-- `multipleAverage` is Mathlib's finite expectation `𝔼 n ∈ [1, N], …`. -/
lemma multipleAverage_eq_expect (T : Fin l → X ≃ᵐ X) (f : Fin l → X → ℂ) (a : ℕ → ℕ) (N : ℕ) (x : X) :
    multipleAverage T f a N x = 𝔼 n ∈ Icc 1 N, ∏ i, f i ((⇑(T i))^[a n] x) := by
  rw [expect_eq_sum_div_card, multipleAverage, Nat.card_Icc, Nat.add_sub_cancel,
    div_eq_inv_mul]

lemma sum_Icc_one {M : Type*} [AddCommMonoid M] (F : ℕ → M) (N : ℕ) :
    ∑ n ∈ Icc 1 N, F n = ∑ k ∈ range N, F (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Icc_succ_top (by omega), sum_range_succ, ih]

/-- For one transformation the linear average is Mathlib's Birkhoff average, shifted by one. -/
lemma multipleAverage_eq_birkhoffAverage (T : X ≃ᵐ X) (f : X → ℂ) (N : ℕ) (x : X) :
    multipleAverage (fun _ : Fin 1 => T) (fun _ => f) id N x =
      birkhoffAverage ℂ T (f ∘ T) N x := by
  rw [birkhoffAverage_comp_apply]
  simp [multipleAverage, birkhoffAverage, birkhoffSum, sum_Icc_one]

/-- The average depends only on the classes of the `f i` modulo null sets. -/
lemma multipleAverage_congr_ae {T : Fin l → X ≃ᵐ X} (hT : ∀ i, MeasurePreserving (T i) μ μ)
    {f g : Fin l → X → ℂ} (h : ∀ i, f i =ᵐ[μ] g i) (a : ℕ → ℕ) (N : ℕ) :
    multipleAverage T f a N =ᵐ[μ] multipleAverage T g a N := by
  have : ∀ n ∈ Icc 1 N, ∀ᵐ x ∂μ, ∀ i, f i ((⇑(T i))^[a n] x) = g i ((⇑(T i))^[a n] x) :=
    fun n _ => ae_all_iff.2 fun i => ((hT i).iterate (a n)).quasiMeasurePreserving.ae (h i)
  filter_upwards [(eventually_all_finset _).2 this] with x hx
  unfold multipleAverage
  congr 1
  exact sum_congr rfl fun n hn => prod_congr rfl fun i _ => hx n hn i

/-- An `L²` limit in the sense of the main theorem is unique up to null sets. -/
lemma limit_unique {A : ℕ → X → ℂ} {g g' : X → ℂ}
    (h : Tendsto (fun N => eLpNorm (A N - g) 2 μ) atTop (𝓝 0))
    (h' : Tendsto (fun N => eLpNorm (A N - g') 2 μ) atTop (𝓝 0)) : g =ᵐ[μ] g' := by
  have hle : ∀ N, eLpNorm (g' - g) 2 μ ≤ eLpNorm (A N - g) 2 μ + eLpNorm (A N - g') 2 μ := by
    intro N
    calc eLpNorm (g' - g) 2 μ = eLpNorm ((A N - g) - (A N - g')) 2 μ := by congr 1; abel
      _ ≤ _ := eLpNorm_sub_le one_le_two
  have hs := h.add h'
  rw [add_zero] at hs
  have h0 : eLpNorm (g' - g) 2 μ = 0 := le_antisymm (ge_of_tendsto' hs hle) bot_le
  rw [eLpNorm_eq_zero_iff two_ne_zero] at h0
  filter_upwards [h0] with x hx
  exact (sub_eq_zero.1 hx).symm

end Average

/-! ## A witness for the hypotheses: three rotations of the circle -/

/-- Three distinct rotations of the circle with Lebesgue measure satisfy every hypothesis. -/
theorem witness :
    ∃ (c : ℝ) (T : Fin 3 → UnitAddCircle ≃ᵐ UnitAddCircle) (f : Fin 3 → UnitAddCircle → ℂ),
      1 < c ∧ c < 2 ∧ (∀ i, MeasurePreserving (T i) AddCircle.haarAddCircle AddCircle.haarAddCircle) ∧
      (∀ i j, Function.Commute (T i) (T j)) ∧ Function.Injective T ∧
      (∀ i, MemLp (f i) ∞ AddCircle.haarAddCircle) := by
  refine ⟨3 / 2, fun i => MeasurableEquiv.addRight ((Real.sqrt 2 * (i + 1 : ℕ) : ℝ) : UnitAddCircle),
    fun i => AddCircle.fourier (i + 1 : ℕ), by norm_num, by norm_num,
    fun i => measurePreserving_add_right _ _, fun i j x => ?_, fun i j h => ?_, fun i => ?_⟩
  · simp only [MeasurableEquiv.coe_addRight]; abel
  · have h' := DFunLike.congr_fun h 0
    simp only [MeasurableEquiv.coe_addRight, zero_add] at h'
    have hs : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hs1 : 1 < Real.sqrt 2 := Real.one_lt_sqrt_two
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h'
    obtain ⟨m, hm⟩ := h'
    rw [zsmul_eq_mul, mul_one, ← mul_sub] at hm
    by_contra hne
    have hne' : ((i + 1 : ℕ) : ℝ) - (j + 1 : ℕ) ≠ 0 := by
      intro e; apply hne; ext; exact_mod_cast (by push_cast at e; linarith : (i : ℝ) = j)
    refine irrational_sqrt_two ⟨m / ((i : ℚ) - j), ?_⟩
    push_cast at hne' hm ⊢
    rw [div_eq_iff (by intro e; apply hne'; linarith), hm]; ring
  · exact memLp_top_of_bound (AddCircle.fourier _).continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by simp [AddCircle.fourier_apply])

end

end SparseCorners.Sanity

end
