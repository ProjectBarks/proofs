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

public import Mathlib

/-!
# Counting ideals of a number field

The number of nonzero integral ideals of norm at most `y` is comparable to `y`, and the sum of
`1 / N(I)` over these ideals grows at least logarithmically.
-/

@[expose] public section

namespace QuaternionKernel.Boxes

open NumberField Ideal Finset Filter Real

open scoped nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in
/-- The nonzero integral ideals of absolute norm at most `y`. -/
noncomputable def idealsLE (y : ℝ) : Finset (Ideal (𝓞 K)) :=
  ((Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) ⌊y⌋₊).toFinset).filter
    fun I => I ≠ ⊥ ∧ (absNorm I : ℝ) ≤ y

variable {K}

@[simp] theorem mem_idealsLE {y : ℝ} {I : Ideal (𝓞 K)} :
    I ∈ idealsLE K y ↔ I ≠ ⊥ ∧ (absNorm I : ℝ) ≤ y := by
  classical
  unfold idealsLE
  rw [mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨Nat.le_floor h.2, h⟩⟩

theorem idealsLE_mono {y y' : ℝ} (h : y ≤ y') : idealsLE K y ⊆ idealsLE K y' := fun _ hI =>
  mem_idealsLE.mpr ⟨(mem_idealsLE.mp hI).1, (mem_idealsLE.mp hI).2.trans h⟩

theorem one_le_absNorm {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : (1 : ℝ) ≤ absNorm I := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt absNorm_eq_zero_iff.mp hI)

theorem one_le_card_idealsLE {y : ℝ} (hy : 1 ≤ y) : 1 ≤ (idealsLE K y).card :=
  card_pos.mpr ⟨⊤, mem_idealsLE.mpr ⟨top_ne_bot, by simpa using hy⟩⟩

theorem card_idealsLE_eq (y : ℝ) :
    (idealsLE K y).card = Nat.card {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ y} := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun := fun I => ⟨⟨I.1, mem_nonZeroDivisors_of_ne_zero (mem_idealsLE.mp I.2).1⟩,
        (mem_idealsLE.mp I.2).2⟩
      invFun := fun I => ⟨I.1.1, mem_idealsLE.mpr ⟨nonZeroDivisors.coe_ne_zero I.1, I.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable (K)

/-- Two-sided linear bounds for the number of ideals. -/
theorem exists_card_idealsLE_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y : ℝ, 1 ≤ y →
      c * y ≤ (idealsLE K y).card ∧ ((idealsLE K y).card : ℝ) ≤ C * y := by
  set r := dedekindZeta_residue K
  have hr : 0 < r := dedekindZeta_residue_pos K
  have ht : Tendsto (fun s : ℝ =>
      (Nat.card {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ s} : ℝ) / s) atTop
      (nhds r) := NumberField.Ideal.tendsto_norm_le_div_atTop₀ K
  obtain ⟨X₀, hX⟩ := eventually_atTop.mp
    ((ht.eventually_const_lt (half_lt_self hr)).and
      (ht.eventually_lt_const (lt_add_one r)))
  set X := max X₀ 1
  have hX1 : 1 ≤ X := le_max_right _ _
  have hX0 : 0 < X := by linarith
  set M : ℝ := ((idealsLE K X).card : ℝ)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  refine ⟨min (r / 2) X⁻¹, max (r + 1) M, lt_min (half_pos hr) (inv_pos.mpr hX0),
    lt_max_of_lt_left (by linarith), fun y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  rcases le_total X y with h | h
  · obtain ⟨h1, h2⟩ := hX y ((le_max_left _ _).trans h)
    rw [← card_idealsLE_eq] at h1 h2
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hy0.le).trans
        ((lt_div_iff₀ hy0).mp h1).le,
      ((div_lt_iff₀ hy0).mp h2).le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hy0.le)⟩
  · have h1 : (1 : ℝ) ≤ (idealsLE K y).card := by exact_mod_cast one_le_card_idealsLE hy
    have h2 : ((idealsLE K y).card : ℝ) ≤ M := by
      simp only [M]; exact_mod_cast card_le_card (idealsLE_mono h)
    refine ⟨?_, ?_⟩
    · calc min (r / 2) X⁻¹ * y ≤ X⁻¹ * y := mul_le_mul_of_nonneg_right (min_le_right _ _) hy0.le
        _ ≤ 1 := inv_mul_le_one_of_le₀ h hX0.le
        _ ≤ _ := h1
    · calc _ ≤ M := h2
        _ ≤ M * y := le_mul_of_one_le_right hM hy
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hy0.le

/-- The number of integral ideals of norm at most `y` is `O(y)`. -/
theorem exists_card_idealsLE_le :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y → ((idealsLE K y).card : ℝ) ≤ C * y := by
  obtain ⟨_, C, _, hC, h⟩ := exists_card_idealsLE_bounds K
  exact ⟨C, hC, fun y hy => (h y hy).2⟩

/-- The sum of `1 / N(I)` over the nonzero ideals of norm at most `y`. -/
noncomputable def idealInvSum (y : ℝ) : ℝ := ∑ I ∈ idealsLE K y, 1 / (absNorm I : ℝ)

variable {K}

theorem one_le_idealInvSum {y : ℝ} (hy : 1 ≤ y) : 1 ≤ idealInvSum K y := by
  have h : (⊤ : Ideal (𝓞 K)) ∈ idealsLE K y := mem_idealsLE.mpr ⟨top_ne_bot, by simpa using hy⟩
  have := single_le_sum (f := fun I : Ideal (𝓞 K) => 1 / (absNorm I : ℝ))
    (fun _ _ => by positivity) h
  simpa [idealInvSum] using this

theorem idealInvSum_mono {y y' : ℝ} (h : y ≤ y') : idealInvSum K y ≤ idealInvSum K y' :=
  sum_le_sum_of_subset_of_nonneg (idealsLE_mono h) fun _ _ _ => by positivity

theorem idealInvSum_add_le {y y' : ℝ} (h : y ≤ y') :
    idealInvSum K y + (((idealsLE K y').card : ℝ) - (idealsLE K y).card) / y' ≤
      idealInvSum K y' := by
  classical
  have hs := idealsLE_mono (K := K) h
  unfold idealInvSum
  rw [← sum_sdiff hs, add_comm]
  gcongr
  rw [← Nat.cast_sub (card_le_card hs), ← card_sdiff_of_subset hs]
  calc ((idealsLE K y' \ idealsLE K y).card : ℝ) / y'
      = ∑ _I ∈ idealsLE K y' \ idealsLE K y, 1 / y' := by simp [div_eq_mul_inv]
    _ ≤ _ := sum_le_sum fun I hI => by
      obtain ⟨h1, h2⟩ := mem_idealsLE.mp (mem_sdiff.mp hI).1
      exact one_div_le_one_div_of_le (by linarith [one_le_absNorm h1]) h2

variable (K)

/-- The sum of `1 / N(I)` over ideals of norm at most `y` is at least `c log y`. -/
theorem exists_le_idealInvSum :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, 1 ≤ y → c * log y ≤ idealInvSum K y := by
  obtain ⟨c, C, hc, hC, hb⟩ := exists_card_idealsLE_bounds K
  set k : ℝ := max 2 (2 * C / c)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hk : 2 * C ≤ c * k := by
    have := (div_le_iff₀ hc).mp (le_max_right 2 (2 * C / c))
    linarith
  have hk0 : 0 < k := by linarith
  have hstep : ∀ t : ℝ, 1 ≤ t → idealInvSum K t + c / 2 ≤ idealInvSum K (k * t) := by
    intro t ht
    have hle : t ≤ k * t := by nlinarith
    have hkt : 0 < k * t := by positivity
    refine le_trans (add_le_add_right ?_ _) (idealInvSum_add_le hle)
    rw [le_div_iff₀ hkt]
    have h1 := (hb (k * t) (ht.trans hle)).1
    have h2 := (hb t ht).2
    nlinarith
  have hind : ∀ j : ℕ, j * (c / 2) ≤ idealInvSum K (k ^ j) := by
    intro j
    induction j with
    | zero => simpa using (zero_le_one.trans (one_le_idealInvSum (K := K) le_rfl))
    | succ j ih =>
      rw [pow_succ', Nat.cast_succ, add_mul, one_mul]
      exact le_trans (by linarith) (hstep _ (one_le_pow₀ (by linarith)))
  have hlk : 0 < log k := log_pos (by linarith)
  -- `idealInvSum y ≥ max 1 ((log y / log k - 1) c / 2)`
  refine ⟨min (c / 2) 1 / (2 * log k), by positivity, fun y hy => ?_⟩
  set m := min (c / 2) 1
  have hm0 : 0 < m := lt_min (half_pos hc) one_pos
  have hm1 : m ≤ c / 2 := min_le_left _ _
  have hm2 : m ≤ 1 := min_le_right _ _
  have hy0 : 0 < y := by linarith
  have hl0 : 0 ≤ log y := log_nonneg hy
  set j := ⌊log y / log k⌋₊
  have hj1 : (j : ℝ) ≤ log y / log k := Nat.floor_le (by positivity)
  have hj2 : log y / log k < j + 1 := Nat.lt_floor_add_one _
  have hkj : k ^ j ≤ y := by
    rw [← log_le_log_iff (by positivity) hy0, log_pow]
    exact (le_div_iff₀ hlk).mp hj1
  have h1 := (hind j).trans (idealInvSum_mono hkj)
  have h2 := one_le_idealInvSum (K := K) hy
  have h3 : (j : ℝ) * m ≤ j * (c / 2) := mul_le_mul_of_nonneg_left hm1 (Nat.cast_nonneg _)
  have h4 : m * (log y / log k) ≤ m * (j + 1) := mul_le_mul_of_nonneg_left hj2.le hm0.le
  calc m / (2 * log k) * log y = m * (log y / log k) / 2 := by field_simp
    _ ≤ _ := by nlinarith

end QuaternionKernel.Boxes
