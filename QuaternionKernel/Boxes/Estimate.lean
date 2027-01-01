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

public import QuaternionKernel.Boxes.Cells

/-!
# The error term for a fixed lattice
-/

@[expose] public section

namespace QuaternionKernel.Boxes

open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Module MeasureTheory Finset
open Real

set_option linter.style.openClassical false
open scoped Classical

theorem add_pow_le_two_pow_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) :
    (x + y) ^ m ≤ 2 ^ m * (x ^ m + y ^ m) := by
  rcases le_total x y with h | h
  · calc (x + y) ^ m ≤ (2 * y) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 2 ^ m * y ^ m := mul_pow _ _ _
      _ ≤ _ := by gcongr; linarith [pow_nonneg hx m]
  · calc (x + y) ^ m ≤ (2 * x) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 2 ^ m * x ^ m := mul_pow _ _ _
      _ ≤ _ := by gcongr; linarith [pow_nonneg hy m]

/-- A real number squeezed between `k (ρ - a)^d` and `k (ρ + a)^d` is close to `k ρ^d`. -/
theorem abs_sub_le_of_squeeze {k a ρ n : ℝ} {m : ℕ} (hk : 0 ≤ k) (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (h1 : k * max (ρ - a) 0 ^ (m + 1) ≤ n) (h2 : n ≤ k * (ρ + a) ^ (m + 1)) :
    |n - k * ρ ^ (m + 1)| ≤ k * (2 * a * (m + 1) * 2 ^ m) * (ρ ^ m + a ^ m) := by
  set lo := max (ρ - a) 0
  have hlo0 : 0 ≤ lo := le_max_right _ _
  have hlo1 : lo ≤ ρ := max_le (by linarith) hρ
  have hlo2 : ρ - a ≤ lo := le_max_left _ _
  have hhi : ρ ≤ ρ + a := by linarith
  have e1 : k * lo ^ (m + 1) ≤ k * ρ ^ (m + 1) := by gcongr
  have e2 : k * ρ ^ (m + 1) ≤ k * (ρ + a) ^ (m + 1) := by gcongr
  have hd := abs_pow_sub_pow_le (a := ρ + a) (b := lo) (n := m + 1)
  rw [abs_of_nonneg (by linarith : 0 ≤ ρ + a), abs_of_nonneg hlo0,
    max_eq_left (hlo1.trans hhi), abs_of_nonneg (by linarith : 0 ≤ ρ + a - lo),
    Nat.add_sub_cancel] at hd
  have hd' : (ρ + a) ^ (m + 1) - lo ^ (m + 1) ≤ 2 * a * (m + 1) * (2 ^ m * (ρ ^ m + a ^ m)) := by
    refine (le_abs_self _).trans (hd.trans ?_)
    push_cast
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (add_pow_le_two_pow_mul hρ ha m) (by positivity) (by positivity)
  have := mul_le_mul_of_nonneg_left hd' hk
  rw [abs_le]
  constructor <;> linarith

/-- Conversion of an error `A (ρ^m + B)` into `E (Y^(1 - 1/d) + 1)` for `Y = k ρ^d`. -/
theorem exists_error_bound {k A B : ℝ} (hk : 0 < k) (hA : 0 ≤ A) (hB : 0 ≤ B) (m : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ ρ : ℝ, 0 ≤ ρ →
      A * (ρ ^ m + B) ≤ E * ((k * ρ ^ (m + 1)) ^ (1 - 1 / ((m : ℝ) + 1)) + 1) := by
  set e : ℝ := 1 - 1 / ((m : ℝ) + 1)
  have hm : (0 : ℝ) < m + 1 := by positivity
  have he : ((m : ℝ) + 1) * e = m := by simp only [e]; field_simp; ring
  have hke : 0 < k ^ e := rpow_pos_of_pos hk _
  refine ⟨A * ((k ^ e)⁻¹ + B), by positivity, fun ρ hρ => ?_⟩
  have : (k * ρ ^ (m + 1)) ^ e = k ^ e * ρ ^ m := by
    rw [mul_rpow hk.le (by positivity), ← rpow_natCast ρ, ← rpow_mul hρ]
    push_cast
    rw [he, rpow_natCast]
  rw [this, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hA
  have h0 : 0 ≤ ρ ^ m := by positivity
  have : (k ^ e)⁻¹ * (k ^ e * ρ ^ m) = ρ ^ m := by field_simp
  nlinarith [mul_nonneg hB (mul_nonneg hke.le h0), inv_pos.mpr hke]

variable {K : Type*} [Field K] [NumberField K]

theorem prod_add_le {r : InfinitePlace K → ℝ} (hr : ∀ w, 0 < r w) {C δ : ℝ} (hδ : 0 ≤ δ)
    (hC : ∀ w, root K (∏ v, r v ^ mult v) ≤ C * r w) :
    ∏ w, (r w + δ) ^ mult w ≤ (root K (∏ v, r v ^ mult v) + C * δ) ^ finrank ℚ K := by
  set P := ∏ v, r v ^ mult v
  have hP : 0 < P := prod_pow_mult_pos hr
  set ρ := root K P
  have hρ : 0 < ρ := root_pos hP
  calc ∏ w, (r w + δ) ^ mult w ≤ ∏ w, (r w * ((ρ + C * δ) / ρ)) ^ mult w := by
        refine prod_le_prod₀ (fun w _ => by have := hr w; positivity) fun w _ => ?_
        refine pow_le_pow_left₀ (by have := hr w; positivity) ?_ _
        rw [← mul_div_assoc, le_div_iff₀ hρ]
        nlinarith [hC w]
    _ = (ρ + C * δ) ^ finrank ℚ K := by
        simp only [mul_pow, prod_mul_distrib, prod_pow_mult_const]
        rw [div_pow]
        change P * (_ / ρ ^ _) = _
        rw [root_pow hP.le]; field_simp

theorem le_prod_sub {r : InfinitePlace K → ℝ} (hr : ∀ w, 0 < r w) {C δ : ℝ} (hδ : 0 ≤ δ)
    (hC : ∀ w, root K (∏ v, r v ^ mult v) ≤ C * r w) :
    max (root K (∏ v, r v ^ mult v) - C * δ) 0 ^ finrank ℚ K ≤
      ∏ w, max (r w - δ) 0 ^ mult w := by
  set P := ∏ v, r v ^ mult v
  have hP : 0 < P := prod_pow_mult_pos hr
  set ρ := root K P
  have hρ : 0 < ρ := root_pos hP
  calc max (ρ - C * δ) 0 ^ finrank ℚ K = ∏ w, (r w * (max (ρ - C * δ) 0 / ρ)) ^ mult w := by
        simp only [mul_pow, prod_mul_distrib, prod_pow_mult_const]
        rw [div_pow]
        change _ = P * (_ / ρ ^ _)
        rw [root_pow hP.le]; field_simp
    _ ≤ _ := by
        refine prod_le_prod₀ (fun w _ => by have := hr w; positivity) fun w _ => ?_
        refine pow_le_pow_left₀ (by have := hr w; positivity) ?_ _
        rw [← mul_div_assoc, div_le_iff₀ hρ]
        rcases le_total (ρ - C * δ) 0 with h | h
        · rw [max_eq_right h, mul_zero]; positivity
        · rw [max_eq_left h]
          have := mul_le_mul_of_nonneg_right (le_max_left (r w - δ) 0) hρ.le
          nlinarith [hC w]

/-- Counting points of a fixed lattice in boxes whose radii are comparable. -/
theorem exists_fixed_lattice_count {ι : Type*} [Fintype ι] (b : Basis ι ℝ (mixedSpace K))
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (o : mixedSpace K) (r : InfinitePlace K → ℝ) (S : Finset (mixedSpace K)),
      (∀ w, 0 < r w) → (∀ w, root K (∏ v, r v ^ mult v) ≤ C * r w) →
      (∀ l, l ∈ S ↔ l ∈ Submodule.span ℤ (Set.range b) ∧ l ∈ closedBox o r) →
      |(S.card : ℝ) - (convexBodyLTFactor K : ℝ) /
          (volume (ZSpan.fundamentalDomain b)).toReal * ∏ v, r v ^ mult v| ≤
        E * (((convexBodyLTFactor K : ℝ) /
          (volume (ZSpan.fundamentalDomain b)).toReal * ∏ v, r v ^ mult v) ^
            (1 - 1 / (finrank ℚ K : ℝ)) + 1) := by
  set V := (volume (ZSpan.fundamentalDomain b)).toReal
  have hV0 := ZSpan.measure_fundamentalDomain_ne_zero (μ := volume) b
  have hVt := (ZSpan.fundamentalDomain_isBounded b).measure_lt_top (μ := volume) |>.ne
  have hV : 0 < V := ENNReal.toReal_pos hV0 hVt
  set κ : ℝ := (convexBodyLTFactor K : ℝ)
  have hκ : 0 < κ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (convexBodyLTFactor_ne_zero K))
  set k := κ / V
  have hk : 0 < k := div_pos hκ hV
  set δ : ℝ := ∑ i, ‖b i‖
  have hδ : 0 ≤ δ := sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨m, hm⟩ : ∃ m, finrank ℚ K = m + 1 := Nat.exists_eq_succ_of_ne_zero finrank_pos.ne'
  obtain ⟨E, hE, hEb⟩ := exists_error_bound (A := k * (2 * (C * δ) * (m + 1) * 2 ^ m))
    (B := (C * δ) ^ m) hk (by positivity) (by positivity) m
  refine ⟨E, hE, fun o r S hr hbal hS => ?_⟩
  set P := ∏ v, r v ^ mult v
  have hP : 0 < P := prod_pow_mult_pos hr
  set ρ := root K P
  have hρ : 0 < ρ := root_pos hP
  have hρd : ρ ^ (m + 1) = P := hm ▸ root_pow hP.le
  have hout : ∀ w, 0 ≤ r w + δ := fun w => by have := hr w; positivity
  have hin : ∀ w, 0 ≤ max (r w - δ) 0 := fun w => le_max_right _ _
  have hO : ∀ l ∈ closedBox o r, ∀ x, ‖x - l‖ ≤ δ → x ∈ closedBox o fun w => r w + δ :=
    fun l hl x hx => mem_closedBox.mpr fun w => by
      have a1 := mem_closedBox.mp hl w
      have a2 := (normAtPlace_le_norm w (x - l)).trans hx
      have a3 := normAtPlace_sub_le_sub_add_sub w x l o
      linarith
  have hfin : (S.card : ENNReal) * volume (ZSpan.fundamentalDomain b) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hVt
  have hreal : ((S.card : ENNReal) * volume (ZSpan.fundamentalDomain b)).toReal = S.card * V := by
    simp [V]
  have h2 : (S.card : ℝ) ≤ k * (ρ + C * δ) ^ (m + 1) := by
    have := (lattice_count_bounds b volume S (closedBox o r) ∅ _ hS (fun _ h => h.elim) hO).2
    rw [volume_closedBox o hout] at this
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top this
    rw [hreal, ENNReal.toReal_ofReal (mul_nonneg hκ.le
      (prod_nonneg fun w _ => pow_nonneg (hout w) _))] at h
    have h' := prod_add_le hr hδ hbal
    rw [hm] at h'
    calc (S.card : ℝ) ≤ κ * (∏ w, (r w + δ) ^ mult w) / V := (le_div_iff₀ hV).mpr h
      _ = k * ∏ w, (r w + δ) ^ mult w := by simp only [k]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h' hk.le
  have h1 : k * max (ρ - C * δ) 0 ^ (m + 1) ≤ S.card := by
    rcases le_total (ρ - C * δ) 0 with hneg | hpos
    · rw [max_eq_right hneg]; simp
    have hge : ∀ w, δ ≤ r w := fun w => by
      have := hbal w
      change ρ ≤ C * r w at this
      rcases hC.eq_or_lt with h0 | h0
      · rw [← h0, zero_mul] at this; linarith
      · exact le_of_mul_le_mul_left (by linarith) h0
    have := (lattice_count_bounds b volume S (closedBox o r)
      (closedBox o fun w => max (r w - δ) 0) _ hS
      (fun x hx l hl => mem_closedBox.mpr fun w => by
        have a1 := mem_closedBox.mp hx w
        rw [max_eq_left (sub_nonneg.mpr (hge w))] at a1
        have a2 := (normAtPlace_le_norm w (x - l)).trans hl
        have a3 := normAtPlace_sub_le_sub_add_sub w l x o
        rw [normAtPlace_sub_comm w l x] at a3
        linarith) hO).1
    rw [volume_closedBox o hin] at this
    have h := ENNReal.toReal_mono hfin this
    rw [hreal, ENNReal.toReal_ofReal (by positivity)] at h
    have h' := le_prod_sub hr hδ hbal
    rw [hm] at h'
    calc k * max (ρ - C * δ) 0 ^ (m + 1) ≤ k * ∏ w, max (r w - δ) 0 ^ mult w :=
          mul_le_mul_of_nonneg_left h' hk.le
      _ = κ * (∏ w, max (r w - δ) 0 ^ mult w) / V := by simp only [k]; ring
      _ ≤ _ := (div_le_iff₀ hV).mpr h
  have h3 := (abs_sub_le_of_squeeze hk.le (mul_nonneg hC hδ) hρ.le h1 h2).trans (hEb ρ hρ.le)
  rw [hρd] at h3
  rw [hm]; push_cast
  exact h3

end QuaternionKernel.Boxes
