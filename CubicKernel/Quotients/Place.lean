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
public import CubicKernel.Quotients.Coord

@[expose] public section

/-! # V-topologies on D come from ramified places -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.MPf

noncomputable section

open CubicKernel.Defs CubicKernel.Arith CubicKernel.Core.AM WithZero

variable {Z : Setup}

/-- The real absolute value. -/
def gR : Gau where
  U x := |x| ≤ 1
  mul {x y} hx hy := by
    rw [abs_mul]; exact mul_le_one₀ hx (abs_nonneg _) hy
  tot {x} h := by
    rw [abs_inv]; exact inv_le_one_of_one_le₀ (not_le.1 h).le
  out := ⟨2, by norm_num⟩

/-- The `v`-adic absolute value. -/
def gV (v : Place) : Gau where
  U x := VDeep v 0 (x : Kv v)
  mul hx hy := by push_cast; exact VDeep.mul' hx hy
  tot {x} h := by
    rw [vdeep_zero_iff] at h ⊢
    rw [Rat.cast_inv, map_inv₀]
    exact inv_le_one_of_one_le₀ (not_le.1 h).le
  out := ⟨(v.prime : ℚ)⁻¹, by
    rw [vdeep_zero_iff, Rat.cast_inv, Rat.cast_natCast, map_inv₀, valued_prime, ← exp_neg,
      ← exp_zero, exp_le_exp]
    omega⟩

theorem isG_real {T : VT ℚ} {M : ℚ → Prop} (hM : T.N M) {C : ℚ} (h : ∀ y, M y → |y| ≤ C) :
    IsG T gR := by
  have hC : 0 < C + 1 := by have := h 0 (T.zero hM); simp at this; linarith
  refine isG_of hM (c := (C + 1)⁻¹) (by positivity) fun x hx ↦ ?_
  show |_| ≤ 1
  rw [abs_mul, abs_of_pos (inv_pos.2 hC), inv_mul_le_iff₀ hC]
  linarith [h x hx]

theorem isG_v {T : VT ℚ} {M : ℚ → Prop} (hM : T.N M) {v : Place}
    (h : ∀ y, M y → ¬ v.prime ∣ y.den) : IsG T (gV v) := by
  refine isG_of hM one_ne_zero fun x hx ↦ ?_
  show VDeep v 0 _
  rw [one_mul, ← Rat.num_div_den x]
  push_cast
  rw [div_eq_mul_inv]
  exact VDeep.mul' (vdeep_intCast _) (vdeep_inv (valued_natCast_of_not_dvd (h x hx)))

/-- Every ball at `v` contains a depth ball. -/
theorem exists_depth {v : Place} {c : ℚ} (hc : c ≠ 0) :
    ∃ k : ℕ, ∀ x : ℚ, VDeep v k (x : Kv v) → (gV v).U (c * x) := by
  obtain ⟨k, hk⟩ := exists_vdeep (c : Kv v)
  refine ⟨k, fun x hx ↦ ?_⟩
  show VDeep v 0 _
  push_cast
  simpa using VDeep.mul hk hx

theorem exists_real_root (a b c : ℝ) : ∃ r : ℝ, r ^ 3 - a * r ^ 2 + b * r - c = 0 := by
  let B := |a| + |b| + |c| + 1
  have hB : 1 ≤ B := by simp only [B]; linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
  have hB2 : B ≤ B ^ 2 := by nlinarith
  have key : ∀ r : ℝ, |r| = B → |a * r ^ 2 - b * r + c| ≤ (B - 1) * B ^ 2 := by
    intro r hr
    have h1 : |a * r ^ 2| = |a| * B ^ 2 := by rw [abs_mul, abs_pow, hr]
    have h2 : |b * r| ≤ |b| * B ^ 2 := by
      rw [abs_mul, hr]; exact mul_le_mul_of_nonneg_left hB2 (abs_nonneg _)
    have h3 : |c| ≤ |c| * B ^ 2 := le_mul_of_one_le_right (abs_nonneg _) (hB.trans hB2)
    calc _ ≤ |a * r ^ 2| + |b * r| + |c| := (abs_add_le _ _).trans (by gcongr; exact abs_sub _ _)
      _ ≤ _ := by simp only [B] at *; nlinarith
  have k1 := abs_le.1 (key B (abs_of_pos (by linarith)))
  have k2 := abs_le.1 (key (-B) (by rw [abs_neg, abs_of_pos (by linarith)]))
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc (a := -B) (b := B)
    (f := fun r ↦ r ^ 3 - a * r ^ 2 + b * r - c) (by linarith) (by fun_prop)
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by nlinarith, by nlinarith⟩)
  exact ⟨r, hr⟩

theorem false_real {T : VT Z.D} (h : IsG (ratT T) gR) : False := by
  obtain ⟨x, hx⟩ := exists_nonRat (D := Z.D)
  refine h.false hx fun c hc ↦ ?_
  obtain ⟨r, hr⟩ := exists_real_root (trd x) (mid x) (nrdQ x)
  let f : ℝ → ℝ := fun t ↦ |(c : ℝ) * (t ^ 3 - trd x * t ^ 2 + mid x * t - nrdQ x)|
  have hf : Continuous f := by fun_prop
  obtain ⟨t, ht⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_lt hf continuous_const)
    (⟨r, by simp [f, hr]⟩ : (f ⁻¹' Set.Iio 1).Nonempty)
  refine ⟨t, ?_⟩
  have : f t ≤ 1 := le_of_lt ht
  simp only [f] at this
  show |_| ≤ 1
  exact_mod_cast this

theorem false_split {T : VT Z.D} {v : Place} (h : IsG (ratT T) (gV v)) (hv : ¬ Z.Ram v) :
    False := by
  obtain ⟨P, -, -, hP⟩ := exists_idem hv (one_ne_zero (α := Z.Dv v))
  rw [one_mul] at hP
  obtain ⟨n, hn⟩ := ev_domB (Cn.id' (δ := depB Z v) (x₀ := P)) hP
  obtain ⟨x, hx⟩ := exists_near_rat P n
  have hd : DomB (Z.loc v x) := hn _ (show Dp v n _ from Dp.sub (dp_zero _) hx |> fun h ↦ by
    simpa using h)
  refine h.false (nonRat_of_domB hd) fun c hc ↦ ?_
  obtain ⟨r, hr⟩ := Dom.root hd
  obtain ⟨k, hk⟩ := exists_depth (v := v) hc
  have hcn : Cn (depL v) (depL v) r fun t ↦
      t ^ 3 - trdB (Z.loc v x) * t ^ 2 + midB (Z.loc v x) * t - nrdB (Z.loc v x) :=
    (((Cn.id'.powL 3).sub ((Cn.const _).mulL (Cn.id'.powL 2))).add
      ((Cn.const _).mulL Cn.id')).sub (Cn.const _)
  obtain ⟨m, hm⟩ := hcn k
  obtain ⟨t, ht⟩ := exists_rat_near r m
  refine ⟨t, hk _ ?_⟩
  have := hm t (vdeep_swap.1 ht)
  simp only [Dep.nb, depL, hr, sub_zero] at this
  simp only [trdB_loc, midB_loc, nrdB_loc] at this
  push_cast; exact this

/-- Every neighbourhood in a V-topology on `D` contains a congruence neighbourhood at the
ramified places. -/
theorem exists_dm_of_vt (T : VT Z.D) {P : Z.D → Prop} (hP : T.N P) :
    ∃ k, ∀ x, Dm k x → P x := by
  obtain ⟨M, hM, ⟨p, hp, h⟩ | ⟨C, h⟩⟩ := exists_monoid (ratT T)
  · have hG := isG_v (v := placeOf p hp) hM (by simpa using h)
    by_cases hv : Z.Ram (placeOf p hp)
    · obtain ⟨c, hc, h'⟩ := hG.box hP
      obtain ⟨k, hk⟩ := exists_depth (v := placeOf p hp) hc
      exact ⟨k, fun x hx ↦ h' x fun i ↦ hk _ (by simpa using hx _ hv i)⟩
    · exact (false_split hG hv).elim
  · exact (false_real (isG_real hM h)).elim

end

end CubicKernel.Core.MPf
