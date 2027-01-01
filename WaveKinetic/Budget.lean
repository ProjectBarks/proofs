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

public import WaveKinetic.Apriori

/-!
# Self-similar scaling and shell budgets

Scaling along self-similar evolutions, weighted shell budgets, and the scaling laws in
abstract form.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.style.haveILetI false

@[expose] public section

section
/-! ## Scaling of `W` and `D` along self-similar evolutions. -/

namespace WaveKinetic.Laws

open MeasureTheory Set Filter Topology _root_.WaveKinetic.Frame

theorem ramp_scale {c : ℝ} (hc : 0 < c) (r x : ℝ) :
    max (c * r - c * x) 0 = c * max (r - x) 0 := by
  rw [mul_max_of_nonneg _ _ hc.le, mul_zero, mul_sub]

theorem sorted_scale {c : ℝ} (hc : 0 < c) (r a b d : ℝ) :
    sortedKernel (fun u => max (c * r - u) 0) (c * a) (c * b) (c * d) =
      sortedKernel (fun u => max (r - u) 0) a b d := by
  unfold sortedKernel
  have e1 : c * d + (c * b - c * a) = c * (d + (b - a)) := by ring
  have e2 : c * d - (c * b - c * a) = c * (d - (b - a)) := by ring
  have e3 : c * a + c * b - c * d = c * (a + b - d) := by ring
  have e4 : c * b * (c * d) = c ^ 2 * (b * d) := by ring
  have e5 : c * (a + b - d) / (c * a * (c * b) * (c * d)) =
      (c⁻¹) ^ 2 * ((a + b - d) / (a * b * d)) := by
    field_simp
  have l1 : c * b ≤ 0 ↔ b ≤ 0 := by
    constructor <;> intro h <;> nlinarith
  have l2 : c * (a + b - d) ≤ 0 ↔ a + b - d ≤ 0 := by
    constructor <;> intro h <;> nlinarith
  simp only [e1, e2, e3, e4, e5, l1, l2, ramp_scale hc, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hc.le, Real.sqrt_sq (inv_nonneg.mpr hc.le)]
  split_ifs <;> field_simp

theorem kr_scale {c : ℝ} (hc : 0 < c) (r x y z : ℝ) :
    kr (c * r) (c * x) (c * y) (c * z) = kr r x y z := by
  unfold kr kernel
  simp only [← mul_min_of_nonneg _ _ hc.le, ← mul_max_of_nonneg _ _ hc.le]
  exact sorted_scale hc r _ _ _

theorem gamma_add_beta (ρ : ℝ) : gamma ρ + beta ρ = (2 - ρ) * beta ρ := by
  unfold gamma; ring

theorem beta_pos {ρ : ℝ} (hρ : Adm ρ) : 0 < beta ρ := by
  have : 0 < 2 * ρ - 1 := by linarith [hρ.1]
  unfold beta; positivity

theorem beta_mul {ρ : ℝ} (hρ : Adm ρ) : beta ρ * (2 * ρ - 1) = 1 := by
  have : 2 * ρ - 1 ≠ 0 := by linarith [hρ.1]
  unfold beta; field_simp

theorem two_gamma {ρ : ℝ} (hρ : Adm ρ) : 2 * gamma ρ - beta ρ = -1 := by
  have := beta_mul hρ; unfold gamma; linarith

theorem W_ss (ρ : ℝ) (Φ : Measure ℝ) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    W (selfSimilar ρ Φ t) r = t ^ (gamma ρ + beta ρ) * W Φ (t ^ (-beta ρ) * r) := by
  set c := t ^ beta ρ with hcdef
  have hc : 0 < c := Real.rpow_pos_of_pos ht _
  have hinv : t ^ (-beta ρ) = c⁻¹ := Real.rpow_neg ht.le _
  rw [Real.rpow_add ht, ← hcdef, hinv, selfSimilar, ← hcdef, W, W, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_assoc, ← integral_const_mul c]
  congr 1
  have := integral_map_equiv (μ := Φ) (MeasurableEquiv.mulLeft₀ c hc.ne')
    (fun x => max (r - x) 0)
  refine this.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  change max (r - c * x) 0 = c * max (c⁻¹ * r - x) 0
  rw [← ramp_scale hc, mul_inv_cancel_left₀ hc.ne']

theorem cube_smul (k : ENNReal) (g : Measure ℝ) [SFinite g] : cube (k • g) = k ^ 3 • cube g := by
  unfold cube
  have : (k • g).prod (k • g) = (k * k) • g.prod g := by
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  rw [this, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, pow_three]

theorem cube_map (e : ℝ ≃ᵐ ℝ) (g : Measure ℝ) [SFinite g] :
    cube (g.map e) = (cube g).map (e.prodCongr (e.prodCongr e)) := by
  unfold cube
  rw [Measure.map_prod_map _ _ e.measurable e.measurable,
    Measure.map_prod_map _ _ e.measurable (e.measurable.prodMap e.measurable)]
  rfl

theorem D_ss (ρ : ℝ) {Φ : Measure ℝ} (hΦ : IsRadon Φ) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    D (selfSimilar ρ Φ t) r = t ^ (3 * gamma ρ) * D Φ (t ^ (-beta ρ) * r) := by
  have := sigmaFinite hΦ
  set c := t ^ beta ρ with hcdef
  have hc : 0 < c := Real.rpow_pos_of_pos ht _
  have hinv : t ^ (-beta ρ) = c⁻¹ := Real.rpow_neg ht.le _
  set e := MeasurableEquiv.mulLeft₀ c hc.ne'
  have hmap : Φ.map (fun x => c * x) = Φ.map e := rfl
  rw [hinv, selfSimilar, ← hcdef, hmap, D, D, cube_smul, cube_map,
    integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, mul_comm (gamma ρ)]
  norm_num only [Nat.cast_ofNat]
  congr 1
  refine (integral_map_equiv (e.prodCongr (e.prodCongr e)) _).trans
    (integral_congr_ae (Eventually.of_forall fun p => ?_))
  change kr r (c * p.1) (c * p.2.1) (c * p.2.2) = kr (c⁻¹ * r) p.1 p.2.1 p.2.2
  rw [← kr_scale hc (c⁻¹ * r), mul_inv_cancel_left₀ hc.ne']

theorem radon_ss (ρ : ℝ) {Φ : Measure ℝ} (hΦ : IsRadon Φ) {t : ℝ} (ht : 0 < t) :
    IsRadon (selfSimilar ρ Φ t) := by
  have hc : 0 < t ^ beta ρ := Real.rpow_pos_of_pos ht _
  have hm : Measurable fun x => t ^ beta ρ * x := measurable_const_mul _
  refine ⟨?_, fun R => ?_⟩
  · rw [selfSimilar, smul_apply, Measure.map_apply hm measurableSet_Iio, smul_eq_mul]
    have : (fun x => t ^ beta ρ * x) ⁻¹' Iio 0 ⊆ Iio 0 := fun x hx => by
      simp only [mem_preimage, mem_Iio] at hx ⊢
      by_contra h; exact absurd hx (not_lt.mpr (mul_nonneg hc.le (not_lt.mp h)))
    rw [measure_mono_null this hΦ.1, mul_zero]
  · rw [selfSimilar, smul_apply, Measure.map_apply hm measurableSet_Iic, smul_eq_mul]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_sub hΦ (R := R / t ^ beta ρ) ?_)
    intro x hx
    exact (le_div_iff₀' hc).mpr hx

/-- `(t^β)^(2-ρ) = t^(γ+β)`. -/
theorem scale_pow (ρ : ℝ) {t : ℝ} (ht : 0 < t) :
    (t ^ (-beta ρ)) ^ (2 - ρ) * t ^ (gamma ρ + beta ρ) = 1 := by
  rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht, gamma_add_beta]
  rw [show -beta ρ * (2 - ρ) + (2 - ρ) * beta ρ = 0 by ring, Real.rpow_zero]

theorem inX_ss {ρ : ℝ} {Φ : Measure ℝ} (hΦ : InX ρ Φ) {t : ℝ} (ht : 0 < t) :
    InX ρ (selfSimilar ρ Φ t) := by
  obtain ⟨hR, A, hA⟩ := hΦ
  refine ⟨radon_ss ρ hR ht, ?_⟩
  set d := t ^ (-beta ρ) with hd
  have hd0 : 0 < d := Real.rpow_pos_of_pos ht _
  have hA0 := normLE_nonneg hA
  -- bound `W Φ q ≤ B q^(2-ρ)` for `q ≥ d`
  set m := max 1 (1 / d) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hmd : 1 ≤ m * d := (div_le_iff₀ hd0).mp (le_max_right _ _)
  have key : ∀ q, d ≤ q → W Φ q ≤ A * m ^ (2 - ρ) * q ^ (2 - ρ) := by
    intro q hq
    have hq0 : 0 < q := hd0.trans_le hq
    have h1 : 1 ≤ m * q := hmd.trans (mul_le_mul_of_nonneg_left hq (by linarith))
    calc W Φ q ≤ W Φ (m * q) := W_mono hR (by nlinarith)
      _ ≤ A * (m * q) ^ (2 - ρ) := hA _ h1
      _ = _ := by rw [Real.mul_rpow (by linarith) hq0.le]; ring
  refine ⟨A * m ^ (2 - ρ), fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  rw [W_ss ρ Φ ht, ← hd]
  have hs := scale_pow ρ ht
  rw [← hd] at hs
  calc t ^ (gamma ρ + beta ρ) * W Φ (d * r)
      ≤ t ^ (gamma ρ + beta ρ) * (A * m ^ (2 - ρ) * (d * r) ^ (2 - ρ)) := by
        gcongr; exact key _ (by nlinarith)
    _ = A * m ^ (2 - ρ) * r ^ (2 - ρ) * (d ^ (2 - ρ) * t ^ (gamma ρ + beta ρ)) := by
        rw [Real.mul_rpow hd0.le hr0.le]; ring
    _ = _ := by rw [hs, mul_one]

theorem ssC : SSC := fun ρ _ Φ hΦ t ht =>
  ⟨inX_ss hΦ ht, fun r _ => ⟨W_ss ρ Φ ht r, D_ss ρ hΦ.1 ht r⟩⟩

end WaveKinetic.Laws
end

section
/-! ## Abstract weighted shell budget (Lemma 4.1), proved by doubling intervals instead of
integration by parts. Only monotonicity of `F` is used. -/

namespace WaveKinetic.Laws

open Set MeasureTheory Finset

/-- Doubling argument: if a quantity `X` consumes the budget `B ≤ S * F` at rate `X² / S`,
and `F` is nondecreasing, then `X` drops below `F / 2` somewhere in `[0, τ]`. -/
theorem exists_le_half {τ S : ℝ} {F B X : ℝ → ℝ} (hτ : 0 ≤ τ) (hS : 0 < S) (hF0 : 0 < F 0)
    (hF : MonotoneOn F (Icc 0 τ))
    (hB : ∀ a b, 0 ≤ a → a ≤ b → b ≤ τ → B b - B a ≤ S * F b)
    (hX : ∀ a b c, 0 ≤ a → a ≤ b → b ≤ τ → 0 ≤ c → (∀ s ∈ Icc a b, c ≤ X s) →
      c ^ 2 * (b - a) ≤ S * (B b - B a))
    (hbig : 16 * S ^ 2 < F 0 * τ) : ∃ s ∈ Icc 0 τ, X s ≤ F s / 2 := by
  by_contra hcon
  push Not at hcon
  have hpos : ∀ a ∈ Icc 0 τ, 0 < F a := fun a ha => hF0.trans_le (hF ⟨le_rfl, hτ⟩ ha ha.1)
  have step : ∀ a b, 0 ≤ a → a ≤ b → b ≤ τ → F b ≤ 2 * F a → (b - a) * F a ≤ 8 * S ^ 2 := by
    intro a b ha hab hb h2
    have hFa := hpos a ⟨ha, hab.trans hb⟩
    have h1 := hX a b (F a / 2) ha hab hb (by positivity) fun s hs => by
      have := hcon s ⟨ha.trans hs.1, hs.2.trans hb⟩
      have := hF ⟨ha, hab.trans hb⟩ ⟨ha.trans hs.1, hs.2.trans hb⟩ hs.1
      linarith
    have h3 : (F a / 2) ^ 2 * (b - a) ≤ S * (S * (2 * F a)) :=
      h1.trans (mul_le_mul_of_nonneg_left ((hB a b ha hab hb).trans
        (mul_le_mul_of_nonneg_left h2 hS.le)) hS.le)
    refine le_of_mul_le_mul_left ?_ hFa
    nlinarith
  have key : ∀ n : ℕ, ∀ a ∈ Icc 0 τ, F τ ≤ 2 ^ n * F a → (τ - a) * F a ≤ 16 * S ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro a ha h
      have := hpos a ha
      have := step a τ ha.1 ha.2 le_rfl (by simp at h; linarith)
      nlinarith
    | succ n ih =>
      intro a ha h
      have hFa := hpos a ha
      by_contra hlt
      push Not at hlt
      set L := 8 * S ^ 2 / F a with hL
      have hLpos : 0 < L := by positivity
      have hLe : L * F a = 8 * S ^ 2 := div_mul_cancel₀ _ hFa.ne'
      have hlen : 2 * L < τ - a := by
        refine lt_of_mul_lt_mul_right ?_ hFa.le
        nlinarith
      have hs : τ - L ∈ Icc 0 τ := ⟨by linarith [ha.1], by linarith⟩
      have hFs : 2 * F a < F (τ - L) := by
        by_contra hle
        have := step a (τ - L) ha.1 (by linarith) hs.2 (not_lt.mp hle)
        nlinarith
      have := ih (τ - L) hs (by
        rw [pow_succ] at h
        nlinarith [pow_pos (two_pos : (0:ℝ) < 2) n])
      nlinarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (F τ / F 0) (one_lt_two : (1:ℝ) < 2)
  have := key n 0 ⟨le_rfl, hτ⟩ ((div_lt_iff₀ hF0).mp hn).le
  linarith

/-- Weighted Cauchy–Schwarz for finite sums. -/
theorem sq_sum_le {ι : Type*} (I : Finset ι) (w m : ι → ℝ) (hw : ∀ i ∈ I, 0 < w i) :
    (∑ i ∈ I, m i) ^ 2 ≤ (∑ i ∈ I, w i) * ∑ i ∈ I, m i ^ 2 / w i :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul I (fun i hi => (hw i hi).le)
    (fun i hi => div_nonneg (sq_nonneg _) (hw i hi).le)
    (fun i hi => by rw [mul_div_cancel₀ _ (hw i hi).ne'])

/-- Multi-shell version: shell `i` spends budget `f i ≤ F` according to
`∫ m_i² ≤ w_i² Δ f_i`. -/
theorem exists_sum_le_half {ι : Type*} (I : Finset ι) (hI : I.Nonempty) {τ : ℝ} {F : ℝ → ℝ}
    (w : ι → ℝ) (f m : ι → ℝ → ℝ) (hw : ∀ i ∈ I, 0 < w i) (hτ : 0 ≤ τ) (hF0 : 0 < F 0)
    (hF : MonotoneOn F (Icc 0 τ))
    (hf : ∀ i ∈ I, ∀ a b, 0 ≤ a → a ≤ b → b ≤ τ → f i b - f i a ≤ F b)
    (hint : ∀ i ∈ I, IntegrableOn (fun s => m i s ^ 2) (Icc 0 τ))
    (hbud : ∀ i ∈ I, ∀ a b, 0 ≤ a → a ≤ b → b ≤ τ →
      ∫ s in Icc a b, m i s ^ 2 ≤ w i ^ 2 * (f i b - f i a))
    (hbig : 16 * (∑ i ∈ I, w i) ^ 2 < F 0 * τ) :
    ∃ s ∈ Icc 0 τ, ∑ i ∈ I, m i s ≤ F s / 2 := by
  refine exists_le_half (B := fun s => ∑ i ∈ I, w i * f i s) hτ (sum_pos hw hI) hF0 hF ?_ ?_ hbig
  · intro a b ha hab hb
    rw [← sum_sub_distrib, sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hf i hi a b ha hab hb) (hw i hi).le
  · intro a b c ha hab hb hc hX
    have hsub : Icc a b ⊆ Icc 0 τ := Icc_subset_Icc ha hb
    have hi' : ∀ i ∈ I, IntegrableOn (fun s => m i s ^ 2 / w i) (Icc a b) :=
      fun i hi => ((hint i hi).mono_set hsub).div_const _
    have hsum : IntegrableOn (fun s => ∑ i ∈ I, m i s ^ 2 / w i) (Icc a b) :=
      integrable_finsetSum I hi'
    have h1 : c ^ 2 * (b - a) ≤ ∫ s in Icc a b, (∑ i ∈ I, w i) * ∑ i ∈ I, m i s ^ 2 / w i := by
      have := setIntegral_mono_on (μ := volume) (f := fun _ => c ^ 2)
        (integrableOn_const (by simp)) (hsum.const_mul _) measurableSet_Icc
        fun s hs => (pow_le_pow_left₀ hc (hX s hs) 2).trans (sq_sum_le I w _ hw)
      simpa [hab, mul_comm] using this
    rw [integral_const_mul, integral_finsetSum I hi'] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sum_pos hw hI).le)
    rw [← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [integral_div, ← mul_sub, div_le_iff₀ (hw i hi)]
    have := hbud i hi a b ha hab hb
    nlinarith

/-- Geometric sums over shells `r₀ q ^ j`, `j < n`. -/
theorem geom_rpow_sum_le {r₀ q α : ℝ} (hr : 0 < r₀) (hq : 1 < q) (n : ℕ) :
    (∑ j ∈ range n, (r₀ * q ^ j) ^ α) * (q ^ α - 1) ≤ (r₀ * q ^ n) ^ α := by
  have hq0 : 0 < q := by linarith
  induction n with
  | zero => simp only [range_zero, sum_empty, zero_mul]; positivity
  | succ n ih =>
    rw [sum_range_succ, add_mul, pow_succ, ← mul_assoc, Real.mul_rpow (by positivity) hq0.le]
    nlinarith

/-- The number of shells needed to cover `[r₀, R)`. -/
theorem exists_shell_count {r₀ q R : ℝ} (hr : 0 < r₀) (hq : 1 < q) (hR : r₀ < R) :
    ∃ n : ℕ, 0 < n ∧ R ≤ r₀ * q ^ n ∧ ∀ j < n, r₀ * q ^ j < R := by
  classical
  have hex : ∃ n : ℕ, R ≤ r₀ * q ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / r₀) hq
    exact ⟨n, ((div_lt_iff₀' hr).mp hn).le⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun j hj => not_le.mp (Nat.find_min hex hj)⟩
  refine Nat.pos_of_ne_zero fun h => ?_
  have := Nat.find_spec hex
  rw [h] at this
  simp at this
  linarith

/-- Sum of `r ^ α` over the shells below `R` is `O(R ^ α)`. -/
theorem shell_sum_le {r₀ q α R : ℝ} (hr : 0 < r₀) (hq : 1 < q) (hα : 0 < α) {n : ℕ}
    (hn : 0 < n) (hlt : ∀ j < n, r₀ * q ^ j < R) :
    ∑ j ∈ range n, (r₀ * q ^ j) ^ α ≤ q ^ α / (q ^ α - 1) * R ^ α := by
  have hq0 : 0 < q := by linarith
  have hqa : 1 < q ^ α := Real.one_lt_rpow hq hα
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := geom_rpow_sum_le (α := α) hr hq (k + 1)
  have hk : 0 < r₀ * q ^ k := by positivity
  rw [pow_succ, ← mul_assoc, Real.mul_rpow hk.le hq0.le] at h
  have h2 : (r₀ * q ^ k) ^ α ≤ R ^ α := Real.rpow_le_rpow hk.le (hlt k k.lt_succ_self).le hα.le
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  have : 0 < q ^ α := by linarith
  nlinarith

end WaveKinetic.Laws
end

section
/-! ## Abstract form of Theorem 1.3 (i), (ii). -/

namespace WaveKinetic.Laws

open Set MeasureTheory Finset

/-- Left endpoint of the `j`-th shell. -/
noncomputable def shl (j : ℕ) : ℝ := 4 * (5 / 4) ^ j

theorem four_le_shl (j : ℕ) : 4 ≤ shl j := by
  unfold shl
  have : (1 : ℝ) ≤ (5 / 4) ^ j := one_le_pow₀ (by norm_num)
  linarith

/-- What Theorem 1.3 needs from a solution on `[0, t]`. `m s r = g_s([r, 5r/4))`. -/
structure Evol (ρ A κ C₁ C₂ t : ℝ) (W N m : ℝ → ℝ → ℝ) : Prop where
  lower : ∀ r, 1 ≤ r → κ * A * r ^ (2 - ρ) ≤ W 0 r
  upper : ∀ r, 1 ≤ r → W 0 r ≤ A * r ^ (2 - ρ)
  mono : ∀ s u r, 0 ≤ s → s ≤ u → u ≤ t → 0 < r → W s r ≤ W u r
  nonneg : ∀ r, 0 < r → 0 ≤ W 0 r
  Pmono : ∀ s r q, 0 ≤ s → s ≤ t → 0 < r → r ≤ q → W s r / r ≤ W s q / q
  PN : ∀ r, 0 < r → W t r / r ≤ N t r
  drift : ∀ r, max 1 ((C₁ * A ^ 2 * t) ^ (1 / (2 * ρ - 1))) ≤ r →
    W t r - W 0 r ≤ C₁ * A ^ 3 * t * r ^ (3 - 3 * ρ)
  mass : ∀ r, 0 < r → N t r ≤ C₂ * A * (max (max r 1) ((A ^ 2 * t) ^ (1 / (2 * ρ - 1)))) ^ (1 - ρ)
  integ : ∀ r, 4 ≤ r → IntegrableOn (fun s => m s r ^ 2) (Icc 0 t)
  budget : ∀ r a b, 4 ≤ r → 0 ≤ a → a ≤ b → b ≤ t →
    2 / 5 * (W 0 (r / 4) / (r / 4)) * ∫ s in Icc a b, m s r ^ 2 ≤ W b r - W a r
  cover : ∀ s R (n : ℕ), 0 ≤ s → s ≤ t → 8 ≤ R → R ≤ shl n →
    W s R / R ≤ 2 * (W s 8 / 8) + ∑ j ∈ range n, m s (shl j)

theorem div_rpow {r e : ℝ} (hr : 0 < r) : r ^ (2 - e) / r = r ^ (1 - e) := by
  rw [← Real.rpow_sub_one hr.ne']; congr 1; ring

theorem mul_rpow' {r e : ℝ} (hr : 0 < r) : r * r ^ (1 - e) = r ^ (2 - e) := by
  rw [← div_rpow hr, mul_div_cancel₀ _ hr.ne']

/-- A small positive number whose `e`-th power is below `ε`. -/
theorem exists_small {e ε : ℝ} (he : 0 < e) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ^ e ≤ ε := by
  refine ⟨min 1 (ε ^ (1 / e)), by positivity, min_le_left _ _, ?_⟩
  calc min 1 (ε ^ (1 / e)) ^ e ≤ (ε ^ (1 / e)) ^ e :=
        Real.rpow_le_rpow (by positivity) (min_le_right _ _) he.le
    _ = ε := by rw [← Real.rpow_mul hε.le, one_div_mul_cancel he.ne', Real.rpow_one]

/-- A number `≥ 1` whose `e`-th power exceeds `B`. -/
theorem exists_large {e : ℝ} (he : 0 < e) (B : ℝ) : ∃ η : ℝ, 1 ≤ η ∧ B < η ^ e := by
  have hB : 0 < max B 0 + 1 := by positivity
  refine ⟨max 1 ((max B 0 + 1) ^ (1 / e)), le_max_left _ _, ?_⟩
  calc B < max B 0 + 1 := by linarith [le_max_left B 0]
    _ = ((max B 0 + 1) ^ (1 / e)) ^ e := by
        rw [← Real.rpow_mul hB.le, one_div_mul_cancel he.ne', Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (le_max_right _ _) he.le

theorem quarter_rpow {ρ r : ℝ} (hρ : 0 ≤ ρ) (hr : 0 < r) : r ^ (1 - ρ) / 4 ≤ (r / 4) ^ (1 - ρ) := by
  rw [Real.div_rpow hr.le (by norm_num)]
  gcongr
  calc (4 : ℝ) ^ (1 - ρ) ≤ 4 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 4 := Real.rpow_one _

/-- Geometric constant. -/
noncomputable def geoC (ρ : ℝ) : ℝ := (5 / 4 : ℝ) ^ (ρ / 2) / ((5 / 4 : ℝ) ^ (ρ / 2) - 1)

theorem geoC_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < geoC ρ := by
  have : 1 < (5 / 4 : ℝ) ^ (ρ / 2) := Real.one_lt_rpow (by norm_num) (by positivity)
  unfold geoC
  exact div_pos (by linarith) (by linarith)

theorem sq_rpow_half {r ρ : ℝ} (hr : 0 < r) : (r ^ (ρ / 2)) ^ 2 = r ^ ρ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; congr 1; push_cast; ring

/-- Lemma 4.1 in selection form. -/
theorem concentration {ρ A κ C₁ C₂ t : ℝ} {W N m : ℝ → ℝ → ℝ} (hρ : 1 / 2 < ρ) (hA : 0 < A)
    (hκ : 0 < κ) (ht : 0 < t) (h : Evol ρ A κ C₁ C₂ t W N m) {R : ℝ} (hR : 8 ≤ R)
    (hbig : 320 * geoC ρ ^ 2 * R ^ (2 * ρ - 1) < κ ^ 2 * (A ^ 2 * t)) :
    κ * A * R ^ (1 - ρ) / 4 ≤ W t 8 / 8 := by
  have hR0 : 0 < R := by linarith
  obtain ⟨n, hn, hcov, hlt⟩ := exists_shell_count (r₀ := 4) (q := 5 / 4) (R := R)
    (by norm_num) (by norm_num) (by linarith)
  set cw := Real.sqrt (10 / (κ * A)) with hcw
  have hcw0 : 0 < cw := by positivity
  have hcw2 : cw ^ 2 = 10 / (κ * A) := Real.sq_sqrt (by positivity)
  have hs0 : ∀ j, 0 < shl j := fun j => by linarith [four_le_shl j]
  have hF0 : κ * A * R ^ (1 - ρ) ≤ W 0 R / R := by
    rw [le_div_iff₀ hR0, mul_assoc, mul_comm (R ^ _), mul_rpow' hR0]
    exact h.lower R (by linarith)
  have hF00 : 0 < W 0 R / R := lt_of_lt_of_le (by positivity) hF0
  have hτ : 0 ≤ t / 2 := by positivity
  have hτt : t / 2 ≤ t := by linarith
  obtain ⟨s, hs, hX⟩ := exists_sum_le_half (range n) (nonempty_range_iff.mpr hn.ne')
    (τ := t / 2) (F := fun s => W s R / R) (fun j => cw * shl j ^ (ρ / 2))
    (fun j s => W s (shl j) / shl j) (fun j s => m s (shl j))
    (fun j _ => by have := hs0 j; positivity) hτ hF00
    (fun a ha b hb hab => by
      exact div_le_div_of_nonneg_right (h.mono a b R ha.1 hab (hb.2.trans hτt) hR0) hR0.le)
    (fun j hj a b ha hab hb => by
      have := hs0 j
      have h1 : 0 ≤ W a (shl j) / shl j :=
        div_nonneg ((h.nonneg _ this).trans (h.mono 0 a _ le_rfl ha (by linarith) this)) this.le
      have h2 := h.Pmono b (shl j) R (by linarith) (by linarith) this (hlt j (mem_range.mp hj)).le
      linarith)
    (fun j _ => (h.integ _ (four_le_shl j)).mono_set (Icc_subset_Icc le_rfl hτt))
    (fun j _ a b ha hab hb => by
      have hr := hs0 j
      have h4 := four_le_shl j
      set r := shl j
      have hb' := h.budget r a b h4 ha hab (hb.trans hτt)
      set I := ∫ s in Icc a b, m s r ^ 2
      have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
      have hq : 0 < r / 4 := by positivity
      have hP : κ * A * (r ^ (1 - ρ) / 4) ≤ W 0 (r / 4) / (r / 4) := by
        rw [le_div_iff₀ hq, mul_assoc, mul_comm _ (r / 4)]
        refine le_trans ?_ (h.lower _ (by linarith))
        rw [← mul_rpow' hq]
        have := quarter_rpow (ρ := ρ) (by linarith) hr
        calc κ * A * (r / 4 * (r ^ (1 - ρ) / 4)) ≤ κ * A * (r / 4 * (r / 4) ^ (1 - ρ)) := by gcongr
          _ = _ := rfl
      have h5 : 2 / 5 * (κ * A * (r ^ (1 - ρ) / 4)) * I ≤ W b r - W a r :=
        le_trans (by gcongr) hb'
      have hprod : r ^ ρ * r ^ (1 - ρ) = r := by
        rw [← Real.rpow_add hr]; simp
      rw [mul_pow, hcw2, sq_rpow_half hr, ← sub_div, mul_div_assoc', le_div_iff₀ hr]
      calc I * r = 10 / (κ * A) * r ^ ρ * (2 / 5 * (κ * A * (r ^ (1 - ρ) / 4)) * I) := by
            conv_lhs => rw [← hprod]
            field_simp
            ring
        _ ≤ _ := by gcongr)
    (by
      rw [← mul_sum]
      have hG := shell_sum_le (r₀ := 4) (q := 5 / 4) (α := ρ / 2) (R := R)
        (by norm_num) (by norm_num) (by positivity) hn hlt
      change ∑ j ∈ range n, shl j ^ (ρ / 2) ≤ geoC ρ * R ^ (ρ / 2) at hG
      have hG0 := geoC_pos (ρ := ρ) (by linarith)
      have hsum0 : 0 ≤ ∑ j ∈ range n, shl j ^ (ρ / 2) :=
        sum_nonneg fun j _ => (Real.rpow_pos_of_pos (hs0 j) _).le
      have hsplit : R ^ ρ = R ^ (2 * ρ - 1) * R ^ (1 - ρ) := by
        rw [← Real.rpow_add hR0]; congr 1; ring
      calc 16 * (cw * ∑ j ∈ range n, shl j ^ (ρ / 2)) ^ 2
          ≤ 16 * (cw * (geoC ρ * R ^ (ρ / 2))) ^ 2 := by gcongr
        _ = 160 * geoC ρ ^ 2 * R ^ ρ / (κ * A) := by
          rw [mul_pow, mul_pow, hcw2, sq_rpow_half hR0]; ring
        _ < κ * A * R ^ (1 - ρ) * (t / 2) := by
          rw [div_lt_iff₀ (by positivity), hsplit]
          have : 0 < R ^ (1 - ρ) := by positivity
          have := mul_lt_mul_of_pos_right hbig this
          linarith
        _ ≤ _ := by gcongr)
  have hst : s ≤ t := hs.2.trans hτt
  have h1 := h.cover s R n hs.1 hst hR hcov
  have h2 : W 0 R / R ≤ W s R / R :=
    div_le_div_of_nonneg_right (h.mono 0 s R le_rfl hs.1 hst hR0) hR0.le
  have h3 : W s 8 / 8 ≤ W t 8 / 8 :=
    div_le_div_of_nonneg_right (h.mono s t 8 hs.1 hst le_rfl (by norm_num)) (by norm_num)
  linarith

/-- The set whose supremum is the front. -/
def frontSet (W : ℝ → ℝ → ℝ) (t : ℝ) : Set ℝ := {r | 1 ≤ r ∧ 2 * W 0 r ≤ W t r} ∪ {1}

/-- Theorem 1.3 (i), (ii) in abstract form. -/
theorem scaling_laws {ρ κ C₁ C₂ : ℝ} (hρ : 1 / 2 < ρ) (hρ1 : ρ < 1) (hκ : 0 < κ)
    (hC₁ : 0 ≤ C₁) :
    ∃ c C L : ℝ, 0 < c ∧ 0 < C ∧ 0 < L ∧ ∀ (A t : ℝ) (W N m : ℝ → ℝ → ℝ), 0 < A → 0 < t →
      Evol ρ A κ C₁ C₂ t W N m →
      L ≤ (A ^ 2 * t) ^ (1 / (2 * ρ - 1)) →
      c * A * ((A ^ 2 * t) ^ (1 / (2 * ρ - 1))) ^ (1 - ρ) ≤ W t 8 / 8 ∧
      W t 8 / 8 ≤ N t 8 ∧
      N t 8 ≤ C * A * ((A ^ 2 * t) ^ (1 / (2 * ρ - 1))) ^ (1 - ρ) ∧
      BddAbove (frontSet W t) ∧
      c * (A ^ 2 * t) ^ (1 / (2 * ρ - 1)) ≤ sSup (frontSet W t) ∧
      sSup (frontSet W t) ≤ C * (A ^ 2 * t) ^ (1 / (2 * ρ - 1)) := by
  have he : 0 < 2 * ρ - 1 := by linarith
  have he' : 0 < 1 - ρ := by linarith
  have hG0 := geoC_pos (ρ := ρ) (by linarith)
  obtain ⟨η, hη, hη1, hηe⟩ := exists_small he (ε := κ ^ 2 / (640 * geoC ρ ^ 2)) (by positivity)
  set c₀ := κ * η ^ (1 - ρ) / 4 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  obtain ⟨c₁, hc₁, hc₁1, hc₁e⟩ := exists_small he' (ε := c₀ / 2) (by positivity)
  obtain ⟨c₂, hc₂, hc₂e⟩ := exists_large he (C₁ / κ + C₁)
  have hC₁κ : 0 ≤ C₁ / κ := by positivity
  set c := min c₀ c₁
  set C := max c₂ C₂
  have hC1 : 1 ≤ C := hc₂.trans (le_max_left _ _)
  refine ⟨c, C, max (8 / η) (8 / c₁), lt_min hc₀0 hc₁, by linarith,
    lt_max_of_lt_left (by positivity), ?_⟩
  intro A t W N m hA ht h hL
  have hAt : 0 < A ^ 2 * t := by positivity
  have hΛe := rpow_beta_cancel hρ hAt.le
  set Λ := (A ^ 2 * t) ^ (1 / (2 * ρ - 1)) with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hR : 8 ≤ η * Λ := by
    have := (div_le_iff₀ hη).mp ((le_max_left _ _).trans hL); linarith
  have hr1 : 8 ≤ c₁ * Λ := by
    have := (div_le_iff₀ hc₁).mp ((le_max_right _ _).trans hL); linarith
  have hΛ8 : 8 ≤ Λ := by nlinarith
  have hlow : c₀ * A * Λ ^ (1 - ρ) ≤ W t 8 / 8 := by
    have := concentration hρ hA hκ ht h hR (by
      rw [Real.mul_rpow hη.le hΛ0.le, hΛe]
      rw [le_div_iff₀ (by positivity)] at hηe
      have : 320 * geoC ρ ^ 2 * η ^ (2 * ρ - 1) < κ ^ 2 := by nlinarith [pow_pos hκ 2]
      have := mul_lt_mul_of_pos_right this hAt
      linarith)
    rw [Real.mul_rpow hη.le hΛ0.le] at this
    rw [hc₀]; linarith
  have hΛp : 0 < A * Λ ^ (1 - ρ) := by positivity
  -- upper bound on the front
  have hc₂0 : 0 < c₂ := by linarith
  have hup : ∀ r ∈ frontSet W t, r ≤ c₂ * Λ := by
    rintro r (⟨hr, hW⟩ | hr)
    · by_contra hgt
      push Not at hgt
      have hr0 : 0 < r := by linarith
      have hre : c₂ ^ (2 * ρ - 1) * (A ^ 2 * t) ≤ r ^ (2 * ρ - 1) := by
        rw [← hΛe, ← Real.mul_rpow hc₂0.le hΛ0.le]
        exact Real.rpow_le_rpow (by positivity) hgt.le he.le
      have hQ : (C₁ * A ^ 2 * t) ^ (1 / (2 * ρ - 1)) ≤ r := by
        have h1 : C₁ * A ^ 2 * t ≤ r ^ (2 * ρ - 1) := by
          have : C₁ * (A ^ 2 * t) ≤ c₂ ^ (2 * ρ - 1) * (A ^ 2 * t) := by gcongr; linarith
          linarith
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 1 / (2 * ρ - 1))
        rwa [← Real.rpow_mul hr0.le, mul_one_div_cancel he.ne', Real.rpow_one] at h2
      have hd := h.drift r (max_le hr hQ)
      have hlt : C₁ * (A ^ 2 * t) < κ * r ^ (2 * ρ - 1) := by
        have : C₁ < κ * c₂ ^ (2 * ρ - 1) := by
          have : C₁ / κ < c₂ ^ (2 * ρ - 1) := by linarith
          rwa [div_lt_iff₀' hκ] at this
        have := mul_lt_mul_of_pos_right this hAt
        have := mul_le_mul_of_nonneg_left hre hκ.le
        linarith
      have h3 := mul_lt_mul_of_pos_right hlt (by positivity : 0 < A * r ^ (3 - 3 * ρ))
      have h4 : κ * r ^ (2 * ρ - 1) * (A * r ^ (3 - 3 * ρ)) = κ * A * r ^ (2 - ρ) := by
        rw [← rpow_tail_mul (ρ := ρ) hr0]; ring
      have := h.lower r hr
      linarith
    · rw [mem_singleton_iff.mp hr]; nlinarith
  have hbdd : BddAbove (frontSet W t) := ⟨_, hup⟩
  -- lower bound on the front
  have hmem : c₁ * Λ ∈ frontSet W t := by
    left
    refine ⟨by linarith, ?_⟩
    have hr0 : 0 < c₁ * Λ := by positivity
    have h1 := hlow.trans (h.Pmono t 8 (c₁ * Λ) ht.le le_rfl (by norm_num) hr1)
    rw [le_div_iff₀ hr0] at h1
    have h2 := h.upper (c₁ * Λ) (by linarith)
    have h3 : (c₁ * Λ) ^ (2 - ρ) ≤ c₀ / 2 * Λ ^ (1 - ρ) * (c₁ * Λ) := by
      rw [← mul_rpow' hr0, Real.mul_rpow hc₁.le hΛ0.le]
      have : 0 < Λ ^ (1 - ρ) := by positivity
      calc c₁ * Λ * (c₁ ^ (1 - ρ) * Λ ^ (1 - ρ)) ≤ c₁ * Λ * (c₀ / 2 * Λ ^ (1 - ρ)) := by gcongr
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_left h3 hA.le
    linarith
  refine ⟨?_, h.PN 8 (by norm_num), ?_, hbdd, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right (min_le_left c₀ c₁) hΛp.le
    change min c₀ c₁ * A * _ ≤ _
    linarith
  · have := h.mass 8 (by norm_num)
    rw [max_eq_right (max_le hΛ8 (by linarith))] at this
    have := mul_le_mul_of_nonneg_right (le_max_right c₂ C₂) hΛp.le
    change _ ≤ max c₂ C₂ * A * _
    linarith
  · exact (mul_le_mul_of_nonneg_right (min_le_right c₀ c₁) hΛ0.le).trans (le_csSup hbdd hmem)
  · exact (csSup_le ⟨_, hmem⟩ hup).trans
      (mul_le_mul_of_nonneg_right (le_max_left c₂ C₂) hΛ0.le)

end WaveKinetic.Laws
end

end
