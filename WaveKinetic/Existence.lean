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

public import WaveKinetic.Lattice

/-!
# Global existence

Approximate solutions with uniform bounds, compactness in ramp form, and passage to the limit.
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
/-! ## Uniform smallness of the contribution of large triples. -/

namespace WaveKinetic.Ramp

open MeasureTheory Set Filter Topology Real _root_.WaveKinetic.Frame
open scoped ENNReal

noncomputable section

/-- The restricted weight `√(r/x)` for `x ≥ T`. -/
def tw (r T x : ℝ) : ℝ := if T ≤ x then √(r / T) * theta T x else 0

theorem tw_nonneg (r T x : ℝ) : 0 ≤ tw r T x := by
  unfold tw; split_ifs
  · exact mul_nonneg (sqrt_nonneg _) (theta_nonneg _ _)
  · exact le_rfl

theorem tw_eq {r T x : ℝ} (hr : 0 < r) (hT : 0 < T) (h : T ≤ x) : tw r T x = √(r / x) := by
  rw [tw, ite_eq_left h, theta_of_ge h, ← sqrt_mul (by positivity)]
  congr 1; field_simp

theorem measurable_tw (r T : ℝ) : Measurable (tw r T) :=
  Measurable.ite (measurableSet_le measurable_const measurable_id)
    (measurable_const.mul (measurable_theta T)) measurable_const

/-- A separable majorant for large triples. -/
def tmaj (r T : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  theta r p.1 * (tw r T p.2.1 * tw r T p.2.2) + tw r T p.1 * (theta r p.2.1 * tw r T p.2.2) +
    tw r T p.1 * (tw r T p.2.1 * theta r p.2.2)

theorem tmaj_terms (r T x y z : ℝ) :
    0 ≤ theta r x * (tw r T y * tw r T z) ∧ 0 ≤ tw r T x * (theta r y * tw r T z) ∧
      0 ≤ tw r T x * (tw r T y * theta r z) := by
  have := theta_nonneg r x; have := theta_nonneg r y; have := theta_nonneg r z
  have := tw_nonneg r T x; have := tw_nonneg r T y; have := tw_nonneg r T z
  refine ⟨?_, ?_, ?_⟩ <;> positivity

theorem tmaj_nonneg (r T : ℝ) (p : ℝ × ℝ × ℝ) : 0 ≤ tmaj r T p := by
  obtain ⟨h1, h2, h3⟩ := tmaj_terms r T p.1 p.2.1 p.2.2
  unfold tmaj; linarith

theorem far_le_tmaj {r T a b c : ℝ} (hr : 0 < r) (hT : 0 < T) (hbc : b ≤ c) (hc : 2 * T ≤ c) :
    (if c < 2 * b then r / c * theta r a else 0) ≤ theta r a * (tw r T b * tw r T c) := by
  have := theta_nonneg r a; have := tw_nonneg r T b; have := tw_nonneg r T c
  split_ifs with hb
  · have hc0 : 0 < c := by linarith
    rw [tw_eq hr hT (by linarith), tw_eq hr hT (by linarith), mul_comm]
    gcongr
    calc r / c = √(r / c) * √(r / c) := (mul_self_sqrt (by positivity)).symm
      _ ≤ _ := by have : 0 < b := by linarith
                  gcongr
  · positivity

theorem tmaj_ge {r T x y z : ℝ} :
    theta r (lo3 x y z) * (tw r T (mid3 x y z) * tw r T (hi3 x y z)) ≤ tmaj r T (x, y, z) := by
  obtain ⟨h1, h2, h3⟩ := tmaj_terms r T x y z
  refine sort3_ind (P := fun a b c => theta r a * (tw r T b * tw r T c) ≤ tmaj r T (x, y, z))
    x y z ?_ ?_ ?_ ?_ ?_ ?_ <;> intro _ _ <;> simp only [tmaj] <;> linarith

theorem k_le_tmaj {r T x y z : ℝ} (hr : 0 < r) (hT : r ≤ T) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hc : 2 * T ≤ max (max x y) z) : k r x y z ≤ tmaj r T (x, y, z) := by
  rw [max_assoc, ← hi3_eq] at hc
  refine le_trans ?_ tmaj_ge
  revert hc
  exact sym_ind (P := fun a b c => 2 * T ≤ c → ks r a b c ≤ theta r a * (tw r T b * tw r T c))
    hx hy hz fun a b c ha hab hbc hc =>
      (ks_far hr ha hab hbc (by linarith)).trans (far_le_tmaj hr (hr.trans_le hT) hbc hc)

/-- Bound on `∫ tw r T dg`. -/
def btw (ρ A r T : ℝ) : ℝ := cθ ρ * A * √r * T ^ (1 / 2 - ρ)

theorem tw_bound {ρ A r T : ℝ} {g : Measure ℝ} (hρ : Adm ρ) (hg : IsRadon g) (h : NormLE ρ g A)
    (hr : 0 < r) (hT : 1 ≤ T) :
    Integrable (tw r T) g ∧ ∫ x, tw r T x ∂g ≤ btw ρ A r T := by
  have hA := normLE_nonneg h
  have hT0 : 0 < T := by linarith
  have hc := cθ_pos hρ
  have e : btw ρ A r T = √(r / T) * (cθ ρ * A * T ^ (1 - ρ)) := by
    rw [btw, sqrt_div hr.le, show (1 / 2 - ρ) = (1 - ρ) - 1 / 2 by ring, rpow_sub hT0,
      ← sqrt_eq_rpow]; ring
  refine bound_of_lintegral (measurable_tw r T) (Eventually.of_forall (tw_nonneg r T))
    (by rw [e]; positivity) ?_
  rw [e, ENNReal.ofReal_mul (sqrt_nonneg _)]
  calc ∫⁻ x, ENNReal.ofReal (tw r T x) ∂g
      ≤ ∫⁻ x, ENNReal.ofReal √(r / T) * ENNReal.ofReal (theta T x) ∂g := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul (sqrt_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        unfold tw; split_ifs
        · exact le_rfl
        · exact mul_nonneg (sqrt_nonneg _) (theta_nonneg _ _)
    _ ≤ _ := by
        rw [lintegral_const_mul _ (measurable_theta T).ennreal_ofReal]
        gcongr
        exact lintegral_theta_le hρ hg hA hT0 fun q hq => h q (hT.trans hq)

theorem theta_bound {ρ A S : ℝ} {g : Measure ℝ} (hρ : Adm ρ) (hg : IsRadon g)
    (h : NormLE ρ g A) (hS : 0 < S) :
    Integrable (theta S) g ∧ ∫ x, theta S x ∂g ≤ bθ ρ A S :=
  bound_of_lintegral (measurable_theta S) (Eventually.of_forall (theta_nonneg S))
    (bθ_nonneg hρ (normLE_nonneg h) hS) (lintegral_theta_le' hρ hg h hS)

theorem tmaj_bound {ρ A r T : ℝ} {g : Measure ℝ} (hρ : Adm ρ) (hg : IsRadon g)
    (h : NormLE ρ g A) (hr : 0 < r) (hT : 1 ≤ T) :
    Integrable (tmaj r T) (cube g) ∧ ∫ p, tmaj r T p ∂(cube g) ≤
      3 * bθ ρ A r * btw ρ A r T ^ 2 := by
  have := sfinite hg
  obtain ⟨i0, b0⟩ := theta_bound hρ hg h hr
  obtain ⟨i1, b1⟩ := tw_bound hρ hg h hr hT
  have j1 := integrable_cube i0 i1 i1
  have j2 := integrable_cube i1 i0 i1
  have j3 := integrable_cube i1 i1 i0
  refine ⟨(j1.fun_add j2).fun_add j3, ?_⟩
  unfold tmaj
  rw [integral_add (j1.fun_add j2) j3, integral_add j1 j2, integral_cube, integral_cube,
    integral_cube]
  have n0 : 0 ≤ ∫ x, theta r x ∂g := integral_nonneg (theta_nonneg r)
  have n1 : 0 ≤ ∫ x, tw r T x ∂g := integral_nonneg (tw_nonneg r T)
  have n2 := n0.trans b0
  calc _ = 3 * (∫ x, theta r x ∂g) * (∫ x, tw r T x ∂g) ^ 2 := by ring
    _ ≤ _ := by gcongr

theorem exists_tail_small {ρ : ℝ} (hρ : Adm ρ) (A : ℝ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ r ≤ T ∧ 3 * bθ ρ A r * btw ρ A r T ^ 2 ≤ ε := by
  have h1 : Tendsto (fun T : ℝ => T ^ (1 / 2 - ρ)) atTop (𝓝 0) := by
    have := tendsto_rpow_neg_atTop (y := ρ - 1 / 2) (by linarith [hρ.1])
    rwa [neg_sub] at this
  have h2 : Tendsto (fun T : ℝ => 3 * bθ ρ A r * btw ρ A r T ^ 2) atTop (𝓝 0) := by
    unfold btw
    simpa using (((h1.const_mul (cθ ρ * A * √r)).pow 2).const_mul (3 * bθ ρ A r))
  obtain ⟨T, hT1, hT2, hT3⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_ge_atTop r).and (h2.eventually (ge_mem_nhds hε)))).exists
  exact ⟨T, hT1, hT2, hT3⟩

/-- The set of triples with a large entry. -/
def far (S : ℝ) : Set (ℝ × ℝ × ℝ) := {p | S ≤ max (max p.1 p.2.1) p.2.2}

theorem measurableSet_far (S : ℝ) : MeasurableSet (far S) :=
  measurableSet_le measurable_const (by fun_prop)

theorem tail_le {ρ A r T : ℝ} {g : Measure ℝ} (hρ : Adm ρ) (hg : IsRadon g)
    (h : NormLE ρ g A) (hr : 0 < r) (hT : 1 ≤ T) (hrT : r ≤ T) :
    ∫ p in far (2 * T), kr3 r p ∂(cube g) ≤ 3 * bθ ρ A r * btw ρ A r T ^ 2 := by
  obtain ⟨hi, hb⟩ := tmaj_bound hρ hg h hr hT
  refine le_trans ?_ ((setIntegral_le_integral (s := far (2 * T)) hi
    (Eventually.of_forall (tmaj_nonneg r T))).trans hb)
  refine integral_mono_ae (D_le hρ hg h hr).1.integrableOn hi.integrableOn ?_
  filter_upwards [ae_restrict_of_ae (ae_cube hg), ae_restrict_mem (measurableSet_far _)]
    with p ⟨h1, h2, h3⟩ hp
  rw [kr3_eq r h1 h2 h3]
  exact k_le_tmaj hr hrT h1 h2 h3 hp

theorem tailC : TailC := by
  intro ρ hρ A r ε hr hε
  obtain ⟨T, hT, hrT, hε⟩ := exists_tail_small hρ A hr hε
  exact ⟨2 * T, fun g hg h => (tail_le hρ hg h hr hT hrT).trans hε⟩

end
end WaveKinetic.Ramp
end

section
/-! ## A family of approximate solutions with uniform bounds. -/

open MeasureTheory Set Filter Topology Finset

namespace WaveKinetic.Frame

noncomputable section

/-- Approximate solutions with bounds uniform in the index. -/
structure Approx (ρ : ℝ) (g₀ : Measure ℝ) (g gd : ℕ → ℝ → Measure ℝ) (d : ℕ → ℝ → ℝ → ℝ) :
    Prop where
  radon : ∀ j t, IsRadon (g j t) ∧ IsRadon (gd j t)
  bound : ∀ T : ℝ, 0 ≤ T → ∃ M : ℝ, ∀ j, ∀ t ∈ Icc 0 T, NormLE ρ (g j t) M
  gd_le : ∀ j t r, 0 ≤ t → W (gd j t) r ≤ W (g j t) r
  d_bd : ∀ j r t, 0 ≤ d j r t ∧ d j r t ≤ D (gd j t) r
  int : ∀ j r a b, IntervalIntegrable (d j r) volume a b
  meas : ∀ j r, Measurable (d j r)
  sub : ∀ j s t r, 0 ≤ s → s ≤ t → W (g j t) r - W (g j s) r = ∫ τ in s..t, d j r τ
  init : WTendsto (fun j => g j 0) atTop g₀
  gap : ∀ t r, 0 ≤ t → 0 < r → Tendsto (fun j => W (g j t) r - W (gd j t) r) atTop (𝓝 0)
  err : ∀ t r, 0 ≤ t → 0 < r → Tendsto (fun j => D (gd j t) r - d j r t) atTop (𝓝 0)

def mkSch (h : ℝ) (n : ℕ) (m₀ : ℕ → ℝ) : Sch :=
  ⟨h, n, h / (1 + 3 / h * mass n m₀ ^ 2), m₀⟩

theorem mkSch_ok {h : ℝ} {n : ℕ} {m₀ : ℕ → ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hm : NonNeg n m₀) :
    (mkSch h n m₀).Ok ∧ (mkSch h n m₀).δ ≤ h := by
  have hΓ : 0 ≤ 3 / h * mass n m₀ ^ 2 := by positivity
  refine ⟨⟨hh, ?_, hm, ?_⟩, ?_⟩ <;> dsimp only [mkSch] <;>
    generalize 3 / h * mass n m₀ ^ 2 = Γ at *
  · positivity
  · rw [div_mul_eq_mul_div, div_le_one (by positivity)]; nlinarith
  · exact div_le_self hh.le (by linarith)

/-- The `j`-th scheme. -/
def sch (g₀ : Measure ℝ) (j : ℕ) : Sch :=
  mkSch (1 / (j + 1)) ((j + 1) ^ 2) (disc g₀ (1 / (j + 1)) ((j + 1) ^ 2))

variable {ρ : ℝ} {g₀ : Measure ℝ}

theorem sch_L (j : ℕ) : pos (sch g₀ j).h (sch g₀ j).n = j + 1 := by
  simp only [sch, mkSch, pos]; push_cast; field_simp

theorem sch_ok' (j : ℕ) : (sch g₀ j).Ok ∧ (sch g₀ j).δ ≤ (sch g₀ j).h :=
  mkSch_ok (by positivity) (by rw [div_le_one (by positivity)]; simp) disc_nonneg

theorem sch_ok (j : ℕ) : (sch g₀ j).Ok := (sch_ok' j).1

theorem sch_δ_le (j : ℕ) : (sch g₀ j).δ ≤ (sch g₀ j).h := (sch_ok' j).2

theorem tendsto_h : Tendsto (fun j => (sch g₀ j).h) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem ev_L (R : ℝ) : ∀ᶠ j in atTop, R ≤ pos (sch g₀ j).h (sch g₀ j).n := by
  simp only [sch_L]
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop R] with j hj
  linarith

/-- From the mass bound to a norm bound. -/
theorem normLE_of_tail {C A t T : ℝ} {g : ℝ → Measure ℝ} (hρ : Adm ρ) (hC : 1 ≤ C) (hA : 0 < A)
    (hg : IsRadon (g t)) (ht : 0 ≤ t) (htT : t ≤ T) (hb : TailBounds ρ C g A t) :
    NormLE ρ (g t) (C * A * max 1 (Lam ρ A T) ^ (1 - ρ)) := by
  intro r hr
  have hr0 : 0 < r := by linarith
  have hρ1 : 0 ≤ 1 - ρ := by linarith [hρ.2]
  set B := max 1 (Lam ρ A T) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  have hL : Lam ρ A t ≤ Lam ρ A T :=
    Real.rpow_le_rpow (by positivity) (by gcongr) (beta_pos hρ).le
  have h1 : max (max r 1) (Lam ρ A t) ≤ B * r :=
    max_le (max_le (by nlinarith) (by nlinarith)) ((hL.trans (le_max_right _ _)).trans (by nlinarith))
  have h2 := (hb.2 r hr0).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (le_max_of_le_left (le_max_of_le_left hr0.le)) h1 hρ1) (by positivity))
  rw [Real.mul_rpow (by linarith) hr0.le] at h2
  rw [rpow_two_sub hr0]
  refine (W_le hg hr0.le).trans ?_
  calc r * N (g t) r ≤ r * (C * A * (B ^ (1 - ρ) * r ^ (1 - ρ))) := by gcongr
    _ = _ := by ring

theorem sch_bound (hB : BootC) (hρ : Adm ρ) (hg : IsRadon g₀) {A : ℝ} (hA : NormLE ρ g₀ A) :
    ∀ T : ℝ, 0 ≤ T → ∃ M : ℝ, ∀ j, ∀ t ∈ Icc 0 T, NormLE ρ ((sch g₀ j).g t) M := by
  obtain ⟨C, hC, hboot⟩ := hB ρ hρ
  intro T hT
  have hA' : 0 < A + 1 := by linarith [normLE_nonneg hA]
  refine ⟨C * (A + 1) * max 1 (Lam ρ (A + 1) T) ^ (1 - ρ), fun j t ht => ?_⟩
  have H := sch_ok (g₀ := g₀) j
  refine normLE_of_tail hρ hC hA' (lat_radon H.hh _ _) ht.1 ht.2
    (hboot (sch g₀ j).g (sch g₀ j).gd (A + 1) (T + 1) (mass (sch g₀ j).n (sch g₀ j).m₀) hA'
      (by linarith) ?_ ?_ (fun r _ => Sch.int_D H r _ _)
      (fun s t r hs hst _ _ => ⟨Sch.inc_nonneg H hs hst r, Sch.inc_le H hs hst r⟩) t
      ⟨ht.1, by linarith [ht.2]⟩)
  · intro r hr
    rw [Sch.W_g_zero H]
    exact (W_disc_le hg H.hh r).trans (normLE_mono hA (by linarith) r hr)
  · intro u hu
    refine ⟨lat_radon H.hh _ _, lat_radon H.hh _ _, ?_, fun r _ => Sch.gd_le H hu.1 r⟩
    have := normLE_mass hρ H.hh (Sch.g_ok H hu.1).1
    rwa [(Sch.g_ok H hu.1).2] at this

theorem tendsto_zero_of_small {f : ℕ → ℝ} (h0 : ∀ j, 0 ≤ f j)
    (h : ∀ ε > 0, ∀ᶠ j in atTop, f j ≤ ε) : Tendsto f atTop (𝓝 0) :=
  tendsto_order.2 ⟨fun _ ha => Eventually.of_forall fun j => ha.trans_le (h0 j),
    fun b hb => (h (b / 2) (by linarith)).mono fun _ hj => by linarith⟩

/-- Uniform smallness of the truncation error. -/
theorem trunc_small (hρ : Adm ρ) (A : ℝ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ (h : ℝ) (n : ℕ) (m : ℕ → ℝ), 0 < h → NonNeg n m → R ≤ pos h n →
      NormLE ρ (lat h n m) A → D (lat h n m) r - QL h n m r ≤ ε := by
  obtain ⟨S, hS⟩ := Ramp.tailC ρ hρ A r ε hr hε
  exact ⟨2 * S, fun h n m hh hm hR hn =>
    (D_sub_QL_le hh hm hR r).trans (hS _ (lat_radon hh _ _) hn)⟩

theorem sch_init (hg : IsRadon g₀) : WTendsto (fun j => (sch g₀ j).g 0) atTop g₀ := by
  intro r hr
  simp only [Sch.W_g_zero (sch_ok _)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun j => W g₀ (r - (sch g₀ j).h))
    ?_ tendsto_const_nhds ?_ (Eventually.of_forall fun j => W_disc_le hg (sch_ok j).hh r)
  · have : Tendsto (fun j => r - (sch g₀ j).h) atTop (𝓝 (r - 0)) := tendsto_const_nhds.sub tendsto_h
    rw [sub_zero] at this
    exact ((W_continuous hg).tendsto r).comp this
  · filter_upwards [ev_L (g₀ := g₀) r] with j hj
    have hh := (sch_ok (g₀ := g₀) j).hh
    have := le_W_disc (n := (sch g₀ j).n) hg hh (r := r - (sch g₀ j).h) (by linarith)
    rwa [sub_add_cancel] at this

theorem exists_approx (hB : BootC) (hρ : Adm ρ) (hg : InX ρ g₀) :
    ∃ g gd d, Approx ρ g₀ g gd d := by
  obtain ⟨hg, A, hA⟩ := hg
  have hbd := sch_bound hB hρ hg hA
  have hgd : ∀ t, 0 ≤ t → ∃ M, ∀ j, NormLE ρ ((sch g₀ j).gd t) M := fun t ht => by
    obtain ⟨M, hM⟩ := hbd t ht
    exact ⟨M, fun j r hr => (Sch.gd_le (sch_ok j) ht r).trans (hM j t ⟨ht, le_rfl⟩ r hr)⟩
  refine ⟨fun j => (sch g₀ j).g, fun j => (sch g₀ j).gd, fun j => (sch g₀ j).d,
    ⟨fun j t => ⟨lat_radon (sch_ok j).hh _ _, lat_radon (sch_ok j).hh _ _⟩, hbd,
      fun j t r ht => Sch.gd_le (sch_ok j) ht r,
      fun j r t => ⟨Sch.d_nonneg (sch_ok j) r t, Sch.d_le (sch_ok j) r t⟩,
      fun j r a b => Sch.int_d (sch_ok j) r a b, fun j r => measurable_stp _ _,
      fun j s t r hs hst => Sch.W_sub (sch_ok j) hs hst r, sch_init hg, ?_, ?_⟩⟩
  · intro t r ht hr
    obtain ⟨M, hM⟩ := hgd t ht
    have H := sch_ok (g₀ := g₀)
    simp only [Sch.W_gap (H _) ht]
    refine squeeze_zero (fun j => mul_nonneg (fr_nonneg (H j).hδ ht) (Sch.d_nonneg (H j) r t))
      (fun j => ?_) (by simpa using (tendsto_h (g₀ := g₀)).mul_const (Ramp.bθ ρ M (2 * r) ^ 3))
    exact mul_le_mul ((fr_le (H j).hδ t).trans (sch_δ_le j))
      ((Sch.d_le (H j) r t).trans (Ramp.D_le hρ (lat_radon (H j).hh _ _) (hM j) hr).2)
      (Sch.d_nonneg (H j) r t) (H j).hh.le
  · intro t r ht hr
    obtain ⟨M, hM⟩ := hgd t ht
    have H := sch_ok (g₀ := g₀)
    refine tendsto_zero_of_small (fun j => sub_nonneg.2 (Sch.d_le (H j) r t)) fun ε hε => ?_
    obtain ⟨R, hR⟩ := trunc_small hρ M hr hε
    filter_upwards [ev_L (g₀ := g₀) R] with j hj
    exact hR _ _ _ (H j).hh (Sch.e_ok (H j) _).1 hj (hM j)

end

end WaveKinetic.Frame
end

section
/-! ## Compactness of measures in ramp form. -/

open MeasureTheory Set Filter Topology

open Function (rightLim leftLim)

namespace WaveKinetic.Frame

/-- Diagonal extraction over a countable index set. -/
theorem extract {ι : Type} [Countable ι] (f : ℕ → ι → ℝ) (B : ι → ℝ)
    (hB : ∀ j i, |f j i| ≤ B i) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i, ∃ l, Tendsto (fun j => f (σ j) i) atTop (𝓝 l) := by
  have hc : IsCompact (pi univ fun i => Icc (-B i) (B i)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨a, -, σ, hσ, h⟩ := hc.tendsto_subseq (x := f) fun j i _ => abs_le.1 (hB j i)
  exact ⟨σ, hσ, fun i => ⟨a i, tendsto_pi_nhds.1 h i⟩⟩

/-- A uniform local bound on `N`. -/
theorem N_bound {ρ A : ℝ} {g : Measure ℝ} (hg : IsRadon g) (hA : NormLE ρ g A) (r : ℝ) :
    N g r ≤ A * (2 * max r 1) ^ (2 - ρ) := by
  have h1 : (1 : ℝ) ≤ max r 1 := le_max_right _ _
  refine (N_mono hg (le_max_left r 1)).trans ((N_le_W hg (by linarith)).trans ?_)
  exact (div_le_self (W_nonneg _ _) h1).trans (hA _ (by linarith))

theorem W_eq_integral {g : Measure ℝ} (hg : IsRadon g) {r : ℝ} (hr : 0 ≤ r) :
    W g r = ∫ u in Ioc 0 r, N g u := by
  rw [← W_sub_eq_integral hg hr, W_of_nonpos hg le_rfl, sub_zero]

/-- The measure with distribution function given by the right limit of `n`. -/
theorem exists_of_monotone {n : ℝ → ℝ} (hn : Monotone n) (h0 : ∀ x, 0 ≤ n x)
    (hneg : ∀ x, x < 0 → n x = 0) :
    ∃ g, IsRadon g ∧ ∀ x, 0 ≤ x → N g x = rightLim n x := by
  let F := hn.stieltjesFunction
  have hF : ∀ x, x < 0 → F x = 0 := fun x hx => by
    have h1 : F x ≤ n (x / 2) := hn.rightLim_le (by linarith)
    have h2 : n x ≤ F x := hn.le_rightLim le_rfl
    rw [hneg _ (by linarith)] at h1; rw [hneg _ hx] at h2; linarith
  have hT : Tendsto F atBot (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx using (hF x hx).symm)
  have hrad : IsRadon F.measure := by
    refine ⟨?_, fun R => by rw [F.measure_Iic hT]; exact ENNReal.ofReal_ne_top⟩
    rw [F.measure_Iio hT]
    have : leftLim F 0 ≤ 0 := by
      rw [F.mono.leftLim_eq_sSup]
      refine csSup_le ⟨F (-1), -1, by norm_num, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩; exact (hF x hx).le
    exact ENNReal.ofReal_eq_zero.2 (by linarith)
  refine ⟨F.measure, hrad, fun x _ => ?_⟩
  rw [N, ← Iic_eq_Icc hrad, F.measure_Iic hT, sub_zero]
  exact ENNReal.toReal_ofReal ((h0 x).trans (hn.le_rightLim le_rfl))

/-- If the distribution functions converge at rational points, the ramp transforms converge. -/
theorem exists_limit_of_rat {ρ A : ℝ} {gs : ℕ → Measure ℝ}
    (hg : ∀ j, IsRadon (gs j) ∧ NormLE ρ (gs j) A)
    (hq : ∀ q : ℚ, ∃ l, Tendsto (fun j => N (gs j) q) atTop (𝓝 l)) :
    ∃ g, IsRadon g ∧ WTendsto gs atTop g := by
  choose L hL using hq
  have hL0 : ∀ q, 0 ≤ L q := fun q => ge_of_tendsto' (hL q) fun j => N_nonneg _ _
  have hLm : ∀ q q' : ℚ, q ≤ q' → L q ≤ L q' := fun q q' h =>
    le_of_tendsto_of_tendsto' (hL q) (hL q') fun j => N_mono (hg j).1 (by exact_mod_cast h)
  let S : ℝ → Set ℝ := fun x => insert 0 (L '' {q : ℚ | (q : ℝ) ≤ x})
  have hbdd : ∀ x, BddAbove (S x) := fun x => by
    obtain ⟨q', hq'⟩ := exists_rat_gt x
    refine ⟨L q', ?_⟩
    rintro _ (rfl | ⟨q, hq, rfl⟩)
    · exact hL0 _
    · exact hLm _ _ (by exact_mod_cast (le_trans (show (q : ℝ) ≤ x from hq) hq'.le))
  let n : ℝ → ℝ := fun x => if x < 0 then 0 else sSup (S x)
  have hn0 : ∀ x, 0 ≤ n x := fun x => by
    simp only [n]; split_ifs
    · exact le_rfl
    · exact le_csSup (hbdd x) (mem_insert _ _)
  have hLn : ∀ (q : ℚ) (x : ℝ), (q : ℝ) ≤ x → 0 ≤ x → L q ≤ n x := fun q x h hx => by
    simp only [n, ite_eq_right (not_lt.2 hx)]; exact le_csSup (hbdd x) (Or.inr ⟨q, h, rfl⟩)
  have hnL : ∀ (q : ℚ) (x : ℝ), x ≤ q → n x ≤ L q := fun q x h => by
    simp only [n]; split_ifs
    · exact hL0 _
    · refine csSup_le ⟨0, mem_insert _ _⟩ ?_
      rintro _ (rfl | ⟨q', hq', rfl⟩)
      · exact hL0 _
      · exact hLm _ _ (Rat.cast_le.1 ((show (q' : ℝ) ≤ x from hq').trans h))
  have hn : Monotone n := fun x y hxy => by
    by_cases hx : x < 0
    · have : n x = 0 := ite_eq_left hx
      rw [this]; exact hn0 y
    · have hy : ¬ y < 0 := fun h => hx (hxy.trans_lt h)
      simp only [n, ite_eq_right hx, ite_eq_right hy]
      refine csSup_le_csSup (hbdd y) ⟨0, mem_insert _ _⟩ (insert_subset_insert ?_)
      exact image_mono fun q (h : (q : ℝ) ≤ x) => h.trans hxy
  obtain ⟨g, hgr, hgN⟩ := exists_of_monotone hn hn0 fun x hx => by simp [n, hx]
  refine ⟨g, hgr, fun r hr => ?_⟩
  simp only [W_eq_integral hgr hr.le, W_eq_integral (hg _).1 hr.le]
  refine tendsto_integral_of_dominated_convergence (fun _ => A * (2 * max r 1) ^ (2 - ρ))
    (fun j => (N_measurable (hg j).1).aestronglyMeasurable) (integrable_const _)
    (fun j => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (N_nonneg _ _)]
    exact (N_mono (hg j).1 hu.2).trans (N_bound (hg j).1 (hg j).2 r)
  · have hc : ∀ᵐ u ∂(volume : Measure ℝ), ContinuousAt n u := by
      rw [ae_iff]; exact hn.countable_not_continuousAt.measure_zero _
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem measurableSet_Ioc] with u hu hur
    have hu0 : 0 < u := hur.1
    rw [hgN u hu0.le, hu.continuousWithinAt.rightLim_eq]
    rw [tendsto_order]
    constructor
    · intro a ha
      obtain ⟨v, hvu, hv⟩ : ∃ v ∈ Ioo 0 u, a < n v := by
        obtain ⟨v, h1, h2⟩ := (Eventually.filter_mono nhdsWithin_le_nhds
          (hu.eventually (lt_mem_nhds ha)) |>.and (Ioo_mem_nhdsLT hu0)).exists
        exact ⟨v, h2, h1⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hvu.2
      have : a < L q := hv.trans_le (hnL q v hq1.le)
      filter_upwards [(hL q).eventually (lt_mem_nhds this)] with j hj
      exact hj.trans_le (N_mono (hg j).1 hq2.le)
    · intro b hb
      obtain ⟨v, hv, huv⟩ := ((hu.eventually (gt_mem_nhds hb)).filter_mono
        nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi u))).exists
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show u < v from huv)
      have : L q < b := (hLn q v hq2.le (by linarith)).trans_lt hv
      filter_upwards [(hL q).eventually (gt_mem_nhds this)] with j hj
      exact (N_mono (hg j).1 hq1.le).trans_lt hj

theorem extract_rat {ρ A : ℝ} {gs : ℕ → Measure ℝ}
    (hg : ∀ j, IsRadon (gs j) ∧ NormLE ρ (gs j) A) :
    ∃ (g : Measure ℝ) (σ : ℕ → ℕ), StrictMono σ ∧ IsRadon g ∧
      WTendsto (fun j => gs (σ j)) atTop g := by
  obtain ⟨σ, hσ, h⟩ := extract (fun j (q : ℚ) => N (gs j) q) (fun q => A * (2 * max (q : ℝ) 1) ^ (2 - ρ))
    fun j q => by rw [abs_of_nonneg (N_nonneg _ _)]; exact N_bound (hg j).1 (hg j).2 _
  obtain ⟨g, hgr, hW⟩ := exists_limit_of_rat (gs := fun j => gs (σ j)) (fun j => hg _) h
  exact ⟨g, σ, hσ, hgr, hW⟩

theorem normLE_of_tendsto {ρ A : ℝ} {ι : Type} {l : Filter ι} [l.NeBot] {gs : ι → Measure ℝ}
    {g : Measure ℝ} (h : ∀ᶠ i in l, NormLE ρ (gs i) A) (hW : WTendsto gs l g) : NormLE ρ g A :=
  fun r hr => le_of_tendsto (hW r (by linarith)) (h.mono fun _ hi => hi r hr)

theorem compactC : CompactC := fun ρ _ gs A hg => by
  obtain ⟨g, σ, hσ, hgr, hW⟩ := extract_rat hg
  exact ⟨g, σ, hσ, hgr, normLE_of_tendsto (Eventually.of_forall fun j => (hg _).2) hW, hW⟩

/-- A uniformly bounded sequence whose ramp transforms converge has a limit. -/
theorem exists_limit {ρ A : ℝ} {gs : ℕ → Measure ℝ}
    (hg : ∀ j, IsRadon (gs j) ∧ NormLE ρ (gs j) A)
    (hc : ∀ r, 0 < r → ∃ l, Tendsto (fun j => W (gs j) r) atTop (𝓝 l)) :
    ∃ g, IsRadon g ∧ NormLE ρ g A ∧ WTendsto gs atTop g := by
  obtain ⟨g, σ, hσ, hgr, hW⟩ := extract_rat hg
  have : WTendsto gs atTop g := fun r hr => by
    obtain ⟨l, hl⟩ := hc r hr
    rwa [tendsto_nhds_unique (hW r hr) (hl.comp hσ.tendsto_atTop)]
  exact ⟨g, hgr, normLE_of_tendsto (Eventually.of_forall fun j => (hg j).2) this, this⟩

end WaveKinetic.Frame
end

section
/-! ## Global existence by passage to the limit. -/

open MeasureTheory Set Filter Topology

namespace WaveKinetic.Frame

noncomputable section

/-- A uniformly Lipschitz family converging on the rationals converges everywhere. -/
theorem exists_tendsto_of_rat {f : ℕ → ℝ → ℝ} {t K : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hlip : ∀ j s, 0 ≤ s → s ≤ t + 1 → |f j t - f j s| ≤ K * |t - s|)
    (hq : ∀ q : ℚ, 0 ≤ (q : ℝ) → ∃ l, Tendsto (fun j => f j q) atTop (𝓝 l)) :
    ∃ l, Tendsto (fun j => f j t) atTop (𝓝 l) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  set η := min 1 (ε / (4 * (K + 1))) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + η by linarith)
  have hq0 : 0 ≤ (q : ℝ) := by linarith
  have hq3 : (q : ℝ) ≤ t + 1 := by linarith [min_le_left 1 (ε / (4 * (K + 1)))]
  have hclose : ∀ j, |f j t - f j q| ≤ ε / 4 := fun j => by
    refine (hlip j q hq0 hq3).trans ?_
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    have h1 : η * (4 * (K + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  obtain ⟨l, hl⟩ := hq q hq0
  obtain ⟨N₀, hN⟩ := Metric.cauchySeq_iff.1 hl.cauchySeq (ε / 4) (by linarith)
  refine ⟨N₀, fun i hi k hk => ?_⟩
  have := hN i hi k hk
  rw [Real.dist_eq] at *
  rw [abs_lt] at *
  have := abs_le.1 (hclose i); have := abs_le.1 (hclose k)
  constructor <;> linarith

/-- Uniform bound on `D`. -/
def Db (ρ M r : ℝ) : ℝ := Ramp.bθ ρ M (2 * r) ^ 3

theorem D_le_Db {ρ M r : ℝ} {g : Measure ℝ} (hρ : Adm ρ) (hg : IsRadon g) (hM : NormLE ρ g M)
    (hr : 0 < r) : D g r ≤ Db ρ M r := (Ramp.D_le hρ hg hM hr).2

theorem Db_nonneg {ρ M r : ℝ} (hρ : Adm ρ) (hM : 0 ≤ M) (hr : 0 < r) : 0 ≤ Db ρ M r :=
  pow_nonneg (Ramp.bθ_nonneg hρ hM (by positivity)) _

namespace Approx
variable {ρ : ℝ} {g₀ : Measure ℝ} {g gd : ℕ → ℝ → Measure ℝ} {d : ℕ → ℝ → ℝ → ℝ}
variable (H : Approx ρ g₀ g gd d)
include H

theorem d_le (hρ : Adm ρ) {M r t : ℝ} {j : ℕ} (ht : 0 ≤ t) (hr : 0 < r)
    (hM : NormLE ρ (g j t) M) : d j r t ≤ Db ρ M r :=
  (H.d_bd j r t).2.trans (D_le_Db hρ (H.radon j t).2
    (fun q hq => (H.gd_le j t q ht).trans (hM q hq)) hr)

theorem inc (hρ : Adm ρ) {M r T s t : ℝ} {j : ℕ} (hr : 0 < r)
    (hM : ∀ u ∈ Icc 0 T, NormLE ρ (g j u) M) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    0 ≤ W (g j t) r - W (g j s) r ∧ W (g j t) r - W (g j s) r ≤ Db ρ M r * (t - s) := by
  rw [H.sub j s t r hs hst]
  refine ⟨intervalIntegral.integral_nonneg hst fun u _ => (H.d_bd j r u).1, ?_⟩
  have := intervalIntegral.integral_mono_on (g := fun _ => Db ρ M r) hst (H.int j r s t)
    intervalIntegrable_const fun u hu => H.d_le hρ (hs.trans hu.1) hr (hM u ⟨hs.trans hu.1, hu.2.trans ht⟩)
  simpa [mul_comm] using this

theorem lip (hρ : Adm ρ) {M r T s t : ℝ} {j : ℕ} (hr : 0 < r)
    (hM : ∀ u ∈ Icc 0 T, NormLE ρ (g j u) M) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |W (g j t) r - W (g j s) r| ≤ Db ρ M r * |t - s| := by
  rcases le_total s t with h | h
  · obtain ⟨a, b⟩ := H.inc hρ hr hM hs.1 h ht.2
    rwa [abs_of_nonneg a, abs_of_nonneg (sub_nonneg.2 h)]
  · obtain ⟨a, b⟩ := H.inc hρ hr hM ht.1 h hs.2
    rwa [abs_sub_comm, abs_sub_comm t, abs_of_nonneg a, abs_of_nonneg (sub_nonneg.2 h)]

theorem subseq (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    Approx ρ g₀ (fun j => g (σ j)) (fun j => gd (σ j)) (fun j => d (σ j)) where
  radon j := H.radon _
  bound T hT := (H.bound T hT).imp fun _ h _ => h _
  gd_le j := H.gd_le _
  d_bd j := H.d_bd _
  int j := H.int _
  meas j := H.meas _
  sub j := H.sub _
  init r hr := (H.init r hr).comp hσ.tendsto_atTop
  gap t r ht hr := (H.gap t r ht hr).comp hσ.tendsto_atTop
  err t r ht hr := (H.err t r ht hr).comp hσ.tendsto_atTop

theorem extract_time (hρ : Adm ρ) : ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ t r : ℝ, 0 ≤ t → 0 < r →
    ∃ l, Tendsto (fun j => W (g (σ j) t) r) atTop (𝓝 l) := by
  have hb : ∀ q : ℚ, ∃ M, ∀ j, IsRadon (g j (max q 0)) ∧ NormLE ρ (g j (max q 0)) M := fun q => by
    obtain ⟨M, hM⟩ := H.bound (max q 0) (le_max_right _ _)
    exact ⟨M, fun j => ⟨(H.radon j _).1, hM j _ ⟨le_max_right _ _, le_rfl⟩⟩⟩
  choose M hM using hb
  obtain ⟨σ, hσ, hc⟩ := extract (fun j (p : ℚ × ℚ) => N (g j (max p.1 0)) p.2)
    (fun p => M p.1 * (2 * max (p.2 : ℝ) 1) ^ (2 - ρ))
    fun j p => by rw [abs_of_nonneg (N_nonneg _ _)]; exact N_bound (hM p.1 j).1 (hM p.1 j).2 _
  refine ⟨σ, hσ, fun t r ht hr => ?_⟩
  obtain ⟨M', hM'⟩ := H.bound (t + 1) (by linarith)
  have hM0 : 0 ≤ M' := normLE_nonneg (hM' 0 0 ⟨le_rfl, by linarith⟩)
  refine exists_tendsto_of_rat (f := fun j s => W (g (σ j) s) r) ht (Db_nonneg hρ hM0 hr)
    (fun j s hs hs' => H.lip hρ hr (hM' _) ⟨hs, hs'⟩ ⟨ht, by linarith⟩) fun q hq => ?_
  obtain ⟨G, -, hG⟩ := exists_limit_of_rat (gs := fun j => g (σ j) (max q 0)) (fun j => hM q _)
    fun p => hc (q, p)
  have := hG r hr
  rw [max_eq_left hq] at this
  exact ⟨_, this⟩

theorem limit (hρ : Adm ρ) (hD : DContC) (hg₀ : InX ρ g₀)
    (hc : ∀ t r : ℝ, 0 ≤ t → 0 < r → ∃ l, Tendsto (fun j => W (g j t) r) atTop (𝓝 l)) :
    ∃ G : ℝ → Measure ℝ, G 0 = g₀ ∧ RampSol ρ (Ici 0) G := by
  have hex : ∀ t : ℝ, ∃ G : Measure ℝ, 0 ≤ t → IsRadon G ∧ WTendsto (fun j => g j t) atTop G := by
    intro t
    by_cases ht : 0 ≤ t
    · obtain ⟨M, hM⟩ := H.bound t ht
      obtain ⟨G, h1, -, h2⟩ := exists_limit (gs := fun j => g j t)
        (fun j => ⟨(H.radon j t).1, hM j t ⟨ht, le_rfl⟩⟩) fun r hr => hc t r ht hr
      exact ⟨G, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨g₀, fun h => absurd h ht⟩
  choose G' hG' using hex
  let G : ℝ → Measure ℝ := fun t => if t = 0 then g₀ else G' t
  have hG : ∀ t, 0 ≤ t → IsRadon (G t) ∧ WTendsto (fun j => g j t) atTop (G t) := fun t ht => by
    by_cases h0 : t = 0
    · subst h0; simp only [G, ite_true]; exact ⟨hg₀.1, H.init⟩
    · simp only [G, ite_eq_right h0]; exact hG' t ht
  have hbd : ∀ T, 0 ≤ T → ∃ M, (∀ j, ∀ t ∈ Icc 0 T, NormLE ρ (g j t) M) ∧
      ∀ t ∈ Icc 0 T, NormLE ρ (G t) M := fun T hT => by
    obtain ⟨M, hM⟩ := H.bound T hT
    exact ⟨M, hM, fun t ht => normLE_of_tendsto (Eventually.of_forall fun j => hM j t ht) (hG t ht.1).2⟩
  have hX : ∀ t ∈ Ici (0 : ℝ), InX ρ (G t) := fun t ht => by
    obtain ⟨M, -, hM⟩ := hbd t ht
    exact ⟨(hG t ht).1, M, hM t ⟨ht, le_rfl⟩⟩
  refine ⟨G, ite_eq_left rfl, hX, fun s hs t ht hst => ?_, fun r hr => ?_, fun s hs t ht hst r hr => ?_⟩
  · obtain ⟨M, -, hM⟩ := hbd t ht
    exact ⟨M, fun τ hτ => hM τ ⟨le_trans hs hτ.1, hτ.2⟩⟩
  · intro t ht
    have ht : 0 ≤ t := ht
    obtain ⟨M, hM, hM'⟩ := hbd (t + 1) (by linarith)
    have hmem : t ∈ Icc 0 (t + 1) := ⟨ht, by linarith⟩
    have hev : ∀ᶠ τ in 𝓝[Ici 0] t, τ ∈ Icc 0 (t + 1) :=
      inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
    refine hD ρ hρ ℝ (𝓝[Ici 0] t) G (G t) M inferInstance (hX t ht)
      (hev.mono fun τ hτ => ⟨(hG τ hτ.1).1, hM' τ hτ⟩) (fun q hq => ?_) r hr
    refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
    have hK := Db_nonneg hρ (normLE_nonneg (hM' t hmem)) hq
    refine ⟨min 1 (ε / (Db ρ M q + 1)), lt_min one_pos (by positivity), fun τ hτ hd => ?_⟩
    rw [lt_min_iff] at hd
    have hτ' : τ ∈ Icc 0 (t + 1) := ⟨hτ, by rw [Real.dist_eq] at hd; linarith [(abs_lt.1 hd.1).2]⟩
    have : |W (G τ) q - W (G t) q| ≤ Db ρ M q * |τ - t| :=
      le_of_tendsto' (((hG τ hτ).2 q hq).sub ((hG t ht).2 q hq)).abs fun j => H.lip hρ hq (hM j) hmem hτ'
    rw [Real.dist_eq] at *
    rw [lt_div_iff₀ (by positivity)] at hd
    nlinarith [abs_nonneg (τ - t)]
  · have hs : 0 ≤ s := hs
    obtain ⟨M, hM, -⟩ := hbd t ht
    have hsub : ∀ τ ∈ uIoc s t, τ ∈ Icc 0 t := fun τ hτ => by
      rw [uIoc_of_le hst.le] at hτ; exact ⟨hs.trans hτ.1.le, hτ.2⟩
    have h1 := ((hG t ht).2 r hr).sub ((hG s hs).2 r hr)
    simp only [H.sub _ s t r hs hst.le] at h1
    refine tendsto_nhds_unique h1 (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => Db ρ M r) (Eventually.of_forall fun j => (H.meas j r).aestronglyMeasurable)
      (Eventually.of_forall fun j => Eventually.of_forall fun τ hτ => ?_)
      intervalIntegrable_const (Eventually.of_forall fun τ hτ => ?_))
    · rw [Real.norm_of_nonneg (H.d_bd j r τ).1]
      exact H.d_le hρ (hsub τ hτ).1 hr (hM j τ (hsub τ hτ))
    · have hτ := hsub τ hτ
      have h2 : Tendsto (fun j => D (gd j τ) r) atTop (𝓝 (D (G τ) r)) := by
        refine hD ρ hρ ℕ atTop (fun j => gd j τ) (G τ) M inferInstance (hX τ hτ.1)
          (Eventually.of_forall fun j => ⟨(H.radon j τ).2,
            fun q hq => (H.gd_le j τ q hτ.1).trans (hM j τ hτ q hq)⟩) (fun q hq => ?_) r hr
        simpa using ((hG τ hτ.1).2 q hq).sub (H.gap τ q hτ.1 hq)
      simpa using h2.sub (H.err τ r hτ.1 hr)

end Approx

theorem existC (hB : BootC) (hD : DContC) : ExistC := by
  intro ρ hρ g₀ hg₀
  obtain ⟨g, gd, d, H⟩ := exists_approx hB hρ hg₀
  obtain ⟨σ, hσ, hc⟩ := H.extract_time hρ
  exact (H.subseq σ hσ).limit hρ hD hg₀ hc

end

end WaveKinetic.Frame
end

end
