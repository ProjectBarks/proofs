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

public import WaveKinetic.TestFunctions

/-!
# Lattice approximation

Basic facts on `W`, `P` and `N`, the lattice collision operator, an explicit Euler scheme and
the discretization of the initial measure.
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
/-! ## Basic facts on `W`, `P`, `N` and the exponents. -/

open MeasureTheory Set Filter Topology

namespace WaveKinetic.Frame

variable {g : Measure ℝ} {r s ρ : ℝ}

theorem ae_nonneg (hg : IsRadon g) : ∀ᵐ x ∂g, 0 ≤ x := by
  rw [ae_iff]; simpa [not_le, Iio_def] using hg.1

theorem fin_of_subset (hg : IsRadon g) {A : Set ℝ} (R : ℝ) (h : A ⊆ Iic R) : g A ≠ ⊤ :=
  ne_top_of_le_ne_top (hg.2 R) (measure_mono h)

theorem isFinite_restrict (hg : IsRadon g) (R : ℝ) : IsFiniteMeasure (g.restrict (Iic R)) :=
  isFiniteMeasure_restrict.2 (hg.2 R)

theorem sfinite (hg : IsRadon g) : SFinite g := by
  have : SigmaFinite g := ⟨⟨fun n => Iic (n : ℝ), fun _ => trivial, fun n => (hg.2 n).lt_top, by
    ext x; simpa using exists_nat_ge x⟩⟩
  infer_instance

/-- A bounded measurable function vanishing beyond `R` is integrable. -/
theorem integrable_of_supp (hg : IsRadon g) {f : ℝ → ℝ} (hf : Measurable f) (R M : ℝ)
    (hM : ∀ x, 0 ≤ x → |f x| ≤ M) (hR : ∀ x, R < x → f x = 0) : Integrable f g := by
  have := isFinite_restrict hg R
  have h1 : IntegrableOn f (Iic R) g := by
    refine Integrable.mono' (integrable_const M) hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae (ae_nonneg hg)] with x hx
    exact hM x hx
  refine (integrableOn_iff_integrable_of_support_subset (s := Iic R) ?_).1 h1
  intro x hx
  by_contra h
  exact hx (hR x (not_le.1 h))

theorem integrable_ramp (hg : IsRadon g) (r : ℝ) : Integrable (fun x => max (r - x) 0) g :=
  integrable_of_supp hg (by fun_prop) r (max r 0)
    (fun x hx => by rw [abs_of_nonneg (le_max_right _ _)]; exact max_le_max (by linarith) le_rfl)
    (fun x hx => max_eq_right (by linarith))

theorem W_nonneg (g : Measure ℝ) (r : ℝ) : 0 ≤ W g r :=
  integral_nonneg fun _ => le_max_right _ _

theorem N_nonneg (g : Measure ℝ) (r : ℝ) : 0 ≤ N g r := ENNReal.toReal_nonneg

theorem shell_nonneg (g : Measure ℝ) (r : ℝ) : 0 ≤ shell g r := ENNReal.toReal_nonneg

theorem W_of_nonpos (hg : IsRadon g) (hr : r ≤ 0) : W g r = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_nonneg hg] with x hx
  exact max_eq_right (by linarith)

theorem Iic_eq_Icc (hg : IsRadon g) (r : ℝ) : g (Iic r) = g (Icc 0 r) := by
  refine le_antisymm ?_ (measure_mono Icc_subset_Iic_self)
  calc g (Iic r) ≤ g (Iio 0 ∪ Icc 0 r) := measure_mono fun x hx => by
        rcases lt_or_ge x 0 with h | h
        exacts [Or.inl h, Or.inr ⟨h, hx⟩]
    _ ≤ g (Iio 0) + g (Icc 0 r) := measure_union_le _ _
    _ = _ := by rw [hg.1, zero_add]

theorem integrable_ind (hg : IsRadon g) (r c : ℝ) :
    Integrable ((Iic r).indicator fun _ => c) g := by
  have := isFinite_restrict hg r
  exact (integrable_indicator_iff measurableSet_Iic).2 (integrable_const c)

theorem integral_ind (hg : IsRadon g) (r c : ℝ) :
    ∫ x, (Iic r).indicator (fun _ => c) x ∂g = c * N g r := by
  rw [integral_indicator measurableSet_Iic, setIntegral_const, measureReal_def, Iic_eq_Icc hg,
    smul_eq_mul, mul_comm, N]

theorem N_mono (hg : IsRadon g) (h : r ≤ s) : N g r ≤ N g s :=
  ENNReal.toReal_mono (fin_of_subset hg s Icc_subset_Iic_self) (measure_mono (Icc_subset_Icc_right h))

theorem W_mono (hg : IsRadon g) (h : r ≤ s) : W g r ≤ W g s :=
  integral_mono (integrable_ramp hg r) (integrable_ramp hg s) fun x =>
    max_le_max (by linarith) le_rfl

theorem W_le (hg : IsRadon g) (hr : 0 ≤ r) : W g r ≤ r * N g r := by
  rw [← integral_ind hg]
  refine integral_mono_ae (integrable_ramp hg r) (integrable_ind hg r r) ?_
  filter_upwards [ae_nonneg hg] with x hx
  by_cases h : x ≤ r
  · rw [indicator_of_mem (show x ∈ Iic r from h)]; exact max_le (by linarith) hr
  · rw [indicator_of_notMem (show x ∉ Iic r from h)]; exact (max_eq_right (by linarith)).le

theorem P_le_N (hg : IsRadon g) (hr : 0 < r) : P g r ≤ N g r := by
  rw [P, div_le_iff₀ hr, mul_comm]; exact W_le hg hr.le

theorem P_nonneg (g : Measure ℝ) (hr : 0 ≤ r) : 0 ≤ P g r := div_nonneg (W_nonneg g r) hr

/-- `(s - r) N(r) ≤ W(s) - W(r)`. -/
theorem le_W_sub (hg : IsRadon g) (h : r ≤ s) : (s - r) * N g r ≤ W g s - W g r := by
  rw [← integral_ind hg, W, W, ← integral_sub (integrable_ramp hg s) (integrable_ramp hg r)]
  refine integral_mono (integrable_ind hg r _)
    ((integrable_ramp hg s).sub (integrable_ramp hg r)) fun x => ?_
  by_cases hx : x ≤ r
  · rw [indicator_of_mem (show x ∈ Iic r from hx)]
    simp only [max_eq_left (show 0 ≤ s - x by linarith), max_eq_left (show 0 ≤ r - x by linarith)]
    linarith
  · rw [indicator_of_notMem (show x ∉ Iic r from hx)]
    exact sub_nonneg.2 (max_le_max (by linarith) le_rfl)

/-- `W(s) - W(r) ≤ (s - r) N(s)`. -/
theorem W_sub_le (hg : IsRadon g) (h : r ≤ s) : W g s - W g r ≤ (s - r) * N g s := by
  rw [← integral_ind hg, W, W, ← integral_sub (integrable_ramp hg s) (integrable_ramp hg r)]
  refine integral_mono ((integrable_ramp hg s).sub (integrable_ramp hg r))
    (integrable_ind hg s _) fun x => ?_
  by_cases hx : x ≤ s
  · rw [indicator_of_mem (show x ∈ Iic s from hx)]
    have := le_max_left (r - x) 0
    have := le_max_right (r - x) 0
    show max (s - x) 0 - max (r - x) 0 ≤ s - r
    rw [sub_le_iff_le_add]; exact max_le (by linarith) (by linarith)
  · rw [indicator_of_notMem (show x ∉ Iic s from hx)]
    show max (s - x) 0 - max (r - x) 0 ≤ 0
    rw [max_eq_right (show s - x ≤ 0 by linarith)]
    linarith [le_max_right (r - x) 0]

theorem N_le_W (hg : IsRadon g) (hr : 0 < r) : N g r ≤ W g (2 * r) / r := by
  rw [le_div_iff₀ hr]
  have := le_W_sub hg (show r ≤ 2 * r by linarith)
  have := W_nonneg g r
  nlinarith

theorem P_mono (hg : IsRadon g) (hr : 0 < r) (h : r ≤ s) : P g r ≤ P g s := by
  have hs : 0 < s := hr.trans_le h
  rw [P, P, div_le_div_iff₀ hr hs]
  have h1 := le_W_sub hg h
  have h2 := W_le hg hr.le
  nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h), mul_le_mul_of_nonneg_left h1 hr.le]

theorem W_continuous (hg : IsRadon g) : Continuous (W g) := by
  rw [continuous_iff_continuousAt]
  intro r
  have key : ∀ x y, x ≤ y → y ≤ r + 1 → |W g y - W g x| ≤ (y - x) * N g (r + 1) := by
    intro x y hxy hy
    rw [abs_of_nonneg (sub_nonneg.2 (W_mono hg hxy))]
    exact (W_sub_le hg hxy).trans (mul_le_mul_of_nonneg_left (N_mono hg hy) (sub_nonneg.2 hxy))
  have hL : LipschitzOnWith (Real.toNNReal (N g (r + 1))) (W g) (Iic (r + 1)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ (N_nonneg _ _), Real.dist_eq, Real.dist_eq]
    rcases le_total x y with h | h
    · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 h), mul_comm]
      exact key x y h hy
    · rw [abs_of_nonneg (sub_nonneg.2 h), mul_comm]; exact key y x h hx
  exact hL.continuousOn.continuousAt (Iic_mem_nhds (by linarith))

/-- `W(s) - W(r) = ∫_r^s N`. -/
theorem W_sub_eq_integral (hg : IsRadon g) (h : r ≤ s) :
    W g s - W g r = ∫ u in Ioc r s, N g u := by
  have := sfinite hg
  have := isFinite_restrict hg s
  let f : ℝ → ℝ → ℝ := fun u x => if x ≤ u then 1 else 0
  have hmeas : Measurable (Function.uncurry f) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const measurable_const
  have hint : Integrable (Function.uncurry f) ((volume.restrict (Ioc r s)).prod (g.restrict (Iic s))) :=
    Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable
      (Eventually.of_forall fun p => by simp only [Function.uncurry, f]; split_ifs <;> simp)
  have e1 : ∫ u in Ioc r s, N g u = ∫ u in Ioc r s, ∫ x in Iic s, f u x ∂g := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have : f u = (Iic u).indicator fun _ => (1 : ℝ) := by
      ext x; simp [f, indicator]
    rw [this, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_eq_left.2 (Iic_subset_Iic.2 hu.2), setIntegral_const, measureReal_def, Iic_eq_Icc hg]
    simp [N]
  rw [e1, integral_integral_swap hint, W, W,
    ← integral_sub (integrable_ramp hg s) (integrable_ramp hg r),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Iic s)]
  · refine setIntegral_congr_fun measurableSet_Iic fun x hx => ?_
    have hx : x ≤ s := hx
    have : (fun u => f u x) = (Ici x).indicator fun _ => (1 : ℝ) := by
      ext u; simp [f, indicator]
    simp only [this]
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def, max_eq_left (sub_nonneg.2 hx)]
    have hv : volume (Ici x ∩ Ioc r s) = ENNReal.ofReal (s - max x r) := by
      rw [← Real.volume_Ioc]
      refine measure_congr ?_
      have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ x := by
        rw [ae_iff]; simp
      filter_upwards [hne] with u hu
      simp only [mem_inter_iff, mem_Ici, mem_Ioc, max_lt_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨lt_of_le_of_ne h1 (Ne.symm hu), h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1.le, h2, h3⟩
    rw [hv, ENNReal.toReal_ofReal (sub_nonneg.2 (max_le hx h))]
    rcases le_total x r with hxr | hxr
    · rw [max_eq_right hxr, max_eq_left (sub_nonneg.2 hxr)]; ring
    · rw [max_eq_left hxr, max_eq_right (sub_nonpos.2 hxr)]; ring
  · intro x hx
    have hx : s < x := not_le.1 hx
    rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_zero]

theorem N_measurable (hg : IsRadon g) : Measurable (N g) :=
  Monotone.measurable fun _ _ h => N_mono hg h

theorem normLE_nonneg {A : ℝ} (h : NormLE ρ g A) : 0 ≤ A := by
  have := (W_nonneg g 1).trans (h 1 le_rfl); simpa using this

theorem normLE_mono {A B : ℝ} (h : NormLE ρ g A) (hAB : A ≤ B) : NormLE ρ g B :=
  fun r hr => (h r hr).trans (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (by linarith) _))

theorem rpow_two_sub {q : ℝ} (hq : 0 < q) (ρ : ℝ) : q ^ (2 - ρ) = q * q ^ (1 - ρ) := by
  rw [show 2 - ρ = 1 + (1 - ρ) by ring, Real.rpow_add hq, Real.rpow_one]

/-- `N(q) ≤ 4 A q^(1-ρ)` when `W(2q) ≤ A (2q)^(2-ρ)`. -/
theorem N_le_of_W (hρ : Adm ρ) (hg : IsRadon g) {A q : ℝ} (hA : 0 ≤ A) (hq : 0 < q)
    (h : W g (2 * q) ≤ A * (2 * q) ^ (2 - ρ)) : N g q ≤ 4 * A * q ^ (1 - ρ) := by
  have h2 : (0 : ℝ) < 2 * q := by linarith
  rw [rpow_two_sub h2, Real.mul_rpow (by norm_num) hq.le] at h
  have h3 : (2 : ℝ) ^ (1 - ρ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 - ρ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hρ.1])
      _ = 2 := Real.rpow_one 2
  have h4 : 0 ≤ q ^ (1 - ρ) := Real.rpow_nonneg hq.le _
  refine (N_le_W hg hq).trans ?_
  rw [div_le_iff₀ hq]
  have : A * (2 * q * (2 ^ (1 - ρ) * q ^ (1 - ρ))) ≤ A * (2 * q * (2 * q ^ (1 - ρ))) := by
    gcongr
  nlinarith

theorem beta_pos (hρ : Adm ρ) : 0 < beta ρ := by
  unfold beta; have := hρ.1; exact one_div_pos.2 (by linarith)

theorem beta_mul (hρ : Adm ρ) : beta ρ * (2 * ρ - 1) = 1 := by
  unfold beta; have := hρ.1; exact one_div_mul_cancel (by linarith)

theorem rpow_beta (hρ : Adm ρ) {x : ℝ} (hx : 0 ≤ x) : (x ^ beta ρ) ^ (2 * ρ - 1) = x := by
  rw [← Real.rpow_mul hx, beta_mul hρ, Real.rpow_one]

theorem gamma_pos (hρ : Adm ρ) : 0 < gamma ρ := mul_pos (by linarith [hρ.2]) (beta_pos hρ)

end WaveKinetic.Frame
end

section
/-! ## The lattice approximation of the collision operator. -/

open MeasureTheory Set Filter Topology Finset

namespace WaveKinetic.Frame

noncomputable section

/-! ### Finite atomic measures -/

section atom
variable {ι κ α β : Type} [MeasurableSpace α] [MeasurableSpace β]

def atom (s : Finset ι) (x : ι → α) (w : ι → ℝ) : Measure α :=
  ∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)

instance (s : Finset ι) (x : ι → α) (w : ι → ℝ) : IsFiniteMeasure (atom s x w) := by
  constructor
  rw [atom, Measure.coe_finsetSum, Finset.sum_apply]
  exact ENNReal.sum_lt_top.2 fun i _ => by simp

theorem integrable_atom [MeasurableSingletonClass α] (s : Finset ι) (x : ι → α) (w : ι → ℝ)
    (f : α → ℝ) : Integrable f (atom s x w) :=
  integrable_finsetSum_measure.2 fun _ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem integral_atom [MeasurableSingletonClass α] (s : Finset ι) (x : ι → α) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (f : α → ℝ) : ∫ y, f y ∂(atom s x w) = ∑ i ∈ s, w i * f (x i) := by
  rw [atom, integral_finsetSum_measure fun _ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine sum_congr rfl fun i hi => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i hi), smul_eq_mul]

theorem atom_apply (s : Finset ι) (x : ι → α) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    {A : Set α} (hA : MeasurableSet A) :
    (atom s x w A).toReal = ∑ i ∈ s, w i * A.indicator (fun _ => (1 : ℝ)) (x i) := by
  rw [atom, Measure.coe_finsetSum, Finset.sum_apply, ENNReal.toReal_sum fun i _ => by
    rw [Measure.smul_apply]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
  refine sum_congr rfl fun i hi => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hw i hi)]
  by_cases h : x i ∈ A <;> simp [h]

theorem atom_eq_zero (s : Finset ι) (x : ι → α) (w : ι → ℝ) {A : Set α}
    (hA : MeasurableSet A) (h : ∀ i ∈ s, x i ∉ A) : atom s x w A = 0 := by
  rw [atom, Measure.coe_finsetSum, Finset.sum_apply]
  exact sum_eq_zero fun i hi => by simp [Measure.dirac_apply' _ hA, h i hi]

theorem atom_prod (s : Finset ι) (x : ι → α) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (t : Finset κ) (y : κ → β) (v : κ → ℝ) :
    (atom s x w).prod (atom t y v) =
      atom (s ×ˢ t) (fun p => (x p.1, y p.2)) (fun p => w p.1 * v p.2) := by
  refine Measure.prod_eq fun A B hA hB => ?_
  simp only [atom, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  rw [sum_product, sum_mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_mul (hw i hi), ← Measure.dirac_prod_dirac, Measure.prod_prod]
  ring

end atom

/-! ### Lattice vectors -/

/-- Sites `0, …, n`. -/
def sites (n : ℕ) : Finset ℕ := range (n + 1)

/-- Position of site `i`. -/
def pos (h : ℝ) (i : ℕ) : ℝ := i * h

/-- Pairing `∑ f_i m_i`. -/
def pr (n : ℕ) (f m : ℕ → ℝ) : ℝ := ∑ i ∈ sites n, m i * f i

def mass (n : ℕ) (m : ℕ → ℝ) : ℝ := ∑ i ∈ sites n, m i

def lat (h : ℝ) (n : ℕ) (m : ℕ → ℝ) : Measure ℝ := atom (sites n) (pos h) m

/-- Admissible lattice vector. -/
def NonNeg (n : ℕ) (m : ℕ → ℝ) : Prop := ∀ i ∈ sites n, 0 ≤ m i

variable {h : ℝ} {n : ℕ} {m : ℕ → ℝ}

theorem pos_nonneg (hh : 0 < h) (i : ℕ) : 0 ≤ pos h i := by unfold pos; positivity

theorem lat_radon (hh : 0 < h) (n : ℕ) (m : ℕ → ℝ) : IsRadon (lat h n m) :=
  ⟨atom_eq_zero _ _ _ measurableSet_Iio fun i _ => not_lt.2 (pos_nonneg hh i),
    fun _ => measure_ne_top (atom _ _ _) _⟩

theorem W_lat (hm : NonNeg n m) (r : ℝ) :
    W (lat h n m) r = pr n (fun i => max (r - pos h i) 0) m :=
  integral_atom _ _ hm _

theorem N_lat (hh : 0 < h) (hm : NonNeg n m) (r : ℝ) :
    N (lat h n m) r = pr n (fun i => if pos h i ≤ r then 1 else 0) m := by
  rw [N, lat, atom_apply _ _ hm measurableSet_Icc]
  refine sum_congr rfl fun i _ => ?_
  simp [indicator, pos_nonneg hh i]

theorem pr_add (f m m' : ℕ → ℝ) : pr n f (fun i => m i + m' i) = pr n f m + pr n f m' := by
  simp [pr, add_mul, sum_add_distrib]

theorem pr_smul (f m : ℕ → ℝ) (c : ℝ) : pr n f (fun i => c * m i) = c * pr n f m := by
  simp [pr, mul_sum, mul_assoc]

theorem pr_one (m : ℕ → ℝ) : pr n (fun _ => 1) m = mass n m := by simp [pr, mass]

theorem pr_mono {f f' : ℕ → ℝ} (hm : NonNeg n m) (hf : ∀ i ∈ sites n, f i ≤ f' i) :
    pr n f m ≤ pr n f' m := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hf i hi) (hm i hi)

theorem pr_nonneg {f : ℕ → ℝ} (hm : NonNeg n m) (hf : ∀ i ∈ sites n, 0 ≤ f i) : 0 ≤ pr n f m :=
  sum_nonneg fun i hi => mul_nonneg (hm i hi) (hf i hi)

/-! ### Collisions -/

def dl (k i : ℕ) : ℝ := if i = k then 1 else 0

theorem pr_dl (f : ℕ → ℝ) {k : ℕ} (hk : k ≤ n) : pr n f (dl k) = f k := by
  simp [pr, dl, sites, Nat.lt_succ_iff, hk]

def lo (x y z : ℕ) : ℕ := min (min x y) z
def mid (x y z : ℕ) : ℕ := max (min x y) (min (max x y) z)
def hi (x y z : ℕ) : ℕ := max (max x y) z

theorem sorted (x y z : ℕ) : lo x y z ≤ mid x y z ∧ mid x y z ≤ hi x y z := by
  unfold lo mid hi; omega

theorem pos_mono (hh : 0 < h) : Monotone (pos h) := fun i j hij => by
  unfold pos; gcongr

theorem kr_sorted (hh : 0 < h) (r : ℝ) (x y z : ℕ) :
    kr r (pos h x) (pos h y) (pos h z) =
      Ramp.Ks (fun u => max (r - u) 0) (pos h (lo x y z)) (pos h (mid x y z))
        (pos h (hi x y z)) := by
  have H := pos_mono hh
  rw [← Ramp.sortedKernel_eq _ (pos_nonneg hh _) (H (sorted x y z).1) (H (sorted x y z).2)]
  simp only [kr, kernel, lo, mid, hi, H.map_min, H.map_max]

/-- Rate of the first collision. -/
def c1 (h : ℝ) (b c : ℕ) : ℝ := Ramp.w1 (pos h b) (pos h c) / 3
/-- Rate of the second collision. -/
def c2 (h : ℝ) (a b c : ℕ) : ℝ := Ramp.w2 (pos h a) (pos h b) (pos h c) / 3

/-- Net change caused by a sorted triple; triples with `2c > n` are dropped. -/
def ev (h : ℝ) (n a b c i : ℕ) : ℝ :=
  if 2 * c ≤ n then
    c1 h b c * (dl (c + (b - a)) i + dl (c - (b - a)) i - 2 * dl c i) +
      c2 h a b c * (dl c i + dl (a + b - c) i - dl a i - dl b i)
  else 0

/-- The truncated ramp kernel on a sorted triple. -/
def kev (h : ℝ) (n : ℕ) (r : ℝ) (a b c : ℕ) : ℝ :=
  if 2 * c ≤ n then Ramp.Ks (fun u => max (r - u) 0) (pos h a) (pos h b) (pos h c) else 0

theorem c2_eq_zero {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hh : 0 < h) (he : a + b ≤ c) :
    c2 h a b c = 0 := by
  rw [c2, Ramp.w2_eq_zero (pos_nonneg hh a) (pos_mono hh hab) (pos_mono hh hbc), zero_div]
  have := pos_mono hh he
  simp only [pos, Nat.cast_add] at *; linarith

theorem pr_lin (f u v : ℕ → ℝ) (s t : ℝ) :
    pr n f (fun i => s * u i + t * v i) = s * pr n f u + t * pr n f v := by
  rw [pr_add, pr_smul, pr_smul]

/-- Pairing an event with any test vector. -/
theorem pr_ev (hh : 0 < h) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    pr n f (ev h n a b c) = if 2 * c ≤ n then
      c1 h b c * (f (c + (b - a)) + f (c - (b - a)) - 2 * f c) +
        c2 h a b c * (f c + f (a + b - c) - f a - f b) else 0 := by
  unfold ev
  split_ifs with hc
  · have e1 : pr n f (fun i => dl (c + (b - a)) i + dl (c - (b - a)) i - 2 * dl c i) =
        f (c + (b - a)) + f (c - (b - a)) - 2 * f c := by
      rw [← pr_dl f (show c + (b - a) ≤ n by omega), ← pr_dl f (show c - (b - a) ≤ n by omega),
        ← pr_dl f (show c ≤ n by omega)]
      simp only [pr, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [pr_lin, e1]
    congr 2
    rw [← pr_dl f (show c ≤ n by omega), ← pr_dl f (show a + b - c ≤ n by omega),
      ← pr_dl f (show a ≤ n by omega), ← pr_dl f (show b ≤ n by omega)]
    simp only [pr, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  · simp [pr]

theorem pr_ev_ramp (hh : 0 < h) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (r : ℝ) :
    pr n (fun i => max (r - pos h i) 0) (ev h n a b c) = kev h n r a b c := by
  rw [pr_ev hh hab hbc, kev]
  split_ifs with hc
  · have p1 : pos h (c + (b - a)) = pos h c + (pos h b - pos h a) := by
      simp only [pos]; push_cast [hab]; ring
    have p2 : pos h (c - (b - a)) = pos h c - (pos h b - pos h a) := by
      simp only [pos]; push_cast [hab, show b - a ≤ c by omega]; ring
    simp only [p1, p2, Ramp.Ks, Ramp.diff1, Ramp.diff2, c1]
    by_cases he : a + b ≤ c
    · rw [c2_eq_zero hab hbc hh he]
      have : Ramp.w2 (pos h a) (pos h b) (pos h c) = 0 := by
        have := c2_eq_zero hab hbc hh he; simpa [c2] using this
      rw [this]; ring
    · have p3 : pos h (a + b - c) = pos h a + pos h b - pos h c := by
        simp only [pos]; push_cast [show c ≤ a + b by omega]; ring
      rw [p3, c2]; ring
  · rfl

theorem kev_bounds (hh : 0 < h) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (r : ℝ) :
    0 ≤ kev h n r a b c ∧
      kev h n r a b c ≤ Ramp.Ks (fun u => max (r - u) 0) (pos h a) (pos h b) (pos h c) := by
  have : 0 ≤ Ramp.Ks (fun u => max (r - u) 0) (pos h a) (pos h b) (pos h c) := by
    have := Ramp.Ks_ramp r (pos_mono hh hab) (pos_mono hh hbc)
    exact (Ramp.ks_nonneg r _ _ _).trans_eq this.symm
  unfold kev; split_ifs
  exacts [⟨this, le_rfl⟩, ⟨le_rfl, this⟩]

theorem w1_le (hh : 0 < h) {b c : ℕ} (hbc : b ≤ c) : Ramp.w1 (pos h b) (pos h c) ≤ 1 / h := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [Ramp.w1, pos, hh.le]
  have hb' : h ≤ pos h b := by
    unfold pos; exact le_mul_of_one_le_left hh.le (by exact_mod_cast hb)
  have hc' := hb'.trans (pos_mono hh hbc)
  unfold Ramp.w1
  refine one_div_le_one_div_of_le hh (Real.le_sqrt_of_sq_le ?_)
  nlinarith

theorem dl_nonneg (k i : ℕ) : 0 ≤ dl k i := by unfold dl; split_ifs <;> norm_num

theorem ev_ge (hh : 0 < h) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (i : ℕ) :
    -(1 / h * (dl a i + dl b i + dl c i)) ≤ ev h n a b c i := by
  have k1 : 0 ≤ c1 h b c := by have := Ramp.w1_nonneg (pos h b) (pos h c); unfold c1; positivity
  have k2 : 0 ≤ c2 h a b c := by
    have := Ramp.w2_nonneg (pos h a) (pos h b) (pos h c); unfold c2; positivity
  have l1 : c1 h b c ≤ 1 / h / 3 := by unfold c1; gcongr; exact w1_le hh hbc
  have l2 : c2 h a b c ≤ 1 / h / 3 := by
    unfold c2; gcongr
    exact (Ramp.w2_le_w1 (pos_nonneg hh a) (pos_mono hh hab) (pos_mono hh hbc)).trans (w1_le hh hbc)
  have := dl_nonneg a i; have := dl_nonneg b i; have := dl_nonneg c i
  have := dl_nonneg (c + (b - a)) i; have := dl_nonneg (c - (b - a)) i
  have := dl_nonneg (a + b - c) i
  have hpos : 0 < 1 / h := by positivity
  unfold ev; split_ifs
  · have e1 : -(2 * (1 / h / 3) * dl c i) ≤
        c1 h b c * (dl (c + (b - a)) i + dl (c - (b - a)) i - 2 * dl c i) := by
      nlinarith [mul_nonneg k1 (add_nonneg (dl_nonneg (c + (b - a)) i) (dl_nonneg (c - (b - a)) i)),
        mul_le_mul_of_nonneg_right l1 (dl_nonneg c i)]
    have e2 : -(1 / h / 3 * (dl a i + dl b i)) ≤
        c2 h a b c * (dl c i + dl (a + b - c) i - dl a i - dl b i) := by
      nlinarith [mul_nonneg k2 (add_nonneg (dl_nonneg c i) (dl_nonneg (a + b - c) i)),
        mul_le_mul_of_nonneg_right l2 (add_nonneg (dl_nonneg a i) (dl_nonneg b i))]
    nlinarith [mul_nonneg hpos.le (dl_nonneg a i), mul_nonneg hpos.le (dl_nonneg b i),
      mul_nonneg hpos.le (dl_nonneg c i)]
  · have : 0 ≤ 1 / h * (dl a i + dl b i + dl c i) := by positivity
    linarith

/-! ### The operator -/

def trip (n : ℕ) : Finset (ℕ × ℕ × ℕ) := sites n ×ˢ sites n ×ˢ sites n

def w3 (m : ℕ → ℝ) (p : ℕ × ℕ × ℕ) : ℝ := m p.1 * (m p.2.1 * m p.2.2)

def ev3 (h : ℝ) (n : ℕ) (p : ℕ × ℕ × ℕ) : ℕ → ℝ :=
  ev h n (lo p.1 p.2.1 p.2.2) (mid p.1 p.2.1 p.2.2) (hi p.1 p.2.1 p.2.2)

/-- The lattice collision operator. -/
def Q (h : ℝ) (n : ℕ) (m : ℕ → ℝ) (i : ℕ) : ℝ := ∑ p ∈ trip n, w3 m p * ev3 h n p i

/-- The truncated drift. -/
def QL (h : ℝ) (n : ℕ) (m : ℕ → ℝ) (r : ℝ) : ℝ := pr n (fun i => max (r - pos h i) 0) (Q h n m)

theorem pr_Q (f : ℕ → ℝ) : pr n f (Q h n m) = ∑ p ∈ trip n, w3 m p * pr n f (ev3 h n p) := by
  simp only [pr, Q, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem mem_trip {p : ℕ × ℕ × ℕ} (hp : p ∈ trip n) :
    p.1 ∈ sites n ∧ p.2.1 ∈ sites n ∧ p.2.2 ∈ sites n := by simpa [trip] using hp

theorem w3_nonneg (hm : NonNeg n m) {p : ℕ × ℕ × ℕ} (hp : p ∈ trip n) : 0 ≤ w3 m p := by
  obtain ⟨a, b, c⟩ := mem_trip hp
  exact mul_nonneg (hm _ a) (mul_nonneg (hm _ b) (hm _ c))

theorem mass_Q (hh : 0 < h) : mass n (Q h n m) = 0 := by
  rw [← pr_one, pr_Q]
  refine sum_eq_zero fun p _ => ?_
  rw [ev3, pr_ev hh (sorted _ _ _).1 (sorted _ _ _).2]; simp; norm_num

theorem QL_eq (hh : 0 < h) (r : ℝ) : QL h n m r = ∑ p ∈ trip n, w3 m p *
    kev h n r (lo p.1 p.2.1 p.2.2) (mid p.1 p.2.1 p.2.2) (hi p.1 p.2.1 p.2.2) := by
  rw [QL, pr_Q]
  exact sum_congr rfl fun p _ => by rw [ev3, pr_ev_ramp hh (sorted _ _ _).1 (sorted _ _ _).2]

theorem cube_lat (hm : NonNeg n m) : cube (lat h n m) =
    atom (trip n) (fun p => (pos h p.1, pos h p.2.1, pos h p.2.2)) (w3 m) := by
  rw [cube, lat, atom_prod _ _ hm, atom_prod _ _ hm]; rfl

theorem D_lat (hm : NonNeg n m) (r : ℝ) :
    D (lat h n m) r = ∑ p ∈ trip n, w3 m p * kr r (pos h p.1) (pos h p.2.1) (pos h p.2.2) := by
  rw [D, cube_lat hm, integral_atom _ _ fun p hp => w3_nonneg hm hp]; rfl

theorem QL_nonneg (hh : 0 < h) (hm : NonNeg n m) (r : ℝ) : 0 ≤ QL h n m r := by
  rw [QL_eq hh]
  exact sum_nonneg fun p hp => mul_nonneg (w3_nonneg hm hp)
    (kev_bounds hh (sorted _ _ _).1 (sorted _ _ _).2 r).1

theorem QL_le (hh : 0 < h) (hm : NonNeg n m) (r : ℝ) : QL h n m r ≤ D (lat h n m) r := by
  rw [QL_eq hh, D_lat hm]
  refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (w3_nonneg hm hp)
  rw [kr_sorted hh]
  exact (kev_bounds hh (sorted _ _ _).1 (sorted _ _ _).2 r).2

/-- The truncation error is carried by triples beyond `n h / 2`. -/
theorem D_sub_QL_le (hh : 0 < h) (hm : NonNeg n m) {S : ℝ} (hS : 2 * S ≤ pos h n) (r : ℝ) :
    D (lat h n m) r - QL h n m r ≤
      ∫ p in {p : ℝ × ℝ × ℝ | S ≤ max (max p.1 p.2.1) p.2.2}, kr3 r p ∂(cube (lat h n m)) := by
  have hmeas : MeasurableSet {p : ℝ × ℝ × ℝ | S ≤ max (max p.1 p.2.1) p.2.2} :=
    measurableSet_le measurable_const (by fun_prop)
  rw [← integral_indicator hmeas, QL_eq hh, D_lat hm, cube_lat hm,
    integral_atom _ _ fun p hp => w3_nonneg hm hp, ← sum_sub_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (w3_nonneg hm hp)
  have hb := kev_bounds (n := n) hh (sorted p.1 p.2.1 p.2.2).1 (sorted p.1 p.2.1 p.2.2).2 r
  have hk := kr_sorted hh r p.1 p.2.1 p.2.2
  by_cases hin : S ≤ max (max (pos h p.1) (pos h p.2.1)) (pos h p.2.2)
  · rw [indicator_of_mem (by exact hin)]
    simp only [kr3]; linarith [hb.1]
  · rw [indicator_of_notMem (by exact hin)]
    have hlt : 2 * hi p.1 p.2.1 p.2.2 ≤ n := by
      by_contra hc
      apply hin
      have : pos h n ≤ pos h (2 * hi p.1 p.2.1 p.2.2) := pos_mono hh (by omega)
      have e : pos h (2 * hi p.1 p.2.1 p.2.2) = 2 * pos h (hi p.1 p.2.1 p.2.2) := by
        simp [pos]; ring
      simp only [hi, (pos_mono hh).map_max] at this e
      linarith
    rw [hk, kev, ite_eq_left hlt, sub_self]

theorem cnt_sorted (x y z i : ℕ) :
    dl (lo x y z) i + dl (mid x y z) i + dl (hi x y z) i = dl x i + dl y i + dl z i := by
  have mm : ∀ (f : ℕ → ℝ) (u v : ℕ), f (min u v) + f (max u v) = f u + f v := by
    intro f u v
    rcases le_total u v with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]
  have key : ∀ f : ℕ → ℝ, f (lo x y z) + f (mid x y z) + f (hi x y z) = f x + f y + f z := by
    intro f
    unfold lo mid hi
    have e1 : min (min x y) (min (max x y) z) = min (min x y) z := by omega
    have e2 := mm f (min x y) (min (max x y) z)
    rw [e1] at e2
    linarith [mm f x y, mm f (max x y) z]
  exact key fun k => dl k i

theorem sum_trip (f g k : ℕ → ℝ) :
    ∑ p ∈ trip n, f p.1 * (g p.2.1 * k p.2.2) =
      (∑ i ∈ sites n, f i) * ((∑ i ∈ sites n, g i) * ∑ i ∈ sites n, k i) := by
  rw [sum_mul, sum_mul]
  simp only [trip, sum_product, mul_sum]

theorem sum_dl {i : ℕ} (hi : i ∈ sites n) : ∑ k ∈ sites n, m k * dl k i = m i := by
  simp [dl, hi]

/-- Loss bound: `Q_i ≥ -(3 M² / h) m_i`. -/
theorem Q_ge (hh : 0 < h) (hm : NonNeg n m) {i : ℕ} (hi : i ∈ sites n) :
    -(3 / h * mass n m ^ 2 * m i) ≤ Q h n m i := by
  have e : ∑ p ∈ trip n, w3 m p * (dl p.1 i + dl p.2.1 i + dl p.2.2 i) = 3 * mass n m ^ 2 * m i := by
    have : ∀ p : ℕ × ℕ × ℕ, w3 m p * (dl p.1 i + dl p.2.1 i + dl p.2.2 i) =
        m p.1 * dl p.1 i * (m p.2.1 * m p.2.2) + m p.1 * (m p.2.1 * dl p.2.1 i * m p.2.2) +
          m p.1 * (m p.2.1 * (m p.2.2 * dl p.2.2 i)) := fun p => by unfold w3; ring
    simp only [this, sum_add_distrib]
    rw [sum_trip (fun k => m k * dl k i) m m, sum_trip m (fun k => m k * dl k i) m,
      sum_trip m m (fun k => m k * dl k i), sum_dl hi, mass]
    ring
  calc -(3 / h * mass n m ^ 2 * m i)
      = ∑ p ∈ trip n, w3 m p * -(1 / h * (dl p.1 i + dl p.2.1 i + dl p.2.2 i)) := by
        rw [show -(3 / h * mass n m ^ 2 * m i) = -(1 / h) * (3 * mass n m ^ 2 * m i) by ring, ← e,
          mul_sum]
        exact sum_congr rfl fun _ _ => by ring
    _ ≤ Q h n m i := sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (by
        rw [← cnt_sorted]; exact ev_ge hh (sorted _ _ _).1 (sorted _ _ _).2 i) (w3_nonneg hm hp)

theorem continuous_Q {X : Type} [TopologicalSpace X] {f : X → ℕ → ℝ}
    (hf : ∀ i, Continuous fun x => f x i) (i : ℕ) : Continuous fun x => Q h n (f x) i := by
  unfold Q w3
  exact continuous_finsetSum _ fun p _ => by fun_prop

end

end WaveKinetic.Frame
end

section
/-! ## Explicit Euler scheme on the lattice. -/

open MeasureTheory Set Filter Topology Finset

namespace WaveKinetic.Frame

noncomputable section

/-! ### Step functions -/

section step
variable {δ : ℝ}

def idx (δ t : ℝ) : ℕ := ⌊t / δ⌋₊

def stp (δ : ℝ) (f : ℕ → ℝ) (t : ℝ) : ℝ := f (idx δ t)

/-- Time elapsed since the last node. -/
def fr (δ t : ℝ) : ℝ := t - idx δ t * δ

def prim (δ : ℝ) (f : ℕ → ℝ) (t : ℝ) : ℝ :=
  δ * ∑ j ∈ range (idx δ t), f j + fr δ t * f (idx δ t)

theorem fr_nonneg (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ fr δ t :=
  sub_nonneg.2 ((le_div_iff₀ hδ).1 (Nat.floor_le (div_nonneg ht hδ.le)))

theorem fr_le (hδ : 0 < δ) (t : ℝ) : fr δ t ≤ δ := by
  have := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one (t / δ))
  unfold fr idx; linarith

theorem idx_mono (hδ : 0 < δ) : Monotone (idx δ) := fun _ _ h =>
  Nat.floor_mono (div_le_div_of_nonneg_right h hδ.le)

theorem idx_eq (hδ : 0 < δ) {j : ℕ} {t : ℝ} (h1 : j * δ ≤ t) (h2 : t < (j + 1) * δ) :
    idx δ t = j := by
  have : 0 ≤ t := le_trans (by positivity) h1
  exact (Nat.floor_eq_iff (div_nonneg this hδ.le)).2 ⟨(le_div_iff₀ hδ).2 h1, (div_lt_iff₀ hδ).2 h2⟩

theorem idx_node (hδ : 0 < δ) (j : ℕ) : idx δ (j * δ) = j :=
  idx_eq hδ le_rfl (by nlinarith)

theorem measurable_stp (δ : ℝ) (f : ℕ → ℝ) : Measurable (stp δ f) :=
  (measurable_of_countable f).comp (Nat.measurable_floor.comp (measurable_id.div_const δ))

theorem int_stp (hδ : 0 < δ) (f : ℕ → ℝ) (a b : ℝ) : IntervalIntegrable (stp δ f) volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := ∑ j ∈ range (idx δ (max a b) + 1), |f j|)
    (by simp) (measurable_stp δ f).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _)
    (mem_range.2 (Nat.lt_succ_of_le (idx_mono hδ hx.2)))

theorem integral_piece (hδ : 0 < δ) (f : ℕ → ℝ) (j : ℕ) {t : ℝ} (h1 : j * δ ≤ t)
    (h2 : t ≤ (j + 1) * δ) : ∫ x in (j * δ)..t, stp δ f x = (t - j * δ) * f j := by
  have : ∫ x in (j * δ)..t, stp δ f x = ∫ _ in (j * δ)..t, f j := by
    rw [intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le h1,
      ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
    rw [stp, idx_eq hδ hx.1 (hx.2.trans_le h2)]
  rw [this, intervalIntegral.integral_const, smul_eq_mul]

theorem integral_stp (hδ : 0 < δ) (f : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (0 : ℝ)..t, stp δ f x = prim δ f t := by
  have h1 : ∫ x in (0 : ℝ)..(idx δ t * δ), stp δ f x = δ * ∑ j ∈ range (idx δ t), f j := by
    have := intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j : ℝ) * δ)
      (n := idx δ t) (f := stp δ f) (μ := volume) fun _ _ => int_stp hδ f _ _
    simp only [Nat.cast_zero, zero_mul] at this
    rw [← this, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    rw [integral_piece hδ f j (by nlinarith) le_rfl]; ring
  have h0 : idx δ t * δ ≤ t := sub_nonneg.1 (fr_nonneg hδ ht)
  have h3 : t ≤ (idx δ t + 1) * δ := by have := fr_le hδ t; unfold fr at this; linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (int_stp hδ f 0 _) (int_stp hδ f _ t),
    h1, integral_piece hδ f _ h0 h3]
  rfl

theorem integral_stp' (hδ : 0 < δ) (f : ℕ → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ x in s..t, stp δ f x = prim δ f t - prim δ f s := by
  rw [← integral_stp hδ f hs, ← integral_stp hδ f (hs.trans hst),
    ← intervalIntegral.integral_add_adjacent_intervals (int_stp hδ f 0 s) (int_stp hδ f s t)]
  ring

end step

/-! ### The scheme -/

/-- Parameters of one Euler scheme. -/
structure Sch where
  h : ℝ
  n : ℕ
  δ : ℝ
  m₀ : ℕ → ℝ

/-- The ramp vector. -/
def rp (h r : ℝ) (i : ℕ) : ℝ := max (r - pos h i) 0

def adv (h : ℝ) (n : ℕ) (c : ℝ) (m : ℕ → ℝ) (i : ℕ) : ℝ := m i + c * Q h n m i

theorem pr_adv (h : ℝ) (n : ℕ) (c : ℝ) (f m : ℕ → ℝ) :
    pr n f (adv h n c m) = pr n f m + c * pr n f (Q h n m) := by
  unfold adv; rw [pr_add, pr_smul]

theorem mass_nonneg {n : ℕ} {m : ℕ → ℝ} (hm : NonNeg n m) : 0 ≤ mass n m := sum_nonneg hm

theorem adv_ok {h : ℝ} {n : ℕ} {c : ℝ} {m : ℕ → ℝ} (hh : 0 < h) (hm : NonNeg n m) (hc : 0 ≤ c)
    (hc' : c * (3 / h * mass n m ^ 2) ≤ 1) :
    NonNeg n (adv h n c m) ∧ mass n (adv h n c m) = mass n m := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (Q_ge hh hm hi) hc
    have h2 := mul_le_mul_of_nonneg_right hc' (hm i hi)
    unfold adv; nlinarith
  · rw [← pr_one, pr_adv, pr_one, pr_one, mass_Q hh]; ring

theorem W_lat' {h : ℝ} {n : ℕ} {m : ℕ → ℝ} (hm : NonNeg n m) (r : ℝ) :
    W (lat h n m) r = pr n (rp h r) m := W_lat hm r

namespace Sch
variable (S : Sch)

def e : ℕ → ℕ → ℝ
  | 0 => S.m₀
  | j + 1 => adv S.h S.n S.δ (e j)

def q (r : ℝ) (j : ℕ) : ℝ := QL S.h S.n (S.e j) r

def g (t : ℝ) : Measure ℝ := lat S.h S.n (adv S.h S.n (fr S.δ t) (S.e (idx S.δ t)))

def gd (t : ℝ) : Measure ℝ := lat S.h S.n (S.e (idx S.δ t))

def d (r t : ℝ) : ℝ := stp S.δ (S.q r) t

structure Ok : Prop where
  hh : 0 < S.h
  hδ : 0 < S.δ
  hm : NonNeg S.n S.m₀
  hc : S.δ * (3 / S.h * mass S.n S.m₀ ^ 2) ≤ 1

variable {S}

theorem e_ok (H : S.Ok) (j : ℕ) : NonNeg S.n (S.e j) ∧ mass S.n (S.e j) = mass S.n S.m₀ := by
  induction j with
  | zero => exact ⟨H.hm, rfl⟩
  | succ j ih =>
    have := adv_ok H.hh ih.1 H.hδ.le (by rw [ih.2]; exact H.hc)
    exact ⟨this.1, this.2.trans ih.2⟩

theorem Γ_nonneg (H : S.Ok) : 0 ≤ 3 / S.h * mass S.n S.m₀ ^ 2 := by
  have := H.hh; positivity

theorem g_ok (H : S.Ok) {t : ℝ} (ht : 0 ≤ t) :
    NonNeg S.n (adv S.h S.n (fr S.δ t) (S.e (idx S.δ t))) ∧
      mass S.n (adv S.h S.n (fr S.δ t) (S.e (idx S.δ t))) = mass S.n S.m₀ := by
  have ih := e_ok H (idx S.δ t)
  have := adv_ok H.hh ih.1 (fr_nonneg H.hδ ht) (by
    rw [ih.2]; exact (mul_le_mul_of_nonneg_right (fr_le H.hδ t) (Γ_nonneg H)).trans H.hc)
  exact ⟨this.1, this.2.trans ih.2⟩

theorem W_e (H : S.Ok) (r : ℝ) (j : ℕ) :
    pr S.n (rp S.h r) (S.e j) = pr S.n (rp S.h r) S.m₀ + S.δ * ∑ i ∈ range j, S.q r i := by
  induction j with
  | zero => simp [e]
  | succ j ih =>
    rw [e, pr_adv, ih, sum_range_succ]; change _ + S.δ * S.q r j = _; ring

theorem W_g (H : S.Ok) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    W (S.g t) r = pr S.n (rp S.h r) S.m₀ + prim S.δ (S.q r) t := by
  rw [g, W_lat' (g_ok H ht).1, pr_adv, W_e H, prim, add_assoc]; rfl

theorem W_gd (H : S.Ok) (t r : ℝ) :
    W (S.gd t) r = pr S.n (rp S.h r) S.m₀ + S.δ * ∑ i ∈ range (idx S.δ t), S.q r i := by
  rw [gd, W_lat' (e_ok H _).1, W_e H]

theorem W_g_zero (H : S.Ok) (r : ℝ) : W (S.g 0) r = W (lat S.h S.n S.m₀) r := by
  rw [W_g H le_rfl, W_lat' H.hm]; simp [prim, fr, idx]

theorem W_sub (H : S.Ok) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (r : ℝ) :
    W (S.g t) r - W (S.g s) r = ∫ τ in s..t, S.d r τ := by
  rw [W_g H hs, W_g H (hs.trans hst)]
  unfold d; rw [integral_stp' H.hδ _ hs hst]; ring

theorem W_gap (H : S.Ok) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    W (S.g t) r - W (S.gd t) r = fr S.δ t * S.d r t := by
  rw [W_g H ht, W_gd H, prim]; unfold d stp; ring

theorem d_nonneg (H : S.Ok) (r t : ℝ) : 0 ≤ S.d r t := QL_nonneg H.hh (e_ok H _).1 r

theorem d_le (H : S.Ok) (r t : ℝ) : S.d r t ≤ D (S.gd t) r := QL_le H.hh (e_ok H _).1 r

theorem int_d (H : S.Ok) (r a b : ℝ) : IntervalIntegrable (S.d r) volume a b := int_stp H.hδ _ a b

theorem int_D (H : S.Ok) (r a b : ℝ) :
    IntervalIntegrable (fun τ => D (S.gd τ) r) volume a b :=
  int_stp H.hδ (fun j => D (lat S.h S.n (S.e j)) r) a b

theorem inc_nonneg (H : S.Ok) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (r : ℝ) :
    0 ≤ W (S.g t) r - W (S.g s) r := by
  rw [W_sub H hs hst]; exact intervalIntegral.integral_nonneg hst fun u _ => d_nonneg H r u

theorem inc_le (H : S.Ok) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (r : ℝ) :
    W (S.g t) r - W (S.g s) r ≤ ∫ τ in s..t, D (S.gd τ) r := by
  rw [W_sub H hs hst]
  exact intervalIntegral.integral_mono_on hst (int_d H r s t) (int_D H r s t) fun u _ => d_le H r u

theorem gd_le (H : S.Ok) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) : W (S.gd t) r ≤ W (S.g t) r := by
  rw [← sub_nonneg, W_gap H ht]; exact mul_nonneg (fr_nonneg H.hδ ht) (d_nonneg H r t)

end Sch

/-- A crude norm bound from the total mass. -/
theorem normLE_mass {ρ h : ℝ} {n : ℕ} {m : ℕ → ℝ} (hρ : Adm ρ) (hh : 0 < h) (hm : NonNeg n m) :
    NormLE ρ (lat h n m) (mass n m) := by
  intro r hr
  have h0 := mass_nonneg hm
  have h1 : r ≤ r ^ (2 - ρ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hr (show (1 : ℝ) ≤ 2 - ρ by linarith [hρ.2])
  have h2 : W (lat h n m) r ≤ r * mass n m := by
    rw [W_lat hm, ← pr_one, ← pr_smul]
    simp only [pr, mul_one, mul_sum]
    exact sum_le_sum fun i hi => by
      rw [mul_comm r]
      exact mul_le_mul_of_nonneg_left (max_le (by linarith [pos_nonneg hh i]) (by linarith)) (hm i hi)
  rw [mul_comm]
  exact h2.trans (mul_le_mul_of_nonneg_right h1 h0)

end

end WaveKinetic.Frame
end

section
/-! ## Discretization of the initial measure. -/

open MeasureTheory Set Filter Topology Finset

namespace WaveKinetic.Frame

noncomputable section

variable {g : Measure ℝ} {h : ℝ} {n : ℕ}

/-- The cell of site `i`. -/
def cell (h : ℝ) (i : ℕ) : Set ℝ := {x | ⌈x / h⌉₊ = i}

theorem measurableSet_cell (h : ℝ) (i : ℕ) : MeasurableSet (cell h i) :=
  (Nat.measurable_ceil.comp (measurable_id.div_const h)) (measurableSet_singleton i)

def disc (g : Measure ℝ) (h : ℝ) (n i : ℕ) : ℝ :=
  ((g.restrict (Iic (pos h n))) (cell h i)).toReal

theorem disc_nonneg : NonNeg n (disc g h n) := fun _ _ => ENNReal.toReal_nonneg

theorem le_up (hh : 0 < h) (x : ℝ) : x ≤ pos h ⌈x / h⌉₊ :=
  (div_le_iff₀ hh).1 (Nat.le_ceil _)

theorem up_le (hh : 0 < h) {x : ℝ} (hx : 0 ≤ x) : pos h ⌈x / h⌉₊ ≤ x + h := by
  have := Nat.ceil_lt_add_one (div_nonneg hx hh.le)
  have := mul_le_mul_of_nonneg_right this.le hh.le
  rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at this
  exact this

theorem ceil_le (hh : 0 < h) {x : ℝ} (hx : x ≤ pos h n) : ⌈x / h⌉₊ ≤ n :=
  Nat.ceil_le.2 ((div_le_iff₀ hh).2 hx)

theorem int_cell (hg : IsRadon g) (i : ℕ) (c : ℝ) :
    Integrable ((cell h i).indicator fun _ => c) (g.restrict (Iic (pos h n))) := by
  have := isFinite_restrict hg (pos h n)
  exact (integrable_const c).indicator (measurableSet_cell h i)

theorem sum_cell (hh : 0 < h) (f : ℕ → ℝ) {x : ℝ} (hx : x ≤ pos h n) :
    ∑ i ∈ sites n, (cell h i).indicator (fun _ => f i) x = f ⌈x / h⌉₊ := by
  rw [sum_eq_single ⌈x / h⌉₊]
  · exact indicator_of_mem (show x ∈ cell h _ from rfl) _
  · intro i _ hi; exact indicator_of_notMem (fun h' => hi (Eq.symm h')) _
  · intro h'; exact absurd (mem_range.2 (Nat.lt_succ_of_le (ceil_le hh hx))) h'

theorem pr_disc (hg : IsRadon g) (hh : 0 < h) (f : ℕ → ℝ) :
    pr n f (disc g h n) = ∫ x in Iic (pos h n), f ⌈x / h⌉₊ ∂g := by
  rw [← setIntegral_congr_fun measurableSet_Iic fun x hx => sum_cell hh f hx,
    integral_finsetSum _ fun i _ => int_cell hg i (f i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ (measurableSet_cell h i)]; rfl

theorem int_disc (hg : IsRadon g) (hh : 0 < h) (f : ℕ → ℝ) :
    IntegrableOn (fun x => f ⌈x / h⌉₊) (Iic (pos h n)) g :=
  IntegrableOn.congr_fun (integrable_finsetSum _ fun i _ => int_cell hg i (f i))
    (fun _ hx => sum_cell hh f hx) measurableSet_Iic

theorem W_disc_le (hg : IsRadon g) (hh : 0 < h) (r : ℝ) : W (lat h n (disc g h n)) r ≤ W g r := by
  rw [W_lat' disc_nonneg, pr_disc hg hh]
  refine (integral_mono (int_disc hg hh _) (integrable_ramp hg r).restrict fun x =>
    max_le_max (by linarith [le_up hh x]) le_rfl).trans ?_
  exact setIntegral_le_integral (integrable_ramp hg r) (Eventually.of_forall fun _ => le_max_right _ _)

theorem le_W_disc (hg : IsRadon g) (hh : 0 < h) {r : ℝ} (hr : r ≤ pos h n) :
    W g r ≤ W (lat h n (disc g h n)) (r + h) := by
  rw [W_lat' disc_nonneg, pr_disc hg hh, W,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Iic (pos h n))]
  · refine integral_mono_ae (integrable_ramp hg r).restrict (int_disc hg hh _) ?_
    filter_upwards [ae_restrict_of_ae (ae_nonneg hg)] with x hx
    exact max_le_max (by linarith [up_le hh hx]) le_rfl
  · intro x hx
    have : pos h n < x := not_le.1 hx
    exact max_eq_right (by linarith)

end

end WaveKinetic.Frame
end

end
