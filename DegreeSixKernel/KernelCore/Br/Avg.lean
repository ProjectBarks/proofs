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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.KernelCore.Br.Cov
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Facts about the circle and averaging of cocycles on compact groups -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace KernelCore.Br

open Filter Topology

noncomputable section

open KernelCore.Gr.Abs MeasureTheory

/-- The circle. -/
abbrev I : Type := UnitAddCircle

/-- The representative in `[-1/2, 1/2)`. -/
def lf (x : I) : ℝ := AddCircle.equivIco (1 : ℝ) (-1 / 2) x

theorem coe_lf (x : I) : (lf x : I) = x := AddCircle.coe_equivIco

theorem lf_coe {x : ℝ} (h : |x| < 1 / 2) : lf x = x := by
  rw [abs_lt] at h
  exact AddCircle.equivIco_coe_of_mem ⟨by linarith, by linarith⟩

theorem abs_lf (x : I) : |lf x| = ‖x‖ := by
  have h := (AddCircle.equivIco (1 : ℝ) (-1 / 2) x).2
  conv_rhs => rw [← coe_lf x]
  refine ((AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 ?_).symm
  rw [abs_le, abs_one]; unfold lf; constructor <;> linarith [h.1, h.2]

theorem eq_of_coe_eq {x y : ℝ} (h : |x - y| < 1) (e : (x : I) = y) : x = y := by
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
    (show ((x - y : ℝ) : I) = 0 by rw [AddCircle.coe_sub, e, sub_self])
  rw [zsmul_eq_mul, mul_one] at hn
  rw [← hn, abs_lt] at h
  have h1 : (-1 : ℤ) < n := by exact_mod_cast h.1
  have h2 : n < 1 := by exact_mod_cast h.2
  have : n = 0 := by omega
  rw [this] at hn
  simp at hn; linarith

theorem continuousAt_lf {x : I} (h : ‖x‖ < 1 / 2) : ContinuousAt lf x := by
  refine continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco _ _ ?_)
  rintro rfl
  rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 (by norm_num)] at h
  norm_num at h

/-- The circle has no small subgroups. -/
theorem eq_zero_of_small {x : I} (h : ∀ n : ℕ, ‖n • x‖ < 1 / 4) : x = 0 := by
  have hx : |lf x| < 1 / 4 := by rw [abs_lf]; simpa using h 1
  have key : ∀ n : ℕ, lf (n • x) = n * lf x := by
    intro n
    induction n with
    | zero => simpa using lf_coe (x := 0) (by norm_num)
    | succ n ih =>
      have h1 : |(n : ℝ) * lf x| < 1 / 4 := by rw [← ih, abs_lf]; exact h n
      have h2 : |((n + 1 : ℕ) : ℝ) * lf x| < 1 / 2 := by
        push_cast; rw [add_mul, one_mul]
        exact (abs_add_le _ _).trans_lt (by linarith)
      rw [← lf_coe h2, succ_nsmul]
      congr 1
      push_cast; rw [add_mul, one_mul, AddCircle.coe_add, ← ih, coe_lf, coe_lf]
  by_contra hne
  have hpos : 0 < |lf x| := abs_pos.2 fun e ↦ hne (by rw [← coe_lf x, e]; rfl)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / |lf x|)
  have := h n
  rw [← abs_lf, key, abs_mul, Nat.abs_cast] at this
  rw [div_lt_iff₀ hpos] at hn
  linarith

theorem isOpen_small : IsOpen {x : I | ‖x‖ < 1 / 4} := isOpen_lt continuous_norm continuous_const

/-- A character of a group that is small on a subgroup vanishes there. -/
theorem eq_zero_of_small_on {E : Type} [Group E] (χ : E → I) {H : Subgroup E}
    (hχ : ∀ a ∈ H, ∀ b ∈ H, χ (a * b) = χ a + χ b) (hs : ∀ a ∈ H, ‖χ a‖ < 1 / 4) {a : E}
    (ha : a ∈ H) : χ a = 0 := by
  have h1 : χ 1 = 0 := by simpa using hχ 1 H.one_mem 1 H.one_mem
  refine eq_zero_of_small fun n ↦ ?_
  have : χ (a ^ n) = n • χ a := by
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ, hχ _ (pow_mem ha n) _ ha, ih, succ_nsmul]
  rw [← this]; exact hs _ (pow_mem ha n)

/-- The point `1/n`. -/
def gen (n : ℕ) : I := ((1 / n : ℝ) : I)

theorem gen_nsmul_eq_zero {n : ℕ} (hn : 0 < n) (j : ℕ) : j • gen n = 0 ↔ n ∣ j := by
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, gen, AddCircle.addOrderOf_period_div hn]

theorem exists_nsmul_gen {n : ℕ} (hn : 0 < n) {x : I} (hx : n • x = 0) : ∃ j : ℕ, j • gen n = x := by
  obtain ⟨j, -, rfl⟩ := (AddCircle.nsmul_eq_zero_iff hn).1 hx
  refine ⟨j, ?_⟩
  rw [gen, ← AddCircle.coe_nsmul, nsmul_eq_mul]; congr 1; ring

/-! ## Averaging -/

/-- A continuous real cocycle on a compact group is a coboundary. -/
theorem exists_avg {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [FirstCountableTopology K] (F : K → K → ℝ) (hF : Continuous F.uncurry)
    (hc : ∀ g h j, F (g * h) j + F g h = F h j + F g (h * j)) :
    ∃ γ : K → ℝ, Continuous γ ∧ ∀ a b, F a b = γ a + γ b - γ (a * b) := by
  let _ : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := MeasureTheory.Measure.haarMeasure ⊤
  have hμ : μ Set.univ = 1 := MeasureTheory.Measure.haarMeasure_self
  have : IsProbabilityMeasure μ := ⟨hμ⟩
  have hint : ∀ a, Integrable (F a) μ := fun a ↦
    (hF.comp (Continuous.prodMk_right a) : Continuous (F a)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨fun a ↦ ∫ k, F a k ∂μ, ?_, fun a b ↦ ?_⟩
  · simpa using continuous_parametric_integral_of_continuous (μ := μ) hF isCompact_univ
  · have h1 : ∀ k, F (a * b) k = F b k + F a (b * k) - F a b := fun k ↦ by
      linarith [hc a b k]
    have h2 : Integrable (fun k ↦ F a (b * k)) μ :=
      (hF.comp ((Continuous.prodMk_right a).comp (continuous_const_mul b)) :
        Continuous fun k ↦ F a (b * k)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h3 : Integrable (fun k ↦ F b k + F a (b * k)) μ := (hint b).add h2
    simp only [h1]
    rw [integral_sub h3 (integrable_const _), integral_add (hint b) h2,
      integral_mul_left_eq_self (F a) b, integral_const]
    simp; ring

/-- A continuous cocycle that is small on a compact open subgroup is a coboundary there. -/
theorem exists_triv {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [FirstCountableTopology A] (f : A × A → I) (hf : Continuous f)
    (hc : ∀ g h j, f (g * h, j) + f (g, h) = f (h, j) + f (g, h * j))
    (K : Subgroup A) (hKo : IsOpen (K : Set A)) (hKc : IsCompact (K : Set A))
    (hs : ∀ a ∈ K, ∀ b ∈ K, ‖f (a, b)‖ < 1 / 8) :
    ∃ γ : A → I, Continuous γ ∧ ∀ a ∈ K, ∀ b ∈ K, f (a, b) = γ a + γ b - γ (a * b) := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have : FirstCountableTopology K := Topology.IsInducing.subtypeVal.firstCountableTopology
  let F : K → K → ℝ := fun a b ↦ lf (f (a, b))
  have hF : ∀ a b, |F a b| < 1 / 8 := fun a b ↦ by rw [abs_lf]; exact hs _ a.2 _ b.2
  have hFc : Continuous F.uncurry := continuous_iff_continuousAt.2 fun p ↦
    ContinuousAt.comp (f := fun p : K × K ↦ f (p.1, p.2))
      (continuousAt_lf ((hs _ p.1.2 _ p.2.2).trans (by norm_num)))
      (hf.comp (by fun_prop)).continuousAt
  obtain ⟨γ, hγ, h⟩ := exists_avg F hFc fun g h j ↦ by
    have := abs_lt.1 (hF (g * h) j)
    have := abs_lt.1 (hF g h)
    have := abs_lt.1 (hF h j)
    have := abs_lt.1 (hF g (h * j))
    refine eq_of_coe_eq (abs_lt.2 ⟨by linarith, by linarith⟩) ?_
    simp only [F, AddCircle.coe_add, coe_lf, Subgroup.coe_mul]
    exact hc _ _ _
  refine ⟨fun a ↦ if ha : a ∈ K then (γ ⟨a, ha⟩ : I) else 0, ?_, fun a ha b hb ↦ ?_⟩
  · refine continuous_iff_continuousAt.2 fun a ↦ ?_
    by_cases ha : a ∈ K
    · have : Continuous fun k : K ↦ ((γ k : ℝ) : I) := (AddCircle.continuous_mk' _).comp hγ
      have h' : ContinuousOn (fun a ↦ if ha : a ∈ K then (γ ⟨a, ha⟩ : I) else 0) K := by
        rw [continuousOn_iff_continuous_domRestrict]
        convert this using 1
        funext k; simp [Set.domRestrict, k.2]
      exact h'.continuousAt (hKo.mem_nhds ha)
    · refine (continuousAt_const (y := (0 : I))).congr ?_
      filter_upwards [(K.isClosed_of_isOpen hKo).isOpen_compl.mem_nhds ha] with b hb
      rw [dite_eq_right (show b ∉ K from hb)]
  · simp only [dite_eq_left ha, dite_eq_left hb, dite_eq_left (mul_mem ha hb)]
    rw [← AddCircle.coe_add, ← AddCircle.coe_sub, ← coe_lf (f (a, b))]
    exact congrArg _ (h ⟨a, ha⟩ ⟨b, hb⟩)

end

end KernelCore.Br
end
