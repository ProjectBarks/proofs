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

public import ThinPart.GapTheory.GroupWalk

@[expose] public section

set_option linter.all false

/-!
# Walks with finitely many steps and gaps from displacement bounds

For indicators, a lower bound on the volume of the symmetric difference between a set and one
of finitely many translates gives an `L²` gap for the average over those translates and the
identity.  This is the form in which a Kazhdan pair is used.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open MeasureTheory Set MulAction
open scoped ENNReal symmDiff

/-- The uniform probability measure on a nonempty finite type. -/
noncomputable def unif (Ω : Type*) [Fintype Ω] [MeasurableSpace Ω] : Measure Ω :=
  (Fintype.card Ω : ℝ≥0∞)⁻¹ • Measure.count

theorem lintegral_unif {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (f : Ω → ℝ≥0∞) : ∫⁻ ω, f ω ∂unif Ω = (Fintype.card Ω : ℝ≥0∞)⁻¹ * ∑ ω, f ω := by
  rw [unif, lintegral_smul_measure, lintegral_fintype]; simp

instance {Ω : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] :
    IsProbabilityMeasure (unif Ω) := by
  constructor
  rw [← lintegral_one, lintegral_unif]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

variable {H G Ω : Type*} [Group H] [Group G] [Countable H] [MulAction H G] [MeasurableSpace G]
  [MeasurableMul G] [MeasurableConstSMul H G]
  {μ : Measure G} [SMulInvariantMeasure H G μ] [μ.IsMulRightInvariant] {E : Set G}

theorem setLIntegral_mul_right (hcomm : ∀ (h : H) (x g : G), h • (x * g) = h • x * g)
    (hE : IsFundamentalDomain H E μ) (g : G) (f : G → ℝ≥0∞)
    (hf : ∀ (h : H) x, f (h • x) = f x) : ∫⁻ x in E, f (x * g) ∂μ = ∫⁻ x in E, f x ∂μ :=
  setLIntegral_comp_of_comm hE (MeasurableEquiv.mulRight g) (measurePreserving_mul_right μ g)
    (fun h x => (hcomm h x g).symm) f hf

theorem ind_pair (A B : Set G) (x : G) :
    2 * (A.indicator 1 x * B.indicator 1 x) + (A ∆ B).indicator (1 : G → ℝ≥0∞) x =
      A.indicator 1 x + B.indicator 1 x := by
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb, mem_symmDiff]
  norm_num

theorem ind_mul_le (A B : Set G) (x : G) :
    2 * (A.indicator 1 x * B.indicator 1 x) ≤ A.indicator 1 x + (B.indicator 1 x : ℝ≥0∞) := by
  rw [← ind_pair]; exact le_self_add

/-- **Gap from displacement.**  Let `mv : Ω → G` be a finite family containing `1`.  If some
translate moves at least a fraction `κ` of the `H`-invariant set `Y`, the average of the
indicator of `Y` over the family has squared `L²` norm at most `1 - κ / (2 |Ω|²)` times the
volume of `Y`. -/
theorem gap_of_displacement [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (hcomm : ∀ (h : H) (x g : G), h • (x * g) = h • x * g)
    (hE : IsFundamentalDomain H E μ) (mv : Ω → G) (o : Ω) (ho : mv o = 1) {κ : ℝ≥0∞}
    {Y : Set G} (hY : MeasurableSet Y) (hinv : ∀ (h : H) x, h • x ∈ Y ↔ x ∈ Y)
    (hfin : ∫⁻ x in E, Y.indicator 1 x ∂μ ≠ ∞)
    (hκ : ∃ ω, κ * ∫⁻ x in E, Y.indicator 1 x ∂μ ≤
      ∫⁻ x in E, (Y ∆ ((· * mv ω) ⁻¹' Y)).indicator 1 x ∂μ) :
    ∫⁻ x in E, (∫⁻ ω, Y.indicator 1 (x * mv ω) ∂unif Ω) ^ 2 ∂μ ≤
      (1 - κ / (2 * (Fintype.card Ω : ℝ≥0∞) ^ 2)) * ∫⁻ x in E, Y.indicator 1 x ∂μ := by
  classical
  set N := ∫⁻ x in E, Y.indicator 1 x ∂μ with hN
  set A : Ω → Set G := fun ω => (· * mv ω) ⁻¹' Y with hA
  have hAm : ∀ ω, MeasurableSet (A ω) := fun ω => measurable_mul_const _ hY
  have hum : ∀ ω, Measurable ((A ω).indicator (1 : G → ℝ≥0∞)) := fun ω =>
    measurable_one.indicator (hAm ω)
  have hAo : A o = Y := by simp [hA, ho]
  have hind : ∀ (h : H) x, Y.indicator (1 : G → ℝ≥0∞) (h • x) = Y.indicator 1 x := fun h x => by
    by_cases hx : x ∈ Y
    · simp [hx, (hinv h x).2 hx]
    · simp [hx, mt (hinv h x).1 hx]
  have hNA : ∀ ω, ∫⁻ x in E, (A ω).indicator 1 x ∂μ = N := fun ω =>
    setLIntegral_mul_right hcomm hE (mv ω) (Y.indicator 1) hind
  set I : Ω → Ω → ℝ≥0∞ := fun a b =>
    ∫⁻ x in E, (A a).indicator 1 x * (A b).indicator 1 x ∂μ with hI
  have hsum : ∀ a b, ∫⁻ x in E, (A a).indicator 1 x + (A b).indicator 1 x ∂μ = 2 * N := by
    intro a b; rw [lintegral_add_left (hum a), hNA, hNA, two_mul]
  have hIle : ∀ a b, I a b ≤ N := by
    intro a b
    have : 2 * I a b ≤ 2 * N := by
      rw [← hsum a b, hI, ← lintegral_const_mul' _ _ (by simp)]
      exact lintegral_mono (ind_mul_le _ _)
    exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 this
  obtain ⟨ω, hω⟩ := hκ
  have hIω : 2 * I o ω + κ * N ≤ 2 * N := by
    rw [← hsum o ω]
    calc 2 * I o ω + κ * N ≤ 2 * I o ω + ∫⁻ x in E, (A o ∆ A ω).indicator 1 x ∂μ := by
          rw [hAo]; gcongr
      _ = ∫⁻ x in E, 2 * ((A o).indicator 1 x * (A ω).indicator 1 x) +
            (A o ∆ A ω).indicator 1 x ∂μ := by
          rw [lintegral_add_right _ (measurable_one.indicator ((hAm o).symmDiff (hAm ω))),
            lintegral_const_mul' _ _ (by simp)]
      _ = _ := lintegral_congr (ind_pair _ _)
  set m : ℝ≥0∞ := (Fintype.card Ω : ℝ≥0∞) with hm
  have hm0 : m ≠ 0 := by
    have : Nonempty Ω := ⟨o⟩; simp [hm]
  have hmt : m ≠ ∞ := ENNReal.natCast_ne_top _
  have htot : ∫⁻ x in E, (∑ ω, (A ω).indicator 1 x) ^ 2 ∂μ = ∑ a, ∑ b, I a b := by
    simp_rw [sq, Finset.sum_mul_sum]
    have hp : ∀ a b, Measurable fun x => (A a).indicator (1 : G → ℝ≥0∞) x *
        (A b).indicator 1 x := fun a b => (hum a).mul (hum b)
    rw [lintegral_finsetSum _ fun a _ => Finset.measurable_fun_sum _ fun b _ => hp a b]
    exact Finset.sum_congr rfl fun a _ => lintegral_finsetSum _ fun b _ => hp a b
  have hbound : 2 * ∑ a, ∑ b, I a b + κ * N ≤ 2 * (m ^ 2 * N) := by
    have hrow : ∀ a, ∑ b, I a b ≤ m * N := fun a =>
      (Finset.sum_le_sum fun b _ => hIle a b).trans (by simp [hm])
    have hrowo : 2 * ∑ b, I o b + κ * N ≤ 2 * (m * N) := by
      have : (m * N) = N + ∑ b ∈ Finset.univ.erase ω, N := by
        rw [Finset.add_sum_erase _ (fun _ => N) (Finset.mem_univ ω)]; simp [hm]
      rw [this, ← Finset.add_sum_erase _ _ (Finset.mem_univ ω)]
      calc 2 * (I o ω + ∑ b ∈ Finset.univ.erase ω, I o b) + κ * N
          = (2 * I o ω + κ * N) + 2 * ∑ b ∈ Finset.univ.erase ω, I o b := by ring
        _ ≤ 2 * N + 2 * ∑ b ∈ Finset.univ.erase ω, N := by
          gcongr with b; exact hIle o b
        _ = _ := by ring
    have : m ^ 2 * N = m * N + ∑ a ∈ Finset.univ.erase o, m * N := by
      rw [Finset.add_sum_erase _ (fun _ => m * N) (Finset.mem_univ o)]; simp [hm]; ring
    rw [this, ← Finset.add_sum_erase _ _ (Finset.mem_univ o)]
    calc 2 * (∑ b, I o b + ∑ a ∈ Finset.univ.erase o, ∑ b, I a b) + κ * N
        = (2 * ∑ b, I o b + κ * N) + 2 * ∑ a ∈ Finset.univ.erase o, ∑ b, I a b := by ring
      _ ≤ 2 * (m * N) + 2 * ∑ a ∈ Finset.univ.erase o, m * N := by
        gcongr with a; exact hrow a
      _ = _ := by ring
  have havg : ∫⁻ x in E, (∫⁻ ω, Y.indicator 1 (x * mv ω) ∂unif Ω) ^ 2 ∂μ =
      (m ^ 2)⁻¹ * ∑ a, ∑ b, I a b := by
    rw [← htot, ← lintegral_const_mul' _ _ (by simp [hm0])]
    refine lintegral_congr fun x => ?_
    rw [lintegral_unif, mul_pow, ENNReal.inv_pow]; rfl
  rw [havg]
  set T := ∑ a, ∑ b, I a b
  have hM0 : m ^ 2 ≠ 0 := pow_ne_zero _ hm0
  have hMt : m ^ 2 ≠ ∞ := ENNReal.pow_ne_top hmt
  have h2M0 : 2 * m ^ 2 ≠ 0 := mul_ne_zero (by simp) hM0
  have h2Mt : 2 * m ^ 2 ≠ ∞ := ENNReal.mul_ne_top (by simp) hMt
  have hκN : κ * N ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp)
    (ENNReal.mul_ne_top hMt hfin)) (le_add_self.trans hbound)
  rw [← ENNReal.mul_le_mul_iff_right h2M0 h2Mt]
  refine ENNReal.le_of_add_le_add_right hκN (le_trans ?_ (?_ : 2 * (m ^ 2 * N) ≤ _))
  · convert hbound using 2
    rw [mul_assoc, ← mul_assoc (m ^ 2), ENNReal.mul_inv_cancel hM0 hMt, one_mul]
  · rw [ENNReal.sub_mul (fun _ _ => hfin), ENNReal.mul_sub (fun _ _ => h2Mt), one_mul]
    have : 2 * m ^ 2 * (κ / (2 * m ^ 2) * N) = κ * N := by
      rw [← mul_assoc, ENNReal.mul_div_cancel h2M0 h2Mt]
    rw [this, ← mul_assoc]
    exact le_tsub_add

end GapTheory
