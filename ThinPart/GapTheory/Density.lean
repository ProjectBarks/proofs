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

public import ThinPart.GapTheory.UniformGap

@[expose] public section

set_option linter.all false

/-!
# Borel density from the contracting walk

If a countable group `Γ` acting on `G` by left translations has a fundamental domain of finite
positive measure, every subspace preserved by `Γ` is preserved by the Cartan family.  Indeed,
otherwise the ratios `c(x, x g)` attached to the subspace would be `Γ`-invariant, and by
symmetry the integral of `c(x, x g) + c(x, x g⁻¹)` is at least twice the covolume.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Matrix MeasureTheory Set
open scoped ENNReal

theorem two_le_add_inv {a : ℝ} (ha : 0 < a) : 2 ≤ a + a⁻¹ := by
  have : 0 ≤ (a - 1) ^ 2 / a := by positivity
  have e : (a - 1) ^ 2 / a = a + a⁻¹ - 2 := by field_simp; ring
  linarith

variable {G n ι : Type*} [Group G] [Fintype n] [DecidableEq n] [Fintype ι]
  [MeasurableSpace G] [MeasurableMul G] [MeasurableInv G]

/-- **Borel density.**  A subspace preserved by a subgroup of finite covolume is preserved by
the Cartan family. -/
theorem CartanFam.not_moves_of_lattice {ρ : G →* Matrix n n ℝ} (C : CartanFam ι ρ)
    (hρ : ∀ i j, Measurable fun x => ρ x i j)
    {Γ : Type*} [Group Γ] [Countable Γ] [MulAction Γ G] [MeasurableConstSMul Γ G]
    {μ : Measure G} [SMulInvariantMeasure Γ G μ] [μ.IsMulRightInvariant] {D : Set G}
    (hD : IsFundamentalDomain Γ D μ) (h0 : μ D ≠ 0) (hfin : μ D ≠ ∞)
    (j : Γ →* G) (hj : ∀ (γ : Γ) (x : G), γ • x = j γ * x)
    {W : Submodule ℝ (n → ℝ)} (hW : ∀ γ, Carries ρ (j γ) W W) : ¬ C.Moves W := by
  intro hm
  obtain ⟨F, σ, l, hl0, hl1, hl⟩ := C.exists_walk
  let c : Step F → G → ℝ := fun s x => C.sratio σ W x (x * stepElt C.ex s)
  have hc0 : ∀ s x, 0 < c s x := fun s x => C.sratio_pos σ W _ _
  have hcm : ∀ s, Measurable (c s) := fun s => C.measurable_sratio hρ σ W _
  have hci : ∀ s (γ : Γ) x, c s (γ • x) = c s x := fun s γ x => by
    simp only [c, hj, mul_assoc]; exact C.sratio_carries σ (hW γ) _ _
  let I : Step F → ℝ≥0∞ := fun s => ∫⁻ x in D, ENNReal.ofReal (c s x) ∂μ
  have hinv : ∀ s x, c (flipStep F s) (x * stepElt C.ex s) = (c s x)⁻¹ := fun s x => by
    simp only [c, flipStep, Equiv.coe_fn_mk, stepElt_not, mul_inv_cancel_right, C.sratio_inv]
  have hpair : ∀ s, 2 * μ D ≤ I s + I (flipStep F s) := fun s => by
    have e : I (flipStep F s) =
        ∫⁻ x in D, ENNReal.ofReal (c (flipStep F s) (x * stepElt C.ex s)) ∂μ :=
      (setLIntegral_mul_right (fun h x g => by simp [hj, mul_assoc]) hD (stepElt C.ex s)
        (fun x => ENNReal.ofReal (c (flipStep F s) x)) fun h x => by simp only [hci]).symm
    rw [e]
    change _ ≤ (∫⁻ x in D, ENNReal.ofReal (c s x) ∂μ) + _
    rw [← lintegral_add_left (hcm s).ennreal_ofReal]
    calc 2 * μ D = ∫⁻ _ in D, (2 : ℝ≥0∞) ∂μ := by simp
      _ ≤ _ := lintegral_mono fun x => by
        rw [hinv, ← ENNReal.ofReal_add (hc0 s x).le (inv_pos.2 (hc0 s x)).le]
        exact_mod_cast ENNReal.ofReal_le_ofReal (two_le_add_inv (hc0 s x))
  set N : ℝ := (Fintype.card (Step F) : ℝ) with hNdef
  have hN : 0 < N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  have hup : ∑ s, I s ≤ ENNReal.ofReal (N * l) * μ D := by
    simp only [I]
    rw [← lintegral_finsetSum _ fun s _ => (hcm s).ennreal_ofReal, ← setLIntegral_const]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => (hc0 s x).le]
    exact ENNReal.ofReal_le_ofReal (hl W hm x)
  have hlow : ENNReal.ofReal N * μ D ≤ ∑ s, I s := by
    have h2 : 2 * (ENNReal.ofReal N * μ D) ≤ 2 * ∑ s, I s := by
      calc 2 * (ENNReal.ofReal N * μ D) = ∑ _s : Step F, 2 * μ D := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hNdef,
              ENNReal.ofReal_natCast]; ring
        _ ≤ ∑ s, (I s + I (flipStep F s)) := Finset.sum_le_sum fun s _ => hpair s
        _ = 2 * ∑ s, I s := by
            rw [Finset.sum_add_distrib, Equiv.sum_comp (flipStep F) I, two_mul]
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h2
  have h3 := (ENNReal.mul_le_mul_iff_left h0 hfin).1 (hlow.trans hup)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  nlinarith

end GapTheory
