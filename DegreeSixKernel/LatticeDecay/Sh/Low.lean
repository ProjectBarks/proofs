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
public import DegreeSixKernel.LatticeDecay.Sh.Flow
public import DegreeSixKernel.LatticeDecay.Sh.Gap
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Lower bound for the averaged kernel -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace LatticeDecay.Sh

noncomputable section

open MeasureTheory Filter Topology Finset Matrix

section Abs
variable {G : Type} [Amb G]

theorem ball_mono {x : G} {u v : ℝ} (h : x ∈ ball u) (h' : u ≤ v) : x ∈ ball v :=
  le_trans (α := ℝ) h h'

theorem int_plat_pos {r : ℝ} (hr : 0 ≤ r) : 0 < ∫ g : G, plat r g ∂haar :=
  (cc_plat r).cont.integral_pos_of_hasCompactSupport_nonneg_nonzero (cc_plat r).hasSupp
    (plat_nonneg r) (x := 1) (by rw [plat_eq (show nrm (1 : G) ≤ r by rwa [nrm_one])]; simp)

/-- Lower bound for the kernel from a set of elements that stay small under conjugation. -/
theorem ker_ge {r : ℝ} {S : Set G} (hS : MeasurableSet S) {d c₁ c₂ s t : G}
    (h1 : ∀ e ∈ S, c₁ * e * s⁻¹ ∈ ball r)
    (h2 : ∀ e ∈ S, c₂⁻¹ * (d⁻¹ * e * d) * t ∈ ball r) :
    haar.real S ≤ ker (plat r) (s * d * t) (c₁ * d * c₂) := by
  have ha := cc_plat (G := G) r
  have hcc : Cc fun x ↦ plat r x * plat r ((c₁ * d * c₂)⁻¹ * x * (s * d * t)) :=
    ha.mul_right ((ha.shiftR _).shiftL _).cont
  rw [ker, ← integral_right s⁻¹, ← integral_left c₁]
  set F := fun e ↦ plat r (c₁ * e * s⁻¹) *
    plat r ((c₁ * d * c₂)⁻¹ * (c₁ * e * s⁻¹) * (s * d * t))
  have hF : Integrable F haar := ((hcc.shiftR s⁻¹).shiftL c₁).int
  refine le_trans ?_ (setIntegral_le_integral (s := S) hF
    (ae_of_all _ fun _ ↦ mul_nonneg (plat_nonneg _ _) (plat_nonneg _ _)))
  rw [setIntegral_congr_fun (g := fun _ ↦ (1 : ℝ)) hS fun e he ↦ ?_]
  · simp
  · simp only [F]
    rw [plat_eq (h1 e he), show (c₁ * d * c₂)⁻¹ * (c₁ * e * s⁻¹) * (s * d * t) =
      c₂⁻¹ * (d⁻¹ * e * d) * t by group, plat_eq (h2 e he), mul_one]

/-- For bounded shears and a set `S` of elements that stay bounded under conjugation by `d`,
the averaged kernel on `B d B` is at least the volume of `S`. -/
theorem exists_kavg_ge {Φ : Flow G} (R A : ℝ)
    (hsh : ∀ s, 0 ≤ s → s ≤ 1 → Φ.s₀ s ∈ ball 1 ∧ Φ.s₁ s ∈ ball 1) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ (T : Shift Φ) (S : Set G), MeasurableSet S →
      (∀ e ∈ S, e ∈ ball A ∧ T.d⁻¹ * e * T.d ∈ ball A) →
      ∀ c₁ ∈ ball R, ∀ c₂ ∈ ball R, haar.real S ≤ kavg T (plat r) (c₁ * T.d * c₂) := by
  obtain ⟨r1, h1⟩ := exists_ball_inv (G := G) R
  obtain ⟨r2, h2⟩ := exists_ball_mul (G := G) (max R r1) A
  obtain ⟨r3, h3⟩ := exists_ball_mul (G := G) r2 1
  refine ⟨max r3 0, le_max_right _ _, fun T S hS hA c₁ hc₁ c₂ hc₂ ↦ ?_⟩
  refine le_avg2 (pow_pos T.pos 2) fun i hi j hj ↦ ?_
  obtain ⟨a0, a1⟩ := sh_mem hi
  obtain ⟨b0, b1⟩ := sh_mem hj
  refine ker_ge hS (fun e he ↦ ?_) fun e he ↦ ?_
  · rw [inv_inv]
    exact ball_mono (h3 _ (h2 _ (ball_mono hc₁ (le_max_left _ _)) _ (hA e he).1) _
      (hsh _ b0 b1).2) (le_max_left _ _)
  · exact ball_mono (h3 _ (h2 _ (ball_mono (h1 _ hc₂) (le_max_right _ _)) _ (hA e he).2) _
      (hsh _ a0 a1).1) (le_max_left _ _)

/-- Volume bound from a covering by left translates. -/
theorem vol_le_of_cover {ι : Type*} (I : Finset ι) (f : ι → G) {U S : Set G}
    (hS : IsCompact S) (h : ∀ g ∈ U, ∃ i ∈ I, f i * g ∈ S) :
    haar.real U ≤ I.card * haar.real S := by
  let V : ι → Set G := fun i ↦ (f i * ·) ⁻¹' S
  have hcov : U ⊆ ⋃ i ∈ I, V i := fun g hg ↦ by
    obtain ⟨i, hi, h⟩ := h g hg
    exact Set.mem_iUnion₂.2 ⟨i, hi, h⟩
  have hle : haar U ≤ I.card * haar S := by
    refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
    simp [V]
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (hS.measure_ne_top (μ := haar))) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this

end Abs

end

end LatticeDecay.Sh
end
