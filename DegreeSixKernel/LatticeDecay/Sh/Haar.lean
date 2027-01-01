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
public import DegreeSixKernel.LatticeDecay.Sh.Rep
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Ambient groups with a proper size function and bi-invariant Haar measure -/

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

open MeasureTheory Measure Filter Topology
open scoped ENNReal NNReal

/-- A locally compact group with a proper continuous size function, all of whose
homomorphisms to `ℝˣ` are trivial. -/
class Amb (G : Type) where
  [grp : Group G]
  [top : TopologicalSpace G]
  [tgrp : IsTopologicalGroup G]
  [t2 : T2Space G]
  [sc : SecondCountableTopology G]
  [ms : MeasurableSpace G]
  [borel : BorelSpace G]
  nrm : G → ℝ
  nrm_one : nrm 1 = 0
  cont_nrm : Continuous nrm
  compact : ∀ r : ℝ, IsCompact {g | nrm g ≤ r}
  perf : ∀ (φ : G →* ℝ) (g : G), φ g = 1

attribute [instance] Amb.grp Amb.top Amb.tgrp Amb.t2 Amb.sc Amb.ms Amb.borel

variable {G : Type} [Amb G]

/-- Size of `g`. -/
abbrev nrm (g : G) : ℝ := Amb.nrm g

theorem nrm_one : nrm (1 : G) = 0 := Amb.nrm_one

theorem cont_nrm : Continuous (nrm (G := G)) := Amb.cont_nrm

/-- The closed ball of radius `r` around `1`. -/
def ball (r : ℝ) : Set G := {g | nrm g ≤ r}

theorem isCompact_ball (r : ℝ) : IsCompact (ball (G := G) r) := Amb.compact r

theorem ball_mem_nhds {r : ℝ} (hr : 0 < r) : ball r ∈ 𝓝 (1 : G) :=
  mem_of_superset ((isOpen_lt cont_nrm continuous_const).mem_nhds
    (show nrm (1 : G) < r by rwa [nrm_one])) fun g hg ↦ le_of_lt (α := ℝ) hg

theorem exists_ball {K : Set G} (hK : IsCompact K) : ∃ r, K ⊆ ball r :=
  (hK.bddAbove_image cont_nrm.continuousOn).imp fun r hr g hg ↦ hr ⟨g, hg, rfl⟩

instance : LocallyCompactSpace G :=
  (isCompact_ball 1).locallyCompactSpace_of_mem_nhds_of_group (ball_mem_nhds one_pos)

/-- A tent bump of radius `r`. -/
def tent (r : ℝ) (g : G) : ℝ := max (r - nrm g) 0

theorem tent_nonneg (r : ℝ) (g : G) : 0 ≤ tent r g := le_max_right _ _

theorem cont_tent (r : ℝ) : Continuous (tent (G := G) r) :=
  (continuous_const.sub cont_nrm).max continuous_const

theorem tent_supp {r : ℝ} {g : G} (h : tent r g ≠ 0) : g ∈ ball r := by
  by_contra h'
  exact h (max_eq_right (sub_nonpos.2 (not_le.1 h').le))

theorem tent_pos {r : ℝ} {g : G} (h : nrm g < r) : 0 < tent r g :=
  lt_max_of_lt_left (sub_pos.2 h)

theorem supp_of_ball {f : G → ℝ} (h : ∃ r, ∀ g, f g ≠ 0 → g ∈ ball r) :
    HasCompactSupport f := h.elim fun r h ↦ HasCompactSupport.intro (isCompact_ball r) fun g hg ↦ by
  by_contra h'; exact hg (h g h')

theorem supp_tent (r : ℝ) : HasCompactSupport (tent (G := G) r) := supp_of_ball ⟨r, fun _ ↦ tent_supp⟩

/-- Haar measure. -/
def haar : Measure G := Measure.haar

instance : (haar (G := G)).IsHaarMeasure := by unfold haar; infer_instance

theorem int_of {f : G → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) : Integrable f haar :=
  hf.integrable_of_hasCompactSupport hs

theorem integral_tent_pos {r : ℝ} (hr : 0 < r) : 0 < ∫ g : G, tent r g ∂haar :=
  (cont_tent r).integral_pos_of_hasCompactSupport_nonneg_nonzero (supp_tent r)
    (tent_nonneg r) (x := 1) (tent_pos (by rwa [nrm_one])).ne'

/-- The modular function, measured on a test function. -/
theorem exists_mod (g : G) : ∃ c : ℝ, ∀ f : G → ℝ, ∫ x, f (x * g) ∂haar = c * ∫ x, f x ∂haar := by
  refine ⟨haarScalarFactor ((haar (G := G)).map (· * g)) haar, fun f ↦ ?_⟩
  have := isMulLeftInvariant_eq_smul ((haar (G := G)).map (· * g)) haar
  have h2 : ∫ x, f x ∂((haar (G := G)).map (· * g)) = ∫ x, f (x * g) ∂haar :=
    (MeasurableEquiv.mulRight g).measurableEmbedding.integral_map f
  rw [← h2]
  conv_lhs => rw [this]
  rw [integral_smul_nnreal_measure]; rfl

/-- The modular function. -/
def modf (g : G) : ℝ := (∫ x, tent 1 (x * g) ∂haar) / ∫ x : G, tent 1 x ∂haar

theorem int_right (g : G) (f : G → ℝ) : ∫ x, f (x * g) ∂haar = modf g * ∫ x, f x ∂haar := by
  obtain ⟨c, hc⟩ := exists_mod g
  rw [modf, hc, hc, mul_div_cancel_right₀ _ (integral_tent_pos one_pos).ne']

/-- The modular function as a homomorphism. -/
def modHom : G →* ℝ where
  toFun := modf
  map_one' := by simp [modf, (integral_tent_pos (G := G) one_pos).ne']
  map_mul' g h := by
    change modf _ = modf g * modf h
    rw [modf, show (fun x ↦ tent 1 (x * (g * h))) = fun x ↦ (fun y ↦ tent 1 (y * h)) (x * g) by
      simp [mul_assoc], int_right g fun y ↦ tent 1 (y * h), mul_div_assoc]; rfl

theorem integral_right (g : G) (f : G → ℝ) : ∫ x, f (x * g) ∂haar = ∫ x, f x ∂haar := by
  rw [int_right, show modf g = 1 from Amb.perf modHom g, one_mul]

theorem integral_left (g : G) (f : G → ℝ) : ∫ x, f (g * x) ∂haar = ∫ x, f x ∂haar :=
  integral_mul_left_eq_self f g

end

end LatticeDecay.Sh
end
