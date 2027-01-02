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

public import ThinPart.GapTheory.Orbits

@[expose] public section

set_option linter.all false

/-!
# The right-translation walk on a group

A countable group `Γ` acts on a group `G` by left translation through a homomorphism `ι`.
The pseudometric on `G` comes from a length function `len`, typically `len g = d(o, g o)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open MeasureTheory Set MulAction
open scoped ENNReal

/-- A length function on a group. -/
structure Len (G : Type*) [Group G] where
  len : G → ℝ
  len_one : len 1 = 0
  len_inv : ∀ g, len g⁻¹ = len g
  len_mul : ∀ g h, len (g * h) ≤ len g + len h

namespace Len

variable {G : Type*} [Group G] (l : Len G)

/-- The left-invariant pseudometric `d(x, y) = len (x⁻¹ y)`. -/
abbrev toPDist : PDist G where
  dst x y := l.len (x⁻¹ * y)
  dst_self x := by simp [l.len_one]
  dst_comm x y := by rw [← l.len_inv]; simp
  dst_triangle x y z := by simpa [mul_assoc] using l.len_mul (x⁻¹ * y) (y⁻¹ * z)

theorem len_nonneg (g : G) : 0 ≤ l.len g := by
  have := l.len_mul g g⁻¹
  rw [mul_inv_cancel, l.len_one, l.len_inv] at this; linarith


end Len

section Walk

variable {Γ G : Type*} [Group Γ] [Group G] [Countable Γ] [MulAction Γ G] [MeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableInv G] [MeasurableConstSMul Γ G]
  {μ : Measure G} [SMulInvariantMeasure Γ G μ] [μ.IsMulRightInvariant] {D : Set G}

/-- Right translation by a random element with symmetric law `φ`. -/
noncomputable def rightWalk (ι : Γ →* G) (hι : ∀ (γ : Γ) (x : G), γ • x = ι γ * x)
    (hD : IsFundamentalDomain Γ D μ) (φ : Measure G) [IsProbabilityMeasure φ]
    [φ.IsInvInvariant] : Walk Γ G G (μ.restrict D) where
  φ := φ
  prob := inferInstance
  mv ω x := x * ω
  inv := Inv.inv
  meas_mv := measurable_snd.mul measurable_fst
  inv_pres h hh := (Measure.measurePreserving_inv φ).lintegral_comp hh
  mv_inv ω x := by simp
  inv_mv ω x := by simp
  comm ω γ x := by simp [hι, mul_assoc]
  pres ω f _ hf := setLIntegral_comp_of_comm hD (MeasurableEquiv.mulRight ω)
    (measurePreserving_mul_right μ ω) (fun γ x => by simp [hι, mul_assoc]) f hf

/-- The gap for each stabilizer, measured on fundamental domains, gives a `GapOp` for the
right-translation walk. -/
noncomputable def rightGapOp {Z : Type*} [MulAction Γ Z] [PDist G] (ι : Γ →* G)
    (hι : ∀ (γ : Γ) (x : G), γ • x = ι γ * x)
    (hD : IsFundamentalDomain Γ D μ) [SFinite (μ.restrict D)] (φ : Measure G)
    [IsProbabilityMeasure φ] [φ.IsInvInvariant] {P : Z → Prop} (hP : {z | P z}.Countable)
    (hPi : ∀ (g : Γ) z, P z → P (g • z)) {r : ℝ} {q : ℝ≥0∞}
    (hr : ∀ᵐ ω ∂φ, ∀ x, dst x (x * ω) ≤ r)
    (hgap : ∀ z, P z → ∀ E : Set G, IsFundamentalDomain (stabilizer Γ z) E μ →
      ∀ Y : Set G, MeasurableSet Y → (∀ g ∈ stabilizer Γ z, ∀ x, g • x ∈ Y ↔ x ∈ Y) →
      ∫⁻ x in E, Y.indicator 1 x ∂μ ≠ ∞ →
      ∫⁻ x in E, (∫⁻ ω, Y.indicator 1 (x * ω) ∂φ) ^ 2 ∂μ ≤ q * ∫⁻ x in E, Y.indicator 1 x ∂μ) :
    GapOp Γ (μ.restrict D) P r q :=
  let W := rightWalk ι hι hD φ
  W.gapOp hP hr (gap_of_stab hD hP hPi W.avg (fun _ => W.meas_avg) (fun _ => W.avg_equiv)
    (fun x => by simp [Walk.avg]) hgap)

end Walk

/-- Finiteness of the set of short elements for a discrete subgroup. -/
theorem finite_short_of_discrete {Γ G : Type*} [Group Γ] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (l : Len G) [PDist G]
    (hl : ∀ x y, dst x y = l.len (x⁻¹ * y)) [MulAction Γ G] (ι : Γ →* G)
    (hinj : Function.Injective ι) (hι : ∀ (γ : Γ) (x : G), γ • x = ι γ * x)
    (hdisc : IsClosed (Set.range ι) ∧ DiscreteTopology (Set.range ι))
    (hcpt : ∀ R, IsCompact {g | l.len g ≤ R}) (R : ℝ) (x : G) : (short Γ R x).Finite := by
  have hK : IsCompact ((fun g => x * g * x⁻¹) '' {g | l.len g ≤ R}) :=
    (hcpt R).image (by fun_prop)
  have := hdisc.2
  have hF : (((fun g => x * g * x⁻¹) '' {g | l.len g ≤ R}) ∩ Set.range ι).Finite :=
    (hK.inter_right hdisc.1).finite (isDiscrete_iff_discreteTopology.2 this |>.mono inter_subset_right)
  refine (hF.preimage hinj.injOn).subset fun γ hγ => ⟨⟨x⁻¹ * ι γ * x, ?_, by group⟩, γ, rfl⟩
  have : dst x (γ • x) ≤ R := hγ
  rwa [hl, hι, ← mul_assoc] at this

end GapTheory
