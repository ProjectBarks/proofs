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

public import ThinPart.Definitions
public import ThinPart.Shared.Defs
public import ThinPart.GapTheory.AssemblyE

@[expose] public section

set_option linter.all false

/-!
# Deduction of the main theorem from the top-level contracts
-/

set_option autoImplicit false

namespace ThinPart

open MeasureTheory
open scoped ENNReal

/-- The statement of the main theorem. -/
abbrev PowerSaving : Prop :=
    ∀ (n : ℕ) (c : Bracket n ℝ), IsAdmissible c →
    ∀ K : Subgroup (AdjointGroup c), IsMaxCompact K →
    ∀ μ : Measure (AdjointGroup c), IsNormalizedHaar c μ →
    ∀ Q : Mat n ℝ, IsInvMetric c K Q → IsNormalizedMetric c K μ Q →
    ∃ α β V₀ : ℝ, 0 < α ∧ 0 < β ∧ 0 < V₀ ∧
      ∀ Γ : Subgroup (AdjointGroup c), ContainsCongruenceSubgroup c Γ →
      DiscreteTopology Γ →
      ∀ F : Set (AdjointGroup c), IsFundamentalDomain Γ F μ → μ F ≠ ∞ →
        V₀ ≤ (μ F).toReal →
        μ (F ∩ thinPart c K Q Γ (β * Real.log (μ F).toReal)) ≤
          ENNReal.ofReal ((μ F).toReal ^ (1 - α))

end ThinPart

namespace Shared

open MeasureTheory ThinPart Real
open scoped ENNReal

/-- The bound in one ambient group. -/
theorem Amb.power_saving (A : Amb) (hrat : RationalC A) (hred : ReductionC A)
    (hdeg : DegreeC A) (hgood : GoodC A) :
    ∃ α β V₀ : ℝ, 0 < α ∧ 0 < β ∧ 0 < V₀ ∧ ∀ P : Arith A, V₀ ≤ P.vol.toReal →
      A.μ (P.F ∩ thinPart A.c A.K A.Q P.Γ (β * log P.vol.toReal)) ≤
        ENNReal.ofReal (P.vol.toReal ^ (1 - α)) := by
  obtain ⟨q, C₁, α₀, hC₁, hα₀, hg⟩ := hgood
  obtain ⟨C₂, δ, hC₂, hδ, hr⟩ := hred q
  obtain ⟨η, c, C₃, D₀, hη, hc, hC₃, hd⟩ := hdeg
  obtain ⟨C, hC, hsub⟩ := OrbitGeom.exists_thinPart_subset A.adm.2.1 A.maxc A.metric
  let r : ∀ P : Arith A, Rat P := fun P => (hrat P).some
  obtain ⟨α, β, V₀, hα, hβ, hV₀, h⟩ := GapTheory.power_saving_of_bounds' (ι := Arith A)
    (fun P => P.vol) (fun P => P.deg) (fun P => P.deg ≤ D₀)
    (fun P R => P.meas (P.thin R)) (fun P R => P.meas ((r P).good q R)) (D₀ := D₀)
    hC₁ hα₀ hC₂.le hδ hC₃ hc hη (fun P => P.fin) (fun P => Nat.cast_nonneg _)
    (fun P a b hab => measure_mono fun x ⟨g, hg, hx⟩ => ⟨g, hg, hx.trans hab⟩)
    (fun P R => (measure_mono (Set.subset_univ _)).trans_eq (Measure.restrict_apply_univ _))
    (fun P R hR => hg P (r P) R hR) (fun P R L hR hL => hr P (r P) R L hR hL)
    (fun P h => h) (fun P h => (hd P (r P)).resolve_left h)
  refine ⟨α, β / C, max V₀ (exp (C / β)), hα, by positivity, lt_max_of_lt_left hV₀,
    fun P hP => ?_⟩
  have h1 : V₀ ≤ P.vol.toReal := (le_max_left _ _).trans hP
  have h2 : exp (C / β) ≤ P.vol.toReal := (le_max_right _ _).trans hP
  have h3 : C / β ≤ log P.vol.toReal := (le_log_iff_exp_le ((exp_pos _).trans_le h2)).2 h2
  have h4 : C ≤ β * log P.vol.toReal := by
    rw [div_le_iff₀ hβ] at h3; linarith
  have h5 := h P ((ENNReal.ofReal_le_iff_le_toReal P.fin).2 h1)
  refine le_trans ?_ h5
  have hR : 0 ≤ β / C * log P.vol.toReal := by
    have : 0 ≤ log P.vol.toReal := le_trans (by positivity) h3
    positivity
  have hle : C * (β / C * log P.vol.toReal + 1) ≤ 2 * (β * log P.vol.toReal) := by
    have : C * (β / C * log P.vol.toReal + 1) = β * log P.vol.toReal + C := by field_simp
    rw [this]
    linarith
  calc A.μ (P.F ∩ thinPart A.c A.K A.Q P.Γ (β / C * log P.vol.toReal))
      ≤ A.μ (P.F ∩ P.thin (2 * (β * log P.vol.toReal))) := by
        refine measure_mono (Set.inter_subset_inter_right _ ?_)
        rintro x hx
        obtain ⟨g, hg, hx⟩ := hsub P.Γ _ hR hx
        exact ⟨g, hg, hx.trans hle⟩
    _ ≤ P.meas (P.thin (2 * (β * log P.vol.toReal))) := by
        rw [Set.inter_comm]; exact Measure.le_restrict_apply _ _

/-- The main theorem from the top-level contracts. -/
theorem conclude_of_contracts (hrat : ∀ A, RationalC A) (hred : ∀ A, ReductionC A)
    (hdeg : ∀ A, DegreeC A) (hgood : ∀ A, GoodC A) : _root_.ThinPart.PowerSaving := by
  intro n c hadm K hK μ hμ Q hQ hN
  obtain ⟨α, β, V₀, hα, hβ, hV₀, h⟩ := Amb.power_saving ⟨n, c, hadm, K, hK, μ, hμ, Q, hQ, hN⟩
    (hrat _) (hred _) (hdeg _) (hgood _)
  refine ⟨α, β, V₀, hα, hβ, hV₀, ?_⟩
  rintro Γ ⟨k, _, _, D, ck, φ, m, ρ, N, hs, hp, hf, hN0, hcont⟩ hdisc F hF hfin hV
  exact h { Γ := Γ, discrete := hdisc, F := F, dom := hF, fin := hfin, k := k, D := D, ck := ck,
            φ := φ, m := m, ρ := ρ, N := N, simple := hs, proj := hp, faithful := hf,
            N_pos := hN0, contains := hcont } hV

end Shared
