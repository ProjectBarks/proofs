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

public import ThinPart.GapTheory.AdjCartan
public import ThinPart.GapTheory.FullReduction
public import ThinPart.Shared.Defs
public import TauCeti.MeasureTheory.Group.FundamentalDomain
public import TauCeti.MeasureTheory.Group.ModularCharacter

@[expose] public section

set_option linter.all false

/-!
# Borel density for lattices in the adjoint group
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Matrix MeasureTheory Set ThinPart Shared
open scoped ENNReal Pointwise

/-- A Haar measure on a group with a lattice is right invariant. -/
theorem isMulRightInvariant_of_lattice {G Γ : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [Group Γ] [Countable Γ] [MulAction Γ G]
    [MeasurableConstSMul Γ G] {μ : Measure G} [μ.IsHaarMeasure] [SMulInvariantMeasure Γ G μ]
    {D : Set G} (hD : IsFundamentalDomain Γ D μ) (hfin : μ D ≠ ∞) (j : Γ →* G)
    (hj : ∀ (γ : Γ) (x : G), γ • x = j γ * x) : μ.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have h0 : μ D ≠ 0 := hD.measure_ne_zero (NeZero.ne μ)
    have hD' : IsFundamentalDomain Γ ((· * g) ⁻¹' D) μ :=
      hD.preimage_of_equiv (Measure.quasiMeasurePreserving_mul_right_of_regular μ g)
        Function.bijective_id fun γ x => by simp [hj, mul_assoc]
    have e := (MeasurableEquiv.mulRight g).map_apply (μ := μ) D
    rw [MeasurableEquiv.coe_mulRight] at e
    obtain ⟨a, ha⟩ : ∃ a : NNReal, Measure.map (· * g) μ = a • μ :=
      ⟨_, Measure.isMulLeftInvariant_eq_smul _ _⟩
    rw [ha, _root_.smul_apply, hD'.measure_eq hD, ENNReal.smul_def, smul_eq_mul] at e
    have : (a : ℝ≥0∞) * μ D = 1 * μ D := by rw [e, one_mul]
    rw [ENNReal.mul_left_inj h0 hfin, ENNReal.coe_eq_one] at this
    rw [ha, this, one_smul]

variable {n : ℕ} {c : Bracket n ℝ}

theorem secondCountable_adj (hc : IsSemisimple c) : SecondCountableTopology (AdjointGroup c) :=
  haveI : SecondCountableTopology (Mat n ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  (OrbitGeom.isClosedEmbedding_mat hc).isInducing.secondCountableTopology

theorem locallyCompact_adj (hc : IsSemisimple c) : LocallyCompactSpace (AdjointGroup c) :=
  haveI : LocallyCompactSpace (Mat n ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℝ))
  (OrbitGeom.isClosedEmbedding_mat hc).locallyCompactSpace

/-- Chosen self-adjoint coordinates. -/
noncomputable def coords (A : Amb) : Coords A.c := (nonempty_coords A.adm.2.1).some

/-- The Cartan family of the ambient group. -/
noncomputable def cartanFam (A : Amb) := (coords A).fam A.adm

theorem lieSpan_cartanFam (A : Amb) : lieSpan (cartanFam A).A = (coords A).L :=
  (coords A).lieSpan_fam A.adm

section Inst

variable {A : Amb}

theorem countable_lat (Λ : Lat A) : Countable Λ.Γ :=
  haveI := secondCountable_adj A.adm.2.1
  haveI := Λ.discrete
  TopologicalSpace.separableSpace_iff_countable.1 inferInstance

theorem isMulRightInvariant_lat (Λ : Lat A) : A.μ.IsMulRightInvariant :=
  haveI := secondCountable_adj A.adm.2.1
  haveI := locallyCompact_adj A.adm.2.1
  haveI := A.haar.1
  haveI := countable_lat Λ
  isMulRightInvariant_of_lattice Λ.dom Λ.fin Λ.Γ.subtype fun _ _ => rfl

theorem latData (Λ : Lat A) : LatData Λ.Γ.subtype A.μ Λ.F :=
  haveI := A.haar.1
  haveI := countable_lat Λ
  ⟨Λ.dom, Λ.dom.measure_ne_zero (NeZero.ne _), Λ.fin, fun _ _ => rfl⟩

end Inst

/-- **Borel density** for a countable group acting by left translations with a fundamental
domain of finite measure. -/
theorem Coords.ad_mem_span (K : Coords c) (hc : IsAdmissible c) {Γ : Type*} [Group Γ]
    [Countable Γ] [MulAction Γ (AdjointGroup c)] [MeasurableConstSMul Γ (AdjointGroup c)]
    {μ : Measure (AdjointGroup c)} [SMulInvariantMeasure Γ (AdjointGroup c) μ]
    [μ.IsMulRightInvariant] {D : Set (AdjointGroup c)} {j : Γ →* AdjointGroup c}
    (h : LatData j μ D) (v : Vec n ℝ) :
    ad c v ∈ Submodule.span ℝ (Set.range fun g => mat (j g)) := by
  have h1 := h.der_mem_envTop (K.fam hc) (Transport.refl K.rep) K.measurable_rep
    (X := K.adK v) (by rw [K.lieSpan_fam]; exact K.adK_mem v)
  have h2 : envTop ℝ (K.rep.comp j) ≤
      (Submodule.span ℝ (Set.range fun g => mat (j g))).map K.cj.toLinearMap := by
    rw [envTop, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨g, rfl⟩, rfl⟩
  obtain ⟨X, hX, e⟩ := h2 h1
  rwa [← K.cj_injective (a₁ := X) (a₂ := ad c v) e]

/-- **Borel density.** -/
theorem density (A : Amb) : DensityC A := by
  intro Λ H hH v
  have := A.haar.1
  have := countable_lat Λ
  have := isMulRightInvariant_lat Λ
  have hD := Λ.dom.subgroup_iUnion_out_inv_smul H
  have hfin : A.μ (⋃ q : Λ.Γ ⧸ H, ((q.out : Λ.Γ))⁻¹ • Λ.F) ≠ ∞ := by
    have := Fintype.ofFinite (Λ.Γ ⧸ H)
    refine ne_top_of_le_ne_top ?_ (measure_iUnion_le _)
    simp only [measure_smul, tsum_fintype, Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) Λ.fin
  have hL : LatData (Λ.Γ.subtype.comp H.subtype) A.μ _ :=
    ⟨hD, hD.measure_ne_zero (NeZero.ne _), hfin, fun _ _ => rfl⟩
  refine Submodule.span_mono ?_ ((coords A).ad_mem_span A.adm hL v)
  rintro _ ⟨g, rfl⟩
  exact ⟨g, g.2, rfl⟩

end GapTheory
