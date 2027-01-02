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

public import ThinPart.GapTheory.Schur

@[expose] public section

set_option linter.all false

/-!
# From a gap for each stabilizer to a gap for families

The mass of an equivariant family over a fundamental domain of `Γ` is the sum, over the orbits
of labels, of the integral of one component over a fundamental domain of the stabilizer.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open MeasureTheory Set MulAction
open scoped ENNReal Pointwise

variable {Γ X Z : Type*} [Group Γ] [Countable Γ] [MeasurableSpace X] [MulAction Γ X]
  [MulAction Γ Z] [MeasurableConstSMul Γ X] {μ : Measure X} [SMulInvariantMeasure Γ X μ]
  {D : Set X}

variable (Γ) in
/-- An element carrying `z` to a point `w` of its orbit. -/
noncomputable def orbRep (z : Z) (w : orbit Γ z) : Γ := w.2.choose

theorem orbRep_smul (z : Z) (w : orbit Γ z) : orbRep Γ z w • z = w := w.2.choose_spec

instance countable_orbit (z : Z) : Countable (orbit Γ z) :=
  (Set.countable_range fun g : Γ => g • z).to_subtype

variable (Γ) in
/-- The fundamental domain of the stabilizer of `z` assembled from translates of `D`. -/
noncomputable def stabDom (D : Set X) (z : Z) : Set X := ⋃ w : orbit Γ z, (orbRep Γ z w)⁻¹ • D

theorem orbRep_inv_inj {z : Z} {w w' : orbit Γ z}
    (h : (orbRep Γ z w)⁻¹ = (orbRep Γ z w')⁻¹) : w = w' := by
  apply Subtype.ext
  rw [← orbRep_smul z w, ← orbRep_smul z w', inv_injective h]

theorem isFundamentalDomain_stabDom (hD : IsFundamentalDomain Γ D μ) (z : Z) :
    IsFundamentalDomain (stabilizer Γ z) (stabDom Γ D z) μ := by
  refine IsFundamentalDomain.mk''
    (NullMeasurableSet.iUnion fun w => hD.nullMeasurableSet_smul _) ?_ ?_ ?_
  · filter_upwards [hD.ae_covers] with x ⟨g, hg⟩
    let w : orbit Γ z := ⟨g • z, mem_orbit z g⟩
    have hmem : (orbRep Γ z w)⁻¹ * g ∈ stabilizer Γ z := by
      rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, orbRep_smul]
    refine ⟨⟨_, hmem⟩, mem_iUnion.2 ⟨w, ?_⟩⟩
    rw [mem_smul_set_iff_inv_smul_mem, inv_inv, Subgroup.smul_def, smul_smul,
      mul_inv_cancel_left]
    exact hg
  · intro h hh
    change μ ((h : Γ) • stabDom Γ D z ∩ stabDom Γ D z) = 0
    rw [stabDom, smul_set_iUnion, iUnion_inter]
    refine measure_iUnion_null fun w => ?_
    rw [inter_iUnion]
    refine measure_iUnion_null fun w' => ?_
    rw [smul_smul]
    refine hD.aedisjoint (i := (h : Γ) * (orbRep Γ z w)⁻¹) (j := (orbRep Γ z w')⁻¹) fun e => hh ?_
    have hw : w = w' := by
      apply Subtype.ext
      have e' : orbRep Γ z w * (h : Γ)⁻¹ = orbRep Γ z w' := by
        rw [← inv_inj, ← e]; simp
      rw [← orbRep_smul z w, ← orbRep_smul z w', ← e', mul_smul,
        mem_stabilizer_iff.1 (inv_mem h.2)]
    subst hw
    exact Subtype.ext (mul_eq_right.1 e)
  · intro h; exact (measurePreserving_smul (h : Γ) μ).quasiMeasurePreserving

theorem setLIntegral_stabDom (hD : IsFundamentalDomain Γ D μ) (z : Z) (u : X → ℝ≥0∞) :
    ∫⁻ x in stabDom Γ D z, u x ∂μ = ∑' w : orbit Γ z, ∫⁻ x in D, u ((orbRep Γ z w)⁻¹ • x) ∂μ := by
  rw [stabDom, lintegral_iUnion₀ (s := fun w : orbit Γ z => (orbRep Γ z w)⁻¹ • D)
    (fun w => hD.nullMeasurableSet_smul _)
    (fun w w' hww => hD.aedisjoint fun e => hww (orbRep_inv_inj e))]
  exact tsum_congr fun w => ((measurePreserving_smul _ μ).setLIntegral_comp_emb
    (measurableEmbedding_const_smul _) _ _).symm

/-- The sum over one orbit, integrated over `D`, is the integral of one component over any
fundamental domain of the stabilizer. -/
theorem tsum_orbit_eq (hD : IsFundamentalDomain Γ D μ) {f : Z → X → ℝ≥0∞} (hf : EquivFam Γ f)
    (z : Z) {E : Set X} (hE : IsFundamentalDomain (stabilizer Γ z) E μ) :
    ∑' w : orbit Γ z, ∫⁻ x in D, f w x ∂μ = ∫⁻ x in E, f z x ∂μ := by
  rw [← (isFundamentalDomain_stabDom hD z).setLIntegral_eq hE (f z) fun h x => ?_,
    setLIntegral_stabDom hD]
  · refine tsum_congr fun w => lintegral_congr fun x => ?_
    rw [← hf (orbRep Γ z w)⁻¹, ← orbRep_smul z w, inv_smul_smul]
  · have := hf h z x
    rwa [mem_stabilizer_iff.1 h.2] at this

/-- Decomposition of the mass along orbits of labels. -/
theorem mass_eq_tsum_orbits {P : Z → Prop} (hP : {z | P z}.Countable)
    (hPi : ∀ (g : Γ) z, P z → P (g • z)) {f : Z → X → ℝ≥0∞} (hf : ∀ z, Measurable (f z))
    (h0 : ∀ z, ¬ P z → ∀ x, f z x = 0) (ν : Measure X) :
    mass ν f = ∑' o : {o : orbitRel.Quotient Γ Z // P o.out},
      ∑' w : orbit Γ o.1.out, ∫⁻ x, f w x ∂ν := by
  have hc : Countable {z // P z} := hP
  let e : (Σ o : {o : orbitRel.Quotient Γ Z // P o.out}, orbit Γ o.1.out) ≃ {z // P z} :=
    { toFun := fun p => ⟨p.2, by
        obtain ⟨g, hg⟩ := p.2.2
        rw [← hg]; exact hPi g _ p.1.2⟩
      invFun := fun z =>
        ⟨⟨Quotient.mk'' z.1, by
            obtain ⟨g, hg⟩ : (Quotient.mk'' z.1 : orbitRel.Quotient Γ Z).out ∈ orbit Γ z.1 :=
              Quotient.mk_out (s := orbitRel Γ Z) z.1
            rw [← hg]; exact hPi g _ z.2⟩,
          ⟨z.1, mem_orbit_symm.1 (Quotient.mk_out (s := orbitRel Γ Z) z.1)⟩⟩
      left_inv := by
        rintro ⟨⟨o, ho⟩, w, hw⟩
        have : (Quotient.mk'' w : orbitRel.Quotient Γ Z) = o :=
          (Quotient.sound' hw).trans (Quotient.out_eq' o)
        subst this; rfl
      right_inv := fun z => rfl }
  unfold mass
  have e1 : ∀ x, ∑' z, f z x = ∑' z : {z // P z}, f z x := fun x =>
    tsum_eq_tsum_subtype fun z hz => h0 z hz _
  simp_rw [e1]
  rw [lintegral_tsum (f := fun (z : {z // P z}) => f z) fun z => (hf z).aemeasurable, ← e.tsum_eq, tsum_sigma']
  rfl

/-- A gap for the stabilizers of single labels gives a gap for families. -/
theorem gap_of_stab (hD : IsFundamentalDomain Γ D μ) {P : Z → Prop} (hP : {z | P z}.Countable)
    (hPi : ∀ (g : Γ) z, P z → P (g • z)) {q : ℝ≥0∞} (op : (X → ℝ≥0∞) → X → ℝ≥0∞)
    (hop : ∀ u, Measurable u → Measurable (op u))
    (heq : ∀ f : Z → X → ℝ≥0∞, EquivFam Γ f → EquivFam Γ fun z => op (f z))
    (hop0 : ∀ x, op (fun _ => 0) x = 0)
    (hgap : ∀ z, P z → ∀ E : Set X, IsFundamentalDomain (stabilizer Γ z) E μ →
      ∀ Y : Set X, MeasurableSet Y → (∀ g ∈ stabilizer Γ z, ∀ x, g • x ∈ Y ↔ x ∈ Y) →
      ∫⁻ x in E, Y.indicator 1 x ∂μ ≠ ∞ →
      ∫⁻ x in E, op (Y.indicator 1) x ^ 2 ∂μ ≤ q * ∫⁻ x in E, Y.indicator 1 x ∂μ)
    (Y : Z → Set X) (hm : ∀ z, MeasurableSet (Y z)) (he : EquivSets Γ Y)
    (hY : ∀ z, (Y z).Nonempty → P z) (hfin : mass (μ.restrict D) (indFam Y) ≠ ∞) :
    mass (μ.restrict D) (fun z x => op (indFam Y z) x ^ 2) ≤
      q * mass (μ.restrict D) (indFam Y) := by
  have hfm : ∀ z, Measurable (indFam Y z) := fun z => measurable_one.indicator (hm z)
  have hz0 : ∀ z, ¬ P z → indFam Y z = fun _ => 0 := fun z hz => by
    funext x; exact indicator_of_notMem (fun hx => hz (hY z ⟨x, hx⟩)) _
  have h0 : ∀ z, ¬ P z → ∀ x, indFam Y z x = 0 := fun z hz x => by rw [hz0 z hz]
  have h1 : ∀ z, ¬ P z → ∀ x, op (indFam Y z) x ^ 2 = 0 := fun z hz x => by
    rw [hz0 z hz, hop0]; simp
  have hE := fun z : Z => isFundamentalDomain_stabDom (Γ := Γ) hD z
  rw [mass_eq_tsum_orbits hP hPi hfm h0] at hfin ⊢
  rw [mass_eq_tsum_orbits hP hPi (fun z => (hop _ (hfm z)).pow_const 2) h1,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun o => ?_
  have hle := (le_tsum _ o).trans_lt hfin.lt_top
  have a1 := tsum_orbit_eq hD he.indFam o.1.out (hE _)
  have a2 := tsum_orbit_eq hD (f := fun z x => op (indFam Y z) x ^ 2)
    (fun g z x => by simp only [heq _ he.indFam g z x]) o.1.out (hE _)
  rw [a1] at hle ⊢
  rw [a2]
  refine hgap _ o.2 _ (hE _) _ (hm _) (fun g hg x => ?_) hle.ne
  have := he g o.1.out x
  rwa [mem_stabilizer_iff.1 hg] at this

end GapTheory
