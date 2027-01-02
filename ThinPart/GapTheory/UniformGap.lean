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

public import ThinPart.GapTheory.CartanWalk

@[expose] public section

set_option linter.all false

/-!
# The uniform spectral gap (substitute for Lemmas 2.3–2.5 and Proposition 2.6)

For a group `G` with a Cartan family there are `r ≥ 0` and `δ > 0` such that, for every
countable group `Γ` mapping to `G` and every family of labels sent equivariantly to subspaces
of the representation space, the labels in `P` going to subspaces that some member of the
family does not preserve,
there is an averaging operator of step `r` contracting squared `L²` norms by `exp (-δ)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Matrix MeasureTheory Set
open scoped ENNReal

universe u v

/-- Weakening the constants of a `GapOp`. -/
def GapOp.mono {Γ X Z : Type*} [Group Γ] [MulAction Γ X] [MulAction Γ Z] [MeasurableSpace X]
    [PDist X] {ν : Measure X} {P : Z → Prop} {r r' : ℝ} {q q' : ℝ≥0∞} (K : GapOp Γ ν P r q)
    (hr : r ≤ r') (hq : q ≤ q') : GapOp Γ ν P r' q' :=
  { K with
    supp := fun u x h => let ⟨y, hy, hd⟩ := K.supp u x h; ⟨y, hy, hd.trans hr⟩
    gap := fun Y h1 h2 h3 h4 => (K.gap Y h1 h2 h3 h4).trans (by gcongr) }

section Walk

variable {Γ G Ω : Type*} [Group Γ] [Group G] [Countable Γ] [MulAction Γ G] [MeasurableSpace G]
  [MeasurableMul G] [MeasurableConstSMul Γ G] [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
  [MeasurableSingletonClass Ω]
  {μ : Measure G} [SMulInvariantMeasure Γ G μ] [μ.IsMulRightInvariant] {D : Set G}

/-- Right translation by a uniformly chosen member of a finite symmetric family. -/
noncomputable def finWalk (j : Γ →* G) (hj : ∀ (γ : Γ) (x : G), γ • x = j γ * x)
    (hD : IsFundamentalDomain Γ D μ) (mv : Ω → G) (inv : Ω ≃ Ω)
    (hinv : ∀ ω, mv (inv ω) = (mv ω)⁻¹) : Walk Γ G Ω (μ.restrict D) where
  φ := unif Ω
  prob := inferInstance
  mv ω x := x * mv ω
  inv := inv
  meas_mv := measurable_from_prod_countable_right fun ω => measurable_mul_const (mv ω)
  inv_pres h _ := by rw [lintegral_unif, lintegral_unif, Equiv.sum_comp inv h]
  mv_inv ω x := by simp [hinv]
  inv_mv ω x := by simp [hinv]
  comm ω γ x := by simp [hj, mul_assoc]
  pres ω f _ hf := setLIntegral_comp_of_comm hD (MeasurableEquiv.mulRight (mv ω))
    (measurePreserving_mul_right μ _) (fun γ x => by simp [hj, mul_assoc]) f hf

end Walk

/-- Flipping the direction of a step. -/
def flipStep {ι : Type*} (F : Finset (ι × ℝ)) : Step F ≃ Step F where
  toFun s := (s.1, !s.2)
  invFun s := (s.1, !s.2)
  left_inv s := by simp
  right_inv s := by simp

variable {G n ι : Type*} [Group G] [Fintype n] [DecidableEq n] [Fintype ι]
  [MeasurableSpace G] [MeasurableMul G] [MeasurableInv G] [PDist G]

/-- **Uniform spectral gap.**  The constants `r`, `δ` depend only on `G`, its Cartan family
and a bound `len` for the length of right translations. -/
theorem CartanFam.exists_gap {ρ : G →* Matrix n n ℝ} (C : CartanFam ι ρ)
    (hρ : ∀ i j, Measurable fun x => ρ x i j) (len : G → ℝ)
    (hlen : ∀ x g, dst x (x * g) ≤ len g) :
    ∃ r δ : ℝ, 0 ≤ r ∧ 0 < δ ∧
      ∀ {Γ : Type u} {Z : Type v} [Group Γ] [Countable Γ] [MulAction Γ G]
        [MeasurableConstSMul Γ G] [MulAction Γ Z] {μ : Measure G} [SMulInvariantMeasure Γ G μ]
        [μ.IsMulRightInvariant] {D : Set G} [SFinite (μ.restrict D)],
        IsFundamentalDomain Γ D μ → ∀ j : Γ →* G, (∀ (γ : Γ) (x : G), γ • x = j γ * x) →
        ∀ P : Z → Prop, {z | P z}.Countable → ∀ sub : Z → Submodule ℝ (n → ℝ),
        (∀ (γ : Γ) z, Carries ρ (j γ) (sub z) (sub (γ • z))) →
        (∀ z, P z → C.Moves (sub z)) →
        Nonempty (GapOp Γ (μ.restrict D) P r (ENNReal.ofReal (Real.exp (-δ)))) := by
  obtain ⟨F, σ, l, hl0, hl1, hl⟩ := C.exists_walk
  let r : ℝ := ∑ s : Step F, |len (stepElt C.ex s)|
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨r, -Real.log l, hr, neg_pos.2 (Real.log_neg hl0 hl1), ?_⟩
  intro Γ Z _ _ _ _ _ μ _ _ D _ hD j hj P hP sub hsub hinv
  let : MeasurableSpace (Step F) := ⊤
  have : MeasurableSingletonClass (Step F) := ⟨fun _ => trivial⟩
  let W := finWalk j hj hD (stepElt C.ex (F := F)) (flipStep F) (stepElt_not C.ex)
  have hN : (0 : ℝ) < Fintype.card (Step F) := by exact_mod_cast Fintype.card_pos
  refine ⟨(W.gapOpOfSchur hP (r := r) (l := ENNReal.ofReal l) ?_
    (fun z x y => ENNReal.ofReal (C.sratio σ (sub z) x y)) ?_ ?_ ?_ ?_ ?_ ?_
    ENNReal.ofReal_ne_top).mono le_rfl ?_⟩
  · refine Filter.Eventually.of_forall fun s x => (hlen x _).trans ((le_abs_self _).trans ?_)
    exact Finset.single_le_sum (f := fun s : Step F => |len (stepElt C.ex s)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
  · exact fun z => measurable_from_prod_countable_left fun s =>
      (C.measurable_sratio hρ σ (sub z) (stepElt C.ex s)).ennreal_ofReal
  · exact fun z x y => (ENNReal.ofReal_pos.2 (C.sratio_pos σ _ x y)).ne'
  · exact fun z x y => ENNReal.ofReal_ne_top
  · intro z x y
    rw [← ENNReal.ofReal_inv_of_pos (C.sratio_pos σ _ x y), C.sratio_inv]
  · intro γ z x y
    simp only [hj, C.sratio_carries σ (hsub γ z)]
  · intro z hz x
    change ∫⁻ s, ENNReal.ofReal (C.sratio σ (sub z) x (x * stepElt C.ex s)) ∂unif (Step F) ≤ _
    rw [lintegral_unif, ← ENNReal.ofReal_sum_of_nonneg fun s _ => (C.sratio_pos σ _ _ _).le,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hN,
      ← ENNReal.ofReal_mul (inv_pos.2 hN).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_le_iff₀ hN]; exact hl _ (hinv z hz) x
  · rw [neg_neg, Real.exp_log hl0, sq]
    exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 hl1.le)

end GapTheory
