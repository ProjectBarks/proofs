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

public import ThinPart.GapTheory.MinBracket
public import ThinPart.OrbitGeom.BallVol

@[expose] public section

set_option linter.all false

/-!
# A Cartan family for the adjoint group
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Matrix ThinPart
open OrbitGeom (adL adL_apply ad_mulVec ad_br ad_injective ad_smul ad_neg ad_sub br_single
  preserves_mat mat_mul_inv mat_inv_mul mat_mul continuous_mat)
open NormedSpace (exp)

variable {n : ℕ} {c : Bracket n ℝ}

/-! ### Exponentials in the adjoint group -/

/-- The exponential as a unit. -/
noncomputable def expU (A : Mat n ℝ) : GL (Fin n) ℝ := ⟨exp A, exp (-A), mexp_add_neg A, mexp_neg_add A⟩

theorem continuous_mexp_smul (A : Mat n ℝ) : Continuous fun t : ℝ => exp (t • A) := by
  open scoped Matrix.Norms.Operator in
  exact continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) A t).continuousAt

theorem expU_mem (hc : IsSemisimple c) (x : Vec n ℝ) : expU (ad c x) ∈ AdjointGroup c := by
  let γ : ℝ → GL (Fin n) ℝ := fun t => expU (t • ad c x)
  have hγ : Continuous γ := Units.continuous_iff.2 ⟨continuous_mexp_smul _, by
    change Continuous fun t : ℝ => exp (-(t • ad c x))
    simpa using continuous_mexp_smul (-ad c x)⟩
  have h0 : γ 0 = 1 := Units.ext (by simp [γ, expU])
  have h1 : γ 1 = expU (ad c x) := Units.ext (by simp [γ, expU])
  rw [OrbitGeom.mem_adjointGroup, ← h1]
  refine OrbitGeom.subset_component (isPreconnected_range hγ) ⟨0, h0⟩ ?_ ⟨1, rfl⟩
  rintro _ ⟨t, rfl⟩
  change IsHom c c (exp (t • ad c x))
  rw [← ad_smul]; exact (isDer_ad hc _).mexp

/-- The element `exp (ad x)` of the adjoint group. -/
noncomputable def expG (hc : IsSemisimple c) (x : Vec n ℝ) : AdjointGroup c :=
  ⟨expU (ad c x), expU_mem hc x⟩

theorem mat_expG (hc : IsSemisimple c) (x : Vec n ℝ) : mat (expG hc x) = exp (ad c x) := rfl

/-! ### Coordinates -/

/-- A change of coordinates `P` on `c` in which `ad(c)` is stable under transposition. -/
structure Coords (c : Bracket n ℝ) where
  P : Mat n ℝ
  unit : IsUnit P.det
  tr : ∀ x, ∃ y, (P * ad c x * P⁻¹)ᵀ = P * ad c y * P⁻¹

theorem nonempty_coords (hc : IsSemisimple c) : Nonempty (Coords c) := by
  obtain ⟨d, g, hg, H, htr⟩ := exists_selfAdj_coords hc
  have e : ∀ x, g * ad c x * g⁻¹ = ad d (g *ᵥ x) := fun x => by
    rw [← H.ad_mul, mul_assoc, mul_nonsing_inv _ hg, mul_one]
  refine ⟨⟨g, hg, fun x => ?_⟩⟩
  obtain ⟨y, hy⟩ := htr (g *ᵥ x)
  exact ⟨g⁻¹ *ᵥ y, by rw [e, e, hy, mulVec_mulVec, mul_nonsing_inv _ hg, one_mulVec]⟩

namespace Coords

variable (K : Coords c)

theorem mul_inv : K.P * K.P⁻¹ = 1 := mul_nonsing_inv _ K.unit
theorem inv_mul : K.P⁻¹ * K.P = 1 := nonsing_inv_mul _ K.unit

/-- Conjugation by `P`. -/
noncomputable def cj : Mat n ℝ →ₐ[ℝ] Mat n ℝ where
  toFun A := K.P * A * K.P⁻¹
  map_one' := by rw [mul_one, K.mul_inv]
  map_mul' A B := by
    simp only [mul_assoc]; rw [← mul_assoc K.P⁻¹, K.inv_mul, one_mul]
  map_zero' := by simp
  map_add' A B := by simp [mul_add, add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, K.mul_inv]

theorem cj_apply (A : Mat n ℝ) : K.cj A = K.P * A * K.P⁻¹ := rfl

theorem cj_mul_P (A : Mat n ℝ) : K.cj A * K.P = K.P * A := by
  rw [cj_apply, mul_assoc, K.inv_mul, mul_one]

theorem cj_injective : Function.Injective K.cj := fun A B h => by
  have := congrArg (fun M => K.P⁻¹ * (M * K.P)) h
  simpa only [cj_mul_P, ← mul_assoc, K.inv_mul, one_mul] using this

theorem cj_mulVec (A : Mat n ℝ) (x : Vec n ℝ) : K.cj A *ᵥ (K.P *ᵥ x) = K.P *ᵥ (A *ᵥ x) := by
  rw [mulVec_mulVec, cj_mul_P, mulVec_mulVec]

/-- The adjoint group in the coordinates `K`. -/
noncomputable def rep : AdjointGroup c →* Mat n ℝ where
  toFun g := K.cj (mat g)
  map_one' := map_one K.cj
  map_mul' g h := map_mul K.cj _ _

theorem rep_apply (g : AdjointGroup c) : K.rep g = K.cj (mat g) := rfl

/-- `ad` in the coordinates `K`. -/
noncomputable def adK : Vec n ℝ →ₗ[ℝ] Mat n ℝ := K.cj.toLinearMap ∘ₗ adL c

theorem adK_apply (x : Vec n ℝ) : K.adK x = K.cj (ad c x) := rfl

/-- The Lie algebra in the coordinates `K`. -/
noncomputable def L : Submodule ℝ (Mat n ℝ) := LinearMap.range K.adK

theorem adK_mem (x : Vec n ℝ) : K.adK x ∈ K.L := ⟨x, rfl⟩

theorem adK_br (hc : IsSemisimple c) (x y : Vec n ℝ) :
    K.adK (br c x y) = brk (K.adK x) (K.adK y) := by
  rw [adK_apply, ad_br hc, map_sub, map_mul, map_mul]; rfl

theorem adK_injective (hc : IsSemisimple c) : Function.Injective K.adK :=
  K.cj_injective.comp (ad_injective hc)

theorem conjLin_adK (g : AdjointGroup c) (x : Vec n ℝ) :
    conjLin K.rep g (K.adK x) = K.adK (mat g *ᵥ x) := by
  refine conjLin_eq ?_
  rw [rep_apply, adK_apply, adK_apply, ← map_mul, ← map_mul,
    ← OrbitGeom.ad_mulVec_of_preserves (preserves_mat g)]

theorem conj_mem (g : AdjointGroup c) : ∀ X ∈ K.L, conjLin K.rep g X ∈ K.L := by
  rintro _ ⟨x, rfl⟩; rw [conjLin_adK]; exact K.adK_mem _

theorem brk_mem (hc : IsSemisimple c) : ∀ X ∈ K.L, ∀ Y ∈ K.L, brk X Y ∈ K.L := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; rw [← K.adK_br hc]; exact K.adK_mem _

theorem isIdeal_comap (hc : IsSemisimple c) {I : Submodule ℝ (Mat n ℝ)} (hI : IsIdeal K.L I) :
    ThinPart.IsIdeal c (I.comap K.adK) := fun x y hy => by
  rw [Submodule.mem_comap, K.adK_br hc]; exact hI.2 _ (K.adK_mem x) _ hy

theorem trace_cj (A : Mat n ℝ) : (K.cj A).trace = A.trace := by
  rw [cj_apply, trace_mul_comm, ← mul_assoc, K.inv_mul, one_mul]

theorem selfAdjLie (hc : IsAdmissible c) : SelfAdjLie K.L where
  brk_mem := K.brk_mem hc.2.1
  tr_mem := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := K.tr x
    exact ⟨y, hy.symm⟩
  center := by
    rintro _ ⟨x, rfl⟩ h
    have : ad c x = 0 := ext_of_mulVec_single fun i => by
      rw [zero_mulVec, ad_mulVec]
      apply K.adK_injective hc.2.1
      rw [K.adK_br hc.2.1, h _ (K.adK_mem _), map_zero]
    rw [adK_apply, this, map_zero]
  noCompact := by
    intro I hI hsk
    by_contra hne
    have hne' : I.comap K.adK ≠ ⊥ := by
      intro h0
      refine hne ((Submodule.eq_bot_iff _).2 fun X hX => ?_)
      obtain ⟨x, rfl⟩ := hI.1 hX
      have : x ∈ I.comap K.adK := hX
      rw [h0, Submodule.mem_bot] at this
      rw [this, map_zero]
    obtain ⟨x, hx, hx0, hk⟩ := hc.2.2 _ (K.isIdeal_comap hc.2.1 hI) hne'
    have hs := (mem_skewP.1 (hsk hx)).2
    have e : killing c x x = -mdot (K.adK x) (K.adK x) := by
      rw [mdot_eq_trace, hs, neg_mul, trace_neg, neg_neg, adK_apply, ← map_mul, trace_cj]; rfl
    have hnn : 0 ≤ mdot (K.adK x) (K.adK x) := nsq_nonneg _
    have := eq_zero_of_mdot_self (X := K.adK x) (by linarith)
    exact hx0 (K.adK_injective hc.2.1 (this.trans (map_zero _).symm))

theorem exists_exp (hc : IsSemisimple c) : ∀ X ∈ K.L, Xᵀ = X → ∃ g, K.rep g = exp X := by
  rintro _ ⟨x, rfl⟩ _
  exact ⟨expG hc x, map_mexp K.cj _⟩

/-- The Cartan family of the adjoint group in the coordinates `K`. -/
noncomputable def fam (hc : IsAdmissible c) :
    CartanFam (Fin (Module.finrank ℝ (symP K.L))) K.rep :=
  (K.selfAdjLie hc).fam K.rep K.conj_mem (K.exists_exp hc.2.1)

theorem lieSpan_fam (hc : IsAdmissible c) : lieSpan (K.fam hc).A = K.L :=
  (K.selfAdjLie hc).lieSpan_eq

theorem measurable_rep (i j : Fin n) : Measurable fun g => K.rep g i j :=
  ((K.cj.toLinearMap.continuous_of_finiteDimensional.comp continuous_mat).matrix_elem i j).measurable

end Coords

end GapTheory
