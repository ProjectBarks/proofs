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

public import ThinPart.LieArith.LieBasic
public import ThinPart.LieArith.Packing
public import ThinPart.BorelHarishChandra.KillingOrderStabilizerLattice

@[expose] public section

set_option linter.all false

/-!
# The stabilizer of an integral order in a real semisimple Lie algebra

The theorem of Borel and Harish-Chandra, taken from the modules under `ThinPart/BorelHarishChandra`
(copied from openai/math, Apache-2.0), in the matrix language of `ThinPart.Definitions`.
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Matrix ThinPart
open OAI.NumberTheory.ArithmeticGroups.Lattices

noncomputable section

variable {n : ℕ}

/-- Matrices as continuous linear maps. -/
def matOp (n : ℕ) : Mat n ℝ ≃ₐ[ℝ] (Vec n ℝ →L[ℝ] Vec n ℝ) :=
  (toLinAlgEquiv' : Mat n ℝ ≃ₐ[ℝ] Module.End ℝ (Vec n ℝ)).trans
    (Module.End.toContinuousLinearMap (Vec n ℝ))

theorem matOp_apply (A : Mat n ℝ) (x : Vec n ℝ) : matOp n A x = A *ᵥ x := rfl

theorem matOp_symm_mulVec (f : Vec n ℝ →L[ℝ] Vec n ℝ) (x : Vec n ℝ) :
    (matOp n).symm f *ᵥ x = f x := by
  rw [← matOp_apply, AlgEquiv.apply_symm_apply]

/-- Invertible matrices as invertible operators. -/
def glOp (n : ℕ) : GL (Fin n) ℝ ≃ₜ* (Vec n ℝ →L[ℝ] Vec n ℝ)ˣ :=
  Units.mapContinuousMulEquiv
    { toMulEquiv := (matOp n).toMulEquiv
      continuous_toFun := (matOp n).toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := (matOp n).symm.toLinearMap.continuous_of_finiteDimensional }

/-- The bracket as a continuous bilinear map. -/
def cbr (c : Bracket n ℝ) : Vec n ℝ →L[ℝ] Vec n ℝ →L[ℝ] Vec n ℝ :=
  ContinuousBracketChange.Construction.finiteBilinearEquiv (brL c)

theorem cbr_apply (c : Bracket n ℝ) (x y : Vec n ℝ) : cbr c x y = br c x y := rfl

theorem cbr_killing (c : Bracket n ℝ) (x y : Vec n ℝ) :
    ContinuousInnerDerivations.Construction.continuousBracketKillingForm (cbr c) x y =
      killing c x y := by
  have : ∀ z, (cbr c z).toLinearMap = toLin' (ad c z) := fun z =>
    LinearMap.ext fun w => (ad_mulVec c z w).symm
  rw [ContinuousInnerDerivations.Construction.continuousBracketKillingForm_apply, this, this,
    killing, ← trace_toLin'_eq, toLin'_mul]
  rfl

/-- The automorphism group in operator form. -/
def autOp (c : Bracket n ℝ) :
    autGroup c ≃ₜ* UnipotentBracketGroup.Construction.continuousBracketUnitGroup (cbr c) where
  toFun g := ⟨glOp n g, g.2⟩
  invFun g := ⟨(glOp n).symm g, fun x y => by
    change (matOp n).symm _ *ᵥ _ = br c ((matOp n).symm _ *ᵥ x) ((matOp n).symm _ *ᵥ y)
    simp only [matOp_symm_mulVec]
    exact g.2 x y⟩
  left_inv g := Subtype.ext ((glOp n).symm_apply_apply g.1)
  right_inv g := Subtype.ext ((glOp n).apply_symm_apply g.1)
  map_mul' g h := Subtype.ext ((glOp n).map_mul g.1 h.1)
  continuous_toFun := ((glOp n).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((glOp n).symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Automorphisms stabilizing a lattice. -/
def ordStab (c : Bracket n ℝ) (Λ : Submodule ℤ (Vec n ℝ)) : Subgroup (autGroup c) :=
  (Bracket.OrderStabilizer.Construction.bracketOrderStabilizer (cbr c) Λ).comap
    (autOp c).toMonoidHom

theorem mem_ordStab {c : Bracket n ℝ} {Λ : Submodule ℤ (Vec n ℝ)} {g : autGroup c} :
    g ∈ ordStab c Λ ↔ ∀ x, mat g *ᵥ x ∈ Λ ↔ x ∈ Λ :=
  Bracket.OrderStabilizer.Construction.mem_bracketOrderStabilizer_iff (cbr c) Λ (autOp c g)

/-- **Borel–Harish-Chandra.** The stabilizer of an integral order has finite covolume. -/
theorem packing_ordStab {c : Bracket n ℝ} (hc : IsSemisimple c) (Λ : Submodule ℤ (Vec n ℝ))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (hint : ∀ x ∈ Λ, ∀ y ∈ Λ, br c x y ∈ Λ) :
    Packing (ordStab c Λ) := by
  refine Packing.comap (autOp c)
    (KillingOrderStabilizerLattice.Construction.killing_order_stabilizer_isLattice Λ (cbr c)
      ⟨hc.alt, (ContinuousJacobi.Construction.continuousJacobi_zero_iff _).2 fun x y z => ?_⟩
      ⟨fun x hx => ?_, fun x hx => ?_⟩ hint)
  · simp only [cbr_apply]; rw [hc.jacobi, add_comm]
  · exact eq_zero_of_killing hc fun y => (cbr_killing c x y).symm.trans (hx y)
  · exact eq_zero_of_killing hc fun y =>
      (killing_comm c x y).trans ((cbr_killing c y x).symm.trans (hx y))

end

end LieArith
