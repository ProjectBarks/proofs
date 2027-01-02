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

public import ThinPart.LieArith.RSysOf
public import ThinPart.LieArith.RFrame
public import ThinPart.LieArith.LieBridge
public import TauCeti.Algebra.Lie.Weights.StructureConstant.Basic
public import TauCeti.Algebra.Lie.Weights.Dimension

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix ThinPart LieAlgebra LieAlgebra.IsKilling LieModule

noncomputable section

section
variable {K L : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] (b : (rootSystem H).Base)

/-- The fundamental coweights. -/
def fcw (j : b.support) : H := (Module.evalEquiv K H).symm (b.toWeightBasis.coord j)

theorem root_fcw [DecidableEq b.support] (i j : b.support) :
    (i.1.1 : Weight K H L) (fcw b j) = if i = j then 1 else 0 := by
  have : (rootSystem H).root i (fcw b j) = b.toWeightBasis.coord j (b.toWeightBasis i) := by
    rw [b.toWeightBasis_apply]; simp [fcw]
  refine this.trans ?_
  rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]

theorem root_fcw' (i : H.root) (j : b.support) : i.1 (fcw b j) = (rco b i j : K) := by
  classical
  have : (rootSystem H).root i (fcw b j) = ∑ l : b.support, (rco b i l : K) * l.1.1 (fcw b j) := by
    conv_lhs => rw [← sum_rco b i]
    simp
  refine this.trans ?_
  simp [root_fcw]

theorem eq_sum_fcw (y : H) : y = ∑ j : b.support, j.1.1 y • fcw b j := by
  classical
  refine (Module.evalEquiv K H).injective (b.toWeightBasis.ext fun l => ?_)
  simp only [b.toWeightBasis_apply, rootSystem_root_apply, Module.evalEquiv_apply,
    Dual.eval_apply, Weight.toLinear_apply]
  change _ = (l.1.1.toLinear) _
  simp [root_fcw]

theorem root_coroot_eq (i : H.root) (j : b.support) :
    j.1.1 (coroot i.1) = ((∑ l, b.cartanMatrix j l * cco b i l : ℤ) : K) := by
  change (rootSystem H).pairing j i = _
  rw [pairing_cco b, Int.cast_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Int.cast_mul, mul_comm]
  congr 1
  exact (b.algebraMap_cartanMatrixIn_apply ℤ _ _).symm

/-- The vectors of the root frame. -/
def rfrV (x : Weight K H L → L) : (rsysOf b).Ix → L
  | .inl j => fcw b ((sIx b).symm j)
  | .inr i => x ((rIx b).symm i).1

variable {b} {x : Weight K H L → L}

theorem rfrV_span (hx : TauCeti.IsSl2System x) : ⊤ ≤ Submodule.span K (Set.range (rfrV b x)) := by
  classical
  rw [← hx.span_range_sup_toSubmodule_eq_top]
  refine sup_le (Submodule.span_le.2 ?_) fun y hy => ?_
  · rintro _ ⟨α, rfl⟩
    by_cases hα : α.IsNonZero
    · exact Submodule.subset_span ⟨.inr (rIx b ⟨α, by simpa using hα⟩), by simp [rfrV]⟩
    · rw [hx.eq_zero_of_isZero α (not_not.1 hα)]; exact zero_mem _
  · have : y = ∑ j : b.support, j.1.1 ⟨y, hy⟩ • (fcw b j : L) := by
      simpa using congrArg Subtype.val (eq_sum_fcw b ⟨y, hy⟩)
    rw [this]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨.inl (sIx b j), by simp [rfrV]⟩

theorem rfrV_card : Fintype.card (rsysOf b).Ix = finrank K L := by
  rw [← TauCeti.card_root_sum_support_eq_finrank H b, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, card_rsysOf, add_comm]

variable (b) in
/-- The root frame as a basis. -/
def rfrB (hx : TauCeti.IsSl2System x) : Basis (rsysOf b).Ix K L :=
  basisOfTopLeSpanOfCardEqFinrank _ (rfrV_span hx) rfrV_card

theorem rfrB_apply (hx : TauCeti.IsSl2System x) (a : (rsysOf b).Ix) : rfrB b hx a = rfrV b x a := by
  simp [rfrB]

theorem rfrV_comm (i j : Fin (rsysOf b).r) : ⁅rfrV b x (.inl i), rfrV b x (.inl j)⁆ = 0 :=
  congrArg Subtype.val (trivial_lie_zero H H (fcw b ((sIx b).symm i))
    (fcw b ((sIx b).symm j)))

theorem rfrV_act (hx : TauCeti.IsSl2System x) (j : Fin (rsysOf b).r) (i : Fin (rsysOf b).m) :
    ⁅rfrV b x (.inl j), rfrV b x (.inr i)⁆ = ((rsysOf b).A i j : K) • rfrV b x (.inr i) := by
  simp only [rfrV]
  rw [rsysOf_A, ← root_fcw']
  exact lie_eq_smul_of_mem_rootSpace (hx.mem_rootSpace _) _

theorem rfr_neg (i : Fin (rsysOf b).m) :
    ((rIx b).symm ((rsysOf b).neg i)).1 = -((rIx b).symm i).1 := by
  refine Weight.ext fun y => ?_
  have : (rootSystem H).root ((rIx b).symm ((rsysOf b).neg i)) =
      -(rootSystem H).root ((rIx b).symm i) := by
    rw [rsysOf_neg, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  exact LinearMap.congr_fun this y

theorem rfrV_opp (hx : TauCeti.IsSl2System x) (i : Fin (rsysOf b).m) :
    ⁅rfrV b x (.inr i), rfrV b x (.inr ((rsysOf b).neg i))⁆ =
      ∑ j, ((rsysOf b).cor i j : K) • rfrV b x (.inl j) := by
  simp only [rfrV]
  rw [rfr_neg, hx.lie_neg _ (H.isNonZero_coe_root _)]
  conv_lhs => rw [eq_sum_fcw b (coroot _)]
  rw [← Equiv.sum_comp (sIx b).symm]
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, root_coroot_eq, rsysOf_cor]

theorem rfrV_sum_ne (hx : TauCeti.IsSl2System x) (i j l : Fin (rsysOf b).m)
    (h : (rsysOf b).A l = (rsysOf b).A i + (rsysOf b).A j) :
    ⁅rfrV b x (.inr i), rfrV b x (.inr j)⁆ ≠ 0 := by
  set e := (rIx b).symm
  have h1 : rco b (e l) = rco b (e i) + rco b (e j) := funext fun a => by
    have := congrFun h (sIx b a)
    simpa [rsysOf_A] using this
  have h2 : (rootSystem H).root (e l) = (rootSystem H).root (e i) + (rootSystem H).root (e j) := by
    rw [← sum_rco b (e l), h1, sum_add_zsmul, sum_rco, sum_rco]
  have h3 : ((e l).1 : H → K) = ((e i).1 : H → K) + (e j).1 :=
    funext fun y => LinearMap.congr_fun h2 y
  simp only [rfrV]
  rw [hx.lie_eq_structureConstant_smul _ _ _ (H.isNonZero_coe_root _) h3]
  exact smul_ne_zero (hx.structureConstant_ne_zero _ _ _ _ h3 (H.isNonZero_coe_root _)
    (H.isNonZero_coe_root _)) (hx.ne_zero _ (H.isNonZero_coe_root _))

end

/-- The root frame of a split Cartan subalgebra. -/
def rfrOf {D : ℕ} {F : Type} [Field F] [CharZero F] {B : SBr D F} {H : LieSubalgebra F (LieOf B)}
    [H.IsCartanSubalgebra] [IsTriangularizable F H (LieOf B)] (b : (rootSystem H).Base)
    {x : Weight F H (LieOf B) → LieOf B} (hx : TauCeti.IsSl2System x) : RFr (rsysOf b) B.c :=
  let B0 := DBas.ofBasis ((rfrB b hx).map (LieOf.vec B))
  have hv : ∀ a, B0.v a = LieOf.vec B (rfrV b x a) := fun a => congrArg (LieOf.vec B) (rfrB_apply hx a)
  { toDBas := B0
    comm := fun i j => by
      rw [hv, hv, ← LieOf.vec_lie, rfrV_comm (x := x), map_zero]
    act := fun j i => by
      rw [hv, hv, ← LieOf.vec_lie, rfrV_act hx, map_smul]
    opp := fun i => by
      simp only [hv]
      rw [← LieOf.vec_lie, rfrV_opp hx, map_sum]
      simp only [map_smul]
    sum_ne := fun i j l h => by
      rw [hv, hv, ← LieOf.vec_lie, ne_eq, LinearEquiv.map_eq_zero_iff]
      exact rfrV_sum_ne hx i j l h }

end

end LieArith
