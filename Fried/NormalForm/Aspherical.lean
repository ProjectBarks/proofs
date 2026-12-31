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

public import Fried.Invariance.Flat
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Comparison
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient

/-! A noncompact universal cover of a surface has trivial second homotopy group, so every map
from the boundary of a cube into it extends over the cube. -/

@[expose] public section

namespace Fried.NormalForm

open Set Topology CategoryTheory Limits
open Fried.Invariance (Cov Deck pr isCov continuous_pr pr_smul exists_sheet finite_smul_inter above)

noncomputable section
variable {S : Surface}

lemma noncompact_cov {γ : Deck S} (hγ : ∀ n : ℕ, 0 < n → γ ^ n ≠ 1) : NoncompactSpace (Cov S) := by
  refine ⟨fun hc => ?_⟩
  let u : Cov S := above (Invariance.base S)
  have hfin := finite_smul_inter (isCompact_singleton (x := u)) hc
  have hinj : Function.Injective fun n : ℕ => γ ^ n := by
    have key : ∀ m n : ℕ, m < n → γ ^ m ≠ γ ^ n := fun m n h e => by
      refine hγ (n - m) (by omega) (mul_left_cancel (a := γ ^ m) ?_)
      rw [← pow_add, Nat.add_sub_cancel' h.le, mul_one, e]
    intro m n e
    rcases lt_trichotomy m n with h | h | h
    exacts [(key m n h e).elim, h, (key n m h e.symm).elim]
  exact infinite_range_of_injective hinj (hfin.subset fun _ _ => ⟨u, rfl, mem_univ _⟩)

lemma subsingleton_pi2 [NoncompactSpace (Cov S)] (u : Cov S) :
    Subsingleton (HomotopyGroup (Fin 2) (Cov S) u) := by
  let ch : Cov S → Chart (Cov S) := fun v =>
    (exists_sheet v).choose.trans (S.locallyEuclidean (pr v)).choose
  have hch : ∀ v, v ∈ (ch v).source := fun v => by
    refine ⟨(exists_sheet v).choose_spec.1, ?_⟩
    change (exists_sheet v).choose v ∈ (S.locallyEuclidean (pr v)).choose.source
    rw [← (exists_sheet v).choose_spec.2]
    exact (S.locallyEuclidean (pr v)).choose_spec
  let _ : ChartedSpace Plane (Cov S) := ⟨range ch, ch, hch, fun v => ⟨v, rfl⟩⟩
  have : Subsingleton (HomotopyGroup (Fin 1) (Cov S) u) :=
    HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.mpr inferInstance
  exact TauCeti.subsingleton_homotopyGroup_of_isZero_homology_singularChains u (fun n =>
    TauCeti.isZero_singularHomology_of_noncompactSpace (E := Plane) (M := Cov S)
      (ModuleCat.of ℤ ℤ) (n := 2) (by simp) (by omega)) 2

/-- Every map out of the boundary of the cube extends over the cube. -/
def FillsCubes (X : Type) [TopologicalSpace X] : Prop :=
  ∀ g : C(Cube.boundary (Fin 3), X), ∃ G : C(Fin 3 → unitInterval, X), ∀ z, G z.1 = g z

lemma fillsCubes [NoncompactSpace (Cov S)] : FillsCubes (Cov S) := by
  intro g
  let e := TauCeti.diskHomeomorphCube.{0} 3
  let b : C(TopCat.diskBoundary.{0} 3, Cube.boundary (Fin 3)) :=
    ⟨fun s => ⟨e (TopCat.diskBoundaryInclusion 3 s),
      (TauCeti.diskHomeomorphCube_mem_boundary_iff _).2 ⟨s, rfl⟩⟩, by fun_prop⟩
  let h : TopCat.diskBoundary.{0} 3 ⟶ TopCat.of (Cov S) := TopCat.ofHom (g.comp b)
  let z' : Cov S := h ⟨TauCeti.sphereNorthPole 2⟩
  have := subsingleton_pi2 z'
  let p : GenLoop (Fin 2) (Cov S) z' :=
    (GenLoop.sphereEquiv 2 (Cov S) z').symm ⟨h.hom.comp ⟨ULift.up, continuous_uliftUp⟩, rfl⟩
  have hp : GenLoop.diskBoundaryMap (X := TopCat.of (Cov S)) p = h := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    rw [GenLoop.diskBoundaryMap_apply, ← GenLoop.coe_sphereEquiv_apply, Equiv.apply_symm_apply]
    rfl
  have hn : h.hom.Nullhomotopic := by
    rw [← hp]
    exact (HomotopyGroup.mk_eq_one_iff_nullhomotopic_diskBoundaryMap (X := TopCat.of (Cov S)) p).1
      (this.elim _ _)
  obtain ⟨F, hF⟩ := (TopCat.Hom.nullhomotopic_iff_exists_diskBoundaryInclusion_comp_eq h).1 hn
  refine ⟨F.hom.comp ⟨e.symm, e.symm.continuous⟩, fun z => ?_⟩
  obtain ⟨s, hs⟩ := (TauCeti.diskHomeomorphCube_mem_boundary_iff (e.symm z.1)).1
    (by rw [Homeomorph.apply_symm_apply]; exact z.2)
  change F.hom (e.symm z.1) = g z
  rw [← hs]
  have : F.hom (TopCat.diskBoundaryInclusion 3 s) = g (b s) := congrArg (fun k => k.hom s) hF
  rw [this]
  congr 1
  exact Subtype.ext (by change e _ = _; rw [hs, Homeomorph.apply_symm_apply])

end
end Fried.NormalForm
