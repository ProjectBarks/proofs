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

public import OddDegreeKernel.Local.SK
public import OddDegreeKernel.Brauer.Br
public import OddDegreeKernel.Brauer.Alg
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant
import all OddDegreeKernel.Local.SK
import all OddDegreeKernel.Brauer.Br
import all OddDegreeKernel.Brauer.Alg
import all TauCeti.Algebra.BigOperators.Finset.Range
import all TauCeti.Algebra.Group.PowMonoidHom
import all TauCeti.Algebra.Group.PowerClassGroup.Basic
import all TauCeti.Algebra.Homology.Ext.ProjectiveResolution
import all TauCeti.Algebra.Homology.HomologySequenceLemmas
import all TauCeti.Algebra.Homology.Linear
import all TauCeti.Algebra.Homology.LinearYoneda
import all TauCeti.Algebra.Homology.Opposite
import all TauCeti.Algebra.MonoidAlgebra.Augmentation
import all TauCeti.Algebra.Polynomial.XPow.SubC
import all TauCeti.CategoryTheory.Linear.Yoneda
import all TauCeti.Data.Nat.Carry
import all TauCeti.FieldTheory.GaloisCohomology.Cyclic
import all TauCeti.FieldTheory.GaloisCohomology.Norm
import all TauCeti.FieldTheory.GaloisCohomology.Solvable
import all TauCeti.FieldTheory.Kummer.Character
import all TauCeti.FieldTheory.Kummer.Cyclic
import all TauCeti.GroupTheory.Commutator
import all TauCeti.GroupTheory.PGroup
import all TauCeti.GroupTheory.Solvable
import all TauCeti.GroupTheory.SpecificGroups.Cyclic.Log
import all TauCeti.LinearAlgebra.Basis.SumCoords
import all TauCeti.LinearAlgebra.Charpoly.Quotient
import all TauCeti.LinearAlgebra.LinearMap.Cardinality
import all TauCeti.LinearAlgebra.Submodule.DirectedUnion
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.LocalH2Bound
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.MaximalUnramified
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.Unramified
import all TauCeti.NumberTheory.LocalField.AlgebraicExtension.Tower
import all TauCeti.NumberTheory.LocalField.Norm.Unramified.Basic
import all TauCeti.NumberTheory.LocalField.NormalBasis
import all TauCeti.NumberTheory.LocalField.Solvable
import all TauCeti.NumberTheory.LocalField.UnitFiltration.GaloisAction
import all TauCeti.NumberTheory.LocalField.UnitFiltration.HerbrandQuotient
import all TauCeti.NumberTheory.LocalField.UnitFiltration.Lattice
import all TauCeti.NumberTheory.LocalField.UnitFiltration.ProP
import all TauCeti.NumberTheory.LocalField.UnitFiltration.RamificationGroup
import all TauCeti.NumberTheory.LocalField.UnitFiltration.TateCohomology
import all TauCeti.NumberTheory.LocalField.UnitFiltration.Uniformizer
import all TauCeti.NumberTheory.LocalField.UnitFiltration.Unramified
import all TauCeti.NumberTheory.LocalField.UnitFiltration.ValuationSequence
import all TauCeti.NumberTheory.LocalField.Unramified.BaseChange
import all TauCeti.NumberTheory.LocalField.Unramified.Factorization
import all TauCeti.RepresentationTheory.Augmentation.Basic
import all TauCeti.RepresentationTheory.Coinvariants
import all TauCeti.RepresentationTheory.Cyclic.Norm
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.Resolution
import all TauCeti.RepresentationTheory.Homological.GroupCohomology.Solvable
import all TauCeti.RepresentationTheory.Homological.GroupHomology.Induced
import all TauCeti.RepresentationTheory.Homological.Resolution
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Coinduced
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Filtration
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Finite
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality
import all TauCeti.RepresentationTheory.Homological.TateCohomology.HerbrandQuotient
import all TauCeti.RepresentationTheory.Homological.TateCohomology.HomologySequence
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Linear
import all TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
import all TauCeti.RepresentationTheory.Homological.TateCohomology.Periodic
import all TauCeti.RepresentationTheory.QuotSMulTop
import all TauCeti.RepresentationTheory.RestrictScalars
import all TauCeti.RingTheory.Norm.CharpolyRev
import all TauCeti.RingTheory.Norm.Henselian
import all TauCeti.SetTheory.Cardinal.Finite
import all TauCeti.Topology.Algebra.Group.Profinite.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic

/-!  # The unramified extension embeds in a local division algebra -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Loc

open TauCeti Polynomial Module ValuativeRel EM

noncomputable section

variable {F D : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [DivisionRing D] [Algebra F D]
  [Algebra.IsCentral F D] [FiniteDimensional F D]

/-- An embedding of a simple extension through a root of the minimal polynomial. -/
theorem nonempty_emb_of_root {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L] {w : L}
    (hw : (minpoly F w).natDegree = finrank F L) {x : D} (hx : aeval x (minpoly F w) = 0) :
    Nonempty (L →ₐ[F] D) := by
  have hi := IsIntegral.of_finite F w
  have : Fact (Irreducible (minpoly F w)) := ⟨minpoly.irreducible hi⟩
  have := (AdjoinRoot.powerBasis (minpoly.ne_zero hi)).finite
  let e := liftD (minpoly F w) w (minpoly.aeval F w)
  have hb : Function.Bijective e := ⟨e.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := e.toLinearMap) (by rw [finrank_adjoinRoot (minpoly.ne_zero hi), hw])).1 e.injective⟩
  exact ⟨(liftD _ x hx).comp (AlgEquiv.ofBijective e hb).symm.toAlgHom⟩

theorem nonempty_emb {d : ℕ} [NeZero d] (hd : d = TauCeti.Algebra.deg F D) :
    Nonempty (Unr F d →ₐ[F] D) := by
  have hd0 : d ≠ 0 := NeZero.ne d
  have hD : finrank F D = d ^ 2 := hd ▸ (TauCeti.Algebra.deg_sq F D).symm
  have hW : finrank F (Unr F d) = d := finrank_unramifiedExtension hd0
  obtain ⟨ζ, hζ⟩ := exists_prim (F := F) hd0
  obtain ⟨E, _, _, hE, ⟨ι⟩⟩ := exists_galois F D (L := Unr F d)
  obtain ⟨Φ⟩ := nonempty_mat hD hE
  let _ : Algebra (Unr F d) E := ι.toRingHom.toAlgebra
  have : IsScalarTower F (Unr F d) E := IsScalarTower.of_algHom ι
  obtain ⟨ψ⟩ := nonempty_mat hD (split_of_triv Φ (restrict_triv (Unr F d) _
    (ClassFieldTheory.brBaseChange_eq_zero_of_isPrimitiveRoot hd0 hζ _ (br_pow _ (pow_triv Φ)))))
  obtain ⟨x, hx⟩ := exists_root hD hW (Ord.restrictHom ψ) (minpoly.aeval F ζ)
  exact nonempty_emb_of_root ((natDegree_prim hd0 hζ).trans hW.symm) hx

/-- `SK₁` of a central division algebra over a local field vanishes. -/
theorem sk_div {ν : D →* F} (hν : IsNrd ν) (x : Dˣ) (hx : ν x = 1) : x ∈ commutator Dˣ := by
  have : NeZero (TauCeti.Algebra.deg F D) := ⟨(TauCeti.Algebra.deg_pos F D).ne'⟩
  exact hν.mem_commutator rfl (nonempty_emb rfl).some x hx

end

end LayerPart.Loc
