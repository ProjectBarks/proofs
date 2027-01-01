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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.KernelCore.Loc.SK
public import DegreeSixKernel.KernelCore.EM.Br
public import DegreeSixKernel.KernelCore.EM.Alg
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The unramified extension embeds in a local division algebra -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace KernelCore.Loc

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

end KernelCore.Loc
end
