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
public import DegreeSixKernel.KernelCore.EM.Br
public import DegreeSixKernel.KernelCore.EM.Alg
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Local-global principle for Brauer classes of odd order -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace KernelCore.EM

open TauCeti TauCeti.ClassFieldTheory NumberField IsDedekindDomain Polynomial TensorProduct
open scoped AdicCompletionExtension

noncomputable section
variable {n : ℕ} [NeZero n] {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L]

theorem inf_eq_zero (w : InfinitePlace K) (x : Br K) (hn : Odd n) (hx : n • x = 0) :
    brBaseChange K w.Completion x = 0 := by
  rw [← infiniteInvAt_eq_zero_iff]
  have h2 : (2 : ℤ) • infiniteInvAt K w x = 0 := infiniteInvAt_mem_torsionBy_two K w x
  have h3 : n • infiniteInvAt K w x = 0 := by rw [← map_nsmul, hx, map_zero]
  rw [two_zsmul] at h2
  obtain ⟨m, rfl⟩ := hn
  rwa [succ_nsmul, mul_nsmul, two_nsmul, h2, nsmul_zero, zero_add] at h3

theorem loc_eq_zero (x : Br K) (hn : Odd n) (hx : n • x = 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), brBaseChange K (v.adicCompletion K) x = 0) :
    brLocalization K x = 0 := by
  refine Prod.ext (DFinsupp.ext fun w ↦ ?_) (funext fun w ↦ ?_)
  · rw [brLocalization_fst_apply, h]; rfl
  · rw [brLocalization_snd_apply, inf_eq_zero w x hn hx]; rfl

/-- A field containing a root of an irreducible polynomial has degree divisible by its
degree. -/
theorem dvd_finrank {F M : Type} [Field F] [Field M] [Algebra F M] {f : F[X]} (hm : f.Monic)
    (h : Irreducible f) {θ : M} (hθ : aeval θ f = 0) : f.natDegree ∣ Module.finrank F M := by
  have := minpoly.degree_dvd (K := F) (x := θ) ⟨_, hm, hθ⟩
  rwa [← minpoly.eq_of_irreducible_of_monic h hθ hm] at this

/-- An `n`-torsion class dies everywhere locally over `L` if at each place of `K` it either
dies or `f` stays irreducible. -/
theorem loc_bc_eq_zero (x : Br K) (hn : Odd n) (hx : n • x = 0) {f : K[X]} (hm : f.Monic)
    (hd : f.natDegree = n) {θ : L} (hθ : aeval θ f = 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), brBaseChange K (v.adicCompletion K) x = 0 ∨
      Irreducible (f.map (algebraMap K (v.adicCompletion K)))) :
    brLocalization L (brBaseChange K L x) = 0 := by
  refine loc_eq_zero _ hn (by rw [← map_nsmul, hx, map_zero]) fun w ↦ ?_
  let v := w.under (𝓞 K)
  rw [brBaseChange_brBaseChange K L (w.adicCompletion L),
    ← brBaseChange_brBaseChange K (v.adicCompletion K) (w.adicCompletion L)]
  rcases h v with h | h
  · rw [h, map_zero]
  · have hdv := dvd_finrank (hm.map _) h (θ := algebraMap L (w.adicCompletion L) θ) (by
      rw [aeval_map_algebraMap, aeval_algebraMap_apply, hθ, map_zero])
    rw [natDegree_map, hd] at hdv
    exact brBaseChange_eq_zero_of_dvd_finrank _ _ hdv _ (by rw [← map_nsmul, hx, map_zero])

variable {D E : Type} [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
  [FiniteDimensional K D] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]

/-- `D` splits at every place where its class dies. -/
theorem split_of_loc_zero (hD : Module.finrank K D = n ^ 2) (Φ : E ⊗[K] D ≃ₐ[E] Mt n E)
    (v : HeightOneSpectrum (𝓞 K))
    (h : brBaseChange K (v.adicCompletion K) (br (cocycleOfSplitting Φ)) = 0) :
    TauCeti.Algebra.IsSplittingField K D (v.adicCompletion K) := by
  have : NumberField E := .of_module_finite K E
  obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 E) v
  exact split_of_bc hD Φ (IsScalarTower.toAlgHom K E (w.adicCompletion E))
    (res K E _ _) (res_comm _ _) _ (bc_apply _ _ _) ((baseChange_br_eq_zero_iff _ _ _).1 h)

theorem finite_not_split (hD : Module.finrank K D = n ^ 2) :
    {v : HeightOneSpectrum (𝓞 K) | IsEmpty (v.adicCompletion K ⊗[K] D ≃ₐ[v.adicCompletion K] Mt n (v.adicCompletion K))}.Finite := by
  obtain ⟨E, _, _, hE⟩ := TauCeti.Algebra.exists_finiteGalois_splittingField K D
  obtain ⟨Φ⟩ := nonempty_mat hD hE
  refine (hasFiniteSupport_finiteInvAt K (br (cocycleOfSplitting Φ))).subset fun v hv h0 ↦ ?_
  exact not_nonempty_iff.2 hv (nonempty_mat hD
    (split_of_loc_zero hD Φ v ((finiteInvAt_eq_zero_iff K v _).1 h0)))

theorem split_of_loc (hn : Odd n) (Φ : E ⊗[K] D ≃ₐ[E] Mt n E) (ι : L →ₐ[K] E) {f : K[X]}
    (hm : f.Monic) (hd : f.natDegree = n) {θ : L} (hθ : aeval θ f = 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), Dies (cocycleOfSplitting Φ) (v.adicCompletion K) ∨
      Irreducible (f.map (algebraMap K (v.adicCompletion K)))) :
    TauCeti.Algebra.IsSplittingField K D L := by
  have : NumberField E := .of_module_finite K E
  let _ : Algebra L E := ι.toRingHom.toAlgebra
  have : IsScalarTower K L E := IsScalarTower.of_algHom ι
  refine split_of_triv Φ (restrict_triv L _ (brLocalization_injective L ?_))
  rw [map_zero]
  exact loc_bc_eq_zero _ hn (br_pow _ (pow_triv Φ)) hm hd hθ fun v ↦
    (h v).imp_left (baseChange_br_loc _ v)

theorem exists_root_of_loc (hn : Odd n) (hD : Module.finrank K D = n ^ 2) {f : K[X]}
    (hm : f.Monic) (hd : f.natDegree = n) (hirr : Irreducible f)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), Nonempty (D →ₐ[K] Mt n (v.adicCompletion K)) ∨
      Irreducible (f.map (algebraMap K (v.adicCompletion K)))) : ∃ x : D, aeval x f = 0 := by
  have : Fact (Irreducible f) := ⟨hirr⟩
  have hL : Module.finrank K (AdjoinRoot f) = n := by
    rw [(AdjoinRoot.powerBasis hm.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hd]
  have : FiniteDimensional K (AdjoinRoot f) :=
    Module.finite_of_finrank_pos (hL ▸ Nat.pos_of_ne_zero (NeZero.ne n))
  have : NumberField (AdjoinRoot f) := .of_module_finite K _
  have hθ : aeval (AdjoinRoot.root f) f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  obtain ⟨E, _, _, hE, ⟨ι⟩⟩ := exists_galois K D (L := AdjoinRoot f)
  obtain ⟨Φ⟩ := nonempty_mat hD hE
  obtain ⟨ψ⟩ := nonempty_mat hD (split_of_loc hn Φ ι hm hd hθ fun v ↦
    (h v).imp_left fun ⟨ψ⟩ ↦ dies hD Φ ψ)
  exact exists_root hD hL (Ord.restrictHom ψ) hθ

end

end KernelCore.EM
end
