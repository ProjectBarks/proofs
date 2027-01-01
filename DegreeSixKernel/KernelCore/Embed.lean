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
public import DegreeSixKernel.KernelCore.EM.Glob
public import DegreeSixKernel.KernelCore.Isotropic
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Embedding fields whose local degrees are multiples of the local index -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace KernelCore.Sk

open TauCeti TauCeti.ClassFieldTheory NumberField IsDedekindDomain Polynomial TensorProduct EM
open scoped AdicCompletionExtension

noncomputable section
section Gen

variable {n : ℕ} [NeZero n] {K D E : Type} [Field K] [DivisionRing D] [Algebra K D]
  [Algebra.IsCentral K D] [FiniteDimensional K D] [Field E] [Algebra K E]
  [FiniteDimensional K E] [IsGalois K E]

/-- If `U/F` splits `D` and `G/F` is finite Galois and receives `E`, the degree of `U/F`
kills the class of `D` over `F`. -/
theorem nsmul_eq_zero (hD : Module.finrank K D = n ^ 2) (Φ : E ⊗[K] D ≃ₐ[E] Mt n E)
    {F U G : Type} [Field F] [Algebra K F] [Field U] [Algebra F U] [FiniteDimensional F U]
    [Algebra.IsSeparable F U] [Field G] [Algebra F G] [FiniteDimensional F G] [IsGalois F G]
    [Algebra K G] [IsScalarTower K F G] (ι : E →ₐ[K] G)
    (hU : TauCeti.Algebra.IsSplittingField F (F ⊗[K] D) U) :
    Module.finrank F U • brBaseChange K F (br (cocycleOfSplitting Φ)) = 0 := by
  let _ : Algebra K U := ((algebraMap F U).comp (algebraMap K F)).toAlgebra
  have : IsScalarTower K F U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨m, ⟨ψ⟩⟩ := (TauCeti.Algebra.isSplittingField_iff F (F ⊗[K] D) U).1 hU
  obtain ⟨ψ'⟩ := nonempty_mat hD ((TauCeti.Algebra.isSplittingField_iff K D U).2
    ⟨m, ⟨(TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv K F D U).symm.trans ψ⟩⟩)
  let σ : U →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let τ : G →ₐ[F] SeparableClosure F := IsSepClosed.lift
  have : FiniteDimensional F σ.fieldRange := σ.toLinearMap.finiteDimensional_range
  have : FiniteDimensional F τ.fieldRange := τ.toLinearMap.finiteDimensional_range
  have : Normal F τ.fieldRange := Normal.of_algEquiv τ.equivFieldRange
  let M := τ.fieldRange ⊔ IntermediateField.normalClosure F σ.fieldRange (SeparableClosure F)
  have : IsGalois F M := IsGalois.mk
  let j : U →ₐ[F] M := (IntermediateField.inclusion
    (σ.fieldRange.le_normalClosure.trans le_sup_right)).comp σ.equivFieldRange.toAlgHom
  let _ : Algebra U M := j.toRingHom.toAlgebra
  have : IsScalarTower F U M := IsScalarTower.of_algHom j
  let _ : Algebra K M := ((algebraMap F M).comp (algebraMap K F)).toAlgebra
  have : IsScalarTower K F M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K U M := IsScalarTower.of_algebraMap_eq fun c ↦
    (j.commutes (algebraMap K F c)).symm
  have : FiniteDimensional U M := FiniteDimensional.right F U M
  have : IsGalois U M := IsGalois.tower_top_of_isGalois F U M
  let i : E →ₐ[K] M := (((IntermediateField.inclusion (le_sup_left : τ.fieldRange ≤ M)).comp
    τ.equivFieldRange.toAlgHom).restrictScalars K).comp ι
  let _ : Algebra E M := i.toRingHom.toAlgebra
  have : IsScalarTower K E M := IsScalarTower.of_algHom i
  have h0 := baseChange_br_of_dies U M _ (dies hD Φ (Ord.restrictHom ψ'))
  rw [← brBaseChange_brBaseChange K F U, brBaseChange_eq_brRes F U σ] at h0
  rw [← brCor_brRes F U σ, h0, map_zero]

end Gen

/-- Every irreducible factor of `f` has degree divisible by `d`. -/
def FacDvd {F : Type} [Field F] (d : ℕ) (f : F[X]) : Prop :=
  ∀ g : F[X], g.Monic → Irreducible g → g ∣ f → d ∣ g.natDegree

theorem facDvd_of_irr {F : Type} [Field F] {d : ℕ} {f : F[X]} (hm : f.Monic)
    (h : Irreducible f) (hd : d ∣ f.natDegree) : FacDvd d f := fun g hg hgi hgf ↦ by
  rwa [eq_of_monic_of_associated hg hm (hgi.associated_of_dvd h hgf)]

theorem FacDvd.dvd {F M : Type} [Field F] [Field M] [Algebra F M] {d : ℕ} {f : F[X]}
    (h : FacDvd d f) (hm : f.Monic) {θ : M} (hθ : aeval θ f = 0) : d ∣ Module.finrank F M :=
  have hi : IsIntegral F θ := ⟨f, hm, hθ⟩
  (h _ (minpoly.monic hi) (minpoly.irreducible hi) (minpoly.dvd F θ hθ)).trans
    (minpoly.degree_dvd hi)

section Gen2

variable {n : ℕ} [NeZero n] {K D E : Type} [Field K] [NumberField K] [DivisionRing D]
  [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]

/-- A field containing a root of a polynomial without real roots is totally complex. -/
theorem isComplex_of_root {L : Type} [Field L] [Algebra K L] {f : K[X]}
    (hr : ∀ σ : K →+* ℝ, ∀ x : ℝ, f.eval₂ σ x ≠ 0) {θ : L} (hθ : aeval θ f = 0)
    (w : InfinitePlace L) : w.IsComplex :=
  InfinitePlace.not_isReal_iff_isComplex.1 fun hw ↦ by
    let τ := InfinitePlace.embedding_of_isReal hw
    refine hr (τ.comp (algebraMap K L)) (τ θ) ?_
    rw [← hom_eval₂, ← aeval_def, hθ, map_zero]

/-- The local index of `D` at `v`. -/
def idxAt (K D : Type) [Field K] [NumberField K] [DivisionRing D]
    [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]
    (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  TauCeti.Algebra.index (v.adicCompletion K) (v.adicCompletion K ⊗[K] D)

theorem idxAt_dvd (hD : Module.finrank K D = n ^ 2) (v : HeightOneSpectrum (𝓞 K)) :
    idxAt K D v ∣ n := by
  have := TauCeti.Algebra.index_dvd_deg (v.adicCompletion K) (v.adicCompletion K ⊗[K] D)
  rwa [TauCeti.Algebra.deg_eq_of_finrank_eq_sq (n := n)
    (by rw [Module.finrank_baseChange, hD])] at this

/-- The local index kills the class of `D` at `v`. -/
theorem idxAt_nsmul (hD : Module.finrank K D = n ^ 2) [Field E] [NumberField E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E] (Φ : E ⊗[K] D ≃ₐ[E] Mt n E)
    (v : HeightOneSpectrum (𝓞 K)) :
    idxAt K D v • brBaseChange K (v.adicCompletion K) (br (cocycleOfSplitting Φ)) = 0 := by
  obtain ⟨u, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 E) v
  obtain ⟨r, _, C, _, _, _, _, _, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing
      ((u.under (𝓞 K)).adicCompletion K) ((u.under (𝓞 K)).adicCompletion K ⊗[K] D)
  obtain ⟨U, _, _, -, _, _, hU, hs⟩ :=
    TauCeti.Algebra.exists_isSplittingField_isSeparable_finrank_eq_deg
      ((u.under (𝓞 K)).adicCompletion K) C
  rw [idxAt, TauCeti.Algebra.index_eq_deg_of_algEquiv_matrix e, ← hU]
  exact nsmul_eq_zero hD Φ (IsScalarTower.toAlgHom K E (u.adicCompletion E))
    (TauCeti.Algebra.IsSplittingField.of_algEquiv _ _ _ e.symm (hs.matrix _ _ _ r))

/-- A totally complex field of degree `n` whose local degrees at every place are multiples of
the local index embeds in `D`. -/
theorem exists_root_of_idx (hD : Module.finrank K D = n ^ 2) {f : K[X]} (hm : f.Monic)
    (hd : f.natDegree = n) (hirr : Irreducible f)
    (hr : ∀ σ : K →+* ℝ, ∀ x : ℝ, f.eval₂ σ x ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), Nonempty (D →ₐ[K] Mt n (v.adicCompletion K)) ∨
      FacDvd (idxAt K D v) (f.map (algebraMap K (v.adicCompletion K)))) :
    ∃ x : D, aeval x f = 0 := by
  have : Fact (Irreducible f) := ⟨hirr⟩
  have hL : Module.finrank K (AdjoinRoot f) = n := by
    rw [(AdjoinRoot.powerBasis hm.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hd]
  have : FiniteDimensional K (AdjoinRoot f) :=
    Module.finite_of_finrank_pos (hL ▸ Nat.pos_of_ne_zero (NeZero.ne _))
  have : NumberField (AdjoinRoot f) := .of_module_finite K _
  have hθ : aeval (AdjoinRoot.root f) f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  obtain ⟨E, _, _, hE, ⟨ι⟩⟩ := exists_galois K D (L := AdjoinRoot f)
  obtain ⟨Φ⟩ := nonempty_mat hD hE
  have : NumberField E := .of_module_finite K E
  let _ : Algebra (AdjoinRoot f) E := ι.toRingHom.toAlgebra
  have : IsScalarTower K (AdjoinRoot f) E := IsScalarTower.of_algHom ι
  obtain ⟨ψ⟩ := nonempty_mat hD (split_of_triv Φ (restrict_triv (AdjoinRoot f) _
    (brLocalization_injective _ (by
      rw [map_zero]
      refine Prod.ext (DFinsupp.ext fun w ↦ ?_) (funext fun w ↦
        brCompletion_eq_zero_of_isComplex w (isComplex_of_root hr hθ w) _)
      rw [brLocalization_fst_apply, Prod.fst_zero, DFinsupp.zero_apply]
      let v := w.under (𝓞 K)
      rw [brBaseChange_brBaseChange K (AdjoinRoot f) (w.adicCompletion (AdjoinRoot f)),
        ← brBaseChange_brBaseChange K (v.adicCompletion K)
          (w.adicCompletion (AdjoinRoot f))]
      rcases h v with h | h
      · rw [baseChange_br_loc _ v (dies hD Φ h.some), map_zero]
      · refine brBaseChange_eq_zero_of_dvd_finrank _ _ (h.dvd (hm.map _)
          (θ := algebraMap (AdjoinRoot f) (w.adicCompletion (AdjoinRoot f))
            (AdjoinRoot.root f)) ?_) _ ?_
        · rw [aeval_map_algebraMap, aeval_algebraMap_apply, hθ, map_zero]
        · exact idxAt_nsmul hD Φ v))))
  exact exists_root hD hL (Ord.restrictHom ψ) hθ

end Gen2

open DegreeSixKernel

variable {Z : Setup}

theorem idx_lt {v : Place} (hv : ¬ Z.An v) : idxAt ℚ Z.D v < Z.n := by
  obtain ⟨r, _, D, _, _, _, _, ⟨e⟩⟩ := Loc.exists_wedderburn v
  have h3 := Loc.two_le e hv
  rw [Fintype.card_fin] at h3
  have hpos := TauCeti.Algebra.deg_pos (Kv v) D
  rw [idxAt, TauCeti.Algebra.index_eq_deg_of_algEquiv_matrix e, ← Loc.mul_deg e]
  exact lt_mul_of_one_lt_left hpos (by omega)

theorem exists_root' {f : ℚ[X]} (hm : f.Monic) (hd : f.natDegree = Z.n)
    (hirr : Irreducible f) (hr : ∀ x : ℝ, aeval x f ≠ 0)
    (h : ∀ v, Z.Ram v → FacDvd (idxAt ℚ Z.D v) (castQ (Kv v) f)) :
    ∃ x : Z.D, aeval x f = 0 :=
  exists_root_of_idx Z.rank hm hd hirr
    (fun σ x ↦ by rw [Subsingleton.elim σ (algebraMap ℚ ℝ)]; exact hr x) fun v ↦ by
      by_cases hv : Z.Ram v
      · exact Or.inr (h v hv)
      · exact Or.inl ⟨Ord.restrictHom (not_isEmpty_iff.1 hv).some⟩

theorem facDvd_idx {v : Place} {f : ℚ[X]} (hm : f.Monic) (hd : f.natDegree = Z.n)
    (h : Irreducible (castQ (Kv v) f)) : FacDvd (idxAt ℚ Z.D v) (castQ (Kv v) f) :=
  facDvd_of_irr (hm.map _) h (by rw [castQ, natDegree_map, hd]; exact idxAt_dvd Z.rank v)

end

end KernelCore.Sk

namespace KernelCore

open Sk

theorem embed : Contract.Embed := fun Z _ ↦
  ⟨fun _ hm hd hirr h hr ↦ exists_root' hm hd hirr hr fun v hv ↦ facDvd_idx hm hd (h v hv),
   fun v₀ hv₀ ↦ ⟨idxAt ℚ Z.D v₀, idxAt_dvd Z.rank v₀, idx_lt hv₀, fun _ hm hd hirr h0 h hr ↦
    exists_root' hm hd hirr hr fun v hv ↦ by
      by_cases e : v = v₀
      · subst e; exact h0
      · exact facDvd_idx hm hd (h v hv e)⟩⟩

end KernelCore
end
