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
public import DegreeSixKernel.KernelCore.MN.Tower
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Ramification and disjointness of composita. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.MN

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero Polynomial IntermediateField TauCeti TauCeti.ClassFieldTheory
open scoped Pointwise AdicCompletionExtension

noncomputable section
section Gen

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

/-- An algebraic integer moved by every nontrivial automorphism. -/
theorem exists_int_gen : ∃ η : 𝓞 K, ∀ τ : K ≃ₐ[F] K, τ (η : K) = η → τ = 1 := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F K
  have : Algebra.IsAlgebraic ℤ K :=
    (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ)).2 inferInstance
  obtain ⟨n, hn, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ ({α} : Finset K)
  have h' : IsIntegral ℤ ((n : K) * α) := by simpa using h
  refine ⟨⟨_, h'⟩, fun τ hτ ↦ TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top hα fun x hx ↦ ?_⟩
  obtain rfl : x = α := hx
  change τ ((n : K) * x) = n * x at hτ
  rw [map_mul, map_intCast] at hτ
  exact mul_left_cancel₀ (Int.cast_ne_zero.2 hn) hτ

/-- Some `Δ ≠ 0` such that every compositum with `K` is unramified outside `Δ`. -/
theorem exists_unr : ∃ Δ : ℕ, Δ ≠ 0 ∧ ∀ (L E : Type) [Field L] [NumberField L] [Algebra F L]
    [Field E] [NumberField E] [Algebra F E] [Algebra K E] [Algebra L E] [IsScalarTower F K E]
    [IsScalarTower F L E], Gen K L E → ∀ w : Pl L, ¬ Abv Δ w → Unr L E w := by
  classical
  obtain ⟨η, hη⟩ := exists_int_gen F K
  let d (τ : K ≃ₐ[F] K) : 𝓞 K := τ • η - η
  have hd (τ : K ≃ₐ[F] K) : algebraMap (𝓞 K) K (d τ) = τ η - η := by
    have e : algebraMap (𝓞 K) K (τ • η) = τ η := algebraMap.coe_smul' τ η K
    rw [map_sub, e]
  let a (τ : K ≃ₐ[F] K) : ℕ := if τ = 1 then 1 else Ideal.absNorm (Ideal.span {d τ})
  have ha (τ : K ≃ₐ[F] K) : a τ ≠ 0 := by
    simp only [a]; split_ifs with h
    · exact one_ne_zero
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact fun h0 ↦ h (hη τ (sub_eq_zero.1 (by rw [← hd, h0, map_zero])))
  refine ⟨∏ τ, a τ, Finset.prod_ne_zero_iff.2 fun τ _ ↦ ha τ, ?_⟩
  intro L E _ _ _ _ _ _ _ _ _ _ hE w hw
  have := hE.isGalois F
  obtain ⟨W, _⟩ := exists_above E w
  refine ⟨⟨W, inferInstance⟩, (Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := L) W.asIdeal).2 ?_⟩
  rw [eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  refine hE.restr_inj (F := F) ?_
  rw [map_one]
  by_contra hne
  set τ := restr F K L E σ
  let ι : 𝓞 K →+* 𝓞 E := algebraMap (𝓞 K) (𝓞 E)
  have hmem : ι (d τ) ∈ W.asIdeal := by
    have e1 (x : 𝓞 K) : algebraMap (𝓞 E) E (ι x) = algebraMap K E (algebraMap (𝓞 K) K x) := rfl
    have e2 : algebraMap (𝓞 E) E (σ • ι η) = σ (algebraMap (𝓞 E) E (ι η)) :=
      algebraMap.coe_smul' σ (ι η) E
    suffices h : ι (d τ) = σ • ι η - ι η from h ▸ Ideal.mem_inertia.1 hσ (ι η)
    apply RingOfIntegers.ext
    change algebraMap (𝓞 E) E (ι (d τ)) = algebraMap (𝓞 E) E (σ • ι η - ι η)
    rw [map_sub (algebraMap (𝓞 E) E) (σ • ι η), e2, e1, e1, hd, map_sub, restr_comm]
  have h1 : ι (a τ : 𝓞 K) ∈ W.asIdeal := by
    have : (a τ : 𝓞 K) ∈ Ideal.span {d τ} := by
      simp only [a, if_neg hne]; exact Ideal.absNorm_mem _
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 this
    rw [hc, map_mul]; exact W.asIdeal.mul_mem_right _ hmem
  rw [map_natCast] at h1
  refine hw ((abv_liesOver w W).1 (abv_iff.2 ?_))
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ τ)
  rw [hc, Nat.cast_mul]
  exact W.asIdeal.mul_mem_right _ h1

omit [IsGalois F K] in
/-- A nontrivial abelian extension fails to split at some place outside `m`. -/
theorem exists_not_spl' [IsAbelianGalois F K] (hK : Module.finrank F K ≠ 1) {m : ℕ}
    (hm : m ≠ 0) : ∃ u : Pl F, ¬ Abv m u ∧ ¬ Spl F K u := by
  by_contra! h
  refine hK (finrank_eq_one_of_stabilizer_eq_bot (abvSet F m) fun u hu ↦ ?_)
  obtain ⟨φ⟩ := h u fun h' ↦ hu ((mem_abvSet hm).2 h')
  obtain ⟨w, hw, φ', -⟩ := exists_algHom_adicCompletion_eq K u φ
  refine ⟨⟨w, hw⟩, Subgroup.card_eq_one.1 ?_⟩
  rw [card_stabilizer_eq_finrank_adicCompletion u w]
  have hb : Function.Bijective φ' :=
    ⟨φ'.toRingHom.injective, fun y ↦ ⟨algebraMap _ _ y, φ'.commutes y⟩⟩
  rw [(AlgEquiv.ofBijective φ' hb).toLinearEquiv.finrank_eq, Module.finrank_self]

/-- A finite set of places outside `m` such that every `L` split there is disjoint from `K`. -/
theorem exists_disj [IsCyclic (K ≃ₐ[F] K)] {m : ℕ} (hm : m ≠ 0) :
    ∃ T : Finset (Pl F), (∀ v ∈ T, ¬ Abv m v) ∧
      ∀ (L E : Type) [Field L] [NumberField L] [Algebra F L] [Field E] [NumberField E]
        [Algebra F E] [Algebra K E] [Algebra L E] [IsScalarTower F K E] [IsScalarTower F L E],
        Gen K L E → (∀ v ∈ T, Spl F L v) → Module.finrank L E = Module.finrank F K := by
  classical
  have := isAbelianGalois_of_isCyclic (F := F) (L := K)
  have key (H : {H : Subgroup (K ≃ₐ[F] K) // H ≠ ⊤}) :
      ∃ u : Pl F, ¬ Abv m u ∧ ¬ Spl F (fixedField H.1) u :=
    exists_not_spl' F (fixedField H.1) (by rw [finrank_fixed]; exact mt Subgroup.index_eq_one.1 H.2) hm
  choose u hu hu' using key
  refine ⟨Finset.univ.image u, fun v hv ↦ ?_, ?_⟩
  · obtain ⟨H, -, rfl⟩ := Finset.mem_image.1 hv; exact hu H
  intro L E _ _ _ _ _ _ _ _ _ _ hE hT
  have := hE.isGalois F
  by_cases hH : (restr F K L E).range = ⊤
  · rw [← IsGalois.card_aut_eq_finrank, ← IsGalois.card_aut_eq_finrank]
    exact Nat.card_congr (Equiv.ofBijective _ ⟨hE.restr_inj (F := F), MonoidHom.range_eq_top.1 hH⟩)
  exfalso
  let H : {H : Subgroup (K ≃ₐ[F] K) // H ≠ ⊤} := ⟨_, hH⟩
  obtain ⟨φ⟩ := hT (u H) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  let pb := Field.powerBasisOfFiniteOfSeparable F (fixedField H.1)
  obtain ⟨y, hy⟩ := exists_of_fixed (F := F) (L := L) (E := E) (x := (pb.gen : K)) fun σ ↦
    (mem_fixedField_iff _ _).1 pb.gen.2 _ ⟨σ, rfl⟩
  have hy' : aeval y (minpoly F pb.gen) = 0 := by
    apply (algebraMap L E).injective
    rw [map_zero, ← aeval_algebraMap_apply, hy, aeval_algebraMap_apply,
      ← IntermediateField.algebraMap_apply, aeval_algebraMap_apply, minpoly.aeval, map_zero, map_zero]
  exact hu' H ⟨φ.comp (pb.lift y hy')⟩

end Gen

theorem exists_disj_pb (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] [IsCyclic (K ≃ₐ[F] K)] {m : ℕ} (hm : m ≠ 0) :
    ∃ T : Finset (Pl F), (∀ v ∈ T, ¬ Abv m v) ∧
      ∀ (L E : Type) [Field L] [NumberField L] [Algebra F L] (pb : PowerBasis F L) [Field E]
        [NumberField E] [Algebra F E] [Algebra K E] [Algebra L E] [IsScalarTower F K E]
        [IsScalarTower F L E], Gen K L E →
        (∀ v ∈ T, ((minpoly F pb.gen).map (algebraMap F (v.adicCompletion F))).Splits) →
        Module.finrank L E = Module.finrank F K := by
  obtain ⟨T, hT, h⟩ := exists_disj F K hm
  refine ⟨T, hT, fun L E _ _ _ pb _ _ _ _ _ _ _ hE hs ↦ h L E hE fun v hv ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := exists_root (hs v hv) (minpoly.natDegree_pos pb.isIntegral_gen).ne'
  exact ⟨pb.lift θ hθ⟩

theorem splits_congr {A : Type} [Field A] {g : ℚ[X]} {f : ℚ →+* A} (f' : ℚ →+* A)
    (h : (g.map f).Splits) : (g.map f').Splits := by
  rwa [Subsingleton.elim f' f]

/-- `exists_unr` over `ℚ`. -/
theorem exists_unrQ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ Δ : ℕ, Δ ≠ 0 ∧ ∀ (L E : Type) [Field L] [NumberField L] [Field E] [NumberField E]
      [Algebra K E] [Algebra L E], Gen K L E → ∀ w : Pl L, ¬ Abv Δ w → Unr L E w := by
  obtain ⟨Δ, hΔ, h⟩ := exists_unr ℚ K
  exact ⟨Δ, hΔ, fun L E _ _ _ _ _ _ ↦ h L E⟩

/-- `exists_disj` over `ℚ`. -/
theorem exists_disjQ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsCyclic (K ≃ₐ[ℚ] K)]
    {m : ℕ} (hm : m ≠ 0) :
    ∃ T : Finset (Pl ℚ), (∀ v ∈ T, ¬ Abv m v) ∧
      ∀ (L E : Type) [Field L] [NumberField L] (pb : PowerBasis ℚ L) [Field E] [NumberField E]
        [Algebra K E] [Algebra L E], Gen K L E → (∀ v ∈ T, SplAt (minpoly ℚ pb.gen) v) →
        Module.finrank L E = Module.finrank ℚ K := by
  obtain ⟨T, hT, h⟩ := exists_disj_pb ℚ K hm
  exact ⟨T, hT, fun L E _ _ pb _ _ _ _ hE hs ↦ h L E pb hE fun v hv ↦ splits_congr _ (hs v hv)⟩

end
end KernelCore.MN
end
