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
public import DegreeSixKernel.CountCover.Mt.Tame
public import DegreeSixKernel.KernelCore.Loc.Fld
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Polynomials with prescribed local shape
-/

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.deprecated false
set_option linter.style.openClassical false

noncomputable section

namespace CountCover.Mt

open Polynomial IntermediateField Module TauCeti ValuativeRel
open TauCeti.Polynomial (monicOfCoeff monic_monicOfCoeff natDegree_monicOfCoeff map_monicOfCoeff
  monicOfCoeff_coeff coeff_monicOfCoeff)
open KernelCore.Loc (Unr)
open Classical

/-! ### Shape over an abstract field -/

section Abs

variable {F : Type} [Field F]

/-- Every root of `g` generates a copy of `U`. -/
structure Shape (U : Type) [Field U] [Algebra F U] (g : F[X]) : Prop where
  monic : g.Monic
  splits : (g.map (algebraMap F U)).Splits
  gen : ∀ θ : U, aeval θ g = 0 → Algebra.adjoin F {θ} = ⊤

variable {U E : Type} [Field U] [Algebra F U] [FiniteDimensional F U] [Field E] [Algebra F E]
  {g : F[X]}

theorem exists_root_of_splits {A : Type} [Field A] [Algebra F A] {f : F[X]}
    (hs : (f.map (algebraMap F A)).Splits) (hd : f.natDegree ≠ 0) : ∃ x : A, aeval x f = 0 := by
  obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (by
    rw [degree_map]; exact fun h ↦ hd (natDegree_eq_of_degree_eq_some h))
  exact ⟨x, by rwa [aeval_def, eval₂_eq_eval_map]⟩

theorem exists_eq_of_splits {A : Type} [Field A] [Algebra F A] {f : F[X]} (hf : f ≠ 0)
    (hs : (f.map (algebraMap F A)).Splits) (ψ : A →ₐ[F] E) {θ : E} (hθ : aeval θ f = 0) :
    ∃ x : A, ψ x = θ := by
  refine hs.mem_range_of_isRoot (Polynomial.map_ne_zero hf) (i := (ψ : A →+* E)) ?_
  rwa [Polynomial.map_map, ψ.comp_algebraMap, IsRoot, eval_map, ← aeval_def]

/-- A root of `g` in `E` generates a copy of `U`. -/
theorem Shape.exists_emb (h : Shape U g) {θ : E} (hθ : aeval θ g = 0) :
    ∃ ψ : U →ₐ[F] E, θ ∈ ψ.range ∧ ψ.range ≤ Algebra.adjoin F {θ} := by
  have hi : IsIntegral F θ := ⟨g, h.monic, hθ⟩
  have hs : ((minpoly F θ).map (algebraMap F U)).Splits :=
    h.splits.of_dvd (Polynomial.map_ne_zero h.monic.ne_zero)
      (Polynomial.map_dvd _ (minpoly.dvd F θ hθ))
  obtain ⟨x, hx⟩ := exists_root_of_splits hs (minpoly.natDegree_pos hi).ne'
  have hxg : aeval x g = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd F θ hθ) hx
  have hxi := IsIntegral.of_finite F x
  let pb := PowerBasis.ofAdjoinEqTop hxi (h.gen x hxg)
  have hm : minpoly F pb.gen = minpoly F θ :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) hx (minpoly.monic hi)).symm
  let ψ := pb.lift θ (by rw [hm]; exact minpoly.aeval F θ)
  have hψ : ψ x = θ := pb.lift_gen _ _
  refine ⟨ψ, ⟨x, hψ⟩, ?_⟩
  rw [← Algebra.map_top, ← h.gen x hxg, AlgHom.map_adjoin, Set.image_singleton, hψ]

theorem Shape.dvd_finrank (h : Shape U g) {θ : E} (hθ : aeval θ g = 0) :
    finrank F U ∣ finrank F E := by
  obtain ⟨ψ, -⟩ := h.exists_emb hθ
  let _ : Algebra U E := ψ.toRingHom.toAlgebra
  have : IsScalarTower F U E := IsScalarTower.of_algHom ψ
  exact ⟨_, (finrank_mul_finrank F U E).symm⟩

/-- Every irreducible factor of `g` has degree `[U : F]`. -/
theorem Shape.natDegree_fac (h : Shape U g) {f : F[X]} (hm : f.Monic) (hi : Irreducible f)
    (hd : f ∣ g) : f.natDegree = finrank F U := by
  have hs : (f.map (algebraMap F U)).Splits :=
    h.splits.of_dvd (Polynomial.map_ne_zero h.monic.ne_zero) (Polynomial.map_dvd _ hd)
  obtain ⟨x, hx⟩ := exists_root_of_splits hs hi.natDegree_pos.ne'
  rw [minpoly.eq_of_irreducible_of_monic hi hx hm]
  exact (PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite F x)
    (h.gen x (aeval_eq_zero_of_dvd_aeval_eq_zero hd hx))).finrank.symm

/-- A polynomial of shape `U` and degree `[U : F]` is irreducible. -/
theorem Shape.irr (h : Shape U g) (hd : g.natDegree = finrank F U) (h0 : g.natDegree ≠ 0) :
    Irreducible g := by
  obtain ⟨x, hx⟩ := exists_root_of_splits h.splits h0
  have hi := IsIntegral.of_finite F x
  have : g = minpoly F x := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) h.monic
    (minpoly.dvd F x hx) (by
      rw [hd]; exact (PowerBasis.ofAdjoinEqTop hi (h.gen x hx)).finrank.le)
  rw [this]; exact minpoly.irreducible hi

theorem Shape.splits_of_emb (h : Shape U g) {θ : E} (hθ : aeval θ g = 0) :
    (g.map (algebraMap F E)).Splits :=
  h.splits.of_algHom (h.exists_emb hθ).choose

end Abs

theorem splits_of_finrank_one {F U : Type} [Field F] [Field U] [Algebra F U] {g : F[X]}
    (h1 : finrank F U = 1) (hs : (g.map (algebraMap F U)).Splits) : g.Splits := by
  have hb := Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h1
  let e := AlgEquiv.ofBijective (Algebra.ofId F U) hb
  have := hs.of_algHom e.symm.toAlgHom
  rwa [Algebra.algebraMap_self, Polynomial.map_id] at this

/-! ### Models over a local field -/

section Loc

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F]

/-- The lower coefficients. -/
def cfs {R : Type} [CommSemiring R] (n : ℕ) (f : R[X]) : Fin n → R := fun i => f.coeff i

theorem adjoin_add_nat (ζ : AlgebraicClosure F) (j : ℕ) :
    F⟮ζ + j⟯ = F⟮ζ⟯ := by
  apply le_antisymm <;> rw [adjoin_simple_le_iff]
  · exact add_mem (mem_adjoin_simple_self F ζ) (_root_.natCast_mem _ j)
  · simpa using sub_mem (mem_adjoin_simple_self F (ζ + j)) (_root_.natCast_mem F⟮ζ + j⟯ j)

theorem adjoin_top_of {U : IntermediateField F (AlgebraicClosure F)} [FiniteDimensional F U]
    {θ : U} (h : finrank F U ≤ (minpoly F θ).natDegree) : Algebra.adjoin F {θ} = ⊤ := by
  have hi := IsIntegral.of_finite F θ
  rw [← adjoin_simple_eq_top_iff_of_isAlgebraic hi.isAlgebraic]
  exact eq_of_le_of_finrank_le le_top (by rwa [finrank_top', adjoin.finrank hi])

/-- A separable integral model whose roots all generate `Unr F d`. -/
theorem exists_model {d r : ℕ} (hd : d ≠ 0) :
    ∃ f : 𝒪[F][X], f.Monic ∧ f.natDegree = r * d ∧ (f.map (algebraMap 𝒪[F] F)).Separable ∧
      Shape (Unr F d) (f.map (algebraMap 𝒪[F] F)) := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_natCard_pow_sub_one (K := F) (AlgebraicClosure F) hd
  have hU : Unr F d = F⟮ζ⟯ := unramifiedExtension_eq_adjoin_simple hd hζ
  have hζi : IsIntegral 𝒪[F] ζ := (hζ.isIntegral (Nat.pos_of_ne_zero (KernelCore.Loc.mu_ne (F := F) hd))).tower_top
  have hint : ∀ j : ℕ, IsIntegral 𝒪[F] (ζ + j) := fun j => hζi.add (isIntegral_natCast j)
  have hF : ∀ j : ℕ, IsIntegral F (ζ + j) := fun j => (hint j).tower_top
  let p : ℕ → 𝒪[F][X] := fun j => minpoly 𝒪[F] (ζ + j)
  have hp : ∀ j, (p j).map (algebraMap 𝒪[F] F) = minpoly F (ζ + j) := fun j =>
    (minpoly.isIntegrallyClosed_eq_field_fractions' F (hint j)).symm
  have hdeg : ∀ j : ℕ, (minpoly F (ζ + j)).natDegree = d := fun j => by
    rw [← adjoin.finrank (hF j), adjoin_add_nat, ← hU]; exact finrank_unramifiedExtension hd
  have hinf : (Set.range p).Infinite := fun hfin => by
    have : (Set.range fun j : ℕ => ζ + j).Finite := by
      refine (hfin.biUnion (t := fun q => ((q.map (algebraMap 𝒪[F] F)).rootSet
        (AlgebraicClosure F))) fun q _ => rootSet_finite _ _).subset ?_
      rintro _ ⟨j, rfl⟩
      refine Set.mem_biUnion (Set.mem_range_self j) ?_
      rw [hp]; exact mem_rootSet.2 ⟨minpoly.ne_zero (hF j), minpoly.aeval F _⟩
    exact Set.infinite_range_of_injective (fun a b h => Nat.cast_injective (add_left_cancel h)) this
  obtain ⟨s, hs, hcard⟩ := hinf.exists_subset_card_eq r
  have hs' : ∀ q ∈ s, ∃ j, p j = q := fun q hq => hs hq
  have hmon : ∀ q ∈ s, q.Monic := fun q hq => by
    obtain ⟨j, rfl⟩ := hs' q hq; exact minpoly.monic (hint j)
  have hfm : (∏ q ∈ s, q).Monic := monic_prod_of_monic _ _ hmon
  refine ⟨∏ q ∈ s, q, hfm, ?_, ?_, hfm.map _, ?_, fun θ hθ => ?_⟩
  · rw [natDegree_prod_of_monic _ _ hmon, Finset.sum_const_nat (m := d), hcard]
    intro q hq; obtain ⟨j, rfl⟩ := hs' q hq
    rw [← (minpoly.monic (hint j)).natDegree_map (algebraMap 𝒪[F] F), hp, hdeg]
  · rw [Polynomial.map_prod]
    refine separable_prod' (fun a ha b hb hab => ?_) fun a ha => ?_
    · obtain ⟨i, rfl⟩ := hs' a ha; obtain ⟨j, rfl⟩ := hs' b hb
      rw [hp, hp]
      refine (minpoly.irreducible (hF i)).coprime_iff_not_dvd.2 fun hdv => hab ?_
      apply Polynomial.map_injective _ (IsFractionRing.injective 𝒪[F] F)
      rw [hp, hp]
      exact eq_of_monic_of_associated (minpoly.monic (hF i)) (minpoly.monic (hF j))
        ((minpoly.irreducible (hF i)).associated_of_dvd (minpoly.irreducible (hF j)) hdv)
    · obtain ⟨i, rfl⟩ := hs' a ha
      rw [hp]; exact (minpoly.irreducible (hF i)).separable
  · rw [Polynomial.map_prod, Polynomial.map_prod]
    refine Splits.prod fun a ha => ?_
    obtain ⟨i, rfl⟩ := hs' a ha
    have hmem : ζ + i ∈ Unr F d := by
      rw [hU, ← adjoin_add_nat ζ i]; exact mem_adjoin_simple_self F _
    have := Normal.splits (F := F) inferInstance (⟨ζ + i, hmem⟩ : Unr F d)
    rwa [IntermediateField.minpoly_eq, ← hp] at this
  · rw [Polynomial.map_prod, map_prod, Finset.prod_eq_zero_iff] at hθ
    obtain ⟨a, ha, hθ⟩ := hθ
    obtain ⟨i, rfl⟩ := hs' a ha
    rw [hp] at hθ
    refine adjoin_top_of ?_
    rw [← minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (hF i)) hθ
      (minpoly.monic (hF i)), hdeg, finrank_unramifiedExtension hd]

theorem aeval_sub_iff {U : IntermediateField F (AlgebraicClosure F)} (x : U) (g : F[X]) :
    aeval x g = 0 ↔ aeval (x : AlgebraicClosure F) g = 0 := by
  rw [IntermediateField.aeval_coe, ZeroMemClass.coe_eq_zero]

/-- The shape is stable under small perturbations. -/
theorem exists_near_shape {d : ℕ} {f : 𝒪[F][X]} (hf : f.Monic)
    (hsep : (f.map (algebraMap 𝒪[F] F)).Separable)
    (hS : Shape (Unr F d) (f.map (algebraMap 𝒪[F] F))) :
    ∃ T : ℕ, ∀ g : 𝒪[F][X], g.Monic → g.natDegree = f.natDegree →
      (∀ i, g.coeff i - f.coeff i ∈ IsLocalRing.maximalIdeal 𝒪[F] ^ T) →
      Shape (Unr F d) (g.map (algebraMap 𝒪[F] F)) := by
  obtain ⟨T, -, hT⟩ := exists_card_aroots_eq (AlgebraicClosure F) hf hsep
  refine ⟨T, fun g hg hd hc => ⟨hg.map _, ?_, fun θ hθ => adjoin_top_of ?_⟩⟩
  · have h1 := hS.splits
    rw [splits_iff_card_roots, natDegree_map] at h1 ⊢
    rw [← aroots_def, hT _ g hg hc, aroots_def, h1, hg.natDegree_map, hf.natDegree_map, hd]
  · by_contra hlt
    have hi := IsIntegral.of_finite F θ
    have hi' : IsIntegral F (θ : AlgebraicClosure F) := hi.map (Unr F d).val
    have := adjoin.finiteDimensional hi'
    have h0 : ((g.map (algebraMap 𝒪[F] F)).aroots F⟮(θ : AlgebraicClosure F)⟯).card ≠ 0 :=
      by
      have hm : AdjoinSimple.gen F (θ : AlgebraicClosure F) ∈
          (g.map (algebraMap 𝒪[F] F)).aroots F⟮(θ : AlgebraicClosure F)⟯ :=
        mem_aroots.2 ⟨(hg.map _).ne_zero, (aeval_sub_iff (U := F⟮(θ : AlgebraicClosure F)⟯)
          (AdjoinSimple.gen F _) _).2 ((aeval_sub_iff θ _).1 hθ)⟩
      exact (Multiset.card_pos_iff_exists_mem.2 ⟨_, hm⟩).ne'
    rw [hT _ g hg hc] at h0
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (Nat.pos_of_ne_zero h0)
    have hle : F⟮(θ : AlgebraicClosure F)⟯ ≤ Unr F d := adjoin_simple_le_iff.2 θ.2
    let y : Unr F d := ⟨x, hle x.2⟩
    have hy : aeval y (f.map (algebraMap 𝒪[F] F)) = 0 := (aeval_sub_iff _ _).2 ((aeval_sub_iff x _).1 (mem_aroots.1 hx).2)
    have htop := hS.gen y hy
    have h1 : (minpoly F y).natDegree = finrank F (Unr F d) :=
      ((PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite F y) htop).finrank).symm
    have h2 : minpoly F y = minpoly F x := by
      rw [IntermediateField.minpoly_eq, IntermediateField.minpoly_eq]
    have h3 := minpoly.natDegree_le (A := F) x
    rw [adjoin.finrank hi', ← IntermediateField.minpoly_eq, ← h2, h1] at h3
    exact hlt h3

end Loc

/-! ### Simultaneous approximation -/

section Glob

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum DegreeSixKernel KernelCore
open KernelCore.Ord

theorem castQ_castP' {R : Type} [CommRing R] [Algebra ℚ R] (f : ℤ[X]) :
    castQ R (castP ℚ f) = castP R f := by
  rw [castQ, castP, castP, Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ R).comp _)]

theorem map_toOv (v : Place) (f : ℤ[X]) :
    (f.map (Int.castRingHom 𝒪[Kv v])).map (algebraMap 𝒪[Kv v] (Kv v)) = castQ (Kv v) (castP ℚ f) := by
  rw [castQ_castP', castP, Polynomial.map_map, RingHom.ext_int ((algebraMap 𝒪[Kv v] (Kv v)).comp _)]

/-- A condition on polynomials over `ℚ_v` that holds on a nonempty open set of monic integral
polynomials of degree `n`. -/
def OpenCond (v : Place) (n : ℕ) (P : (Kv v)[X] → Prop) : Prop :=
  ∃ (c : Fin n → 𝒪[Kv v]) (T : ℕ), ∀ a : Fin n → ℤ,
    (∀ i, (a i : 𝒪[Kv v]) - c i ∈ IsLocalRing.maximalIdeal 𝒪[Kv v] ^ T) →
      P (castQ (Kv v) (castP ℚ (monicOfCoeff a)))

theorem openCond_shape (v : Place) {d r : ℕ} (hd : d ≠ 0) :
    OpenCond v (r * d) (Shape (Unr (Kv v) d)) := by
  have : CharZero (Kv v) := charZero_of_injective_algebraMap (algebraMap ℚ (Kv v)).injective
  obtain ⟨f, hf, hdeg, hsep, hS⟩ := exists_model (F := Kv v) (r := r) hd
  obtain ⟨T, hT⟩ := exists_near_shape hf hsep hS
  refine ⟨cfs _ f, T, fun a ha => ?_⟩
  rw [← map_toOv, map_monicOfCoeff]
  refine hT _ (monic_monicOfCoeff _) (by rw [natDegree_monicOfCoeff, hdeg]) fun i => ?_
  conv => rw [← monicOfCoeff_coeff hf hdeg]
  by_cases hi : i < r * d
  · rw [coeff_monicOfCoeff _ ⟨i, hi⟩, coeff_monicOfCoeff _ ⟨i, hi⟩]; exact ha _
  · rw [← coeff_sub]
    have : (monicOfCoeff (fun i => Int.castRingHom 𝒪[Kv v] (a i)) - monicOfCoeff fun i : Fin (r * d) =>
        f.coeff i).coeff i = 0 := by
      rcases (not_lt.1 hi).eq_or_lt with rfl | hlt
      · simp
      · rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_monicOfCoeff]),
          coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_monicOfCoeff]), sub_zero]
    rw [this]; exact zero_mem _

theorem exists_approx_int (V : Finset Place) (c : ∀ v, 𝒪[Kv v]) (T : Place → ℕ) :
    ∃ a : ℤ, ∀ v ∈ V, (a : 𝒪[Kv v]) - c v ∈ IsLocalRing.maximalIdeal 𝒪[Kv v] ^ T v := by
  obtain ⟨a, ha⟩ := exists_forall_valued_sub_le (K := ℚ) V
    (fun v => v.integerEquivAdicCompletionIntegers (c v)) T
  obtain ⟨z, rfl⟩ := exists_int_eq a
  refine ⟨z, fun v hv => (mem_maximalIdeal_integer_pow_iff v).2 ?_⟩
  change Valued.v ((z : Kv v) - c v) ≤ _
  rw [Valuation.map_sub_swap]
  have := ha v hv
  rwa [map_intCast] at this

theorem exists_deep (V : Finset Place) (T : Place → ℕ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ v ∈ V, (N : 𝒪[Kv v]) ∈ IsLocalRing.maximalIdeal 𝒪[Kv v] ^ T v := by
  refine ⟨∏ v ∈ V, v.prime ^ T v,
    Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (prime_prime v).ne_zero, fun v hv => ?_⟩
  rw [mem_maximalIdeal_integer_pow_iff]
  change VDeep v (T v) (((∏ v ∈ V, v.prime ^ T v : ℕ) : ℕ) : Kv v)
  exact (vdeep_natCast_iff _ _).2 (Finset.dvd_prod_of_mem (fun v : Place => v.prime ^ T v) hv)

/-- A monic integral polynomial satisfying open conditions at finitely many places, together
with a modulus preserving them. -/
theorem exists_coeffs (V : Finset Place) (n : ℕ) (P : ∀ v, (Kv v)[X] → Prop)
    (h : ∀ v ∈ V, OpenCond v n (P v)) :
    ∃ (a : Fin n → ℤ) (N : ℕ), N ≠ 0 ∧ ∀ b : Fin n → ℤ, ∀ v ∈ V,
      P v (castQ (Kv v) (castP ℚ (monicOfCoeff fun i => a i + (N : ℤ) * b i))) := by
  have h' : ∀ v, ∃ (c : Fin n → 𝒪[Kv v]) (T : ℕ), v ∈ V → ∀ a : Fin n → ℤ,
      (∀ i, (a i : 𝒪[Kv v]) - c i ∈ IsLocalRing.maximalIdeal 𝒪[Kv v] ^ T) →
        P v (castQ (Kv v) (castP ℚ (monicOfCoeff a))) := fun v => by
    by_cases hv : v ∈ V
    · obtain ⟨c, T, h⟩ := h v hv; exact ⟨c, T, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hv⟩
  choose c T hT using h'
  choose a ha using fun i => exists_approx_int V (fun v => c v i) T
  obtain ⟨N, hN, hNv⟩ := exists_deep V T
  refine ⟨a, N, hN, fun b v hv => hT v hv _ fun i => ?_⟩
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, add_sub_right_comm]
  exact add_mem (ha i v hv) (Ideal.mul_mem_right _ _ (hNv v hv))

/-- A monic real polynomial of even positive degree is bounded below. -/
theorem exists_lower {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) (c : Fin n → ℝ) :
    ∃ B : ℝ, ∀ x : ℝ, -B ≤ x ^ n + ∑ i : Fin n, c i * x ^ (i : ℕ) := by
  set A : ℝ := ∑ i, |c i| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨A + A ^ n, fun x => ?_⟩
  have hx : x ^ n = |x| ^ n := (hn.pow_abs x).symm
  have h1 : ∀ i : Fin n, -(|c i| * (1 + |x| ^ (n - 1))) ≤ c i * x ^ (i : ℕ) := fun i => by
    have hp : |x| ^ (i : ℕ) ≤ 1 + |x| ^ (n - 1) := by
      rcases le_total |x| 1 with h | h
      · linarith [pow_le_one₀ (n := (i : ℕ)) (abs_nonneg x) h,
          pow_nonneg (abs_nonneg x) (n - 1)]
      · linarith [pow_le_pow_right₀ h (Nat.le_sub_one_of_lt i.2)]
    have : |c i * x ^ (i : ℕ)| ≤ |c i| * (1 + |x| ^ (n - 1)) := by
      rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    linarith [neg_abs_le (c i * x ^ (i : ℕ))]
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← hA] at h2
  have h3 : A * |x| ^ (n - 1) ≤ x ^ n + A ^ n := by
    rw [hx]
    have e : ∀ y : ℝ, y * y ^ (n - 1) = y ^ n := fun y => by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]
    rcases le_total A |x| with h | h
    · have := mul_le_mul_of_nonneg_right h (pow_nonneg (abs_nonneg x) (n - 1))
      rw [e] at this
      linarith [pow_nonneg hA0 n]
    · have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) h (n - 1)) hA0
      rw [e] at this
      linarith [pow_nonneg (abs_nonneg x) n]
  linarith

/-- Shifting the constant term by a multiple of `N` removes all real roots. -/
theorem exists_noReal {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) (a : Fin n → ℤ) {N : ℕ}
    (hN : N ≠ 0) : ∃ b : Fin n → ℤ, ∀ x : ℝ,
      aeval x (castP ℚ (monicOfCoeff fun i => a i + (N : ℤ) * b i)) ≠ 0 := by
  obtain ⟨B, hB⟩ := exists_lower hn hn0 fun i => (a i : ℝ)
  obtain ⟨t, ht⟩ := exists_nat_gt B
  let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
  refine ⟨Pi.single i0 (t : ℤ), fun x => ?_⟩
  rw [← eval_map_algebraMap, ← castQ, castQ_castP', castP, map_monicOfCoeff,
    TauCeti.Polynomial.eval_monicOfCoeff]
  have e : ∀ i : Fin n, ((Int.castRingHom ℝ (a i + (N : ℤ) *
      (Pi.single i0 (t : ℤ) : Fin n → ℤ) i)) * x ^ (i : ℕ)) =
      (a i : ℝ) * x ^ (i : ℕ) + if i = i0 then (N : ℝ) * t else 0 := fun i => by
    by_cases h : i = i0
    · subst h; simp [i0]
    · simp [h]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have := mul_le_mul_of_nonneg_right hN1 (Nat.cast_nonneg (α := ℝ) t)
  have := hB x
  exact (show (0 : ℝ) < x ^ n + (∑ i : Fin n, (a i : ℝ) * x ^ (i : ℕ) + N * t) by linarith).ne'

theorem irr_of_map {F K : Type} [Field F] [Field K] (φ : F →+* K) {f : F[X]} (hm : f.Monic)
    (h : Irreducible (f.map φ)) : Irreducible f :=
  hm.irreducible_of_irreducible_map φ f h

theorem exists_mu {v : Place} {q : ℕ} (hd : q ∣ v.prime - 1) : ∃ ζ : Kv v, IsPrimitiveRoot ζ q := by
  obtain ⟨ζ, hζ⟩ := TauCeti.exists_isPrimitiveRoot_natCard_residueField_sub_one (Kv v)
  rw [IsDedekindDomain.HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm,
    asIdeal_eq, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank,
    Module.finrank_self, pow_one] at hζ
  have hn := Nat.sub_pos_of_lt (prime_prime v).one_lt
  obtain ⟨d, e⟩ := hd
  exact ⟨_, hζ.pow hn (e.trans (mul_comm q d))⟩

theorem finrank_unr (v : Place) {d : ℕ} (hd : d ≠ 0) : finrank (Kv v) (Unr (Kv v) d) = d :=
  TauCeti.finrank_unramifiedExtension (K := Kv v) (Ω := AlgebraicClosure (Kv v)) hd

/-- `f` has local degree `d` at `v`, every factor generating the unramified extension. -/
def ShAt (v : Place) (d : ℕ) (f : ℚ[X]) : Prop := Shape (Unr (Kv v) d) (castQ (Kv v) f)

theorem ShAt.splits {v : Place} {f : ℚ[X]} (h : ShAt v 1 f) : (castQ (Kv v) f).Splits :=
  splits_of_finrank_one (finrank_unr v one_ne_zero) (Shape.splits h)

theorem ShAt.irr {v : Place} {f : ℚ[X]} (h0 : f.natDegree ≠ 0) (h : ShAt v f.natDegree f) :
    Irreducible (castQ (Kv v) f) :=
  Shape.irr h (by rw [finrank_unr v h0, castQ, natDegree_map]) (by rwa [castQ, natDegree_map])

theorem ShAt.fac {v : Place} {d : ℕ} (hd : d ≠ 0) {f : ℚ[X]} (h : ShAt v d f) :
    ∀ g : (Kv v)[X], g.Monic → Irreducible g → g ∣ castQ (Kv v) f → d ∣ g.natDegree :=
  fun g hg hi hgf => by rw [Shape.natDegree_fac h hg hi hgf, finrank_unr v hd]

/-- A monic irreducible polynomial of even degree `n` without real roots and with prescribed
local degrees. -/
theorem exists_poly {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) (V : Finset Place) (d : Place → ℕ)
    (hd : ∀ v ∈ V, d v ≠ 0 ∧ d v ∣ n) :
    ∃ f : ℚ[X], f.Monic ∧ f.natDegree = n ∧ Irreducible f ∧ (∀ x : ℝ, aeval x f ≠ 0) ∧
      ∀ v ∈ V, ShAt v (d v) f := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (V.sup Place.prime + 1)
  let u := placeOf p hpp
  have hu : u ∉ V := fun h => by
    have := Finset.le_sup (f := Place.prime) h
    rw [show Place.prime u = p from prime_placeOf _ _] at this; omega
  let e : Place → ℕ := fun v => if v ∈ V then d v else n
  have he : ∀ v ∈ V, e v = d v := fun v hv => if_pos hv
  have heu : e u = n := if_neg hu
  obtain ⟨a, N, hN, hS⟩ := exists_coeffs (insert u V) n
    (fun v => Shape (Unr (Kv v) (e v))) fun v hv => by
      obtain ⟨h0, r, hr⟩ : e v ≠ 0 ∧ e v ∣ n := by
        by_cases hv : v ∈ V
        · rw [he v hv]; exact hd v hv
        · rw [show e v = n from if_neg hv]; exact ⟨hn0, dvd_rfl⟩
      have := openCond_shape v (r := r) h0
      rwa [mul_comm, ← hr] at this
  obtain ⟨b, hb⟩ := exists_noReal hn hn0 a hN
  have hS := hS b
  set f := monicOfCoeff fun i => a i + (N : ℤ) * b i
  have hfm : (castP ℚ f).Monic := (monic_monicOfCoeff _).map _
  have hfd : (castP ℚ f).natDegree = n :=
    ((monic_monicOfCoeff _).natDegree_map _).trans (natDegree_monicOfCoeff _)
  have hSu : ShAt u (castP ℚ f).natDegree (castP ℚ f) := by
    have := hS u (Finset.mem_insert_self _ _)
    rwa [heu, ← hfd] at this
  exact ⟨_, hfm, hfd, irr_of_map _ hfm (hSu.irr (hfd ▸ hn0)), hb,
    fun v hv => by have := hS v (Finset.mem_insert_of_mem hv); rwa [he v hv] at this⟩

end Glob

end CountCover.Mt

end
end
