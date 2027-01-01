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
public import DegreeSixKernel.LatticeDecay.Ei.BN.Main
public import DegreeSixKernel.KernelCore.Loc.Fld
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Cubics over a number field with prescribed local behaviour -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false
set_option linter.unnecessarySimpa false

namespace LatticeDecay.Ei.Sh

open Polynomial IntermediateField Module TauCeti ValuativeRel
open KernelCore.Loc (Unr)

noncomputable section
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
/-! ### Cubics over a local field -/

/-- The cubic `X³ - a X² + b X - c`. -/
def cub {R : Type} [CommRing R] (c : Fin 3 → R) : R[X] := BN.cpoly (c 0) (c 1) (c 2)

theorem map_cub {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (c : Fin 3 → R) :
    (cub c).map φ = cub fun i ↦ φ (c i) := BN.map_cpoly ..

/-- The coefficients of a cubic. -/
def cof {R : Type} [CommRing R] (f : R[X]) : Fin 3 → R := ![-f.coeff 2, f.coeff 1, -f.coeff 0]

theorem cub_cof {R : Type} [CommRing R] [Nontrivial R] {f : R[X]} (hf : f.Monic)
    (hd : f.natDegree = 3) : cub (cof f) = f := by
  refine Polynomial.ext fun n ↦ ?_
  rw [cub, BN.cpoly_coeff]
  rcases n with _ | _ | _ | _ | n
  · simp [cof]
  · simp [cof]
  · simp [cof]
  · have := hf.coeff_natDegree; rw [hd] at this; simpa using this.symm
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

theorem coeff_cub_sub {R : Type} [CommRing R] {I : Ideal R} {c d : Fin 3 → R}
    (h : ∀ i, c i - d i ∈ I) (n : ℕ) : (cub c).coeff n - (cub d).coeff n ∈ I := by
  rw [cub, cub, BN.cpoly_coeff, BN.cpoly_coeff]
  split_ifs
  · rw [neg_sub_neg, ← neg_sub]; exact I.neg_mem (h 2)
  · exact h 1
  · rw [neg_sub_neg, ← neg_sub]; exact I.neg_mem (h 0)
  · simp
  · simp

section Loc2
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F]

/-- An open condition on cubics over a local field. -/
def OpenC (P : F[X] → Prop) : Prop :=
  ∃ (c : Fin 3 → 𝒪[F]) (T : ℕ), ∀ a : Fin 3 → 𝒪[F],
    (∀ i, a i - c i ∈ IsLocalRing.maximalIdeal 𝒪[F] ^ T) → P (cub fun i ↦ (a i : F))

theorem openC_of {d r : ℕ} (hd : d ≠ 0) (h3 : r * d = 3) {P : F[X] → Prop}
    (hP : ∀ g : F[X], g.natDegree = 3 → Shape (Unr F d) g → P g) : OpenC P := by
  obtain ⟨f, hf, hdeg, hsep, hS⟩ := exists_model (F := F) (r := r) hd
  obtain ⟨T, hT⟩ := exists_near_shape hf hsep hS
  refine ⟨cof f, T, fun a ha ↦ ?_⟩
  have e : (cub a).map (algebraMap 𝒪[F] F) = cub fun i ↦ (a i : F) := map_cub _ _
  have hg : (cub a).natDegree = 3 := BN.cpoly_natDegree ..
  rw [← e]
  refine hP _ (by rw [e]; exact BN.cpoly_natDegree ..) (hT _ (BN.cpoly_monic ..) (by rw [hg, hdeg, h3]) ?_)
  rw [← cub_cof hf (hdeg.trans h3)]
  exact coeff_cub_sub ha

theorem openC_irr : OpenC (F := F) Irreducible :=
  openC_of (d := 3) (r := 1) (by norm_num) rfl fun g hg hS ↦
    hS.irr (by rw [hg, finrank_unramifiedExtension (by norm_num)]) (by omega)

theorem splits_of_shape1 {g : F[X]} (hS : Shape (Unr F 1) g) : g.Splits := by
  have h1 : finrank F (Unr F 1) = 1 := finrank_unramifiedExtension one_ne_zero
  exact splits_of_finrank_one (U := Unr F 1) h1 hS.splits

theorem openC_splits : OpenC (F := F) fun g ↦ g.Splits :=
  openC_of (d := 1) (r := 3) one_ne_zero rfl fun _ _ hS ↦ splits_of_shape1 hS

end Loc2

/-! ### Over a number field -/

section Glob
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

variable {K : Type} [Field K] [NumberField K]

local instance (v : BN.Pl K) : Finite (𝓞 K ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

local instance (v : BN.Pl K) : CharZero (v.adicCompletion K) :=
  charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective

/-- The image of an integer in `𝒪_v`. -/
def toO (v : BN.Pl K) : 𝓞 K →+* 𝒪[v.adicCompletion K] :=
  (v.integerEquivAdicCompletionIntegers (K := K)).symm.toRingHom.comp
    (algebraMap (𝓞 K) (v.adicCompletionIntegers K))

theorem coe_toO (v : BN.Pl K) (a : 𝓞 K) :
    (toO v a : v.adicCompletion K) = algebraMap (𝓞 K) (v.adicCompletion K) a := (rfl)

theorem exists_approx (V : Finset (BN.Pl K)) (c : ∀ v : BN.Pl K, 𝒪[v.adicCompletion K])
    (T : BN.Pl K → ℕ) :
    ∃ a : 𝓞 K, ∀ v ∈ V, toO v a - c v ∈ IsLocalRing.maximalIdeal 𝒪[v.adicCompletion K] ^ T v := by
  obtain ⟨a, ha⟩ := exists_forall_valued_sub_le (K := K) V
    (fun v => v.integerEquivAdicCompletionIntegers (c v)) T
  refine ⟨a, fun v hv => (mem_maximalIdeal_integer_pow_iff v).2 ?_⟩
  change Valued.v ((toO v a : v.adicCompletion K) - c v) ≤ _
  rw [Valuation.map_sub_swap]
  exact ha v hv

/-- A cubic over `K` that is irreducible on `R` and splits completely on `S`. -/
theorem exists_cub (R S : Finset (BN.Pl K)) (hRS : Disjoint R S) :
    ∃ p : BN.C3 K,
      (∀ v ∈ R, Irreducible (p.poly.map (algebraMap K (v.adicCompletion K)))) ∧
      ∀ v ∈ S, (p.poly.map (algebraMap K (v.adicCompletion K))).Splits := by
  classical
  let P : ∀ v : BN.Pl K, (v.adicCompletion K)[X] → Prop := fun v g ↦
    if v ∈ R then Irreducible g else g.Splits
  have h' : ∀ v : BN.Pl K, OpenC (P v) := fun v ↦ by
    by_cases hv : v ∈ R
    · simpa [P, hv] using openC_irr (F := v.adicCompletion K)
    · simpa [P, hv] using openC_splits (F := v.adicCompletion K)
  choose c T hT using h'
  choose a ha using fun i ↦ exists_approx (R ∪ S) (fun v ↦ c v i) T
  have key : ∀ v ∈ R ∪ S, P v ((cub fun i ↦ (a i : K)).map (algebraMap K _)) := fun v hv ↦ by
    rw [map_cub]
    convert hT v (fun i ↦ toO v (a i)) fun i ↦ ha i v hv using 2
    funext i
    rw [coe_toO, RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
  refine ⟨⟨a 0, a 1, a 2⟩, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · have := key v (Finset.mem_union_left _ hv)
    simp only [P, hv, ↓reduceIte] at this
    exact this
  · have hn := Finset.disjoint_right.1 hRS hv
    have := key v (Finset.mem_union_right _ hv)
    simp only [P, hn, ↓reduceIte] at this
    exact this

end Glob

end

end LatticeDecay.Ei.Sh
end
