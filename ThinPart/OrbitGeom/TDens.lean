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

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Splitting
public import TauCeti.NumberTheory.Chebotarev.Density.SplitsCompletely
public import TauCeti.NumberTheory.Chebotarev.Density.Abelian
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
public import TauCeti.RingTheory.ClassGroup.Basic

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option linter.style.openClassical false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open NumberField IsDedekindDomain TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
  NumberField.Chebotarev
open scoped symmDiff

variable {K : Type} [Field K] [NumberField K]

/-- The primes of `K` in the class `c`. -/
def clsSet (c : ClassGroup (𝓞 K)) : Set (HeightOneSpectrum (𝓞 K)) := {v | v.classGroupMk = c}

theorem mem_clsSet (c : ClassGroup (𝓞 K)) (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ frobeniusPrimeSet K (hilbertClassField K) (ConjClasses.mk (hilbertClassArtinEquiv K c)) ↔
      v.classGroupMk = c := by
  let J : integralIdealsPrimeTo (Modulus.one K) := ⟨v.asIdeal, by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff]
    exact ⟨v.ne_bot, by simp⟩⟩
  have : (J : Ideal (𝓞 K)).IsMaximal := v.isMaximal
  have hur : ∀ (Q : Ideal (𝓞 (hilbertClassField K))) [Q.IsPrime] [Q.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q := fun Q _ _ =>
    isUnramifiedAt_hilbertClassField K ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  have h := rayClassArtinMap_idealClass (isAdmissibleModulus_rayClassField (Modulus.one K)) J hur
  rw [← rayClassArtinEquiv_apply, ← hilbertClassArtinEquiv_oneEquivClassGroup, idealClass_apply,
    oneEquivClassGroup_rayClassMk] at h
  have e : v.classGroupMk = ClassGroup.mk K ((NumberFieldArithmetic.integralIdealsAwayHom K
      (Modulus.one K).support J : _) : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) := by
    rw [HeightOneSpectrum.classGroupMk_eq_mk K]
    exact congrArg _ (Units.ext (NumberFieldArithmetic.coe_integralIdealsAwayHom (K := K) (Modulus.one K).support J).symm)
  rw [mem_frobeniusPrimeSet_iff_artinSymbol_eq hur, ← h, e]
  constructor
  · intro h
    obtain ⟨g, hg⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 h)
    rw [mul_comm' g, mul_inv_cancel_right] at hg
    exact (hilbertClassArtinEquiv K).injective hg
  · intro h; rw [h]

theorem dens_clsSet (c : ClassGroup (𝓞 K)) :
    NumberField.Set.HasDirichletDensity (clsSet c) (1 / (Nat.card (ClassGroup (𝓞 K)) : ℝ)) := by
  have h := hasDirichletDensity_abelianFrobenius K (hilbertClassField K) mul_comm'
    (hilbertClassArtinEquiv K c)
  rw [← Nat.card_congr (hilbertClassArtinEquiv K).toEquiv] at h
  rwa [show clsSet c = _ from Set.ext fun v => (mem_clsSet c v).symm]

/-- The primes with class in a subgroup `N` have density `1 / [Cl : N]`. -/
theorem dens_sub (N : Subgroup (ClassGroup (𝓞 K))) :
    NumberField.Set.HasDirichletDensity {v : HeightOneSpectrum (𝓞 K) | v.classGroupMk ∈ N}
      (1 / (N.index : ℝ)) := by
  have h := NumberField.Set.hasDirichletDensity_biUnion_finset (s := (Finset.univ : Finset N))
    (f := fun c : N => clsSet c.1) (fun c _ => dens_clsSet c.1) fun c _ d _ hcd =>
      Set.disjoint_left.2 fun v h1 h2 => hcd (Subtype.ext (h1.symm.trans h2))
  have e : {v : HeightOneSpectrum (𝓞 K) | v.classGroupMk ∈ N} = ⋃ c ∈ (Finset.univ : Finset N), clsSet c.1 := by
    ext v; simp [clsSet]
  rw [e]
  convert h using 1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    ← N.card_mul_index]
  have : (Nat.card N : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  push_cast; field_simp

/-- Every class contains a prime of degree one outside any finite set. -/
theorem exists_prime_cls (c : ClassGroup (𝓞 K)) {B : Set (HeightOneSpectrum (𝓞 K))}
    (hB : B.Finite) : ∃ v, v.classGroupMk = c ∧ (Ideal.absNorm v.asIdeal).Prime ∧ v ∉ B := by
  have h := hasDirichletDensity_inter_compl_higherDegreePrimes_iff.2 (dens_clsSet c)
  obtain ⟨v, ⟨h1, h2⟩, h3⟩ := ((h.infinite (by simp)).sdiff hB).nonempty
  exact ⟨v, h1, not_not.1 (mt mem_higherDegreePrimes_iff_not_prime_absNorm.2 h2), h3⟩

/-- A subgroup of `Cl_K` containing almost all primes split in `L` has index `≤ [L : K]`. -/
theorem index_le_of_split (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (N : Subgroup (ClassGroup (𝓞 K))) {B : Set (HeightOneSpectrum (𝓞 K))} (hB : B.Finite)
    (h : ∀ v ∈ frobeniusPrimeSet K L 1, v ∉ B → v.classGroupMk ∈ N) : N.index ≤ finrank K L := by
  have h1 : NumberField.Set.HasDirichletDensity (frobeniusPrimeSet K L 1 \ B)
      (1 / finrank K L) :=
    (hasDirichletDensity_frobeniusPrimeSet_one K L).of_finite_symmDiff (hB.subset fun v hv => by
      rw [Set.mem_symmDiff] at hv
      rcases hv with hv | hv
      · exact absurd hv.1.1 hv.2
      · by_contra hb; exact hv.2 ⟨hv.1, hb⟩)
  have h2 := h1.mono (fun v (hv : v ∈ frobeniusPrimeSet K L 1 \ B) => h v hv.1 hv.2) (dens_sub N)
  have p1 : (0 : ℝ) < finrank K L := by exact_mod_cast finrank_pos
  have p2 : (0 : ℝ) < N.index := by exact_mod_cast Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  exact_mod_cast (one_div_le_one_div p1 p2).1 h2

end

end OrbitGeom.Tor
