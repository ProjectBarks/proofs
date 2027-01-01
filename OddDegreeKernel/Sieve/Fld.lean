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

public import OddDegreeKernel.Sieve.Def
public import TauCeti.NumberTheory.NumberField.Index.DedekindCriterion
import all OddDegreeKernel.Sieve.Def
import all TauCeti.Algebra.Polynomial.Degree.Operations
import all TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import all TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import all TauCeti.NumberTheory.NumberField.Discriminant.OfIntegralBasis
import all TauCeti.NumberTheory.NumberField.Index.Basic
import all TauCeti.NumberTheory.NumberField.Index.DedekindCriterion
import all TauCeti.NumberTheory.NumberField.Index.Discriminant
import all TauCeti.NumberTheory.NumberField.Index.Exponent
import all TauCeti.NumberTheory.NumberField.Index.PowerBasis
import all TauCeti.NumberTheory.NumberField.Minpoly
import all TauCeti.RingTheory.Polynomial.GaussLemma
import all TauCeti.RingTheory.Polynomial.Resultant.Basic
import all TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import all TauCeti.RingTheory.Polynomial.RootEnumeration
import all TauCeti.RingTheory.PowerBasis

/-! The field cut out by `g`, its index and Dedekind's criterion. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Sv

open Polynomial Finset Inputs Module NumberField
open TauCeti.NumberField

noncomputable section

theorem aeval_castP {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (x : A) (g : ℤ[X]) :
    aeval x (castP R g) = aeval x g := by
  rw [castP, ← algebraMap_int_eq, aeval_map_algebraMap]

theorem eval_castP_eq {R : Type} [CommRing R] (x : R) (g : ℤ[X]) :
    (castP R g).eval x = aeval x g := by
  rw [castP, eval_map, aeval_def, algebraMap_int_eq]

theorem irrQ {g : ℤ[X]} (hg : g.Monic) {p : ℕ} [Fact p.Prime] (h : InertMod p g) :
    Irreducible (castP ℚ g) := by
  rw [castP, ← algebraMap_int_eq, ← hg.irreducible_iff_irreducible_map_fraction_map]
  exact hg.irreducible_of_irreducible_map _ _ h

theorem minpoly_eq {g : ℤ[X]} (hg : g.Monic) (hi : Irreducible (castP ℚ g)) {A : Type}
    [Field A] [Algebra ℚ A] {x : A} (hx : aeval x g = 0) : minpoly ℚ x = castP ℚ g :=
  (minpoly.eq_of_irreducible_of_monic hi (by rwa [aeval_castP]) (hg.map _)).symm

theorem aeval_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A) (g : ℤ[X]) :
    aeval (φ x) g = φ (aeval x g) := aeval_algHom_apply φ.toIntAlgHom x g

variable {L : Type} [Field L] [NumberField L] {n : ℕ} {g : ℤ[X]} {u : 𝓞 L}

theorem aeval_coe (u : 𝓞 L) (g : ℤ[X]) : aeval (u : L) g = ((aeval u g : 𝓞 L) : L) :=
  aeval_map (algebraMap (𝓞 L) L) u g

section Gen

variable (hg : g.Monic) (hd : g.natDegree = n) (hi : Irreducible (castP ℚ g))
  (hL : IsField L n g u)
include hg hd hi hL

theorem root_coe : aeval (u : L) g = 0 := by rw [aeval_coe, hL.2]; rfl

theorem minpolyQ : minpoly ℚ (u : L) = castP ℚ g := minpoly_eq hg hi (root_coe hg hd hi hL)

theorem adjoin_top : IntermediateField.adjoin ℚ {(u : L)} = ⊤ := by
  rw [Field.primitive_element_iff_minpoly_natDegree_eq, minpolyQ hg hd hi hL, castP,
    hg.natDegree_map, hd, hL.1]

/-- `u` as a generator. -/
def gen : IntegralPrimitiveElement L :=
  ⟨u, (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
    (IsAlgebraic.of_finite ℚ _)).1 (adjoin_top hg hd hi hL)⟩

theorem minpolyZ : minpoly ℤ u = g := by
  apply map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
  rw [← RingOfIntegers.minpoly_rat_coe, minpolyQ hg hd hi hL, castP, algebraMap_int_eq]

theorem idx_pos : 0 < idx u := by
  have := (gen hg hd hi hL).index_pos
  rwa [IntegralPrimitiveElement.index_def] at this

theorem discr_g : g.discr = (idx u : ℤ) ^ 2 * discr L := by
  have := (gen hg hd hi hL).discr_minpoly_eq_index_sq_mul_discr
  have e : (gen hg hd hi hL).index = idx u := by
    rw [IntegralPrimitiveElement.index_def]; rfl
  rwa [e, show (gen hg hd hi hL).1 = u from rfl, minpolyZ hg hd hi hL] at this

theorem emb_inj : Function.Injective fun σ : L →ₐ[ℚ] ℂ => σ (u : L) := fun σ τ h => by
  refine (gen hg hd hi hL).powerBasis.algHom_ext ?_
  rw [IntegralPrimitiveElement.powerBasis_gen]; exact h

theorem exists_emb {A : Type} [Field A] [Algebra ℚ A] {x : A} (hx : aeval x g = 0) :
    ∃ σ : L →ₐ[ℚ] A, σ (u : L) = x := by
  have hgen : (gen hg hd hi hL).powerBasis.gen = u := IntegralPrimitiveElement.powerBasis_gen _
  have hx' : aeval x (minpoly ℚ (gen hg hd hi hL).powerBasis.gen) = 0 := by
    rw [hgen, minpolyQ hg hd hi hL, aeval_castP, hx]
  exact ⟨(gen hg hd hi hL).powerBasis.lift x hx', by
    rw [← hgen, PowerBasis.lift_gen]⟩

/-- A bound for the discriminant of `g`. -/
theorem discr_g_le {B : ℝ} (hB : 0 ≤ B) (h : ∀ σ : L →ₐ[ℚ] ℂ, ‖σ (u : L)‖ ≤ B) :
    |(g.discr : ℝ)| ≤ (2 * B) ^ (n * (n - 1)) := by
  set pb := (gen hg hd hi hL).powerBasis
  have hdim : pb.dim = n := by rw [← pb.finrank, hL.1]
  let e : Fin pb.dim ≃ (L →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by rw [AlgHom.card, pb.finrank]; simp)
  have h1 := Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e
  rw [(gen hg hd hi hL).discr_powerBasis_eq_minpoly_discr,
    show (gen hg hd hi hL).1 = u from rfl, minpolyZ hg hd hi hL] at h1
  have h2 := congrArg norm h1
  simp only [eq_intCast, map_intCast, Complex.norm_intCast, norm_prod, norm_pow] at h2
  rw [h2]
  have hsum : ∑ i : Fin pb.dim, (Ioi i).card * 2 = n * (n - 1) := by
    simp only [Fin.card_Ioi, Nat.sub_sub, add_comm 1]
    rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun i => pb.dim - (i + 1)),
      show ∑ i ∈ range pb.dim, (pb.dim - (i + 1)) = ∑ i ∈ range pb.dim, i by
        rw [← sum_range_reflect]; exact sum_congr rfl fun i hi => by have := mem_range.1 hi; omega,
      sum_range_id_mul_two, hdim]
  rw [← hsum, ← prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  rw [mul_comm _ 2, pow_mul, ← prod_const]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
  have a : ‖e j pb.gen‖ ≤ B := h (e j)
  have b : ‖e i pb.gen‖ ≤ B := h (e i)
  have c := norm_sub_le (e j pb.gen) (e i pb.gen)
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2

/-- Dedekind's criterion: a prime dividing the index makes `g` deficient. -/
theorem def_of_dvd {p : ℕ} [Fact p.Prime] (hp : p ∣ idx u) :
    ∃ d, 1 ≤ d ∧ d + d ≤ n ∧ Def p d g := by
  classical
  set θ := gen hg hd hi hL
  have hmin : minpoly ℤ θ.1 = g := minpolyZ hg hd hi hL
  have hidx : θ.index = idx u := by rw [IntegralPrimitiveElement.index_def]; rfl
  set G := g.map (Int.castRingHom (ZMod p)) with hG
  have hGm : G.Monic := hg.map _
  set F := UniqueFactorizationMonoid.normalizedFactors G
  have hF : ∀ φ ∈ F, Irreducible φ ∧ φ.Monic := fun φ hφ =>
    ⟨((Polynomial.mem_normalizedFactors_iff hGm.ne_zero).1 hφ).1,
      ((Polynomial.mem_normalizedFactors_iff hGm.ne_zero).1 hφ).2.1⟩
  let φ : F.toFinset → (ZMod p)[X] := fun i => i.1
  let e : F.toFinset → ℕ := fun i => F.count i.1
  have hfact : (minpoly ℤ θ.1).map (Int.castRingHom (ZMod p)) = ∏ i, φ i ^ e i := by
    have := leadingCoeff_mul_prod_normalizedFactors G
    rw [hGm.leadingCoeff, C_1, one_mul] at this
    rw [hmin, ← hG, prod_coe_sort F.toFinset fun ψ => ψ ^ F.count ψ, ← prod_multiset_count]
    exact this.symm
  have hlift : ∀ i, ∃ Φ : ℤ[X], Φ.map (Int.castRingHom (ZMod p)) = φ i ∧
      Φ.natDegree = (φ i).natDegree ∧ Φ.Monic := fun i =>
    lifts_and_natDegree_eq_and_monic (map_surjective _ ZMod.intCast_surjective _)
      (hF i.1 (Multiset.mem_toFinset.1 i.2)).2
  choose Φ hΦ hΦd hΦm using hlift
  obtain ⟨H, hH⟩ := θ.exists_C_mul_eq_minpoly_sub_prod hfact hΦ
  by_contra hno
  refine θ.not_dvd_index_of_forall_eq_one_or_not_dvd_map (φ := φ) (e := e)
    (fun i => (hF i.1 (Multiset.mem_toFinset.1 i.2)).1)
    (fun i => (hF i.1 (Multiset.mem_toFinset.1 i.2)).2) Subtype.val_injective
    (fun i => Multiset.count_pos.2 (Multiset.mem_toFinset.1 i.2)) hΦ hH (fun i => ?_)
    (hidx ▸ hp)
  by_contra hc
  push Not at hc
  obtain ⟨he, hdv⟩ := hc
  have he2 : 2 ≤ e i := by
    have h0 : 0 < e i := Multiset.count_pos.2 (Multiset.mem_toFinset.1 i.2)
    have : e i ≠ 1 := he
    omega
  set k := Φ i ^ (e i - 2) * ∏ j ∈ univ.erase i, Φ j ^ e j with hk
  have hkm : k.Monic := ((hΦm i).pow _).mul (monic_prod_of_monic _ _ fun j _ => (hΦm j).pow _)
  have hprod : ∏ j, Φ j ^ e j = Φ i ^ 2 * k := by
    rw [← mul_prod_erase _ _ (mem_univ i), hk, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' he2]
  have hdeg : (Φ i).natDegree + (Φ i).natDegree + k.natDegree = n := by
    have := congrArg natDegree hfact
    rw [hmin, hg.natDegree_map, hd] at this
    have h2 : (∏ j, Φ j ^ e j).map (Int.castRingHom (ZMod p)) = ∏ i, φ i ^ e i := by
      rw [Polynomial.map_prod]; simp only [Polynomial.map_pow, hΦ]
    rw [← h2, hprod, (((hΦm i).pow 2).mul hkm).natDegree_map,
      ((hΦm i).pow 2).natDegree_mul hkm, natDegree_pow] at this
    omega
  have hd1 : 1 ≤ (Φ i).natDegree := hΦd i ▸ (hF i.1 (Multiset.mem_toFinset.1 i.2)).1.natDegree_pos
  refine hno ⟨_, hd1, by omega, Φ i, k, H, hΦm i, rfl, hkm, hdeg.trans hd.symm, ?_, ?_⟩
  · rw [hH, hmin, hprod]; ring
  · rw [castP, hΦ]; exact hdv

end Gen

end

end CountPart.Sv
