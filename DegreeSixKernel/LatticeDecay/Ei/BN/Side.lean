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
public import DegreeSixKernel.LatticeDecay.Ei.BN.Gal
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # One cubic extension inside a Galois extension -/

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero Polynomial
open scoped Pointwise AdicCompletionExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace LatticeDecay.Ei.BN

noncomputable section
/-! ### Embeddings of cubic fields -/

section Emb

variable {B : Type} [Field B] {f : B[X]}

/-- The embedding of `B[X]/(f)` attached to a root. -/
def liftR {A : Type} [Field A] [Algebra B A] (x : A) (hx : aeval x f = 0) :
    AdjoinRoot f →ₐ[B] A :=
  AdjoinRoot.liftAlgHom f (Algebra.ofId B A) x hx

theorem liftR_mk {A : Type} [Field A] [Algebra B A] (x : A) (hx : aeval x f = 0) (q : B[X]) :
    liftR x hx (AdjoinRoot.mk f q) = aeval x q := rfl

theorem liftR_root {A : Type} [Field A] [Algebra B A] (x : A) (hx : aeval x f = 0) :
    liftR x hx (AdjoinRoot.root f) = x := AdjoinRoot.lift_root hx

theorem aeval_root' (f : B[X]) : aeval (AdjoinRoot.root f) f = 0 := by
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

theorem finrank_adjoinRoot (hf : Irr3 f) : Module.finrank B (AdjoinRoot f) = 3 := by
  rw [(AdjoinRoot.powerBasis hf.monic.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hf.deg]

theorem liftR_bijective (hf : Irr3 f) {A : Type} [Field A] [Algebra B A]
    (hA : Module.finrank B A = 3) (x : A) (hx : aeval x f = 0) :
    Function.Bijective (liftR x hx) := by
  have : Fact (Irreducible f) := ⟨hf.irr⟩
  have : Module.Finite B (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.monic.ne_zero).finite
  have : Module.Finite B A := Module.finite_of_finrank_pos (by omega)
  have hi : Function.Injective (liftR x hx).toLinearMap := (liftR x hx).toRingHom.injective
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_adjoinRoot hf, hA])).1 hi⟩

/-- The isomorphism with `B[X]/(f)`. -/
def equivR (hf : Irr3 f) {A : Type} [Field A] [Algebra B A]
    (hA : Module.finrank B A = 3) (x : A) (hx : aeval x f = 0) : AdjoinRoot f ≃ₐ[B] A :=
  AlgEquiv.ofBijective _ (liftR_bijective hf hA x hx)

theorem equivR_mk (hf : Irr3 f) {A : Type} [Field A] [Algebra B A]
    (hA : Module.finrank B A = 3) (x : A) (hx : aeval x f = 0) (q : B[X]) :
    equivR hf hA x hx (AdjoinRoot.mk f q) = aeval x q := rfl

/-- A cubic without roots has no root in an extension of degree dividing `4`. -/
theorem no_root_of_dvd {A A' : Type} [Field A] [Field A'] [Algebra A A'] (ι : B →+* A)
    (hf : Irr3 f) (hno : ∀ r : A, f.eval₂ ι r ≠ 0)
    (hd : Module.finrank A A' ∣ 4) (r : A') : f.eval₂ ((algebraMap A A').comp ι) r ≠ 0 := by
  intro hr
  have hdeg : (f.map ι).natDegree = 3 := by rw [natDegree_map, hf.deg]
  have hirr : Irreducible (f.map ι) :=
    irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun x hx ↦
      hno x (by rwa [IsRoot, eval_map] at hx)
  have hr' : aeval r (f.map ι) = 0 := by rwa [aeval_def, eval₂_map]
  have := minpoly.degree_dvd (K := A) (⟨_, hf.monic.map ι, hr'⟩ : IsIntegral A r)
  rw [← minpoly.eq_of_irreducible_of_monic hirr hr' (hf.monic.map ι), hdeg] at this
  exact absurd (this.trans hd) (by decide)

theorem Irr3.map {A : Type} [Field A] [Algebra B A] (hf : Irr3 f)
    (hd : Module.finrank B A ∣ 4) : Irr3 (f.map (algebraMap B A)) := by
  have hdeg : (f.map (algebraMap B A)).natDegree = 3 := by rw [natDegree_map, hf.deg]
  refine ⟨hf.monic.map _, irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hdeg]; decide) fun x hx ↦ ?_, hdeg⟩
  rw [IsRoot, eval_map] at hx
  have := minpoly.degree_dvd (K := B) (⟨_, hf.monic, hx⟩ : IsIntegral B x)
  rw [← minpoly.eq_of_irreducible_of_monic hf.irr hx hf.monic, hf.deg] at this
  exact absurd (this.trans hd) (by decide)

end Emb

/-! ### Local behaviour of a cyclic cubic extension -/

section Loc

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem exists_cyc3 [IsGalois F K] (hK : Module.finrank F K = 3) :
    ∃ σ : K ≃ₐ[F] K, Cyc3 σ := by
  have hc : Nat.card (K ≃ₐ[F] K) = 3 := by rw [IsGalois.card_aut_eq_finrank, hK]
  have : Nontrivial (K ≃ₐ[F] K) := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : K ≃ₐ[F] K)
  exact ⟨σ, hK, hσ, inferInstance⟩

theorem spl_of_root {g : F[X]} (hg : Irr3 g) (hK : Module.finrank F K = 3) {θ : K}
    (hθ : aeval θ g = 0) {u : Pl F} {r : u.adicCompletion F} (hr : aeval r g = 0) :
    Spl F K u :=
  ⟨(liftR r hr).comp (equivR hg hK θ hθ).symm.toAlgHom⟩

theorem exists_root_of_spl {g : F[X]} {θ : K} (hθ : aeval θ g = 0) {u : Pl F}
    (h : Spl F K u) : ∃ r : u.adicCompletion F, aeval r g = 0 := by
  obtain ⟨φ⟩ := h
  exact ⟨φ θ, by rw [aeval_algHom_apply, hθ, map_zero]⟩

variable {σ : K ≃ₐ[F] K}

theorem Cyc3.mem_stab (h : Cyc3 σ) {u : Pl F} (hu : ¬ Spl F K u) (w : Pl K)
    [w.asIdeal.LiesOver u.asIdeal] (τ : K ≃ₐ[F] K) : τ • w.asIdeal = w.asIdeal := by
  have := h.gal
  set D := MulAction.stabilizer (K ≃ₐ[F] K) w.asIdeal
  have hd : Nat.card D ∣ 3 := h.card ▸ Subgroup.card_subgroup_dvd_card D
  rcases (Nat.dvd_prime Nat.prime_three).1 hd with h1 | h3
  · exfalso
    rw [card_stabilizer_eq_finrank_adicCompletion u w] at h1
    let e := AlgEquiv.ofBijective (Algebra.ofId (u.adicCompletion F) (w.adicCompletion K))
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h1)
    exact hu ⟨(e.symm.toAlgHom.restrictScalars F).comp
      (IsScalarTower.toAlgHom F K (w.adicCompletion K))⟩
  · have : D = ⊤ := Subgroup.eq_top_of_card_eq D (by rw [h3, h.card])
    exact (show τ ∈ D from this ▸ Subgroup.mem_top τ)

theorem Cyc3.inv (h : Cyc3 σ) {m : ℕ} (hu : ∀ u : Pl F, Abv m u → ¬ Spl F K u) : Inv m σ :=
  fun w hw x ↦ valuation_apply_eq_of_asIdeal_eq_smul σ
    (h.mem_stab (hu _ ((abv_under w).2 hw)) w σ).symm x

theorem Cyc3.uniq (h : Cyc3 σ) {m : ℕ} (hu : ∀ u : Pl F, Abv m u → ¬ Spl F K u)
    (w w' : Pl K) (hw : Abv m w) (_ : Abv m w') (he : w.under (𝓞 F) = w'.under (𝓞 F)) :
    w = w' := by
  have := h.gal
  have : w'.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := under_eq_iff_liesOver.1 he.symm
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (w.under (𝓞 F)).asIdeal
    w.asIdeal w'.asIdeal (K ≃ₐ[F] K)
  exact HeightOneSpectrum.ext ((h.mem_stab (hu _ ((abv_under w).2 hw)) w τ).symm.trans hτ)

/-- If `θ` generates `K/F`, `η = n θ` is integral and `η - σ η` divides a unit `Δ` in some
extension, then `K/F` is unramified. -/
theorem Cyc3.unr (h : Cyc3 σ) {E : Type} [Field E] [NumberField E] [Algebra K E]
    {η : K} (hη : IsIntegral ℤ η) (hmov : σ η ≠ η) {u : Pl F} {Δ : F} (hΔ : vl u Δ = 1)
    (hdiv : ∀ τ : K ≃ₐ[F] K, τ η ≠ η → ∃ z : E, IsIntegral ℤ z ∧
      algebraMap K E (algebraMap F K Δ) = algebraMap K E (τ η - η) * z) : Unr F K u := by
  have := h.gal
  obtain ⟨w, _⟩ := exists_above K u
  refine ⟨⟨w, inferInstance⟩, (Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := F) w.asIdeal).2 ?_⟩
  rw [eq_bot_iff]
  intro τ hτ
  rw [Subgroup.mem_bot]
  by_contra hne
  have hτ' : Cyc3 τ := ⟨h.rank, hne, h.gal⟩
  have hmov' : τ η ≠ η := fun e ↦ by
    obtain ⟨y, rfl⟩ := hτ'.fixed e
    exact hmov (σ.commutes y)
  obtain ⟨z, hz, hz'⟩ := hdiv τ hmov'
  let η' : 𝓞 K := ⟨η, hη⟩
  have hmem := Ideal.mem_inertia.1 hτ η'
  have hlt : vl w (τ η - η) < 1 := by
    have := (valuation_lt_one_iff_mem (K := K) w _).2 hmem
    have e : algebraMap (𝓞 K) K (τ • η') = τ η := algebraMap.coe_smul' τ η' K
    have e2 : algebraMap (𝓞 K) K (τ • η' - η') = τ η - η := by rw [map_sub, e]; rfl
    rw [← e2]; exact this
  obtain ⟨W, _⟩ := exists_above E w
  have h1 : vl W (algebraMap K E (algebraMap F K Δ)) = 1 := by
    rw [vl_algebraMap w W, vl_algebraMap u w, hΔ, one_pow, one_pow]
  have h2 : vl W (algebraMap K E (τ η - η)) < 1 := by
    rw [vl_algebraMap w W]; exact pow_lt_one' hlt (ram_ne_zero w W)
  have h3 : vl W z ≤ 1 := W.valuation_le_one (⟨z, hz⟩ : 𝓞 E)
  rw [hz', map_mul] at h1
  exact (mul_lt_one_of_lt_of_le h2 h3).ne h1

end Loc

end

end LatticeDecay.Ei.BN
end
