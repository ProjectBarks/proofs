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

public import QuaternionKernel.Inputs.Defs
public import QuaternionKernel.Detect.Quad
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Splitting

/-!
# The upper bound for the density of primes in the kernel of a ray class quotient, through the class field of that quotient
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open NumberField IsDedekindDomain Filter Topology TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields QuaternionKernel.Detect

namespace Inputs.Ray

noncomputable section

variable {L : Type} [Field L] [NumberField L] (R : RayQuot L)

/-- A modulus divisible by `R.m`, every place of `R.T` and every real place. -/
def modu : Modulus L where
  finitePart := R.m * ∏ v ∈ R.T, v.asIdeal
  finitePart_ne_bot := by
    rw [← Ideal.zero_eq_bot]
    refine mul_ne_zero R.m_supp.1 (Finset.prod_ne_zero_iff.mpr fun v _ => ?_)
    simpa using v.ne_bot
  infinitePart := (narrowModulus L).infinitePart

theorem mem_support (v : QuaternionKernel.Place L) : v ∈ (modu R).support ↔ v ∈ R.T := by
  rw [Modulus.mem_support_iff]
  constructor
  · intro h
    rcases v.prime.dvd_or_dvd h with h | h
    · exact R.m_supp.2 v (Ideal.le_of_dvd h)
    · obtain ⟨w, hw, hd⟩ := (Prime.dvd_finsetProd_iff v.prime _).mp h
      rwa [← HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd hd))]
  · intro h
    exact (Finset.dvd_prod_of_mem (fun v : QuaternionKernel.Place L => v.asIdeal) h).mul_left _

theorem mem_iff (I : Ideal (𝓞 L)) : I ∈ integralIdealsPrimeTo (modu R) ↔ QuaternionKernel.PrimeTo R.T I := by
  rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff, QuaternionKernel.PrimeTo]
  simp only [mem_support, Ideal.dvd_iff_le]

/-- Every real embedding comes from a real place. -/
theorem pos_of_forall {x : L}
    (h : ∀ w ∈ (narrowModulus L).infinitePart, 0 < InfinitePlace.embedding_of_isReal w.2 x)
    (σ : L →+* ℝ) : 0 < σ x := by
  let φ : L →+* ℂ := Complex.ofRealHom.comp σ
  have hφ : ComplexEmbedding.IsReal φ := by
    rw [ComplexEmbedding.isReal_iff]; ext y; simp [φ]
  have hw := InfinitePlace.isReal_mk_iff.mpr hφ
  have := h ⟨_, hw⟩ (mem_narrowModulus_infinitePart _)
  have e := InfinitePlace.embedding_of_isReal_apply hw x
  rw [InfinitePlace.embedding_mk_eq_of_isReal hφ] at e
  have e' : InfinitePlace.embedding_of_isReal hw x = σ x := Complex.ofReal_injective e
  rwa [← e']

/-- The homomorphism of `R` on integral ideals. -/
def hom : integralIdealsPrimeTo (modu R) →* Multiplicative R.G where
  toFun I := .ofAdd (R.f I)
  map_one' := by
    have h1 : QuaternionKernel.PrimeTo R.T (1 : Ideal (𝓞 L)) := (mem_iff R 1).mp (one_mem _)
    have := R.mul 1 1 h1 h1
    rw [mul_one] at this
    exact congrArg Multiplicative.ofAdd (left_eq_add.mp this)
  map_mul' I J := congrArg Multiplicative.ofAdd
    (R.mul I J ((mem_iff R I).mp I.2) ((mem_iff R J).mp J.2))

theorem hom_ker (J : integralIdealsPrimeTo (modu R)) (h : idealClass (modu R) J = 1) :
    hom R J = 1 := by
  obtain ⟨α, hα, hpos, hJ⟩ := (idealClass_eq_one_iff_exists_generator J).mp h
  change Multiplicative.ofAdd (R.f J) = 1
  rw [hJ, R.ray α (Ideal.mul_le_left (I := R.m) hα) (hJ ▸ (mem_iff R J).mp J.2)
    (pos_of_forall hpos)]
  rfl

/-- The induced homomorphism on the ray class group. -/
def lift : RayClassGroup (modu R) →* Multiplicative R.G := idealClassLift (hom R) (hom_ker R)

theorem lift_apply (J : integralIdealsPrimeTo (modu R)) :
    lift R (idealClass (modu R) J) = .ofAdd (R.f J) := idealClassLift_idealClass _ _ J

theorem lift_surj : Function.Surjective (lift R) := by
  refine idealClassLift_surjective _ fun x => ?_
  obtain ⟨I, hI, rfl⟩ := R.surj x.toAdd
  exact ⟨⟨I, (mem_iff R I).mpr hI⟩, rfl⟩

/-- The subgroup of the Galois group of the ray class field cut out by `R`. -/
def sub : Subgroup Gal(rayClassField (modu R)/L) :=
  (lift R).ker.map (rayClassArtinEquiv (modu R)).toMonoidHom

/-- The class field of `R`. -/
abbrev fld : IntermediateField L (rayClassField (modu R)) := IntermediateField.fixedField (sub R)

instance : IsAbelianGalois L (fld R) := IsAbelianGalois.tower_bot L _ (rayClassField (modu R))

theorem adm : IsAdmissibleModulus L (fld R) (modu R) :=
  (isAdmissibleModulus_rayClassField (modu R)).tower_bot

theorem ker_artin : (rayClassArtinMap (modu R) (adm R)).ker = (lift R).ker := by
  ext c
  obtain ⟨c, rfl⟩ := rayClassQuotient_surjective (modu R) c
  rw [MonoidHom.mem_ker, rayClassArtinMap_rayClassQuotient, ← MonoidHom.mem_ker,
    ker_ideleClassArtinMap L (fld R), mem_range_ideleClassNormMap_fixedField_iff, sub,
    ← rayClassArtinMap_rayClassQuotient (isAdmissibleModulus_rayClassField _),
    ← rayClassArtinEquiv_apply]
  exact Subgroup.mem_map_iff_mem (rayClassArtinEquiv (modu R)).injective

theorem finrank_fld : Module.finrank L (fld R) = Fintype.card R.G := by
  rw [← IsGalois.card_aut_eq_finrank, ← Subgroup.card_top (G := Gal(fld R/L)),
    ← MonoidHom.range_eq_top.mpr (rayClassArtinMap_surjective (adm R)), ← Subgroup.index_ker,
    ker_artin, Subgroup.index_ker, MonoidHom.range_eq_top.mpr (lift_surj R),
    Subgroup.card_top, Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card]

/-- Primes in the kernel split completely in the class field. -/
theorem split (v : QuaternionKernel.Place L) (hv : v ∉ R.T) (h0 : R.f v.asIdeal = 0) :
    (above (fld R) v).card = Fintype.card R.G ∧
      ∀ w ∈ above (fld R) v, Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal := by
  let J : integralIdealsPrimeTo (modu R) := ⟨v.asIdeal, (mem_iff R _).mpr ⟨v.ne_bot,
    fun w hw hle => hv (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hle) ▸ hw)⟩⟩
  have : (J : Ideal (𝓞 L)).IsMaximal := v.isMaximal
  have h1 : rayClassArtinMap (modu R) (adm R) (idealClass (modu R) J) = 1 := by
    rw [← MonoidHom.mem_ker, ker_artin, MonoidHom.mem_ker, lift_apply]
    exact congrArg Multiplicative.ofAdd h0
  constructor
  · have h := (ncard_primesOver_eq_finrank_iff_rayClassArtinMap_idealClass_eq_one (adm R) J).mpr h1
    rw [finrank_fld] at h
    rw [← h, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _
      (f := fun w : QuaternionKernel.Place (fld R) => w.asIdeal) fun _ _ e => HeightOneSpectrum.ext e]
    congr 1
    ext Q
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.isPrime, liesOver_of_mem_above hw⟩
    · rintro ⟨hQ, hl⟩
      exact ⟨⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩,
        mem_above.2 ((Ideal.liesOver_iff_dvd_map hQ.ne_top).1 hl), rfl⟩
  · intro w hw
    have := liesOver_of_mem_above hw
    have h := orderOf_rayClassArtinMap_idealClass (adm R) J w.asIdeal
    rw [h1, orderOf_one] at h
    rw [← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal, ← h, pow_one]

theorem bound : ∃ M : ℝ,
    ∀ᶠ s in 𝓝[>] (1 : ℝ), ∀ P : Finset (QuaternionKernel.Place L),
      (∀ v ∈ P, v ∉ R.T ∧ R.f v.asIdeal = 0) →
      ∑ v ∈ P, wt s v.asIdeal ≤ lam s / Fintype.card R.G + M := by
  classical
  obtain ⟨M, -, hM⟩ := prime_sum_bounds (fld R)
  have hg : (0 : ℝ) < Fintype.card R.G := by exact_mod_cast Fintype.card_pos
  refine ⟨M / Fintype.card R.G, hM.mono fun s hs P hP => ?_⟩
  have h := hs.1 (P.biUnion (above (fld R)))
  rw [Finset.sum_biUnion] at h
  · rw [Finset.sum_congr rfl (g := fun v => (Fintype.card R.G : ℝ) * wt s v.asIdeal),
      ← Finset.mul_sum] at h
    · rw [← add_div, le_div_iff₀ hg, mul_comm]; exact h
    · intro v hv
      obtain ⟨hc, hn⟩ := split R v (hP v hv).1 (hP v hv).2
      rw [Finset.sum_congr rfl (g := fun _ => wt s v.asIdeal) fun w hw => by
        simp only [wt, hn w hw], Finset.sum_const, hc, nsmul_eq_mul]
  · intro v _ v' _ hne
    exact Finset.disjoint_left.mpr fun w h h' =>
      hne ((mem_above_iff.mp h).symm.trans (mem_above_iff.mp h'))

end

end Inputs.Ray

namespace Inputs

/-- The contract `RayBound`. -/
theorem rayBound : RayBound := fun _ _ _ R => Ray.bound R

end Inputs
